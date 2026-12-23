/-
Satellites of closed braids by closed braids are closed braids.
-/
import Canon.Lemmas.Homfly.Satellite.CableTube
import Canon.Lemmas.Homfly.Annulus.SideBySide
import Canon.Lemmas.Homfly.SkeinPush

/-!
# Satellites of closed braids

Let a loop of configurations rest in the slots `0, 1, …` and then read the word `w`, and put the
closures of braids `β c` into thin tubes around its closed curves, the curve `c` starting in the
slot `f c`.  The result is the closed braid of the cables of `w`, preceded by the braids `β c` in
the slots of the cables of their base slots (`Homfly.exists_push_eq_braidClass`).

## Main definitions

* `Homfly.unsquash`: the inverse of the squashing of the radius.
* `Homfly.clusterPos`: the position of the image of a strand in the tube.

## Main results

* `Homfly.image_pushPoints_cableTube`.
* `Homfly.exists_push_eq_braidClass`.
-/

noncomputable section

namespace Homfly

open Set Function Annulus AnnulusLoop
open Braid (IsConfLoop IdleOn ReadsOn Holonomy BraidGroup slotsAfter cableOffset cableBraid
  cableOffset_add_le clusterSlots)
open Braid.ClosedBraid (cyl cyl_eq_cyl contDiff_cyl cyl_add_int_mul_two_pi
  existsUnique_sameCycle_cycleMin)
open scoped ContDiff

/-- The inverse of the squashing of the radius. -/
def unsquash (y : ℝ) : ℝ := (y - 1) / (2 - y)

/-- Unsquashed radii are positive. -/
theorem unsquash_pos {y : ℝ} (h1 : 1 < y) (h2 : y < 2) : 0 < unsquash y :=
  div_pos (by linarith) (by linarith)

/-- Squashing undoes unsquashing. -/
theorem squash_unsquash {y : ℝ} (h2 : y < 2) : squash (unsquash y) = y := by
  have h : (2 - y : ℝ) ≠ 0 := by linarith
  have h' : 1 + (y - 1) / (2 - y) = 1 / (2 - y) := by field_simp; ring
  rw [squash, unsquash, h']
  field_simp
  ring

/-- The order of squashed radii is that of the radii. -/
theorem squash_lt_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : squash a < squash b ↔ a < b :=
  ⟨fun h => not_le.1 fun hle => h.not_ge (hle.eq_or_lt.elim (fun e => e ▸ le_rfl)
    fun hlt => (squash_lt_squash hb hlt).le), squash_lt_squash ha⟩

/-- The order of unsquashed radii is that of the squashed ones. -/
theorem unsquash_lt_iff {a b : ℝ} (ha : 1 < a) (ha' : a < 2) (hb : 1 < b) (hb' : b < 2) :
    unsquash a < unsquash b ↔ a < b := by
  rw [← squash_lt_iff (unsquash_pos ha ha') (unsquash_pos hb hb'), squash_unsquash ha',
    squash_unsquash hb']

/-- Radii and heights in the same order at corresponding angles read the same word. -/
theorem readsOn_transfer {A : Type*} {n : ℕ} {r z r' z' : A → ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hr : ∀ φ a b, r b (φ / k) < r a (φ / k) → r' b φ < r' a φ)
    (hz : ∀ φ a b, z b (φ / k) < z a (φ / k) → z' b φ < z' a φ) :
    ∀ {w : List (Fin (n - 1) × Bool)} {e : A ≃ Fin n} {α β : ℝ}, ReadsOn r z w e α β →
      ReadsOn r' z' w e (α * k) (β * k) := by
  have hI : ∀ {α β φ : ℝ}, φ ∈ Icc (α * k) (β * k) → φ / k ∈ Icc α β := fun h =>
    ⟨(le_div_iff₀ hk).2 h.1, (div_le_iff₀ hk).2 h.2⟩
  intro w
  induction w with
  | nil =>
    exact fun h => ⟨mul_lt_mul_of_pos_right h.1 hk,
      fun φ hφ a b hab => hr φ a b (h.2 _ (hI hφ) a b hab)⟩
  | cons l w ih =>
    intro e α β h
    obtain ⟨t, u, h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨t * k, u * k, mul_lt_mul_of_pos_right h1 hk, mul_lt_mul_of_pos_right h2 hk,
      mul_lt_mul_of_pos_right h3 hk, fun φ hφ a b hab => hr φ a b (h4 _ (hI hφ) a b hab),
      fun φ hφ => ⟨fun a b hab hn => hr φ a b ((h5 _ (hI hφ)).1 a b hab hn), fun a b ha hb => ?_⟩,
      ih h6⟩
    have := (h5 _ (hI hφ)).2 a b ha hb
    cases hl : l.2 <;> simp [hl] at this ⊢ <;> exact hz _ _ _ this

/-- The position in the tube of the strand `P`, at the angle `φ` of the image, of the strand `p`
of a pattern. -/
def clusterPos (k : ℕ) (P p : ℝ → ℝ × ℝ) (ε φ : ℝ) : ℝ × ℝ :=
  ((P φ).1 + ε * ((p (φ / k)).1 - 3 / 2), (P φ).2 + ε * Real.arctan (p (φ / k)).2)

/-- The position depends smoothly on the angle. -/
theorem contDiff_clusterPos {k : ℕ} {P p : ℝ → ℝ × ℝ} {ε : ℝ} (hP : ContDiff ℝ ∞ P)
    (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (clusterPos k P p ε) := by
  have hd : ContDiff ℝ ∞ fun φ => p (φ / k) := hp.comp (contDiff_id.div_const _)
  exact (hP.fst.add (contDiff_const.mul (hd.fst.sub contDiff_const))).prodMk
    (hP.snd.add (contDiff_const.mul (Real.contDiff_arctan.comp hd.snd)))

/-- The tube carries a point of a strand to the cluster position. -/
theorem cableTube_strand {k : ℕ} {P p : ℝ → ℝ × ℝ} {ε : ℝ} (hk : 0 < k)
    (hP : ∀ φ, P (φ + k * (2 * Real.pi)) = P φ) (hp : ∀ θ, 0 < (p θ).1) (θ : ℝ) :
    cableTube k P ε (cyl (p θ) θ) = cyl (clusterPos k P p ε (k * θ)) (k * θ) := by
  have h : (k : ℝ) * θ / k = θ := by
    field_simp
  rw [show p θ = ((p θ).1, (p θ).2) from rfl, cableTube_cyl hP (hp θ), clusterPos, h]

/-- A field may be scaled by a positive function without changing the framed points. -/
theorem framedPointsOn_smul_field (γ f : ℝ → EuclideanSpace ℝ (Fin 3)) {g : ℝ → ℝ}
    (hg : ∀ t, 0 < g t) (s : Set ℝ) :
    framedPointsOn γ (fun t => g t • f t) s = framedPointsOn γ f s := by
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨t, ht, a, e * g t, b, ha, mul_pos he (hg t), by rw [smul_smul]⟩
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨t, ht, a, e / g t, b, ha, div_pos he (hg t),
      by rw [smul_smul, div_mul_cancel₀ _ (hg t).ne']⟩

/-- The tube carries the framed points of a strand to those of the image strand. -/
theorem image_pushPoints_cableTube {k : ℕ} {P p : ℝ → ℝ × ℝ} {ε : ℝ} (hk : 0 < k)
    (hPs : ContDiff ℝ ∞ P) (hP : ∀ φ, P (φ + k * (2 * Real.pi)) = P φ) (hps : ContDiff ℝ ∞ p)
    (hp : ∀ θ, 0 < (p θ).1) (hε : 0 < ε) :
    pushPoints (cableTube k P ε) '' framedPointsOn (fun θ => cyl (p θ) θ) (fun _ => vertical)
        univ =
      framedPointsOn (fun φ => cyl (clusterPos k P p ε φ) φ) (fun _ => vertical) univ := by
  have haxis : ∀ θ, 0 < axisDist (cyl (p θ) θ) := fun θ => by
    rw [show p θ = ((p θ).1, (p θ).2) from rfl, axisDist_cyl (hp θ).le]
    exact hp θ
  rw [image_pushPoints_framedPointsOn (γ := fun θ => cyl (p θ) θ)
    ((contDiff_cyl hps contDiff_id).differentiable (by simp))
    fun θ _ => (contDiffAt_cableTube hPs hP (haxis θ)).differentiableAt (by simp)]
  rw [show (fun θ => fderiv ℝ (cableTube k P ε) (cyl (p θ) θ) vertical) =
      fun θ => (ε / (1 + (p θ).2 ^ 2)) • vertical from
    funext fun θ => fderiv_cableTube_vertical hPs hP (hp θ) (p θ).2 θ,
    framedPointsOn_smul_field _ (fun _ => vertical) (fun θ => by positivity)]
  rw [show (cableTube k P ε ∘ fun θ => cyl (p θ) θ) =
      fun θ => (fun φ => cyl (clusterPos k P p ε φ) φ) ((k : ℝ) * θ) from
    funext fun θ => cableTube_strand hk hP hp θ]
  exact framedPointsOn_comp_mul (fun φ => cyl (clusterPos k P p ε φ) φ) (fun _ => vertical)
    (Nat.cast_pos.2 hk)

variable {n m : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {f : Fin m → Fin n}

/-- **The satellite of a closed braid by closed braids is a closed braid.** -/
theorem exists_push_eq_braidClass {F : Set ℂ} (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)
    (hc : IsConfLoop π r z) {w : List (Fin (n - 1) × Bool)} {γ : ℝ} (hγ : 0 < γ)
    (hidle : IdleOn r (Equiv.refl _) 0 γ) (hread : ReadsOn r z w (Equiv.refl _) γ (2 * Real.pi))
    (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k) (s : Fin n → ℕ)
    (hs : ∀ a, s (π a) = s a) {N : ℕ} (hN : ∑ a, s a = N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ (hE : IsEmbeddingFamily (fun _ => region) F fun c =>
          cableTube (minimalPeriod π (f c)) (squashPos r z (f c)) ε)
        (u : ∀ c, List (Fin (s (f c) - 1) × Bool)),
        ∃ D : Fin m → ClosedLink region,
          (∀ c, Quot.mk _ (D c) = wordClass mem_interior_region_of (u c)) ∧
          Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) (hE.push D) = braidClass hF
            ((List.ofFn fun c => BraidGroup.shiftHom (cableOffset s (Equiv.refl _) (f c))
                (cableOffset_add_le hN _ _) (BraidGroup.mk _ (FreeGroup.mk (u c)))).prod *
              cableBraid s hN w (Equiv.refl _)) := by
  classical
  obtain ⟨δ, hδ, -, hgap⟩ := exists_squashPos_gap hc
  have hk : ∀ c, 0 < minimalPeriod π (f c) := fun c =>
    Braid.ClosedBraid.minimalPeriod_pos π (f c)
  have hpd : ∀ c φ, squashPos r z (f c) (φ + minimalPeriod π (f c) * (2 * Real.pi)) =
      squashPos r z (f c) φ := fun c => squashPos_add_period hc (f c)
  -- points without strands
  rcases N with _ | M
  · refine ⟨1, one_pos, fun ε hε _ hE u => ?_⟩
    have h0 : ∀ c, s (f c) = 0 := fun c => by
      have := (Finset.sum_eq_zero_iff.1 hN) (f c) (Finset.mem_univ _)
      exact this
    refine ⟨fun c => ⟨_, isSurfaceTangle_curves mem_interior_region_of
      (Braid.ClosedBraid.isConfLoop_strandPos (u c)) (existsUnique_sameCycle_cycleMin _)⟩,
      fun c => rfl, ?_⟩
    obtain ⟨v, hv⟩ := exists_word ((List.ofFn fun c => BraidGroup.shiftHom
      (cableOffset s (Equiv.refl _) (f c)) (cableOffset_add_le hN _ _)
        (BraidGroup.mk _ (FreeGroup.mk (u c)))).prod * cableBraid s hN w (Equiv.refl _))
    rw [← hv, braidClass_mk]
    refine mk_eq_loopClass _ ((hE.points_pushUnion fun c =>
      isSurfaceTangle_curves mem_interior_region_of
        (Braid.ClosedBraid.isConfLoop_strandPos (u c))
        (existsUnique_sameCycle_cycleMin _)).trans ?_)
    have he : ∀ {j : ℕ}, j = 0 → ∀ (r z : Fin j → ℝ → ℝ), loopPoints r z = ∅ := by
      rintro j rfl r z
      exact iUnion_of_empty _
    rw [he rfl]
    refine iUnion_eq_empty.2 fun c => ?_
    rw [points_curves (Braid.ClosedBraid.isConfLoop_strandPos (u c))
      (existsUnique_sameCycle_cycleMin _), he (h0 c), image_empty]
  -- the place of a strand in its cycle
  have hloc : ∀ a, ∃ c : Fin m, ∃ d : ℕ, d < minimalPeriod π (f c) ∧ (π ^ d) (f c) = a := by
    intro a
    obtain ⟨c, hca, -⟩ := hf a
    obtain ⟨d, -, hd⟩ := hca.exists_pow_eq' 
    refine ⟨c, d % minimalPeriod π (f c), Nat.mod_lt _ (hk c), ?_⟩
    rw [← hd, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow,
      iterate_mod_minimalPeriod_eq]
  choose cp dp hdlt hda using hloc
  have huniq : ∀ c d, d < minimalPeriod π (f c) → ∀ a, (π ^ d) (f c) = a →
      cp a = c ∧ dp a = d := by
    intro c d hd a ha
    obtain rfl : cp a = c := (hf a).unique ⟨dp a, by simpa using hda a⟩ ⟨d, by simpa using ha⟩
    refine ⟨rfl, iterate_injOn_Iio_minimalPeriod (hdlt a) hd ?_⟩
    simpa only [Equiv.Perm.iterate_eq_pow] using (hda a).trans ha.symm
  have hsp : ∀ a, s a = s (f (cp a)) := fun a => by
    have : ∀ d b, s ((π ^ d) b) = s b := by
      intro d
      induction d with
      | zero => simp
      | succ d ih => exact fun b => by rw [pow_succ', Equiv.Perm.mul_apply, hs, ih]
    conv_lhs => rw [← hda a]
    exact this _ _
  set ν := Braid.cableSlot s hN (Equiv.refl (Fin n))
  obtain ⟨η₁, hη₁, hcluster⟩ := Braid.exists_readsOn_cluster (r := fun a θ => squash (r a θ))
    (z := z) hN ν (fun a => (contDiff_squashPos hc a).continuous.fst) (e := Equiv.refl _)
    (α := 0) (β := γ) (fun θ hθ a b hab => squash_lt_squash (hc.pos b θ) (hidle θ hθ a b hab))
  have hsqread : ReadsOn (fun a θ => squash (r a θ)) z w (Equiv.refl _) (γ / 2) (2 * Real.pi) := by
    have h1 : ReadsOn r z w (Equiv.refl _) (γ / 2) (2 * Real.pi) :=
      ReadsOn.extend_left (by linarith) (hidle.mono (by linarith) le_rfl) hread
    simpa using readsOn_transfer (r' := fun a θ => squash (r a θ)) (z' := z) one_pos
      (fun φ a b h => squash_lt_squash (hc.pos b φ) (by simpa using h))
      (fun φ a b h => by simpa using h) h1
  obtain ⟨η₂, hη₂, hcable⟩ := Braid.exists_holonomy_cluster (r := fun a θ => squash (r a θ))
    (z := z) hN ν (fun a => (contDiff_squashPos hc a).continuous.fst) hc.continuous_z hsqread
  refine ⟨min δ (min η₁ η₂ / 3), lt_min hδ (div_pos (lt_min hη₁ hη₂) three_pos),
    fun ε hε hε₀ hE u => ?_⟩
  have hεδ : ε ≤ δ := hε₀.trans (min_le_left _ _)
  have hεη : 3 * ε ≤ min η₁ η₂ := by linarith [hε₀.trans (min_le_right _ _)]
  have hγ2 : γ < 2 * Real.pi := hread.lt
  -- the windows of the patterns
  let T : ℕ → ℝ := fun l => γ / 2 * l / m
  have hm : ∀ c : Fin m, (0 : ℝ) < m := fun c => by exact_mod_cast c.pos
  have hTmono : ∀ {i j : ℕ}, i ≤ j → T i ≤ T j := fun h => by
    simp only [T]
    gcongr
  have hTm : ∀ {l}, l ≤ m → T l ≤ γ / 2 := fun {l} hl => by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp only [T, h, Nat.cast_zero, div_zero]; positivity
    · refine (hTmono hl).trans (le_of_eq ?_)
      simp only [T]
      field_simp
  have hk1 : ∀ c, (1 : ℝ) ≤ minimalPeriod π (f c) := fun c => by exact_mod_cast hk c
  have hpat : ∀ c : Fin m, ∃ (rp zp : Fin (s (f c)) → ℝ → ℝ)
      (h : IsConfLoop (Braid.strandPerm (u c)) rp zp),
      loopClass mem_interior_region_of h = wordClass mem_interior_region_of (u c) ∧
      ReadsOn rp zp (u c) (Equiv.refl _) (T c / minimalPeriod π (f c))
        (T ((c : ℕ) + 1) / minimalPeriod π (f c)) ∧
      IdleOn rp (Equiv.refl _) 0 (T c / minimalPeriod π (f c)) ∧
      IdleOn rp (slotsAfter (u c) (Equiv.refl _)) (T ((c : ℕ) + 1) / minimalPeriod π (f c))
        (2 * Real.pi) := fun c => by
    refine exists_delayed_loop mem_interior_region_of (u c) ?_ ?_ ?_
    · simp only [T]; positivity
    · refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.2 (hk c))
      simp only [T]
      push_cast
      have := hm c
      gcongr
      linarith
    · exact (div_le_self (by simp only [T]; positivity) (hk1 c)).trans
        ((hTm c.isLt).trans (by linarith))
  choose rp zp hp hpclass hpread hpidle hpafter using hpat
  -- the strands of the cables
  let K : Fin m → ℕ := fun c => minimalPeriod π (f c)
  let G : ∀ c, Fin (s (f c)) → ℝ → ℝ × ℝ := fun c i =>
    clusterPos (K c) (squashPos r z (f c)) (squashPos (rp c) (zp c) i) ε
  let Q : (Σ a, Fin (s a)) → ℝ → ℝ × ℝ := fun x φ =>
    G (cp x.1) (Fin.cast (hsp x.1) x.2) (φ + dp x.1 * (2 * Real.pi))
  have hQ : ∀ c d, d < K c → ∀ a, (π ^ d) (f c) = a → ∀ (j : Fin (s a)) (i : Fin (s (f c))),
      (i : ℕ) = j → ∀ φ, Q ⟨a, j⟩ φ = G c i (φ + d * (2 * Real.pi)) := by
    intro c d hd a ha j i hij φ
    obtain ⟨rfl, rfl⟩ := huniq c d hd a ha
    rw [show i = Fin.cast (hsp a) j from Fin.ext hij]
  have hnear : ∀ x φ, |(Q x φ).1 - squash (r x.1 φ)| ≤ ε / 2 ∧ |(Q x φ).2 - z x.1 φ| ≤ 2 * ε := by
    intro x φ
    have hP : squashPos r z (f (cp x.1)) (φ + dp x.1 * (2 * Real.pi)) =
        (squash (r x.1 φ), z x.1 φ) := by
      simp only [squashPos, Braid.shift_nat_mul hc.shift_r, Braid.shift_nat_mul hc.shift_z, hda]
    simp only [Q, G, clusterPos, hP]
    set q := squashPos (rp (cp x.1)) (zp (cp x.1)) (Fin.cast (hsp x.1) x.2)
      ((φ + dp x.1 * (2 * Real.pi)) / K (cp x.1))
    have h1 : 1 < q.1 ∧ q.1 < 2 :=
      ⟨one_lt_squash ((hp _).pos _ _), squash_lt_two ((hp _).pos _ _)⟩
    rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hε]
    constructor
    · have : |q.1 - 3 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    · have : |Real.arctan q.2| ≤ 2 := abs_le.2
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan q.2, Real.pi_le_four],
          by linarith [Real.arctan_lt_pi_div_two q.2, Real.pi_le_four]⟩
      nlinarith
  have hQ12 : ∀ x φ, 1 < (Q x φ).1 ∧ (Q x φ).1 < 2 := fun x φ => by
    have h1 := (hgap φ x.1).1
    have h2 := abs_le.1 (hnear x φ).1
    simp only [squashPos] at h1
    constructor <;> linarith
  let R : Fin (M + 1) → ℝ → ℝ := fun q φ => unsquash (Q (ν.symm q) φ).1
  let Z : Fin (M + 1) → ℝ → ℝ := fun q φ => (Q (ν.symm q) φ).2
  have hRν : ∀ x φ, R (ν x) φ = unsquash (Q x φ).1 := fun x φ => by
    simp only [R, Equiv.symm_apply_apply]
  have hZν : ∀ x φ, Z (ν x) φ = (Q x φ).2 := fun x φ => by
    simp only [Z, Equiv.symm_apply_apply]
  have hclus : ∀ α β η, min η₁ η₂ ≤ η →
      Braid.IsClusterOf ν squash η (fun a θ => squash (r a θ)) z R Z α β := by
    intro α β η hη θ _ x
    rw [hRν, hZν, squash_unsquash (hQ12 x θ).2]
    exact ⟨(hnear x θ).1.trans_lt (by linarith), (hnear x θ).2.trans_lt (by linarith)⟩
  have hmono : MonotoneOn squash (Ioi 0) := fun a ha b _ hab =>
    hab.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (squash_lt_squash ha h).le
  have hRpos : ∀ q φ, 0 < R q φ := fun q φ =>
    unsquash_pos (hQ12 (ν.symm q) φ).1 (hQ12 (ν.symm q) φ).2
  -- the order of two strands of one cable
  have horder : ∀ c d, d < K c → ∀ a, (π ^ d) (f c) = a →
      ∀ (j j' : Fin (s a)) (i i' : Fin (s (f c))), (i : ℕ) = j → (i' : ℕ) = j' → ∀ φ,
      (rp c i' ((φ + d * (2 * Real.pi)) / K c) < rp c i ((φ + d * (2 * Real.pi)) / K c) →
        R (ν ⟨a, j'⟩) φ < R (ν ⟨a, j⟩) φ) ∧
      (zp c i' ((φ + d * (2 * Real.pi)) / K c) < zp c i ((φ + d * (2 * Real.pi)) / K c) →
        Z (ν ⟨a, j'⟩) φ < Z (ν ⟨a, j⟩) φ) := by
    intro c d hd a ha j j' i i' hij hij' φ
    have e1 := hQ c d hd a ha j i hij φ
    have e2 := hQ c d hd a ha j' i' hij' φ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hRν, hRν, unsquash_lt_iff (hQ12 _ φ).1 (hQ12 _ φ).2 (hQ12 _ φ).1 (hQ12 _ φ).2, e1, e2]
      have := squash_lt_squash ((hp c).pos i' _) h
      simp only [G, clusterPos, squashPos]
      nlinarith
    · rw [hZν, hZν, e1, e2]
      have := Real.arctan_strictMono h
      simp only [G, clusterPos, squashPos]
      nlinarith
  -- the inner orders
  let q : ℕ → ∀ a, Fin (s a) ≃ Fin (s a) := fun l a =>
    (finCongr (hsp a)).trans (((if dp a = 0 ∧ l ≤ (cp a : ℕ) then Equiv.refl _
      else slotsAfter (u (cp a)) (Equiv.refl _)) : Fin _ ≃ Fin _).trans (finCongr (hsp a).symm))
  have hinner : ∀ l φ, φ ∈ Icc 0 (2 * Real.pi) → ∀ a,
      (dp a = 0 ∧ l ≤ (cp a : ℕ) → φ ≤ T (cp a)) →
      (¬(dp a = 0 ∧ l ≤ (cp a : ℕ)) → dp a ≠ 0 ∨ T ((cp a : ℕ) + 1) ≤ φ) →
      ∀ i j, q l a i < q l a j → R (ν ⟨a, j⟩) φ < R (ν ⟨a, i⟩) φ := by
    intro l φ hφ a hb ha i j hij
    have hkpos : (0 : ℝ) < K (cp a) := Nat.cast_pos.2 (hk _)
    have hd1 : (dp a : ℝ) + 1 ≤ K (cp a) := by exact_mod_cast hdlt a
    refine (horder (cp a) (dp a) (hdlt a) a (hda a) i j (Fin.cast (hsp a) i) (Fin.cast (hsp a) j)
      rfl rfl φ).1 ?_
    simp only [q, Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast] at hij
    by_cases h : dp a = 0 ∧ l ≤ (cp a : ℕ)
    · rw [if_pos h] at hij
      refine hpidle (cp a) _ ⟨div_nonneg (by simpa [h.1] using hφ.1) hkpos.le, ?_⟩ _ _
        hij
      simp only [h.1, Nat.cast_zero, zero_mul, add_zero]
      exact div_le_div_of_nonneg_right (hb h) hkpos.le
    · rw [if_neg h] at hij
      refine hpafter (cp a) _ ⟨div_le_div_of_nonneg_right ?_ hkpos.le, ?_⟩ _ _ hij
      · rcases ha h with h0 | h0
        · have h1 : (1 : ℝ) ≤ dp a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
          have := hTm (show (cp a : ℕ) + 1 ≤ m from (cp a).isLt)
          nlinarith [hφ.1, Real.pi_pos]
        · exact h0.trans (le_add_of_nonneg_right (by positivity))
      · rw [div_le_iff₀ hkpos]
        nlinarith [hφ.2, Real.pi_pos]
  have hinj : ∀ φ x y, Q x φ = Q y φ → x = y := by
    rintro φ ⟨a, i⟩ ⟨b, j⟩ hxy
    set θ := fun a : Fin n => (φ + dp a * (2 * Real.pi)) / K (cp a)
    have hpos : ∀ c i θ, 0 < (squashPos (rp c) (zp c) i θ).1 := fun c i θ =>
      squashPos_pos (hp c) i θ
    have hE' : ∀ a (i : Fin (s a)), cableTube (K (cp a)) (squashPos r z (f (cp a))) ε
        (cyl (squashPos (rp (cp a)) (zp (cp a)) (Fin.cast (hsp a) i) (θ a)) (θ a)) =
        cyl (Q ⟨a, i⟩ φ) φ := fun a i => by
      have hK0 : (K (cp a) : ℝ) ≠ 0 := (Nat.cast_pos.2 (hk _)).ne'
      rw [cableTube_strand (hk _) (hpd _) (hpos _ _), show (K (cp a) : ℝ) * θ a =
        φ + dp a * (2 * Real.pi) by simp only [θ]; field_simp]
      exact cyl_add_int_mul_two_pi _ _ (dp a : ℤ)
    have hmem : ∀ c i θ, cyl (squashPos (rp c) (zp c) i θ) θ ∈ thickening region := fun c i θ =>
      cyl_mem_thickening mem_interior_region_of (one_lt_squash ((hp c).pos _ _))
        (squash_lt_two ((hp c).pos _ _)) _
    obtain ⟨hcd, hpts⟩ := hE.eq_imp (cp a) (cp b) _ (hmem _ _ (θ a)) _ (hmem _ _ (θ b))
      ((hE' a i).trans ((congrArg (cyl · φ) hxy).trans (hE' b j).symm))
    obtain ⟨hpp, l, hl⟩ := cyl_eq_cyl (hpos _ _ _) (hpos _ _ _) hpts
    have hab : a = b := by
      have hKab : K (cp a) = K (cp b) := by rw [hcd]
      have hK0 : (0 : ℝ) < K (cp a) := Nat.cast_pos.2 (hk _)
      have h1 : ((dp a : ℤ) - dp b : ℝ) = (l : ℝ) * K (cp a) := by
        simp only [θ, ← hKab] at hl
        field_simp at hl
        have := Real.two_pi_pos
        push_cast
        nlinarith
      have h2 : (dp a : ℤ) - dp b = l * K (cp a) := by exact_mod_cast h1
      have hl0 : l = 0 := by
        have ha := hdlt a
        have hb := hdlt b
        simp only [K] at h2 hKab
        nlinarith
      rw [← hda a, ← hda b, hcd, show dp a = dp b by simp [hl0] at h2; omega]
    subst hab
    have hθ : squashPos (rp (cp a)) (zp (cp a)) (Fin.cast (hsp a) i) (θ a) =
        squashPos (rp (cp a)) (zp (cp a)) (Fin.cast (hsp a) j) (θ a) := hpp
    rw [Fin.cast_injective _ (squashPos_injective (hp _) _ hθ)]
  -- the holonomy over the windows
  let g : Fin m → BraidGroup (M + 1) := fun c =>
    BraidGroup.shiftHom (cableOffset s (Equiv.refl _) (f c)) (cableOffset_add_le hN _ _)
      (BraidGroup.mk _ (FreeGroup.mk (u c)))
  have hwin : ∀ l, l ≤ m → Holonomy R Z 0 (T l) ((List.ofFn g).take l).prod := by
    intro l
    induction l with
    | zero =>
      intro _
      have hT0 : T 0 = 0 := by simp [T]
      rw [hT0, List.take_zero, List.prod_nil, ← Braid.transport_self (fun x => R x 0)
        (fun x => Z x 0)]
      refine Holonomy.piece le_rfl fun θ hθ θ' hθ' a b hab => ?_
      obtain rfl : θ = 0 := le_antisymm hθ.2 hθ.1
      obtain rfl : θ' = 0 := le_antisymm hθ'.2 hθ'.1
      have hne : R a 0 ≠ R b 0 ∨ Z a 0 ≠ Z b 0 := by
        by_contra! h
        refine hab (ν.symm.injective (hinj 0 _ _ (Prod.ext ?_ h.2)))
        rw [← squash_unsquash (hQ12 (ν.symm a) 0).2, ← squash_unsquash (hQ12 (ν.symm b) 0).2]
        exact congrArg squash h.1
      exact hne.imp (fun h => mul_self_pos.2 (sub_ne_zero.2 h))
        fun h => mul_self_pos.2 (sub_ne_zero.2 h)
    | succ l ih =>
      intro hl
      let c : Fin m := ⟨l, hl⟩
      have hc0 := huniq c 0 (hk c) (f c) rfl
      have hqc : q l (f c) = Equiv.refl _ := Equiv.ext fun i => Fin.ext (by
        simp only [q, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
        rw [if_pos ⟨hc0.2, by rw [hc0.1]⟩]
        rfl)
      have hkc : (0 : ℝ) < K c := Nat.cast_pos.2 (hk c)
      have hlocal : ReadsOn (fun j θ => R (ν ⟨f c, j⟩) θ) (fun j θ => Z (ν ⟨f c, j⟩) θ) (u c)
          (q l (f c)) (T l) (T (l + 1)) := by
        rw [hqc]
        have h := readsOn_transfer (r' := fun j θ => R (ν ⟨f c, j⟩) θ)
          (z' := fun j θ => Z (ν ⟨f c, j⟩) θ) hkc (fun φ a b h => ?_) (fun φ a b h => ?_) (hpread c)
        · simpa [K, c, div_mul_cancel₀ _ hkc.ne'] using h
        · exact (horder c 0 (hk c) (f c) rfl a b a b rfl rfl φ).1 (by simpa using h)
        · exact (horder c 0 (hk c) (f c) rfl a b a b rfl rfl φ).2 (by simpa using h)
      have h := hcluster R Z squash (f c) (u c) (q l) (T l) (T (l + 1))
        (by simp only [T]; positivity) ((hTm hl).trans (by linarith)) hmono hRpos
        (hclus _ _ _ (min_le_left _ _)) (fun θ hθ b hb => hinner l θ
          ⟨le_trans (by simp only [T]; positivity) hθ.1,
            hθ.2.trans ((hTm hl).trans (by linarith))⟩ b (fun hb' => ?_) fun hb' => ?_) hlocal
      · rw [List.take_succ_eq_append_getElem (by simpa using hl), List.prod_append,
          List.prod_singleton, List.getElem_ofFn]
        have h' := h.holonomy
        rw [Braid.mk_map_shiftLetter] at h'
        exact (ih (Nat.le_of_succ_le hl)).trans h'
      · have hne : (cp b : ℕ) ≠ l := fun e => hb (by
          rw [← hda b, hb'.1, show cp b = c from Fin.ext e]
          rfl)
        exact hθ.2.trans (hTmono (by omega))
      · by_cases h0 : dp b = 0
        · exact Or.inr ((hTmono (by
            have : ¬l ≤ (cp b : ℕ) := fun e => hb' ⟨h0, e⟩
            omega)).trans hθ.1)
        · exact Or.inl h0
  -- the holonomy over the full turn
  have hg : Holonomy R Z 0 (2 * Real.pi)
      ((List.ofFn g).prod * cableBraid s hN w (Equiv.refl _)) := by
    have h1 := hwin m le_rfl
    rw [List.take_of_length_le (by simp)] at h1
    have hTγ : T m = γ / 2 := by
      have hm0 : 0 < m := (cp (ν.symm 0).1).pos
      simp only [T]
      field_simp
    rw [hTγ] at h1
    refine h1.trans (hcable R Z squash (q m) hmono hRpos (hclus _ _ _ (min_le_right _ _))
      fun θ hθ a => hinner m θ ⟨le_trans (by positivity) hθ.1, hθ.2⟩ a
        (fun h => absurd h.2 (by simp))
        fun _ => Or.inr ((hTm (cp a).isLt).trans hθ.1))
  -- the loop
  let ρ : Equiv.Perm (Σ a, Fin (s a)) := Equiv.sigmaCongr π fun a =>
    (finCongr (hsp a)).trans
      (((if dp a + 1 < K (cp a) then Equiv.refl _ else Braid.strandPerm (u (cp a))) :
        Fin _ ≃ Fin _).trans (finCongr ((hsp a).symm.trans (hs a).symm)))
  have hshift : ∀ x φ, Q x (φ + 2 * Real.pi) = Q (ρ x) φ := by
    rintro ⟨a, j⟩ φ
    have hx : ρ ⟨a, j⟩ = ⟨π a, Fin.cast ((hsp a).symm.trans (hs a).symm)
        ((if dp a + 1 < K (cp a) then Equiv.refl _ else Braid.strandPerm (u (cp a)))
          (Fin.cast (hsp a) j))⟩ := by
      simp [ρ, Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight]
    rw [hx]
    have hπa : (π ^ (dp a + 1)) (f (cp a)) = π a := by
      rw [pow_succ', Equiv.Perm.mul_apply, hda]
    show G (cp a) _ _ = _
    by_cases h : dp a + 1 < K (cp a)
    · rw [hQ (cp a) (dp a + 1) h (π a) hπa _ (Fin.cast (hsp a) j) (by simp [if_pos h])]
      congr 1
      push_cast
      ring
    · have he : dp a + 1 = K (cp a) := by
        have := hdlt a
        simp only [K] at h ⊢
        omega
      have hπ0 : (π ^ 0) (f (cp a)) = π a := by
        rw [← hπa, he]
        simpa using (Braid.ClosedBraid.pow_minimalPeriod_apply π (f (cp a))).symm
      rw [hQ (cp a) 0 (hk _) (π a) hπ0 _ (Braid.strandPerm (u (cp a)) (Fin.cast (hsp a) j))
        (by simp [if_neg h])]
      have hK0 : (K (cp a) : ℝ) ≠ 0 := (Nat.cast_pos.2 (hk _)).ne'
      rw [show φ + 2 * Real.pi + dp a * (2 * Real.pi) = φ + (K (cp a) : ℝ) * (2 * Real.pi) by
        rw [← he]; push_cast; ring]
      simp only [G, clusterPos, Nat.cast_zero, zero_mul, add_zero, K]
      rw [hpd, show (φ + (minimalPeriod π (f (cp a)) : ℝ) * (2 * Real.pi)) /
          minimalPeriod π (f (cp a)) = φ / minimalPeriod π (f (cp a)) + 2 * Real.pi by
        field_simp [show (minimalPeriod π (f (cp a)) : ℝ) ≠ 0 from hK0],
        squashPos_add_two_pi (hp _)]
  have hQs : ∀ x, ContDiff ℝ ∞ (Q x) := fun x =>
    (contDiff_clusterPos (contDiff_squashPos hc _) (contDiff_squashPos (hp _) _)).comp
      (contDiff_id.add contDiff_const)
  let σ : Equiv.Perm (Fin (M + 1)) := ν.symm.trans (ρ.trans ν)
  have hconf : IsConfLoop σ R Z := by
    refine ⟨fun x => ?_, fun x => (hQs _).snd, hRpos, fun θ a b h1 h2 => ?_, fun a θ => ?_,
      fun a θ => ?_⟩
    · exact ((hQs _).fst.sub contDiff_const).div (contDiff_const.sub (hQs _).fst) fun φ => by
        have := (hQ12 (ν.symm x) φ).2
        linarith
    · refine ν.symm.injective (hinj θ _ _ (Prod.ext ?_ h2))
      rw [← squash_unsquash (hQ12 (ν.symm a) θ).2, ← squash_unsquash (hQ12 (ν.symm b) θ).2]
      exact congrArg squash h1
    · simp [R, σ, hshift]
    · simp [Z, σ, hshift]
  refine ⟨fun c => ⟨_, isSurfaceTangle_curves mem_interior_region_of (hp c)
    (existsUnique_sameCycle_cycleMin _)⟩, hpclass, ?_⟩
  rw [← loopClass_eq_of_holonomy hF hconf hg]
  refine mk_eq_loopClass hconf ((hE.points_pushUnion fun c =>
    isSurfaceTangle_curves mem_interior_region_of (hp c)
      (existsUnique_sameCycle_cycleMin _)).trans ?_)
  have hlp : ∀ x, framedPointsOn (fun φ => cyl (squashPos R Z (ν x) φ) φ) (fun _ => vertical) univ =
      framedPointsOn (fun φ => cyl (G (cp x.1) (Fin.cast (hsp x.1) x.2) φ) φ) (fun _ => vertical)
        univ := fun x => by
    rw [← framedPointsOn_comp_add (fun φ => cyl (G (cp x.1) (Fin.cast (hsp x.1) x.2) φ) φ)
      (fun _ => vertical) (dp x.1 * (2 * Real.pi))]
    congr 1
    funext φ
    rw [show squashPos R Z (ν x) φ = Q x φ from Prod.ext
      (by simp only [squashPos, hRν]; exact squash_unsquash (hQ12 x φ).2) (hZν x φ)]
    exact (cyl_add_int_mul_two_pi _ φ (dp x.1 : ℤ)).symm
  have himg : ∀ c i, pushPoints (cableTube (K c) (squashPos r z (f c)) ε) ''
      framedPointsOn (fun θ => cyl (squashPos (rp c) (zp c) i θ) θ) (fun _ => vertical) univ =
        framedPointsOn (fun φ => cyl (G c i φ) φ) (fun _ => vertical) univ := fun c i =>
    image_pushPoints_cableTube (hk c) (contDiff_squashPos hc _) (hpd c)
      (contDiff_squashPos (hp c) i) (squashPos_pos (hp c) i) hε
  simp only [points_curves (hp _) (existsUnique_sameCycle_cycleMin _), loopPoints, image_iUnion]
  refine subset_antisymm (iUnion_subset fun c => iUnion_subset fun i => ?_)
    (iUnion_subset fun y => ?_)
  · obtain ⟨hc1, -⟩ := huniq c 0 (hk c) (f c) rfl
    refine (himg c i).le.trans (le_trans (le_of_eq ?_) (subset_iUnion _ (ν ⟨f c, i⟩)))
    rw [hlp]
    congr 1
    funext φ
    congr 1
    have := hQ c 0 (hk c) (f c) rfl i i rfl φ
    simp only [Q, Nat.cast_zero, zero_mul, add_zero, (huniq c 0 (hk c) (f c) rfl).2] at this
    exact this.symm
  · obtain ⟨x, rfl⟩ := ν.surjective y
    rw [hlp, ← himg]
    exact subset_iUnion_of_subset (cp x.1) (subset_iUnion_of_subset (Fin.cast (hsp x.1) x.2)
      Subset.rfl)

end Homfly
