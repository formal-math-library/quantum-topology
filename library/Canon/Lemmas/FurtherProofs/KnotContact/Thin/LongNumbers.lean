/-
The discs of the long chords of thin knots are counted like those over rings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DiscWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonStrands
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ListedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RingCounts

/-!
# Long chords of thin knots and of rings

If a ring follows the two strands of a thin knot that a long chord joins, then the strips of this
chord have the numbers of those over the ring.  If it follows a strand over the resting half, then
so have the half turns.

## Main definition

* `KnotContact.Thin.ringPlace`: the places on a ring.

## Main result

* `KnotContact.Thin.KnotFamily.eventually_wordCount_eq`
-/

open ComplementaryLemmas (lineWord)
open Filter Set Topology Braid
open ContactCurves.ConormalDGA (isSame_symm)

noncomputable section

namespace KnotContact.Thin

variable {n m M q : ℕ}

/-- The place at the angle `θ` of the ring with the radius `f` and the height `g`. -/
abbrev ringPlace (m : ℕ) (b ε : ℝ) (f g : ℝ → ℝ) (θ : ℝ) : Space :=
  point (ripple m b (b ^ 2) fun _ : Fin 1 => f) (ripple m b 0 fun _ => g) ε 0 θ

theorem ringPlace_add {b : ℝ} {f g : ℝ → ℝ}
    (hf : IsConfLoop 1 (ripple m b (b ^ 2) fun _ : Fin 1 => f) (ripple m b 0 fun _ => g)) (ε θ : ℝ)
    (k : ℤ) : ringPlace m b ε f g (θ + k * (2 * Real.pi)) = ringPlace m b ε f g θ := by
  rw [ringPlace, point_add hf, one_zpow, Equiv.Perm.one_apply]

/-- The opposite step is half a turn away, in both directions. -/
theorem exists_wideAngle_opposite (hm : 0 < m) (s : ZMod (2 * m)) (σ : ℤˣ) : ∃ k : ℤ,
    wideAngle (opposite s) + σ * Real.pi = wideAngle s + k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := ((SlicedChord.e s (0 : Fin 1) 0).finishAt_angle hm fun _ => 1).2 trivial
  replace hk : wideAngle (opposite s) - (wideAngle s + Real.pi) = k * (2 * Real.pi) := hk
  obtain rfl | rfl := Int.units_eq_one_or σ
  · exact ⟨k + 1, by push_cast; linarith⟩
  · exact ⟨k, by push_cast; linarith⟩

theorem exists_wideAngle_add_one (hm : 0 < m) (s : ZMod (2 * m)) : ∃ k : ℤ,
    wideAngle (s + 1) = wideAngle s + Real.pi / m + k * (2 * Real.pi) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨k, hk⟩ : ((2 * m : ℕ) : ℤ) ∣ (s + 1).val - (s.val + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have h1 : ((s + 1).val : ℝ) = s.val + 1 + 2 * m * k := by
    have h2 : ((s + 1).val : ℤ) = s.val + 1 + 2 * m * k := by push_cast at hk; linarith
    exact_mod_cast h2
  refine ⟨k, ?_⟩
  rw [wideAngle, wideAngle, h1]
  field_simp
  ring

/-- The angle of the step opposite the first one. -/
theorem wideAngle_natCast (hm : 0 < m) :
    wideAngle ((m : ℕ) : ZMod (2 * m)) = wideAngle (0 : ZMod (2 * m)) + Real.pi := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [wideAngle, wideAngle, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero]
  field_simp
  push_cast
  ring

/-- The strands in the step opposite the first one. -/
theorem strandAt_natCast (hm : 0 < M * q) (β : Blocks n) :
    β.strandAt q ((M * q : ℕ) : ZMod (2 * (M * q))) = (β.slot M)⁻¹ := by
  rw [Blocks.strandAt, ZMod.val_natCast_of_lt (by omega),
    Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left hm)]

/-- The narrow slices before and after a step. -/
private theorem exists_narrowAngle (hm : 0 < m) (s : ZMod (2 * m)) (v : Bool) : ∃ k : ℤ,
    narrowAngle (if v then s + 1 else s) =
      wideAngle s + (if v then 1 else -1) * (Real.pi / (2 * m)) + k * (2 * Real.pi) := by
  have h (s : ZMod (2 * m)) : narrowAngle s = wideAngle s - Real.pi / (2 * m) := by
    rw [narrowAngle, wideAngle]
    ring
  cases v
  · exact ⟨0, by simp [h, sub_eq_add_neg]⟩
  · obtain ⟨k, hk⟩ := exists_wideAngle_add_one hm s
    refine ⟨k, ?_⟩
    rw [if_pos rfl, if_pos rfl, h, hk]
    ring

/-- The ends of the long chords over a ring before and after a step. -/
private theorem IsRingKnot.ends {b ε : ℝ} {f g : ℝ → ℝ} {K : SpaceKnot}
    {N : SlicedChord 1 m → ReebChord K} (hN : IsRingKnot m b ε f g N) (hm : 0 < m)
    (hf : IsConfLoop 1 (ripple m b (b ^ 2) fun _ : Fin 1 => f) (ripple m b 0 fun _ => g))
    (s : ZMod (2 * m)) (v : Bool) :
    (N (.c (if v then s + 1 else s) 0 0)).start.1 =
        ringPlace m b ε f g (wideAngle s + (if v then 1 else -1) * (Real.pi / (2 * m))) ∧
      (N (.c (if v then s + 1 else s) 0 0)).finish.1 =
        ringPlace m b ε f g
          (wideAngle (opposite s) + (if v then 1 else -1) * (Real.pi / (2 * m))) := by
  have h (s : ZMod (2 * m)) : ringPlace m b ε f g (narrowAngle (if v then s + 1 else s)) =
      ringPlace m b ε f g (wideAngle s + (if v then 1 else -1) * (Real.pi / (2 * m))) := by
    obtain ⟨k, hk⟩ := exists_narrowAngle hm s v
    rw [hk, ringPlace_add hf]
  refine ⟨(hN.isNaming.start _).trans (h s), (hN.isNaming.finish _).trans (Eq.trans ?_ (h _))⟩
  have h1 : opposite (if v then s + 1 else s) = if v then opposite s + 1 else opposite s := by
    cases v
    · rfl
    · exact add_right_comm s 1 _
  rw [← h1]
  rfl

/-- The sums of all discs, for given capping operators. -/
private theorem exists_sums {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsStandardRegular K J) (C : ∀ c : ReebChord K, FramedCapping J c) :
    ∃ (ν : ℝ → Space) (hν : IsSeifertNormal K ν) (path : ∀ c : ReebChord K, FramedPath K ν c),
      ∀ c, ∃ x, IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
        ConeDisc.IsSame (fun D σ m => D.HasFramedSign C σ ∧ D.HasFramedWeight hν path m)
        lineWord x := by
  obtain ⟨p, hp⟩ := hJ.transverse.1.hasMorseChords.exists_hasMorseLinkChords
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  exact ⟨N, hN, fun c => (hR.nonempty_framedPath hN c).some, fun c =>
    exists_isSumOverClasses hJ hp ⟨N, hN, R, hR, hp.notMem⟩ _ C c⟩

namespace KnotFamily

variable {T : KnotFamily n M q} {δ b ε : ℝ} {β : Blocks n}

/-- The ends of the long chords before and after a step. -/
private theorem joins_long (hT : T.IsThin δ b ε) (hβ : β.IsClosed M) (hm : 0 < M * q)
    (s : ZMod (2 * (M * q))) (i j : Fin n) (v : Bool) : T.Joins δ b ε β (β.long q s i j v)
      ((if v then 1 else -1) * (Real.pi / (2 * (M * q : ℕ)))) s j (opposite s) i := by
  cases v
  · rw [if_neg Bool.false_ne_true, neg_one_mul]
    exact joins_c hT hβ s i j
  · rw [if_pos rfl, one_mul]
    exact joins_next_c hT hβ s hm i j

/-- **Over the resting half** the strands keep their numbers. -/
theorem place_opposite_restSlice (hT : T.IsThin δ b ε) (hβ : β.IsClosed M) (hm : 0 < M * q) (σ : ℤˣ)
    (i : Fin n) (x : ℝ) : place δ b ε β (opposite (restSlice (M * q) σ)) (σ * Real.pi + x) i =
      place δ b ε β (restSlice (M * q) σ) x i := by
  have h0 : β.strandAt q (0 : ZMod (2 * (M * q))) = 1 := by
    rw [Blocks.strandAt, ZMod.val_zero, Nat.zero_div]
    simp [Blocks.slot]
  have h := (hT.isSliced β hβ).toIsConfLoop
  obtain rfl | rfl := Int.units_eq_one_or σ
  · have h3 : wideAngle (0 : ZMod (2 * (M * q))) + Real.pi + (((1 : ℤˣ) : ℤ) * Real.pi + x) =
        wideAngle (0 : ZMod (2 * (M * q))) + x + (1 : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [place, place, show restSlice (M * q) 1 = 0 from if_pos rfl, opposite, zero_add, h0,
      strandAt_natCast hm, wideAngle_natCast hm, h3, point_add h, zpow_one, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply, Equiv.Perm.one_apply]
  · have h3 : wideAngle (0 : ZMod (2 * (M * q))) + (((-1 : ℤˣ) : ℤ) * Real.pi + x) =
        wideAngle (0 : ZMod (2 * (M * q))) + Real.pi + x + (-1 : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [place, place, show restSlice (M * q) (-1) = (M * q : ℕ) from if_neg (by decide), opposite,
      ← Nat.cast_add, ← two_mul, ZMod.natCast_self, h0, strandAt_natCast hm, wideAngle_natCast hm,
      h3, point_add h, zpow_neg_one, Equiv.Perm.one_apply]

section Discs

variable {J : Phase → Phase →L[ℝ] Phase} {D : ConeDisc (T.knot β) J}
  (hl : ∀ (x : SlicedChord n (M * q)) (y : Fin D.arity → SlicedChord n (M * q)),
    D.positive = T.name β x → (∀ i, D.negative i = T.name β (y i)) → T.IsListed β D x y)
include hl

/-- The discs that are counted by the number of a long chord. -/
private theorem strip_iff {s : ZMod (2 * (M * q))} {i j : Fin n} {v : Bool}
    (hD : List.ofFn D.negative = [T.name β (β.long q s i j v)]) :
    ((D.positive = T.name β (.e s i j) ∧ D.IsRigid) ∧ D.RotatesBy 0) ∧
      D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β)
        (β.flatClass (.e s i j) [β.long q s i j v]) ↔
      D.positive = T.name β (.e s i j) ∧ D.IsRigid := by
  obtain ⟨l, hl'⟩ : ∃ l, l = β.long q s i j v := ⟨_, rfl⟩
  rw [← hl'] at hD ⊢
  have h1 : D.arity = 1 := by simpa using congrArg List.length hD
  have h2 (i) : D.negative i = T.name β l :=
    List.mem_singleton.1 (hD ▸ List.mem_ofFn.2 ⟨i, rfl⟩)
  have h3 : List.ofFn (fun _ : Fin D.arity => l) = [l] := by rw [h1]; rfl
  refine ⟨fun h => h.1.1, fun h => ?_⟩
  obtain ⟨h4, -, h5⟩ | ⟨σ, -, -, -, -, -, -, h4, -⟩ := hl _ _ h.1 h2
  · exact ⟨⟨h, h4⟩, h3 ▸ h5⟩
  · have h5 := h4 (Fin.cast h1.symm 0)
    subst hl'
    cases v <;> simp [Blocks.long, SlicedChord.halfChords, arcChords] at h5

/-- The discs that are counted by the number of half turns. -/
private theorem turn_iff {σ υ : ℤˣ} {i : Fin n} (hD : List.ofFn D.negative = []) :
    ((D.positive = T.name β (.c (restSlice (M * q) σ) i i) ∧ D.IsRigid) ∧
      D.RotatesBy ((σ : ℤ) * Real.pi)) ∧
        D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) (turnClass σ υ) ↔
      (D.positive = T.name β (.c (restSlice (M * q) σ) i i) ∧ D.IsRigid) ∧ D.IsHalfTurn σ υ := by
  have h0 : D.arity = 0 := by simpa using congrArg List.length hD
  have : IsEmpty (Fin D.arity) := by
    rw [h0]
    infer_instance
  have key (h : D.positive = T.name β (.c (restSlice (M * q) σ) i i)) : ∃ σ' υ' : ℤˣ,
      D.IsHalfTurn σ' υ' ∧ (σ' = σ →
        D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) (turnClass σ υ')) := by
    obtain ⟨-, h1, -⟩ | ⟨σ', υ', τ, h1, h2, h3, -, -, h4⟩ := hl _ isEmptyElim h isEmptyElim
    · generalize hw : List.ofFn _ = w at h1
      cases h1
      simpa [h0] using congrArg List.length hw
    · exact ⟨σ', υ', ⟨h1, τ, h2, h3⟩, fun h5 => by subst h5; exact (h4 i i rfl).1⟩
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨σ', υ', h4, h5⟩ := key h1.1
    obtain rfl : σ' = σ :=
      Units.ext (by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (h4.1.eq h2))
    have h6 := congrFun (hasFramedWeight_eq D (h5 rfl) h3) 1
    obtain rfl : υ' = υ := by
      obtain rfl | rfl := Int.units_eq_one_or υ <;> obtain rfl | rfl := Int.units_eq_one_or υ' <;>
        simp [turnClass] at h6 ⊢
    exact ⟨h1, h4⟩
  · obtain ⟨σ', υ', h4, h5⟩ := key h1.1
    obtain ⟨rfl, rfl⟩ := h4.eq h2
    exact ⟨⟨h1, h2.1⟩, h5 rfl⟩

end Discs

/-- **The discs of the long chords of a thin knot** are counted like those over a ring. -/
theorem eventually_wordCount_eq (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (b : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ {β : Blocks n}, β.IsClosed M → ∀ {f g : ℝ → ℝ},
      IsSliced (M * q) 1 (ripple (M * q) b (b ^ 2) fun _ : Fin 1 => f)
        (ripple (M * q) b 0 fun _ => g) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      HasMorseLinkChords (T.knot β) (T.base β) → (∀ s, ‖T.knot β 0 s‖ ≤ 3) →
    ∀ {K : SpaceKnot} {N : SlicedChord 1 (M * q) → ReebChord K}, IsRingKnot (M * q) b ε f g N →
    ∀ {cap : ∀ K : SpaceKnot, ReebChord K → EndOperator}, IsUniformCapping cap modelStructure →
    ∀ {J flat half}, T.IsApproximation (fun β => cap (T.knot β)) J flat half →
      (∀ j, IsStandardRegular K (J j) ∧
        ∀ c : ReebChord K, ∃ C : FramedCapping (J j) c, C.toEndOperator = cap K c) →
    ∀ᶠ j in atTop, ∀ {k : ℤ} {H : ZMod (2 * (M * q)) → ℤˣ} {y : ZMod (2 * (M * q)) → Bool → ℤˣ},
      HasRingCounts N (J j) (cap K) k H y →
      (∀ s i i', (∀ x : ℝ, |x| ≤ 2 * Real.pi / (M * q : ℕ) →
          ringPlace (M * q) b ε f g (wideAngle s + x) = place δ b ε β s x i' ∧
          ringPlace (M * q) b ε f g (wideAngle (opposite s) + x) =
            place δ b ε β (opposite s) x i) →
        ∀ v, wordCount [β.long q s i i' v] (β.flatClass (.e s i i') [β.long q s i i' v])
          (flat j β (.e s i i')) = y s v) ∧
      ∀ (σ : ℤˣ) (i : Fin n), (∀ x ∈ Icc (-(8 * (Real.pi / (2 * (M * q : ℕ)))))
          (Real.pi + 8 * (Real.pi / (2 * (M * q : ℕ)))),
          ringPlace (M * q) b ε f g (wideAngle (opposite (restSlice (M * q) σ)) + σ * x) =
            place δ b ε β (opposite (restSlice (M * q) σ)) (σ * x) i) →
        ∀ υ, wordCount [] (turnClass σ υ) (half j β σ (.c (restSlice (M * q) σ) i i)) =
          H (restSlice (M * q) σ) * k := by
  filter_upwards [eventually_isListed n hM hδ b, eventually_ge_atTop 24] with q hlist hq β hβ f g hf
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  have hρ (i j : Fin 1) : (1 : Equiv.Perm (Fin 1)).SameCycle i j := Subsingleton.elim i j ▸ .rfl
  have h1 := eventually_imp_distrib_left.2 fun h : IsSliced (M * q) (β.slot M)
      (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 (β.height δ)) =>
    (h.eventually_wordTotal_strips_eq (hq.trans (Nat.le_mul_of_pos_left q hM))
      (hβ.length_eq ▸ hβ.sameCycle) hf hρ).and
    (h.eventually_wordTotal_halfTurns_eq (hq.trans (Nat.le_mul_of_pos_left q hM))
      (hβ.length_eq ▸ hβ.sameCycle) hf hρ)
  filter_upwards [h1, hlist] with ε h1 hlist T hT hp hK₃ K N hN cap hcap J flat half hJ hK
  obtain ⟨hstrip, hhalf⟩ := h1 (hT.isSliced β hβ)
  have hcyl (l) := (hK l).1.admissible.1
  filter_upwards [hstrip ⟨_, hT.knot_eq β hβ⟩ hN.isKnot hcap hJ.tendsto hcyl,
    hhalf ⟨_, hT.knot_eq β hβ⟩ hN.isKnot hcap hJ.tendsto hcyl,
    hlist T hT β hβ hp.pure hK₃ J hJ.tendsto hcyl] with j hstrip hhalf hl k H y hH
  choose C' hC' using (hK j).2
  obtain ⟨ν, hν, path, hx'⟩ := exists_sums (hK j).1 C'
  have hd := hJ.isDifferential j
  have hw : 0 < Real.pi / (2 * (M * q : ℕ)) := by positivity
  refine ⟨fun s i i' hring v => ?_, fun σ i hring υ => ?_⟩
  · obtain ⟨C, hC, hflat⟩ := hd.flat β hβ (.e s i i')
    obtain ⟨x, hx⟩ := exists_isSumOverClasses (hd.isRegular β hβ) hp (T.coordinates β) (T.path β) C
      (T.name β (.e s i i'))
    obtain ⟨x', hx'⟩ := hx' (N (.e s 0 0))
    rw [← hH.strip hC' s v hx', wordCount_eq,
      ← wordCoeff_rename (hT.isNaming β hβ).bijective.injective, List.map_singleton, ← wordCount_eq,
      wordCount_eq_wordTotal (fun D hD => strip_iff (hl D) hD) hflat hx]
    obtain ⟨k₀, hk₀⟩ := exists_wideAngle_opposite hm s 1
    replace hk₀ (a : ℝ) : wideAngle (opposite s) + Real.pi + a =
        wideAngle s + a + k₀ * (2 * Real.pi) := by
      rw [Units.val_one, Int.cast_one, one_mul] at hk₀
      linarith
    have hT' (a : ℝ) : point (ripple (M * q) b (b ^ 2) (β.radius δ))
        (ripple (M * q) b 0 (β.height δ)) ε ((β.slot M ^ (-k₀)) (β.strandAt q s i'))
          (wideAngle (opposite s) + Real.pi + a) = place δ b ε β s a i' := by
      rw [hk₀, point_add (hT.isSliced β hβ).toIsConfLoop, ← Equiv.Perm.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, Equiv.Perm.one_apply, place]
    have hf' (a : ℝ) : ringPlace (M * q) b ε f g (wideAngle (opposite s) + Real.pi + a) =
        ringPlace (M * q) b ε f g (wideAngle s + a) := by
      rw [hk₀, ringPlace_add hf.toIsConfLoop]
    have he := joins_e hT hβ s i i'
    have hc := joins_long hT hβ hm s i i' v
    have hc' := hN.ends hm hf.toIsConfLoop s v
    have ht : |(if v then 1 else -1) * (Real.pi / (2 * (M * q : ℕ)))| =
        Real.pi / (2 * (M * q : ℕ)) := by
      rw [abs_mul, abs_of_pos hw]
      cases v <;> simp
    generalize (if v then 1 else -1) * (Real.pi / (2 * (M * q : ℕ))) = t at hc hc' ht
    have h2 : 2 * Real.pi / (M * q : ℕ) = 4 * (Real.pi / (2 * (M * q : ℕ))) := by ring
    have h0 := hring 0 (by rw [abs_zero]; positivity)
    have h1 := hring t (by linarith)
    refine hstrip hC hC' (i := β.strandAt q (opposite s) i)
      (j := (β.slot M ^ (-k₀)) (β.strandAt q s i')) (i' := 0) (j' := 0)
      (θ := wideAngle (opposite s)) (t := t) (fun a ha => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hx'
    · have h3 := hring a (h2 ▸ (abs_lt.2 ha).le)
      exact ⟨h3.2.symm, (hT' a).trans (h3.1.symm.trans (hf' a).symm)⟩
    · rw [he.2, place, add_zero]
    · rw [he.1, ← hT' 0, add_zero]
    · rw [he.2, ← h0.2, add_zero]
      exact hN.isNaming.finish _
    · rw [he.1, ← h0.1, add_zero]
      exact hN.isNaming.start _
    · linarith
    · exact hc.2
    · rw [hc.1, ← hT' t]
    · rw [hc.2, hc'.2, h1.2]
    · rw [hc.1, hc'.1, h1.1]
  · have hsame {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} (D E : ConeDisc K J)
        (h : D.IsSame E) : D.IsHalfTurn σ υ ↔ E.IsHalfTurn σ υ :=
      ⟨.of_isSame h, .of_isSame (isSame_symm h)⟩
    obtain ⟨C, hC, hhalf'⟩ := hd.half β hβ σ (.c (restSlice (M * q) σ) i i)
    obtain ⟨_, hx⟩ := exists_isSumOverClasses (hd.isRegular β hβ) hp (T.coordinates β) (T.path β) C
      (T.name β (.c (restSlice (M * q) σ) i i))
    obtain ⟨x, -, -, hx, -⟩ := hx.exists_add (fun D => D.IsHalfTurn σ υ) hsame
    obtain ⟨_, hx'⟩ := hx' (N (.c (restSlice (M * q) σ) 0 0))
    obtain ⟨x', -, -, hx', -⟩ := hx'.exists_add (fun D => D.IsHalfTurn σ υ) hsame
    rw [← hH.halfTurn hC' _ σ υ hx', wordCount_eq,
      ← wordCoeff_rename (hT.isNaming β hβ).bijective.injective, List.map_nil, ← wordCount_eq,
      wordCount_eq_wordTotal (fun D hD => turn_iff (hl D) hD) hhalf' hx]
    have hc := joins_c hT hβ (restSlice (M * q) σ) i i
    have hc' := hN.ends hm hf.toIsConfLoop (restSlice (M * q) σ) false
    simp only [Bool.false_eq_true, if_false, neg_one_mul] at hc'
    have hrest := place_opposite_restSlice hT hβ hm σ i
    generalize restSlice (M * q) σ = s at hc hc' hrest hring hx hx' ⊢
    have hring' (a : ℝ) (ha : a ∈ Icc (-(7 * (Real.pi / (2 * (M * q : ℕ)))))
        (Real.pi + 7 * (Real.pi / (2 * (M * q : ℕ))))) :
        ringPlace (M * q) b ε f g
            (wideAngle (opposite s) + (σ * a + -(Real.pi / (2 * (M * q : ℕ))))) =
          place δ b ε β (opposite s) (σ * a + -(Real.pi / (2 * (M * q : ℕ)))) i := by
      have h1 := hring (a - σ * (Real.pi / (2 * (M * q : ℕ)))) <| by
        obtain rfl | rfl := Int.units_eq_one_or σ <;>
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] <;>
            exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have h2 : σ * (a - σ * (Real.pi / (2 * (M * q : ℕ)))) =
          σ * a + -(Real.pi / (2 * (M * q : ℕ))) := by
        obtain rfl | rfl := Int.units_eq_one_or σ <;> push_cast <;> ring
      rwa [h2] at h1
    have hpi := Real.pi_pos
    have h0 := hring' 0 ⟨by linarith, by linarith⟩
    have h1 := hring' Real.pi ⟨by linarith, by linarith⟩
    rw [mul_zero, zero_add] at h0
    obtain ⟨k₀, hk₀⟩ := exists_wideAngle_opposite hm s σ
    refine hhalf hC hC' (i := β.strandAt q (opposite s) i) (i' := 0)
      (θ := wideAngle (opposite s) + -(Real.pi / (2 * (M * q : ℕ)))) (fun a ha => ?_) hc.2 ?_ ?_ ?_
        hx hx'
    · rw [add_assoc, add_comm (-_)]
      exact (hring' a (Ioo_subset_Icc_self ha)).symm
    · rw [hc.1, ← hrest, place, add_assoc, add_comm (-_)]
    · rw [hc'.2, h0, hc.2]
    · rw [hc'.1, hc.1, ← hrest, ← h1, ← add_assoc, hk₀, add_right_comm,
        ringPlace_add hf.toIsConfLoop]

end KnotFamily

end KnotContact.Thin

end
