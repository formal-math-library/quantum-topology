/-
Births of a family on a manifold of any dimension are inserted births.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenericPath
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.ChartFunctions
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Normal

/-!
# Births of a family are inserted births, in dimension `n + 1`

Near a birth of a smooth family of functions there are two times on opposite sides whose members
are joined by paths of Morse functions to two functions which differ by a birth inserted in a
chart, provided that the critical points of the nearby members stay in a compact set; the paths
then differ from reparametrised pieces of the family on a compact set only. No normal form of the
birth is used: in linear coordinates the rescaled family is close to the model.

## Main definitions

* `HandleCalculus.AreMorseHomotopic`: joined by a smooth path of Morse functions.

## Main results

* `HandleCalculus.exists_isBirth_of_isBirthPoint_of_isCompact`: the two functions with an inserted
  birth, on any manifold, for a family without critical points outside a compact set near the time
  of the birth;
* `HandleCalculus.exists_isBirth_of_isBirthPoint`: the same on a closed manifold.
-/

noncomputable section

open Set Filter Function Metric Module Canon Canon.BirthJet
open HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- A smooth family all whose members in the unit interval are Morse joins the two functions. -/
def AreMorseHomotopic (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (f g : M → ℝ) : Prop :=
  ∃ H : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry H) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 n) (H t)) ∧ H 0 = f ∧ H 1 = g

/-- Reversing a path of Morse functions. -/
theorem AreMorseHomotopic.symm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ}
    (h : AreMorseHomotopic n f g) : AreMorseHomotopic n g f := by
  obtain ⟨H, hH, hm, h0, h1⟩ := h
  refine ⟨fun t => H (1 - t), ?_, fun t ht => hm _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    by simpa using h1, by simpa using h0⟩
  exact hH.comp ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 - t)).comp
    contMDiff_fst |>.prodMk contMDiff_snd)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {F : ℝ → M → ℝ} {t₀ : ℝ} {z : M}

/-- At a birth point there are a chart and scales in which the family is normal. -/
theorem exists_isNormalBirth
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint (n + 1) F t₀ z) :
    ∃ (s : Fin n → ℝ) (c κ : ℝ) (φ : OpenPartialHomeomorph M (Space n)), (∀ i, s i ^ 2 = 1) ∧
      0 < c ∧
      κ ≠ 0 ∧ φ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M ∧ z ∈ φ.source ∧ φ z = 0 ∧
      IsNormalBirth (fun q => c * F (t₀ + κ * q.1) (φ.symm q.2)) φ.target s := by
  obtain ⟨e, he, hze, hj⟩ := hb
  obtain ⟨s, c, κ, L, hs, hc, hκ, hn⟩ := exists_isNormalBirth_of_isBirthJet e.open_target
    (contDiffOn_familyInChart hF he) (e.map_source hze) hj
  set S : (Space n) ≃ₜ (Space n) := (Homeomorph.addLeft (-e z)).trans L.symm.toHomeomorph
  have hS : ContDiff ℝ ∞ S := L.symm.contDiff.comp (contDiff_const.add contDiff_id)
  have hS' : ContDiff ℝ ∞ S.symm := by
    show ContDiff ℝ ∞ fun p => -(-e z) + L p
    fun_prop
  refine ⟨s, c, κ, e.transHomeomorph S, hs, hc, hκ,
    transHomeomorph_mem_maximalAtlas_of_contDiff he S hS hS', by simpa using hze, by simp [S], ?_⟩
  convert hn using 2
  · simp [S, Homeomorph.addLeft]
  · ext p; simp [S, Homeomorph.addLeft]

/-- Near the time of a birth every other degenerate critical point is excluded, if the critical
points of the nearby members stay in a compact set. -/
theorem eventually_forall_nondegenerate_of_isCompact
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint (n + 1) F t₀ z) {K : Set M} (hK : IsCompact K)
    (hout : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, ¬IsCriticalPoint (𝓡 (n + 1)) (F t) x)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 (n + 1)) (F t₀) x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F t₀) x) :
    ∀ᶠ t in 𝓝 t₀, ∀ x, (t, x) ≠ (t₀, z) → IsCriticalPoint (𝓡 (n + 1)) (F t) x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F t) x := by
  refine ((hK.eventually_forall_of_forall_eventually (P := fun t x =>
    (t, x) ≠ (t₀, z) → IsCriticalPoint (𝓡 (n + 1)) (F t) x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F t) x) fun x _ => ?_).and hout).mono
    fun t ⟨ht, ho⟩ x hne hc => ht x (by_contra fun hxK => ho x hxK hc) hne hc
  rcases eq_or_ne x z with rfl | hx
  · obtain ⟨e, he, hxe, hj⟩ := hb
    have hev := hj.eventually_eq (isOpen_univ.prod e.open_target) (contDiffOn_familyInChart hF he)
      ⟨trivial, e.map_source hxe⟩
    filter_upwards [(show Tendsto (fun r : ℝ × M => (r.1, e r.2)) (𝓝 (t₀, x))
        (𝓝 (t₀, e x)) from continuousAt_fst.prodMk
          ((e.continuousAt hxe).comp continuousAt_snd)).eventually hev,
      continuousAt_snd.eventually (e.open_source.mem_nhds hxe)] with r hr hre hne hc
    by_contra hn
    obtain ⟨v, hv⟩ := (exists_isDegenerateJet_iff hF he hre).2 ⟨hc, hn⟩
    have h := hr v hv
    exact hne (Prod.ext (congrArg Prod.fst h :) (e.injOn hre hxe (congrArg Prod.snd h :)))
  · exact mem_of_superset ((isOpen_setOf_critical_imp_nondegenerate hF).mem_nhds (x := (t₀, x))
      (hnd x hx)) fun r hr _ => hr

/-- On a closed manifold, near the time of a birth every other degenerate critical point is
excluded. -/
theorem eventually_forall_nondegenerate [CompactSpace M]
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint (n + 1) F t₀ z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 (n + 1)) (F t₀) x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F t₀) x) :
    ∀ᶠ t in 𝓝 t₀, ∀ x, (t, x) ≠ (t₀, z) → IsCriticalPoint (𝓡 (n + 1)) (F t) x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F t) x :=
  eventually_forall_nondegenerate_of_isCompact hF hb isCompact_univ
    (Eventually.of_forall fun _ x hx => absurd (mem_univ x) hx) hnd

/-- A permutation of the coordinates other than the first, extended by fixing the first. -/
def permExtend (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cons 0 fun i => (σ i).succ
  invFun := Fin.cons 0 fun i => (σ.symm i).succ
  left_inv l := Fin.cases (by simp) (fun i => by simp) l
  right_inv l := Fin.cases (by simp) (fun i => by simp) l

/-- The coordinates other than the first permuted. -/
def permCoord (σ : Equiv.Perm (Fin n)) : Space n ≃ₗᵢ[ℝ] Space n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (permExtend σ).symm

theorem permCoord_apply_zero (σ : Equiv.Perm (Fin n)) (p : Space n) : permCoord σ p 0 = p 0 := by
  simp [permCoord, permExtend, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

theorem permCoord_apply_succ (σ : Equiv.Perm (Fin n)) (p : Space n) (i : Fin n) :
    permCoord σ p i.succ = p (σ i).succ := by
  simp [permCoord, permExtend, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

theorem transForm_permCoord {s : Fin n → ℝ} {j : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ l, s (σ l) = morseSign j l) (p : Space n) :
    transForm (morseSign j) (permCoord σ p) = transForm s p := by
  simp only [transForm, permCoord_apply_succ, ← hσ]
  exact Equiv.sum_comp σ fun i => s i * p i.succ ^ 2

theorem flat_permCoord {s : Fin n → ℝ} {j : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ l, s (σ l) = morseSign j l) (p : Space n) :
    flat (morseSign j) (permCoord σ p) = flat s p := by
  simp [flat, transForm_permCoord hσ, permCoord_apply_zero]

theorem height_permCoord {s : Fin n → ℝ} {j : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ l, s (σ l) = morseSign j l) (m : ℝ) (p : Space n) :
    height (morseSign j) m (permCoord σ p) = height s m p := by
  simp [height, coeff, cutoff, (permCoord σ).norm_map, transForm_permCoord hσ,
    permCoord_apply_zero]

/-- Near a birth point of a family whose nearby members have their critical points in a compact
set, two functions which differ by an inserted birth are related to two members at times on
opposite sides by any relation which holds between the ends of each path of Morse functions that
differs from a reparametrised piece of the family on a compact set only. -/
theorem exists_isBirth_of_isBirthPoint_of_isCompact [T2Space M]
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint (n + 1) F t₀ z) {L : Set M} (hL : IsCompact L)
    (hout : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ L, ¬IsCriticalPoint (𝓡 (n + 1)) (F t) x)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 (n + 1)) (F t₀) x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F t₀) x)
    {δ : ℝ} (hδ : 0 < δ) {R : (M → ℝ) → (M → ℝ) → Prop}
    (hR : ∀ (H : ℝ → M → ℝ) (γ : ℝ → ℝ) (K : Set M),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry H) → ContDiff ℝ ∞ γ →
      IsCompact K → (∀ t, ∀ x ∉ K, H t x = F (γ t) x) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 (n + 1)) (H t)) → R (H 0) (H 1)) :
    ∃ (j : ℕ) (a c : ℝ) (ψ : OpenPartialHomeomorph M (Space n)) (G G' : M → ℝ)
      (t₁ t₂ : ℝ), |t₁ - t₀| < δ ∧ |t₂ - t₀| < δ ∧ (t₁ - t₀) * (t₂ - t₀) < 0 ∧
      IsBirth G G' j a c ψ ∧ IsMorseFunction (𝓡 (n + 1)) G ∧ IsMorseFunction (𝓡 (n + 1)) G' ∧
      R (F t₁) G ∧ ∃ K, R (F t₂) K ∧ R K G' := by
  obtain ⟨s, A, κ, φ, hs, hA, hκ, hφ, hzφ, hφz, hn⟩ := exists_isNormalBirth hF hb
  set h : ℝ × Space n → ℝ := fun q => A * F (t₀ + κ * q.1) (φ.symm q.2) with hh
  -- the three paths of parameters
  set γ₁ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 0, 1)
  set γ₂ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 1, 1)
  set γ₃ : ℝ → ℝ × ℝ × ℝ := fun m => (0, m, 2 * m - 1)
  set Q : Set (ℝ × ℝ × ℝ) := γ₁ '' Icc 0 1 ∪ (γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1)
  have hQ : IsCompact Q := (isCompact_Icc.image (by fun_prop)).union
    ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop)))
  have hQm : ∀ q ∈ Q, IsModel s q := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [isModel_flat s m, isModel_height_zero s m, by
      convert isModel_height s (m := 1 - m) ⟨by linarith [hm.2], by linarith [hm.1]⟩ using 2
      simp; ring]
  have hQτ : ∀ q ∈ Q, q.2.2 ∈ Icc (-1 : ℝ) 1 := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;>
      simp only [γ₁, γ₂, γ₃, mem_Icc] at hm ⊢ <;> constructor <;> linarith [hm.1, hm.2]
  -- a small scale
  have hcont : Continuous fun d : ℝ => |κ| * |d| ^ 4 := by fun_prop
  obtain ⟨η, hη, hηnd⟩ := Metric.eventually_nhds_iff.1 
    (eventually_forall_nondegenerate_of_isCompact hF hb hL hout hnd)
  obtain ⟨d, ⟨hd, hblend⟩, hdδ, hdη⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (hn.eventually_forall_blend hs hQ hQm 512)).and
      (((hcont.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hδ)).and
        ((hcont.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hη))
          |>.filter_mono nhdsWithin_le_nhds) |>.exists
  replace hd : 0 < d := hd
  set T : ℝ → ℝ := fun τ => t₀ + κ * (d ^ 4 * τ)
  have hT : ∀ τ ∈ Icc (-1 : ℝ) 1, |T τ - t₀| ≤ |κ| * |d| ^ 4 := fun τ hτ => by
    simp only [T, add_sub_cancel_left, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (abs_le.2 hτ))
      (abs_nonneg κ)
  set ψ := φ.transHomeomorph (scaleHomeomorph hd.ne')
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hφ _ (scale d⁻¹).contDiff (scale d).contDiff
  have hψs : ∀ p, ψ.symm p = φ.symm (scale d p) := fun p => rfl
  have hψt : ψ.target = scale d ⁻¹' φ.target := rfl
  set K := closedBall (0 : (Space n)) 512
  have hKt : K ⊆ ψ.target := fun p hp => hψt ▸ (hblend (γ₁ 0)
    (.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))) p hp).1
  set a := d ^ 6 / A
  have ha : 0 < a := by positivity
  set X : ℝ × ℝ × ℝ → (Space n) → ℝ := fun q p =>
    a * (blend s q.1 q.2.1 (rescaled h d q.2.2) p - rescaled h d q.2.2 p)
  set Φ : ℝ × ℝ × ℝ → M → ℝ := fun q x =>
    F (T q.2.2) x + ψ.source.indicator (fun x => X q (ψ x)) x
  have hX0 : ∀ q p, 368 ≤ ‖p‖ → X q p = 0 := fun q p hp => by
    have : cutoff p = 0 := cutoff_eq_zero (by nlinarith [norm_nonneg p])
    simp [X, blend, birthBump, blendCutoff_eq_zero hp, this]
  have hXK : ∀ q p, p ∉ K → X q p = 0 := fun q p hp => hX0 q p (by
    have : 512 < ‖p‖ := by simpa [K] using hp
    linarith)
  have hsmooth : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => Φ (γ q.1) q.2 := by
    intro γ hγ
    refine ContMDiff.add ?_ (contMDiff_indicator_chart hψ (X := fun q => X (γ q.1) q.2) ?_
      (isCompact_closedBall _ _) hKt fun m p _ hp => hXK _ p hp)
    · exact hF.comp ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun m => T (γ m).2.2)).comp
        contMDiff_fst |>.prodMk contMDiff_snd)
    · have hr : ContDiffOn ℝ ∞ (fun q : ℝ × (Space n) => rescaled h d (γ q.1).2.2 q.2)
          (univ ×ˢ ψ.target) := by
        unfold rescaled
        refine contDiffOn_const.mul (ContDiffOn.sub ?_ ?_)
        · exact hn.smooth.comp (ContDiff.contDiffOn (by fun_prop)) fun q hq => ⟨trivial, hq.2⟩
        · exact hn.smooth.comp (ContDiff.contDiffOn (by fun_prop))
            fun q _ => ⟨trivial, hn.zero_mem⟩
      have h1 := contDiff_blendCutoff (n := n)
      have h2 := contDiff_flat s
      have h3 := contDiff_birthBump (n := n)
      simp only [X, blend]
      fun_prop
  have hval : ∀ q, ∀ p ∈ ψ.target, Φ q (ψ.symm p) =
      a * blend s q.1 q.2.1 (rescaled h d q.2.2) p + F (T q.2.2) z := fun q p hp => by
    have h0 : φ.symm 0 = z := by rw [← hφz, φ.left_inv hzφ]
    simp only [Φ, indicator_of_mem (ψ.map_target hp), ψ.right_inv hp, X]
    rw [hψs, show F (T q.2.2) (φ.symm (scale d p)) =
      a * rescaled h d q.2.2 p + F (T q.2.2) z by
        simp only [rescaled, hh, a, T, h0]; field_simp; ring]
    ring
  have hmorse : ∀ q ∈ Q, IsMorseFunction (𝓡 (n + 1)) (Φ q) := fun q hq => by
    refine isMorseFunction_of_eq_blend hψ ?_ hKt (f₀ := F (T q.2.2))
      (fun x hx => ?_) (fun x hx => ?_) ha.ne' (hval q) fun p hp => (hblend q hq p hp).2
    · exact (hsmooth (fun _ => q) contDiff_const).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    · filter_upwards [((isCompact_closedBall _ _).image_of_continuousOn
        (ψ.continuousOn_symm.mono hKt)).isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [Φ, add_eq_left]
      by_cases hys : y ∈ ψ.source
      · rw [indicator_of_mem hys]
        exact hXK q _ fun hk => hy ⟨_, hk, ψ.left_inv hys⟩
      · exact indicator_of_notMem hys _
    · refine hηnd (lt_of_le_of_lt (hT _ (hQτ q hq)) hdη) x fun e => hx ⟨0, ?_, ?_⟩
      · simp [K]
      · rw [hψs, map_zero, ← hφz, φ.left_inv hzφ]
        exact (congrArg Prod.snd e).symm
  have hpath : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → γ '' Icc 0 1 ⊆ Q →
      R (Φ (γ 0)) (Φ (γ 1)) := fun γ hγ hγQ => by
    refine hR (fun m => Φ (γ m)) (fun m => T (γ m).2.2) (ψ.symm '' K) (hsmooth γ hγ) (by fun_prop)
      ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hKt))
      (fun m x hx => ?_) fun m hm => hmorse _ (hγQ (mem_image_of_mem _ hm))
    simp only [Φ, add_eq_left]
    by_cases hxs : x ∈ ψ.source
    · rw [indicator_of_mem hxs]
      exact hXK _ _ fun hk => hx ⟨_, hk, ψ.left_inv hxs⟩
    · exact indicator_of_notMem hxs _
  have p₁ := hpath γ₁ (by fun_prop) subset_union_left
  have p₂ := hpath γ₂ (by fun_prop) (subset_union_left.trans subset_union_right)
  have p₃ := hpath γ₃ (by fun_prop) (subset_union_right.trans subset_union_right)
  have e1 : Φ (γ₁ 0) = F (T 1) := funext fun x => by simp [Φ, X, γ₁, blend]
  have e2 : Φ (γ₃ 0) = F (T (-1)) := funext fun x => by simp [Φ, X, γ₃, blend]
  have e3 : Φ (γ₂ 0) = Φ (γ₃ 1) := by
    simp [γ₂, γ₃, show (2 : ℝ) - 1 = 1 by norm_num]
  have m₁ := hmorse _ (.inl (mem_image_of_mem γ₁ (right_mem_Icc.2 zero_le_one)))
  have m₂ := hmorse _ (.inr (.inl (mem_image_of_mem γ₂ (right_mem_Icc.2 zero_le_one))))
  obtain ⟨j, σ, hj, hσ⟩ := exists_perm_morseSign s hs
  set P : Space n ≃ₜ Space n :=
    (permCoord σ).toContinuousLinearEquiv.toHomeomorph
  have hP : ContDiff ℝ ∞ P := (permCoord σ).toContinuousLinearEquiv.contDiff
  have hP' : ContDiff ℝ ∞ P.symm := (permCoord σ).toContinuousLinearEquiv.symm.contDiff
  have hPn : ∀ p, ‖P p‖ = ‖p‖ := (permCoord σ).norm_map
  have hflat : ∀ p, flat (morseSign j) (P p) = flat s p := flat_permCoord hσ
  have hheight : ∀ p, height (morseSign j) 0 (P p) = height s 0 p := height_permCoord hσ 0
  set ψ' := ψ.transHomeomorph P
  have hψ' : ψ' ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hψ _ hP hP'
  refine ⟨j, a, F (T 1) z, ψ'.restr (ψ'.source ∩ ψ' ⁻¹' ball 0 200), Φ (γ₁ 1), Φ (γ₂ 1),
    T 1, T (-1), (hT 1 (by norm_num)).trans_lt hdδ, (hT (-1) (by norm_num)).trans_lt hdδ,
    by simp only [T]; nlinarith [mul_self_pos.2 (mul_ne_zero hκ (pow_ne_zero 4 hd.ne'))], ?_, m₁,
    m₂, e1 ▸ p₁, Φ (γ₃ 1), e2 ▸ p₃, e3 ▸ p₂⟩
  have ho : IsOpen (ψ'.source ∩ ψ' ⁻¹' ball 0 200) := ψ'.isOpen_inter_preimage isOpen_ball
  have hsrc : ∀ x, x ∈ (ψ'.restr (ψ'.source ∩ ψ' ⁻¹' ball 0 200)).source ↔
      x ∈ ψ.source ∧ ‖ψ x‖ < 200 := fun x => by
    rw [ψ'.restr_source' _ ho]
    simp [ψ', hPn]
  have hin : ∀ q x, x ∈ ψ.source → Φ q x =
      a * blend s q.1 q.2.1 (rescaled h d q.2.2) (ψ x) + F (T q.2.2) z := fun q x hx => by
    simpa [ψ.left_inv hx] using hval q _ (ψ.map_source hx)
  refine ⟨hj, ha, restr_mem_maximalAtlas' hψ' ho, fun p hp => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · have hp' : ‖p‖ < 200 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp) (by norm_num)
    have hpt : p ∈ ψ'.target := by
      show P.symm p ∈ ψ.target
      refine hKt ?_
      have : ‖P.symm p‖ = ‖p‖ := (hPn _).symm.trans (by rw [P.apply_symm_apply])
      simp [K, this]
      linarith
    rw [OpenPartialHomeomorph.restr_target, ho.interior_eq]
    exact ⟨hpt, ψ'.map_target hpt, by simpa [ψ'.right_inv hpt] using hp'⟩
  · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
    rw [hin _ x hx, show (ψ'.restr (ψ'.source ∩ ψ' ⁻¹' ball 0 200)) x = P (ψ x) from rfl, hflat]
    simp [γ₁, blend, blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
  · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
    rw [hin _ x hx, show (ψ'.restr (ψ'.source ∩ ψ' ⁻¹' ball 0 200)) x = P (ψ x) from rfl,
      hheight]
    simp [γ₂, blend, height, coeff, flat, birthBump,
      blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
    left
    ring
  · by_cases hxs : x ∈ ψ.source
    · have hb0 : cutoff (ψ x) = 0 := cutoff_eq_zero (by
        have := not_lt.1 fun hlt => hx ((hsrc x).2 ⟨hxs, hlt⟩)
        nlinarith)
      simp [Φ, γ₁, γ₂, indicator_of_mem hxs, X, blend, birthBump, hb0]
    · simp [Φ, γ₁, γ₂, indicator_of_notMem hxs]

/-- Near a birth point on a closed manifold there are two times on opposite sides whose members
are joined by paths of Morse functions to two functions which differ by an inserted birth. -/
theorem exists_isBirth_of_isBirthPoint [T2Space M] [CompactSpace M]
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint (n + 1) F t₀ z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 (n + 1)) (F t₀) x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F t₀) x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j : ℕ) (a c : ℝ) (ψ : OpenPartialHomeomorph M (Space n)) (G G' : M → ℝ)
      (t₁ t₂ : ℝ), |t₁ - t₀| < δ ∧ |t₂ - t₀| < δ ∧ (t₁ - t₀) * (t₂ - t₀) < 0 ∧
      IsBirth G G' j a c ψ ∧ IsMorseFunction (𝓡 (n + 1)) G ∧ IsMorseFunction (𝓡 (n + 1)) G' ∧
      AreMorseHomotopic (n + 1) (F t₁) G ∧
      ∃ K, AreMorseHomotopic (n + 1) (F t₂) K ∧ AreMorseHomotopic (n + 1) K G' :=
  exists_isBirth_of_isBirthPoint_of_isCompact hF hb isCompact_univ
    (Eventually.of_forall fun _ x hx => absurd (mem_univ x) hx) hnd hδ
    fun H _ _ hH _ _ _ hm => ⟨H, hH, hm, rfl, rfl⟩

end HandleCalculus
