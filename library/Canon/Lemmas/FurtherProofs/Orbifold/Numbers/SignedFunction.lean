/-
Functions on which a finite group acts by signs and which have no degenerate zeros.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Signed functions without degenerate zeros

A finite group acts on a closed manifold and `χ` is a character of the group.  If `χ` is not trivial
on the stabiliser of a point, suppose that the stabiliser multiplies more tangent vectors by `χ`
than it fixes.  Then some smooth function is multiplied by `χ` under the group and its derivative
is different from zero at each of its zeros.

Such a function is made in small steps, starting from zero.  A small change of a function does no
harm where the zeros are not degenerate already, so it is enough to find small changes which work
near a given point `y₀`.  The points with a smaller stabiliser can wait.  Near `y₀` the others are
the common fixed points of the stabiliser.  The functions which are added are affine in a chart,
then summed over the group with the signs of `χ`.  One which fails is determined by a fixed point,
and the fixed points have a smaller dimension than these functions.

## Main result

* `FurtherProofs.Orbifold.exists_signed_regular`: a signed function without degenerate zeros.
-/

open scoped Manifold ContDiff Topology
open Manifold Module Set Filter Function MulAction

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [Group G]

namespace SignedFunction

section Linear

variable (A : G →* (E →L[ℝ] E)) (χ : G →* ℝ)

/-- The vectors which the elements of a group multiply by the values of a character. -/
def eigenspace : Submodule ℝ E where
  carrier := {v | ∀ g, A g v = χ g • v}
  add_mem' hv hw g := by rw [map_add, hv, hw, smul_add]
  zero_mem' g := by simp
  smul_mem' c v hv g := by rw [map_smul, hv, smul_comm]

/-- The same action on the jets of functions. -/
def onJets : G →* (ℝ × E →L[ℝ] ℝ × E) where
  toFun g := (ContinuousLinearMap.id ℝ ℝ).prodMap (A g)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

variable {A χ} in
theorem finrank_eigenspace_lt [FiniteDimensional ℝ E]
    (h : χ = 1 ∨ finrank ℝ (eigenspace A 1) < finrank ℝ (eigenspace A χ)) :
    finrank ℝ (eigenspace A 1) < finrank ℝ (eigenspace (onJets A) χ) := by
  obtain rfl | h := h
  · let f : ℝ × eigenspace A 1 →ₗ[ℝ] eigenspace (onJets A) 1 :=
      (LinearMap.prodMap LinearMap.id (eigenspace A 1).subtype).codRestrict _ fun w g =>
        Prod.ext (one_smul ℝ _).symm (w.2.2 g)
    have hf : Injective f := fun v w h => Prod.ext (congrArg (·.1.1) h)
      (Subtype.ext (congrArg (·.1.2) h))
    have h₁ := LinearMap.finrank_le_finrank_of_injective hf
    rw [finrank_prod, finrank_self] at h₁
    omega
  · let f : eigenspace A χ →ₗ[ℝ] eigenspace (onJets A) χ :=
      (LinearMap.inr ℝ ℝ E ∘ₗ (eigenspace A χ).subtype).codRestrict _ fun w g =>
        Prod.ext (smul_zero _).symm (w.2 g)
    have hf : Injective f := fun v w h => Subtype.ext (congrArg (·.1.2) h)
    exact h.trans_le (LinearMap.finrank_le_finrank_of_injective hf)

variable {A χ} in
/-- A linear involution which reverses more vectors than it fixes. -/
theorem finrank_eigenspace_one_lt [FiniteDimensional ℝ E] {g : G} (hg : ∀ h, h = 1 ∨ h = g)
    (hχ : χ g = -1)
    (h : 2 * finrank ℝ (LinearMap.eqLocus (A g).toLinearMap LinearMap.id) < finrank ℝ E) :
    finrank ℝ (eigenspace A 1) < finrank ℝ (eigenspace A χ) := by
  let B := (ContinuousLinearMap.id ℝ E - A g).toLinearMap
  have h₁ : finrank ℝ B.range + _ = _ := B.finrank_range_add_finrank_ker
  have h₂ : B.ker = LinearMap.eqLocus (A g).toLinearMap LinearMap.id := by
    ext v
    change v - A g v = 0 ↔ A g v = v
    rw [sub_eq_zero, eq_comm]
  have h₃ : finrank ℝ (eigenspace A 1) ≤ finrank ℝ B.ker :=
    Submodule.finrank_mono fun v hv => h₂ ▸ (hv g).trans (one_smul ℝ v)
  have h₄ : finrank ℝ B.range ≤ finrank ℝ (eigenspace A χ) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩ k
    obtain hk | hk := hg k
    · simp [hk]
    · have h₅ : g * g = 1 := (hg (g * g)).elim id fun h₅ => by
        rw [mul_eq_left.1 h₅, map_one] at hχ
        norm_num at hχ
      change A k (v - A g v) = χ k • (v - A g v)
      rw [hk, map_sub, ← mul_apply_eq_comp, ← map_mul, h₅, map_one, hχ]
      simp
  rw [h₂] at h₁ h₃
  omega

variable [Finite G]

/-- The sum over a group, as a map to the eigenvectors. -/
def average : E →L[ℝ] eigenspace A χ :=
  (∑ᶠ g, χ g⁻¹ • A g).codRestrict _ fun v h => by
    have := Fintype.ofFinite G
    rw [finsum_eq_sum_of_fintype, sum_apply, map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change A h (χ g⁻¹ • A g v) = χ h • χ (h * g)⁻¹ • A (h * g) v
    rw [map_smul, map_mul, smul_smul, mul_inv_rev, map_mul, mul_left_comm, ← map_mul χ h,
      mul_inv_cancel, map_one, mul_one]
    rfl

variable {A χ}

theorem coe_average (v : E) : (average A χ v : E) = ∑ᶠ g, χ g⁻¹ • A g v := by
  have := Fintype.ofFinite G
  change (∑ᶠ g, χ g⁻¹ • A g) v = _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_apply]
  rfl

theorem average_coe (v : eigenspace A χ) : average A χ v = (Nat.card G : ℝ) • v := by
  have := Fintype.ofFinite G
  ext
  rw [coe_average, finsum_eq_sum_of_fintype, Submodule.coe_smul, Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul, ← Finset.card_univ]
  refine Finset.sum_eq_card_nsmul fun g _ => ?_
  rw [v.2 g, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

/-- The common fixed points of maps near the elements of a linear group have at most the dimension
of the space of the fixed vectors. -/
theorem dimH_fixedPoints_le [FiniteDimensional ℝ E] {s : G → E → E} {B : Set E}
    (hs : ∀ g, ApproximatesLinearOn (s g) (A g) B 2⁻¹) :
    dimH {u ∈ B | ∀ g, s g u = u} ≤ finrank ℝ (eigenspace A 1) := by
  have := Fintype.ofFinite G
  let T := {u ∈ B | ∀ g, s g u = u}
  let f (u : T) : eigenspace A 1 := average A 1 u.1
  have hf : AntilipschitzWith 2 f := AntilipschitzWith.of_le_mul_dist fun u v => by
    have h₁ (g : G) : ‖(u : E) - v - A g (u - v)‖ ≤ 2⁻¹ * ‖(u : E) - v‖ := by
      have h := hs g u.1 u.2.1 v.1 v.2.1
      rwa [u.2.2, v.2.2, NNReal.coe_inv, NNReal.coe_ofNat] at h
    have h₂ : (Fintype.card G : ℝ) * ‖(u : E) - v‖ ≤
        ‖∑ g, A g (u - v : E)‖ + Fintype.card G * (2⁻¹ * ‖(u : E) - v‖) := by
      have h := norm_add_le (∑ g, A g (u - v : E)) (∑ g, ((u : E) - v - A g (u - v)))
      rw [← Finset.sum_add_distrib] at h
      simp only [add_sub_cancel, Finset.sum_const, Finset.card_univ] at h
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h
      refine h.trans (add_le_add_right ?_ _)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun g _ => h₁ g).trans_eq ?_)
      rw [nsmul_eq_mul, Finset.card_univ]
    have h₃ : dist (f u) (f v) = ‖∑ g, A g (u - v : E)‖ := by
      rw [dist_eq_norm]
      change ‖average A 1 (u : E) - average A 1 (v : E)‖ = _
      rw [← map_sub, Submodule.coe_norm, coe_average, finsum_eq_sum_of_fintype]
      simp
    rw [h₃, Subtype.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
    have h₄ : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    nlinarith [norm_nonneg ((u : E) - v)]
  calc dimH T = dimH ((↑) '' (univ : Set T) : Set E) := by simp
    _ = dimH (univ : Set T) := isometry_subtype_coe.dimH_image _
    _ ≤ dimH (f '' univ) := hf.le_dimH_image _
    _ ≤ dimH univ := dimH_mono (subset_univ _)
    _ = _ := Real.dimH_univ_eq_finrank _

end Linear

section Jet

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The value and the derivative of a map at a point, as one linear map. -/
def jet (ψ : E → F) (u : E) : ℝ × E →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight (ψ u) +
    fderiv ℝ ψ u ∘L ContinuousLinearMap.snd ℝ ℝ E

theorem jet_congr {ψ ψ' : E → F} {u : E} (h : ψ =ᶠ[𝓝 u] ψ') : jet ψ u = jet ψ' u := by
  rw [jet, jet, h.fderiv_eq, h.self_of_nhds]

theorem contDiffOn_jet {ψ : E → F} {B : Set E} (hB : IsOpen B) (hψ : ContDiffOn ℝ ∞ ψ B) :
    ContDiffOn ℝ 1 (jet ψ) B :=
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) F
    (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp_contDiffOn (hψ.of_le (by simp))).add
      ((hψ.fderiv_of_isOpen (m := 1) hB
        (by exact WithTop.coe_le_coe.2 (le_top (a := 2)))).clm_comp contDiffOn_const)

theorem eventually_isUnit_jet [FiniteDimensional ℝ F] {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) {R : F →L[ℝ] ℝ × E} {u : E} (hu : u ∈ U)
    (h : IsUnit (jet ψ u ∘L R)) :
    ∀ᶠ v in 𝓝 u, IsUnit (jet ψ v ∘L R) := by
  have := FiniteDimensional.complete ℝ F
  obtain ⟨m, hm⟩ := h
  have h₁ : {a | IsUnit a} ∈ 𝓝 (jet ψ u ∘L R) := hm ▸ Units.nhds m
  exact ((((contDiffOn_jet hU hψ).clm_comp contDiffOn_const).contDiffAt
    (hU.mem_nhds hu)).continuousAt).preimage_mem_nhds h₁

theorem finrank_dual [FiniteDimensional ℝ F] : finrank ℝ (F →L[ℝ] ℝ) = finrank ℝ F :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq.symm.trans
    Subspace.dual_finrank_eq

/-- Most linear functions of `ψ` can be added to a function without making degenerate zeros in a
small set. -/
theorem dense_setOf_jet_ne [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B T : Set E}
    (hB : IsOpen B) (hB' : Convex ℝ B) (hT : T ⊆ B) {ψ : E → F} (hψ : ContDiffOn ℝ ∞ ψ B)
    (R : F →L[ℝ] ℝ × E) (hR : ∀ u ∈ B, IsUnit (jet ψ u ∘L R)) (hd : dimH T < finrank ℝ F)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f B) :
    Dense {p : F →L[ℝ] ℝ | ∀ u ∈ T, jet f u ≠ p ∘L jet ψ u} := by
  have := FiniteDimensional.complete ℝ F
  let Φ (u : E) : F →L[ℝ] ℝ := (jet f u ∘L R) ∘L Ring.inverse (jet ψ u ∘L R)
  have hΦ : ContDiffOn ℝ 1 Φ B := by
    refine ((contDiffOn_jet hB hf).clm_comp contDiffOn_const).clm_comp fun u hu => ?_
    obtain ⟨m, hm⟩ := hR u hu
    have h₂ : ContDiffAt ℝ 1 Ring.inverse (jet ψ u ∘L R) :=
      hm ▸ contDiffAt_ringInverse (R := F →L[ℝ] F) ℝ m
    exact h₂.comp_contDiffWithinAt u ((contDiffOn_jet hB hψ).clm_comp contDiffOn_const u hu)
  have h₁ : Dense (Φ '' T)ᶜ :=
    hΦ.dense_compl_image_of_dimH_lt_finrank hB' hT (by rwa [finrank_dual])
  refine h₁.mono fun p (hp : p ∉ Φ '' T) u hu h => hp ⟨u, hu, ?_⟩
  change (jet f u ∘L R) ∘L _ = p
  rw [h, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  exact congrArg (p ∘L ·) (Ring.mul_inverse_cancel _ (hR u (hT hu)))

theorem jet_sub_comp {ψ : E → F} {f : E → ℝ} {u : E} (hf : DifferentiableAt ℝ f u)
    (hψ : DifferentiableAt ℝ ψ u) (p : F →L[ℝ] ℝ) :
    jet (fun u => f u - p (ψ u)) u = jet f u - p ∘L jet ψ u := by
  have h := (hf.hasFDerivAt.sub (p.hasFDerivAt.comp u hψ.hasFDerivAt)).fderiv
  refine ContinuousLinearMap.ext fun v => ?_
  change v.1 * (f u - p (ψ u)) + fderiv ℝ (f - p ∘ ψ) u v.2 =
    v.1 * f u + fderiv ℝ f u v.2 - p (v.1 • ψ u + fderiv ℝ ψ u v.2)
  rw [h, map_add, map_smul, smul_eq_mul]
  change _ + (fderiv ℝ f u v.2 - p (fderiv ℝ ψ u v.2)) = _
  ring

end Jet

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N]

variable (I) in
/-- The zeros of a function in a set are not degenerate. -/
def IsRegularOn (f : N → ℝ) (L : Set N) : Prop :=
  ∀ y ∈ L, f y = 0 → mfderiv I 𝓘(ℝ) f y ≠ 0

variable [MulAction G N] (χ : G →* ℝ)

variable (I) in
/-- The smooth functions which the elements of a group multiply by the values of a character. -/
def IsSigned (f : N → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (g : G) y, f (g • y) = χ g * f y

variable (I) in
/-- Each signed function without degenerate zeros in some compact set can be replaced by one which
also has none in the given set. -/
def CanRegularize (K : Set N) : Prop :=
  ∀ f, IsSigned I χ f → ∀ L, IsCompact L → IsRegularOn I f L →
    ∃ f', IsSigned I χ f' ∧ IsRegularOn I f' L ∧ IsRegularOn I f' K

variable {χ}

theorem CanRegularize.mono {K K' : Set N} (h : CanRegularize I χ K') (hK : K ⊆ K') :
    CanRegularize I χ K := by
  intro f hf L hL hfL
  obtain ⟨f', hf', h₁, h₂⟩ := h f hf L hL hfL
  exact ⟨f', hf', h₁, fun y hy => h₂ y (hK hy)⟩

theorem CanRegularize.union {K K' : Set N} (h : CanRegularize I χ K) (h' : CanRegularize I χ K')
    (hK : IsCompact K) : CanRegularize I χ (K ∪ K') := by
  intro f hf L hL hfL
  obtain ⟨f₁, hf₁, h₁, h₁'⟩ := h f hf L hL hfL
  obtain ⟨f₂, hf₂, h₂, h₂'⟩ := h' f₁ hf₁ (L ∪ K) (hL.union hK) fun y hy => hy.elim (h₁ y) (h₁' y)
  exact ⟨f₂, hf₂, fun y hy => h₂ y (.inl hy), fun y hy => hy.elim (fun h => h₂ y (.inr h)) (h₂' y)⟩

theorem CanRegularize.of_forall {C : Set N} (hC : IsCompact C)
    (h : ∀ y ∈ C, ∃ K ∈ 𝓝 y, IsCompact K ∧ CanRegularize I χ K) : CanRegularize I χ C := by
  obtain ⟨K, hK, -, hK'⟩ := hC.induction_on (p := fun S => ∃ K, S ⊆ K ∧ IsCompact K ∧
    CanRegularize I χ K) ⟨∅, subset_rfl, isCompact_empty, fun f hf _ _ h => ⟨f, hf, h, by
      simp [IsRegularOn]⟩⟩ (fun _ _ h ⟨K, hK, h'⟩ => ⟨K, h.trans hK, h'⟩)
      (fun _ _ ⟨K, hK, h₁, h₁'⟩ ⟨K', hK', h₂, h₂'⟩ => ⟨K ∪ K', union_subset_union hK hK',
        h₁.union h₂, h₁'.union h₂' h₁⟩)
      fun y hy => by
        obtain ⟨K, hK, h'⟩ := h y hy
        exact ⟨K, nhdsWithin_le_nhds hK, K, subset_rfl, h'⟩
  exact hK'.mono hK

variable [I.Boundaryless] [IsManifold I ∞ N]

/-- The inverse of a chart is smooth. -/
theorem contMDiffAt_extChartAt_symm {y₀ y : N} (hy : y ∈ (extChartAt I y₀).source) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I y₀).symm (extChartAt I y₀ y) :=
  (contMDiffOn_extChartAt_symm y₀).contMDiffAt
    ((isOpen_extChartAt_target y₀).mem_nhds ((extChartAt I y₀).map_source hy))

/-- A degenerate zero of a function is a degenerate zero in each chart. -/
theorem jet_comp_extChartAt_symm_eq_zero {f : N → ℝ} {y₀ y : N}
    (hy : y ∈ (extChartAt I y₀).source) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (h₀ : f y = 0)
    (h : mfderiv I 𝓘(ℝ) f y = 0) :
    jet (f ∘ (extChartAt I y₀).symm) (extChartAt I y₀ y) = 0 := by
  have h₁ := (extChartAt I y₀).left_inv hy
  rw [jet, ← mfderiv_eq_fderiv, mfderiv_comp (I' := I) _ (h₁.symm ▸ hf.mdifferentiableAt (by simp))
    ((contMDiffAt_extChartAt_symm hy).mdifferentiableAt (by simp)), comp_apply, h₁, h, h₀]
  refine ContinuousLinearMap.ext fun v => ?_
  change v.1 * 0 + 0 = 0
  rw [mul_zero, add_zero]

/-- A small change of a function near a point makes no degenerate zeros. -/
theorem eventually_mfderiv_ne_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → N → ℝ} (hg : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (uncurry g)) {p : P} {y : N}
    (h : g p y = 0 → mfderiv I 𝓘(ℝ) (g p) y ≠ 0) :
    ∀ᶠ z in 𝓝 (p, y), g z.1 z.2 = 0 → mfderiv I 𝓘(ℝ) (g z.1) z.2 ≠ 0 := by
  have hg' (p) : ContMDiff I 𝓘(ℝ) ∞ (g p) := hg.comp (contMDiff_const.prodMk contMDiff_id)
  by_cases h₀ : g p y = 0
  · let x := extChartAt I y
    have h₁ : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun z : P × E => g z.1 (x.symm z.2))
        (p, x y) := by
      refine hg.contMDiffAt.comp (p, x y) (f := fun z : P × E => (z.1, x.symm z.2)) ?_
      exact contMDiffAt_fst.prodMk ((contMDiffAt_extChartAt_symm (mem_extChartAt_source y)).comp
        (p, x y) contMDiffAt_snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at h₁
    have h₂ : ContinuousAt (fun z : P × E => fderiv ℝ (fun u => g z.1 (x.symm u)) z.2) (p, x y) :=
      (ContDiffAt.fderiv (m := 0) (f := fun (z : P × E) u => g z.1 (x.symm u)) (g := Prod.snd)
        (n := ∞) (h₁.comp ((p, x y), x y) (f := fun w : (P × E) × E => (w.1.1, w.2))
          (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)).continuousAt
    have h₃ : fderiv ℝ (fun u => g p (x.symm u)) (x y) ≠ 0 := fun h₃ => h h₀ (by
      rw [((hg' p).mdifferentiableAt (by simp)).mfderiv, I.range_eq_univ, fderivWithin_univ]
      exact h₃)
    have h₄ : ContinuousAt (fun z : P × N => (z.1, x z.2)) (p, y) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (p, y))
        (continuousAt_extChartAt (I := I) y) continuousAt_snd)
    have h₅ : ∀ᶠ z : P × N in 𝓝 (p, y), z.2 ∈ x.source :=
      continuousAt_snd.eventually (extChartAt_source_mem_nhds y)
    filter_upwards [h₄.eventually (h₂.eventually_ne h₃), h₅] with z hz hz' h₆ h₇
    refine hz (ContinuousLinearMap.ext fun v => ?_)
    have h₈ := DFunLike.congr_fun (jet_comp_extChartAt_symm_eq_zero hz' (hg' z.1) h₆ h₇) (0, v)
    change 0 * _ + fderiv ℝ (fun u => g z.1 (x.symm u)) (x z.2) v = 0 at h₈
    rwa [zero_mul, zero_add] at h₈
  · filter_upwards [hg.continuous.continuousAt.eventually_ne h₀] with z hz h₁
    exact absurd h₁ hz

/-- It is enough that most functions in a linear family can be subtracted. -/
theorem CanRegularize.of_frequently {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : N → F} (hΨ : ContMDiff I 𝓘(ℝ, F) ∞ Ψ) (hΨ' : ∀ (g : G) y, Ψ (g • y) = χ g • Ψ y)
    {K : Set N} (h : ∀ f, IsSigned I χ f →
      ∃ᶠ p : F →L[ℝ] ℝ in 𝓝 0, IsRegularOn I (fun y => f y - p (Ψ y)) K) :
    CanRegularize I χ K := by
  intro f hf L hL hfL
  have h₁ : ContMDiff (𝓘(ℝ, F →L[ℝ] ℝ).prod I) 𝓘(ℝ) ∞
      (uncurry fun (p : F →L[ℝ] ℝ) y => f y - p (Ψ y)) :=
    (hf.1.comp contMDiff_snd).sub (contMDiff_fst.clm_apply (hΨ.comp contMDiff_snd))
  have h₂ : (fun y => f y - (0 : F →L[ℝ] ℝ) (Ψ y)) = f := by simp
  rw [← h₂] at hfL
  have h₃ : ∀ᶠ p : F →L[ℝ] ℝ in 𝓝 0, IsRegularOn I (fun y => f y - p (Ψ y)) L :=
    hL.eventually_forall_of_forall_eventually fun y hy => eventually_mfderiv_ne_zero h₁ (hfL y hy)
  obtain ⟨p, hp, hp'⟩ := ((h f hf).and_eventually h₃).exists
  refine ⟨fun y => f y - p (Ψ y), ⟨h₁.comp (contMDiff_const.prodMk contMDiff_id),
    fun g y => ?_⟩, hp', hp⟩
  change f (g • y) - p (Ψ (g • y)) = χ g * (f y - p (Ψ y))
  rw [hf.2, hΨ', map_smul, smul_eq_mul, mul_sub]

/-- The action of the stabiliser of a point on the tangent vectors. -/
def isotropy (hG : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) (y : N) :
    stabilizer G y →* (E →L[ℝ] E) where
  toFun g := mfderiv I I (g.1 • · : N → N) y
  map_one' := by
    have h : (((1 : stabilizer G y) : G) • · : N → N) = id := funext (one_smul G)
    rw [h]
    exact mfderiv_id
  map_mul' g h := by
    have h₁ : ((↑(g * h) : G) • · : N → N) = (g.1 • ·) ∘ (h.1 • ·) := funext (mul_smul g.1 h.1)
    have h₂ := mfderiv_comp (I' := I) y ((hG g).mdifferentiableAt (by simp))
      ((hG h).mdifferentiableAt (by simp))
    rw [h₁, h₂]
    have h₃ : h.1 • y = y := h.2
    rw [h₃]
    rfl

/-- Elements which do not fix a point take the points near it away. -/
theorem exists_nhds_stabilizer [Finite G] [T2Space N] (hG : ∀ g : G, Continuous (g • · : N → N))
    (y₀ : N) : ∃ W ∈ 𝓝 y₀, ∀ y ∈ W, ∀ g : G, g • y ∈ W → g ∈ stabilizer G y₀ := by
  have h (g : G) : ∃ W ∈ 𝓝 y₀, ∀ y ∈ W, g • y ∈ W → g ∈ stabilizer G y₀ := by
    by_cases hg : g • y₀ = y₀
    · exact ⟨univ, univ_mem, fun _ _ _ => hg⟩
    · obtain ⟨V, V', hV, hV', h₀, h₀', h⟩ := t2_separation (Ne.symm hg)
      exact ⟨V ∩ (g • ·) ⁻¹' V', (hV.inter (hV'.preimage (hG g))).mem_nhds ⟨h₀, h₀'⟩,
        fun y hy hy' => (h.le_bot ⟨hy'.1, hy.2⟩).elim⟩
  choose W hW h using h
  exact ⟨⋂ g, W g, Filter.iInter_mem.2 hW,
    fun y hy g hy' => h g y (mem_iInter.1 hy g) (mem_iInter.1 hy' g)⟩

variable [Finite G] [FiniteDimensional ℝ E] [T2Space N]

/-- Signed functions can be changed near a point, on the points with the same stabiliser. -/
theorem exists_canRegularize (hG : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {y₀ : N}
    (hχ : χ.comp (stabilizer G y₀).subtype = 1 ∨ finrank ℝ (eigenspace (isotropy hG y₀) 1) <
      finrank ℝ (eigenspace (isotropy hG y₀) (χ.comp (stabilizer G y₀).subtype))) :
    ∃ K ∈ 𝓝 y₀, IsCompact K ∧ (∀ y ∈ K, stabilizer G y ≤ stabilizer G y₀) ∧
      CanRegularize I χ (fixedPoints (stabilizer G y₀) N ∩ K) := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  have := Fintype.ofFinite G
  let S := stabilizer G y₀
  have := Fintype.ofFinite S
  let A := isotropy hG y₀
  let x := extChartAt I y₀
  let s (g : S) : E → E := x ∘ (g.1 • ·) ∘ x.symm
  let av := average (onJets A) (χ.comp S.subtype)
  obtain ⟨W, hW, hW'⟩ := exists_nhds_stabilizer (fun g => (hG g).continuous) y₀
  obtain ⟨θ, hθ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hW).ex_mem
  let X (y : N) : ℝ × E := θ y • (1, x y - x y₀)
  have hX : ContMDiff I 𝓘(ℝ, ℝ × E) ∞ X := θ.contMDiff_smul (by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_const.prodMk ((contMDiffOn_extChartAt.mono (by simp)).sub contMDiffOn_const))
  let Ψ (y : N) := av (∑ g : G, χ g⁻¹ • X (g • y))
  have hΨ : ContMDiff I 𝓘(ℝ, eigenspace (onJets A) (χ.comp S.subtype)) ∞ Ψ :=
    av.contMDiff.comp (contMDiff_finsetSum fun g _ =>
      (χ g⁻¹ • ContinuousLinearMap.id ℝ (ℝ × E)).contMDiff.comp (hX.comp (hG g)))
  have hΨ' (h : G) (y : N) : Ψ (h • y) = χ h • Ψ y := by
    change av _ = χ h • av _
    rw [← map_smul, Finset.smul_sum]
    refine congrArg av (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_)
    change χ g⁻¹ • X (g • h • y) = χ h • χ (g * h)⁻¹ • X ((g * h) • y)
    rw [smul_smul (χ h), ← map_mul, mul_inv_rev, mul_inv_cancel_left, mul_smul]
  let ψ (u : E) := av (∑ g : S, χ (g.1)⁻¹ • (1, s g u - x y₀))
  have hΨψ {z : N} (hz : z ∈ W) (hz' : ∀ g : S, θ (g.1 • z) = 1) (hx : z ∈ x.source) :
      Ψ z = ψ (x z) := by
    refine congrArg av (Fintype.sum_of_injective (↑· : S → G) Subtype.val_injective _ _
      (fun g hg => ?_) fun g => ?_).symm
    · have h : θ (g • z) = 0 := by
        by_contra h
        exact hg ⟨⟨g, hW' z hz g (hθ (subset_tsupport _ h))⟩, rfl⟩
      change χ g⁻¹ • (θ (g • z) • _) = 0
      rw [h, zero_smul, smul_zero]
    · change _ = χ (g.1)⁻¹ • (θ (g.1 • z) • (1, x (g.1 • z) - x y₀))
      rw [hz', one_smul]
      change _ • (1, x (g.1 • x.symm (x z)) - x y₀) = _
      rw [x.left_inv hx]
  let U : Set E := x.target ∩ x.symm ⁻¹' {y | ∀ g : S, g.1 • y ∈ x.source}
  have hU : IsOpen U := (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
    (isOpen_extChartAt_target y₀) (by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun g => (isOpen_extChartAt_source y₀).preimage
        (hG g).continuous)
  have hx₀ : x.symm (x y₀) = y₀ := x.left_inv (mem_extChartAt_source y₀)
  have hU₀ : x y₀ ∈ U := ⟨mem_extChartAt_target y₀, fun g => by
    rw [hx₀, g.2]
    exact mem_extChartAt_source y₀⟩
  have hs (g : S) : ContDiffOn ℝ ∞ (s g) U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_extChartAt.comp ((hG g).comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm y₀).mono inter_subset_left)) fun u hu => by
        rw [← extChartAt_source I]
        exact hu.2 g
  have hs₀ (g : S) : s g (x y₀) = x y₀ := by
    change x (g.1 • x.symm (x y₀)) = _
    rw [hx₀, g.2]
  have hs₁ (g : S) : HasStrictFDerivAt (s g) (A g) (x y₀) := by
    have hA : A g = fderiv ℝ (s g) (x y₀) := by
      change (mfderiv I I (g.1 • · : N → N) y₀ : E →L[ℝ] E) = _
      rw [((hG g).mdifferentiableAt (by simp)).mfderiv, I.range_eq_univ, fderivWithin_univ,
        writtenInExtChartAt, g.2]
    rw [hA]
    exact ((hs g).contDiffAt (hU.mem_nhds hU₀)).hasStrictFDerivAt (by simp)
  have hψ : ContDiffOn ℝ ∞ ψ U :=
    av.contDiff.comp_contDiffOn (ContDiffOn.sum fun g _ =>
      (χ (g.1)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × E)).contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk ((hs g).sub contDiffOn_const)))
  have hψ₀ : IsUnit (jet ψ (x y₀) ∘L (eigenspace (onJets A) (χ.comp S.subtype)).subtypeL) := by
    have h₁ : HasFDerivAt ψ (av ∘L ∑ g : S, χ (g.1)⁻¹ • (0 : E →L[ℝ] ℝ).prod (A g)) (x y₀) :=
      av.hasFDerivAt.comp _ (HasFDerivAt.fun_sum fun g _ =>
        ((hasFDerivAt_const _ _).prodMk ((hs₁ g).hasFDerivAt.sub_const _)).fun_const_smul _)
    have h₂ (w : ℝ × E) : jet ψ (x y₀) w = av (av w : ℝ × E) := by
      change w.1 • av (∑ g : S, χ (g.1)⁻¹ • (1, s g (x y₀) - x y₀)) + fderiv ℝ ψ (x y₀) w.2 = _
      rw [h₁.fderiv]
      change _ + av ((∑ g : S, χ (g.1)⁻¹ • (0 : E →L[ℝ] ℝ).prod (A g)) w.2) = _
      rw [← map_smul, ← map_add, coe_average, finsum_eq_sum_of_fintype, sum_apply, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine congrArg av (Finset.sum_congr rfl fun g _ => ?_)
      rw [hs₀, sub_self, smul_comm]
      change χ (g.1)⁻¹ • (w.1 • (1, 0)) + χ (g.1)⁻¹ • ((0 : ℝ), A g w.2) =
        χ (g.1)⁻¹ • (w.1, A g w.2)
      rw [← smul_add]
      simp
    have h₃ : jet ψ (x y₀) ∘L (eigenspace (onJets A) (χ.comp S.subtype)).subtypeL =
        algebraMap ℝ _ ((Nat.card S : ℝ) * Nat.card S) := by
      refine ContinuousLinearMap.ext fun w => ?_
      change jet ψ (x y₀) (w : ℝ × E) = ((Nat.card S : ℝ) * Nat.card S) • w
      rw [h₂, average_coe, average_coe]
      exact smul_smul _ _ _
    rw [h₃]
    exact (IsUnit.mk0 _ (by simp)).map _
  have h₁ (g : S) : ∃ V ∈ 𝓝 (x y₀), ApproximatesLinearOn (s g) (A g) V 2⁻¹ :=
    (hs₁ g).approximates_deriv_on_nhds (.inr (by simp))
  choose V hV hV' using h₁
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hU.mem_nhds hU₀)
    (Filter.inter_mem (Filter.iInter_mem.2 hV) (eventually_isUnit_jet hU hψ hU₀ hψ₀)))
  have hO : IsOpen {y | ∀ᶠ z in 𝓝 y, z ∈ W ∧ ∀ g : S, θ (g.1 • z) = 1} :=
    isOpen_setOfPred_eventually_nhds
  obtain ⟨K, hK, hK₀, hK'⟩ := exists_compact_subset
    (hO.inter ((continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀)
      (Metric.isOpen_ball (x := x y₀) (ε := r)))) (x := y₀)
    ⟨Filter.Eventually.and hW (eventually_all.2 fun g => by
      have h := (hG g).continuous.continuousAt (x := y₀)
      rw [ContinuousAt, g.2] at h
      exact h.eventually θ.eventuallyEq_one), mem_extChartAt_source y₀, Metric.mem_ball_self hr⟩
  refine ⟨K, mem_interior_iff_mem_nhds.1 hK₀, hK, fun y hy g hg => ?_,
    .of_frequently hΨ hΨ' fun f hf => ?_⟩
  · have h := (hK' hy).1.self_of_nhds.1
    exact hW' y h g (by rwa [mem_stabilizer_iff.1 hg])
  have hf' : ContDiffOn ℝ ∞ (f ∘ x.symm) (Metric.ball (x y₀) r) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hf.1.comp_contMDiffOn ((contMDiffOn_extChartAt_symm y₀).mono fun u hu => (hr' hu).1.1)
  have hψ' := hψ.mono fun u hu => (hr' hu).1
  have hd := dense_setOf_jet_ne Metric.isOpen_ball (convex_ball _ _)
    (T := {u ∈ Metric.ball (x y₀) r | ∀ g : S, s g u = u}) (sep_subset _ _) hψ'
    (eigenspace (onJets A) (χ.comp S.subtype)).subtypeL (fun u hu => (hr' hu).2.2)
    ((dimH_fixedPoints_le fun g => (hV' g).mono_set fun u hu =>
      mem_iInter.1 (hr' hu).2.1 g).trans_lt (Nat.cast_lt.2 (finrank_eigenspace_lt hχ))) hf'
  refine (mem_closure_iff_frequently.1 (hd 0)).mono fun p hp y hy h₃ h₄ => ?_
  obtain ⟨hy₁, hy₂, hy₃⟩ := hK' hy.2
  refine hp (x y) ⟨hy₃, fun g => ?_⟩ ?_
  · change x (g.1 • x.symm (x y)) = x y
    rw [x.left_inv hy₂]
    exact congrArg x (hy.1 g)
  have h₅ := jet_comp_extChartAt_symm_eq_zero (f := fun y => f y - p (Ψ y)) hy₂
    (hf.1.sub (p.contMDiff.comp hΨ)) h₃ h₄
  have h₆ : (fun y => f y - p (Ψ y)) ∘ x.symm =ᶠ[𝓝 (x y)] fun u => (f ∘ x.symm) u - p (ψ u) := by
    have h₇ := (contMDiffAt_extChartAt_symm hy₂).continuousAt
    rw [ContinuousAt, x.left_inv hy₂] at h₇
    filter_upwards [h₇.eventually hy₁, Metric.isOpen_ball.mem_nhds hy₃] with u hu hu'
    change f (x.symm u) - p (Ψ (x.symm u)) = f (x.symm u) - p (ψ u)
    rw [hΨψ hu.1 hu.2 (x.map_target (hr' hu').1.1), x.right_inv (hr' hu').1.1]
  rw [jet_congr h₆, jet_sub_comp
    ((hf'.contDiffAt (Metric.isOpen_ball.mem_nhds hy₃)).differentiableAt (by simp))
    ((hψ'.contDiffAt (Metric.isOpen_ball.mem_nhds hy₃)).differentiableAt (by simp))] at h₅
  exact sub_eq_zero.1 h₅

omit [Finite G] in
/-- It is enough to deal with a closed set first and then near the other points. -/
theorem CanRegularize.of_inter {K D : Set N} (hK : IsCompact K) (hD : IsClosed D)
    (h : CanRegularize I χ (D ∩ K))
    (h' : ∀ y ∈ K, y ∉ D → ∃ K' ∈ 𝓝 y, IsCompact K' ∧ CanRegularize I χ K') :
    CanRegularize I χ K := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  intro f hf L hL hfL
  obtain ⟨f₁, hf₁, h₁, h₁'⟩ := h f hf L hL hfL
  have hO : IsOpen {y | f₁ y = 0 → mfderiv I 𝓘(ℝ) f₁ y ≠ 0} := isOpen_iff_mem_nhds.2 fun y hy =>
    (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually
      (eventually_mfderiv_ne_zero (P := ℝ) (g := fun _ => f₁) (hf₁.1.comp contMDiff_snd) hy)
  obtain ⟨O, hO₁, hDO, hO₂, hO₃⟩ :=
    exists_open_between_and_isCompact_closure (hK.inter_left hD) hO h₁'
  obtain ⟨f₂, hf₂, h₂, h₂'⟩ := CanRegularize.of_forall (hK.diff hO₁)
    (fun y hy => h' y hy.1 fun hyD => hy.2 (hDO ⟨hyD, hy.1⟩)) f₁ hf₁ (L ∪ closure O) (hL.union hO₃)
    fun y hy => hy.elim (h₁ y) (hO₂ ·)
  exact ⟨f₂, hf₂, fun y hy => h₂ y (.inl hy), fun y hy => (em (y ∈ O)).elim
    (fun h => h₂ y (.inr (subset_closure h))) fun h => h₂' y ⟨hy, h⟩⟩

end SignedFunction

open SignedFunction

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [MulAction G N]

/-- **A signed function without degenerate zeros.**  A finite group acts on a closed manifold and
`χ` is a character.  If `χ` is not trivial on the stabiliser of a point, the stabiliser multiplies
more tangent vectors by `χ` than it fixes.  Then some smooth function is multiplied by `χ` under the
group and has a derivative different from zero at each of its zeros. -/
theorem exists_signed_regular [Finite G] [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
    (hG : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) (χ : G →* ℝ)
    (hχ : ∀ y, χ.comp (stabilizer G y).subtype = 1 ∨ finrank ℝ (eigenspace (isotropy hG y) 1) <
      finrank ℝ (eigenspace (isotropy hG y) (χ.comp (stabilizer G y).subtype))) :
    ∃ f : N → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ (g : G) y, f (g • y) = χ g * f y) ∧
      ∀ y, f y = 0 → mfderiv I 𝓘(ℝ) f y ≠ 0 := by
  have h (S : Subgroup G) : ∀ y : N, stabilizer G y = S →
      ∃ K ∈ 𝓝 y, IsCompact K ∧ CanRegularize I χ K := by
    have := Finite.of_injective (fun S : Subgroup G => (S : Set G)) SetLike.coe_injective
    have : WellFoundedLT (Subgroup G) := inferInstance
    induction S using WellFoundedLT.induction with
    | _ S ih =>
    rintro y rfl
    obtain ⟨K, hK, hK', hKs, h⟩ := exists_canRegularize hG (hχ y)
    have hD : IsClosed (fixedPoints (stabilizer G y) N) := by
      have h₁ : fixedPoints (stabilizer G y) N = ⋂ g : stabilizer G y, {z | g.1 • z = z} := by
        ext
        rw [mem_iInter]
        rfl
      rw [h₁]
      exact isClosed_iInter fun g => isClosed_eq (hG g).continuous continuous_id
    exact ⟨K, hK, hK', .of_inter hK' hD h fun z hz hzD => ih _ ((hKs z hz).lt_of_not_ge
      fun h => hzD fun g => h g.2) z rfl⟩
  obtain ⟨f, hf, -, hf'⟩ := CanRegularize.of_forall isCompact_univ (fun y _ => h _ y rfl) 0
    (show IsSigned I χ 0 from ⟨contMDiff_const, by simp⟩) ∅ isCompact_empty (by simp [IsRegularOn])
  exact ⟨f, hf.1, hf.2, fun y => hf' y (mem_univ y)⟩

end FurtherProofs.Orbifold
