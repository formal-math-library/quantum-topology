/-
The homogeneous parts of vector bundles over the moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.TorusAction

/-!
# The homogeneous parts of a curve bundle

Let the multiplicative group act on the fibres of a curve bundle.  The vectors on which a scalar `t`
acts by `t ^ j` form a curve bundle as well, and the whole bundle is the direct sum of these parts.

## Main definitions

* `GromovWitten.CurveBundle.TorusAction.homogeneous`: the homogeneous parts.
* `GromovWitten.CurveBundle.TorusAction.homogeneousEquiv`: families of homogeneous vectors and their
  sums.
* `GromovWitten.CurveBundle.TorusAction.generator`: the operator that multiplies the vectors of
  weight `j` by `j`.

## Main results

* `GromovWitten.CurveBundle.TorusAction.tendsToVector_homogeneousEquiv_iff`: sums converge when
  their homogeneous parts do.
-/

open Filter Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveBundle.TorusAction

variable {g n : ℕ} {ι : Type} {w : ι → ℕ} {V : CurveBundle g n w} {k : ι → ℤ}
  (A : V.TorusAction k) (j : ℤ) {C C' : StableNodalCurve g n}

variable (C) in
/-- The vectors of weight `j`: a scalar `t` acts on them by `t ^ j`. -/
def weightSpace : Submodule ℂ (V.fibre C) where
  carrier := {x | ∀ t : ℂˣ, A.act C t x = ((t ^ j : ℂˣ) : ℂ) • x}
  add_mem' hx hy t := by rw [map_add, hx, hy, smul_add]
  zero_mem' t := by rw [map_zero, smul_zero]
  smul_mem' c x hx t := by rw [map_smul, hx, smul_comm]

variable (C) in
/-- Coordinates in which the scalars act with the weights. -/
theorem exists_frame : ∃ φ : V.fibre C ≃ₗ[ℂ] (ι → ℂ), ∀ t x i,
    φ (A.act C t x) i = ((t ^ k i : ℂˣ) : ℂ) * φ x i := by
  obtain ⟨F, f, P, r, hN, -⟩ := exists_coverDiscs C 0
  obtain ⟨e, he, -⟩ := F.exists_iso_curveFamily_zero ⟨f, P, r, hN⟩
  refine ⟨(V.map e he).trans (V.frame F ⟨f, P, r, hN⟩ 0), fun t x i => ?_⟩
  rw [LinearEquiv.trans_apply, A.map_act, A.frame_act, LinearEquiv.trans_apply]

section

variable {A j} {φ : V.fibre C ≃ₗ[ℂ] (ι → ℂ)}
  (hφ : ∀ t x i, φ (A.act C t x) i = ((t ^ k i : ℂˣ) : ℂ) * φ x i)
include hφ

/-- The vectors of weight `j` have no other coordinates than those of weight `j`. -/
theorem mem_weightSpace_iff {x : V.fibre C} :
    x ∈ A.weightSpace j C ↔ ∀ i, k i ≠ j → φ x i = 0 := by
  refine ⟨fun hx i hi => ?_, fun hx t => φ.injective (funext fun i => ?_)⟩
  · have h := congrFun (congrArg φ (hx (.mk0 2 two_ne_zero))) i
    rw [hφ, map_smul, Pi.smul_apply, smul_eq_mul] at h
    refine (mul_eq_mul_right_iff.1 h).resolve_left fun h => hi ?_
    refine zpow_right_injective₀ (two_pos : (0 : ℝ) < 2) (by norm_num) ?_
    simpa [Units.val_zpow_eq_zpow_val] using congrArg norm h
  · rw [hφ, map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : k i = j
    · rw [hi]
    · rw [hx i hi, mul_zero, mul_zero]

open Classical in
/-- The coordinates of the vectors of weight `j`. -/
def weightCoord : A.weightSpace j C ≃ₗ[ℂ] ({i // k i = j} → ℂ) where
  toFun x i := φ x i
  map_add' x y := funext fun i => congrFun (map_add φ x.1 y.1) i
  map_smul' c x := funext fun i => congrFun (map_smul φ c x.1) i
  invFun y := ⟨φ.symm fun i => if h : k i = j then y ⟨i, h⟩ else 0,
    (mem_weightSpace_iff hφ).2 fun i hi => by rw [LinearEquiv.apply_symm_apply, dif_neg hi]⟩
  left_inv x := Subtype.ext (φ.symm_apply_eq.2 (funext fun i => by
    split_ifs with h
    exacts [rfl, ((mem_weightSpace_iff hφ).1 x.2 i h).symm]))
  right_inv y := funext fun i => by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, dif_pos i.2]

end

/-- **The homogeneous part** of weight `j`: the vectors on which a scalar `t` acts by `t ^ j`. -/
def homogeneous : CurveBundle g n fun _ : {i // k i = j} => 1 where
  fibre C := A.weightSpace j C
  dilate C t := t • LinearMap.id
  map e he := (V.map e he).ofSubmodules _ _ (by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩ t
      exact (A.map_act e he t x).symm.trans ((congrArg _ (hx t)).trans (map_smul _ _ _))
    · refine ⟨(V.map e he).symm y, fun t => (V.map e he).injective ?_, by simp⟩
      rw [A.map_act, map_smul, LinearEquiv.apply_symm_apply, hy t])
  map_trans e e' he he' x := Subtype.ext (V.map_trans e e' he he' x.1)
  map_dilate e he t x := map_smul _ t x
  domain := V.domain
  isOpen_domain := V.isOpen_domain
  zero_mem_domain := V.zero_mem_domain
  frame F hN a := weightCoord (A.frame_act F hN a)
  frame_dilate F hN a t x i := by
    rw [pow_one]
    exact congrFun (map_smul (weightCoord (A.frame_act F hN a)) t x) i
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hl _ :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1
      (V.tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hl _) i

variable [Fintype ι]

variable (C) in
/-- The sum of a family of homogeneous vectors. -/
def homogeneousSum : (∀ j : range k, (A.homogeneous j).fibre C) →ₗ[ℂ] V.fibre C :=
  ∑ j : range k, (A.weightSpace j C).subtype ∘ₗ LinearMap.proj j

variable {A} in
/-- The coordinates of a sum of homogeneous vectors. -/
theorem coord_homogeneousSum {φ : V.fibre C ≃ₗ[ℂ] (ι → ℂ)}
    (hφ : ∀ t x i, φ (A.act C t x) i = ((t ^ k i : ℂˣ) : ℂ) * φ x i)
    (x : ∀ j : range k, (A.homogeneous j).fibre C) {j : range k} {i : ι} (hi : k i = j) :
    φ (A.homogeneousSum C x) i = φ (x j).1 i := by
  rw [homogeneousSum, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_single j (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ _) h
  exact (mem_weightSpace_iff hφ).1 (x l).2 i fun h => hl (Subtype.ext (h.symm.trans hi))

variable (C) in
/-- **The vectors are the sums of homogeneous vectors.** -/
def homogeneousEquiv : (∀ j : range k, (A.homogeneous j).fibre C) ≃ₗ[ℂ] V.fibre C :=
  .ofBijective (A.homogeneousSum C) <| by
    obtain ⟨φ, hφ⟩ := A.exists_frame C
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => funext fun j => ?_, fun y => ?_⟩
    · refine (weightCoord hφ).map_eq_zero_iff.1 (funext fun i => ?_)
      exact (coord_homogeneousSum hφ x i.2).symm.trans (congrFun ((congrArg φ hx).trans
        (map_zero φ)) i)
    · refine ⟨fun j => (weightCoord hφ).symm fun i => φ y i, φ.injective (funext fun i => ?_)⟩
      exact (coord_homogeneousSum hφ _ (j := ⟨k i, mem_range_self i⟩) rfl).trans (congrFun
        ((weightCoord hφ).apply_symm_apply fun l : {l // k l = k i} => φ y l) ⟨i, rfl⟩)

/-- The isomorphisms of curves respect the homogeneous parts. -/
theorem homogeneousEquiv_map {e : RiemannSurface.Biholomorph C.carrier C'.carrier}
    (he : IsNodalIso C C' e) (x : ∀ j : range k, (A.homogeneous j).fibre C) :
    A.homogeneousEquiv C' (fun j => (A.homogeneous j).map e he (x j)) =
      V.map e he (A.homogeneousEquiv C x) := by
  change A.homogeneousSum C' _ = V.map e he (A.homogeneousSum C x)
  simp only [homogeneousSum, LinearMap.sum_apply, map_sum]
  rfl

/-- The scalars act on the homogeneous parts by their powers. -/
theorem homogeneousEquiv_smul (t : ℂˣ) (x : ∀ j : range k, (A.homogeneous j).fibre C) :
    A.homogeneousEquiv C (fun j => ((t ^ (j : ℤ) : ℂˣ) : ℂ) • x j) =
      A.act C t (A.homogeneousEquiv C x) := by
  change A.homogeneousSum C _ = A.act C t (A.homogeneousSum C x)
  simp only [homogeneousSum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => ((x j).2 t).symm

variable (C) in
/-- **The generator** of the action: the operator that multiplies the vectors of weight `j` by
`j`. -/
def generator : Module.End ℂ (V.fibre C) :=
  (A.homogeneousEquiv C).conj (LinearMap.pi fun j : range k => ((j : ℤ) : ℂ) • LinearMap.proj j)

theorem generator_homogeneousEquiv (x : ∀ j : range k, (A.homogeneous j).fibre C) :
    A.generator C (A.homogeneousEquiv C x) = A.homogeneousEquiv C fun j => ((j : ℤ) : ℂ) • x j := by
  rw [generator, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

variable {A j}

/-- A vector on which the scalars act by their `j`-th powers is multiplied by `j`. -/
theorem generator_of_act {x : V.fibre C}
    (hx : ∀ t : ℂˣ, A.act C t x = ((t ^ j : ℂˣ) : ℂ) • x) : A.generator C x = (j : ℂ) • x := by
  obtain ⟨φ, hφ⟩ := A.exists_frame C
  obtain ⟨y, rfl⟩ := (A.homogeneousEquiv C).surjective x
  refine φ.injective (funext fun i => ?_)
  have h1 (y : ∀ j : range k, (A.homogeneous j).fibre C) :
      φ (A.homogeneousEquiv C y) i = φ (y ⟨k i, mem_range_self i⟩).1 i :=
    coord_homogeneousSum hφ y rfl
  have h2 : (k i : ℂ) * φ (A.homogeneousEquiv C y) i = j * φ (A.homogeneousEquiv C y) i := by
    by_cases hi : k i = j
    · rw [hi]
    · rw [(mem_weightSpace_iff hφ).1 hx i hi, mul_zero, mul_zero]
  rw [generator_homogeneousEquiv, h1, map_smul, Pi.smul_apply, smul_eq_mul, ← h2, h1]
  exact congrFun (map_smul φ (k i : ℂ) _) i

/-- Equivariant linear maps respect the generators. -/
theorem map_generator {ι' : Type} [Fintype ι'] {w' : ι' → ℕ} {V' : CurveBundle g n w'}
    {k' : ι' → ℤ} {A' : V'.TorusAction k'} {f : V.fibre C →ₗ[ℂ] V'.fibre C'}
    (hf : ∀ t x, f (A.act C t x) = A'.act C' t (f x)) (x : V.fibre C) :
    f (A.generator C x) = A'.generator C' (f x) := by
  obtain ⟨y, rfl⟩ := (A.homogeneousEquiv C).surjective x
  rw [generator_homogeneousEquiv]
  change f (A.homogeneousSum C _) = A'.generator C' (f (A.homogeneousSum C y))
  simp only [homogeneousSum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul f ((j : ℤ) : ℂ) (y j).1).trans
    (generator_of_act fun t => by rw [← hf, (y j).2 t, map_smul]).symm

/-- **Vectors converge** when their homogeneous parts do. -/
theorem tendsToVector_homogeneousEquiv_iff {D : ℕ → StableNodalCurve g n}
    {h : ∀ l, C.carrier → (D l).carrier} {x : ∀ l, ∀ j : range k, (A.homogeneous j).fibre (D l)}
    {x₀ : ∀ j : range k, (A.homogeneous j).fibre C} :
    V.TendsToVector h (fun l => A.homogeneousEquiv (D l) (x l)) (A.homogeneousEquiv C x₀) ↔
      ∀ j : range k, (A.homogeneous j).TendsToVector h (fun l => x l j) (x₀ j) := by
  have key {D E : StableNodalCurve g n} {F : CoverDiscs E} {hN : ∃ f P r, F.Normalises f P r}
      {a : Fin F.paramDim → ℂ} {e : RiemannSurface.Biholomorph D.carrier
        (F.curveFamily hN a).carrier} (he : IsNodalIso _ _ e)
      (x : ∀ j : range k, (A.homogeneous j).fibre D) {j : range k} (i : {i // k i = j}) :
      V.frame F hN a (V.map e he (A.homogeneousEquiv D x)) i =
        (A.homogeneous j).frame F hN a ((A.homogeneous j).map e he (x j)) i := by
    rw [← homogeneousEquiv_map]
    exact coord_homogeneousSum (A.frame_act F hN a) _ i.2
  constructor
  · intro H j E F hN a ha p h' H' φ hφ e he γ hγ hl
    refine tendsto_pi_nhds.2 fun i => ?_
    rw [← key]
    exact (tendsto_pi_nhds.1 (H E F hN a ha p h' H' φ hφ e he γ hγ hl) i).congr
      fun l => key (he l) _ i
  · intro H E F hN a ha p h' H' φ hφ e he γ hγ hl
    refine tendsto_pi_nhds.2 fun i => ?_
    have h1 := tendsto_pi_nhds.1 (H ⟨k i, mem_range_self i⟩ E F hN a ha p h' H' φ hφ e he γ hγ hl)
      ⟨i, rfl⟩
    rw [← key] at h1
    exact h1.congr fun l => (key (he l) _ _).symm

end GromovWitten.CurveBundle.TorusAction
