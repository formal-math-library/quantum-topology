import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Families of hyperplanes over the extended simplex

The vertical tangent vectors of a family `M ⊆ ℝ^r × ℝ^d × |Δ^l|_e` given by one linear equation.

## Main results

* `Published2.BordismFamily.mem_verticalSpace_linear`: they are the vectors killed by the equation.
* `Published2.BordismFamily.mem_verticalSpace_diagonal`: the case of the diagonal of the plane.
-/

open HigherBord

namespace Published2.BordismFamily

variable {r d l : ℕ}

/-- The vertical tangent vectors of a family given by one linear equation `f = 0` that is not
constant on the members are the vectors killed by `f`. -/
theorem mem_verticalSpace_linear {M : Set (Total r d l)} (f : Ambient r d l →ₗ[ℝ] ℝ)
    (hM : ∀ y, y ∈ M ↔ f y.toAmbient = 0) {u : (Fin r → ℝ) × (Fin d → ℝ)}
    (hu : f (u.1, u.2, 0) = 1) {x : Total r d l} (hx : x ∈ M) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace M x ↔ f (v.1, v.2, 0) = 0 := by
  let g : Ambient r d l →ₗ[ℝ] ℝ := (∑ i, LinearMap.proj i) ∘ₗ simplexProj r d l
  let L : Ambient r d l →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap (LinearMap.pi ![f, g])
  have hg (e : Ambient r d l) : g e = ∑ i, e.2.2 i := by simp [g, simplexProj]
  have hL : Function.Surjective L := fun y => by
    let e : Ambient r d l := (0, 0, Pi.single 0 (y 1))
    refine ⟨(y 0 - f e) • (u.1, u.2, 0) + e, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    · change f _ = y 0
      rw [map_add, map_smul, hu]
      simp
    · change g _ = y 1
      rw [hg]
      simp [e]
  have hset : Total.toAmbient '' M ∩ Set.univ = {e | L e = ![0, 1]} ∩ Set.univ := by
    ext e
    simp only [Set.inter_univ, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact funext (Fin.forall_fin_two.2 ⟨(hM y).1 hy, (hg _).trans y.2.2.2⟩)
    · intro he
      exact ⟨(e.1, e.2.1, ⟨e.2.2, (hg e).symm.trans (congrFun he 1)⟩), (hM _).2 (congrFun he 0), rfl⟩
  have hF := isLocalEquation_affine L ![0, 1] hL isOpen_univ (Set.mem_univ x.toAmbient) hset
  change ((v.1, v.2, 0) : Ambient r d l) ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩, fderiv_clm_sub_const, LinearMap.mem_ker]
  refine ⟨fun h => congrFun h 0, fun h => funext (Fin.forall_fin_two.2 ⟨h, (hg _).trans ?_⟩)⟩
  simp

/-- The vertical tangent vectors of the diagonal of the plane are the vectors with two equal
coordinates. -/
theorem mem_verticalSpace_diagonal {x : Total 0 2 0} (hx : x.2.1 0 = x.2.1 1)
    (v : (Fin 0 → ℝ) × (Fin 2 → ℝ)) :
    v ∈ verticalSpace {y : Total 0 2 0 | y.2.1 0 = y.2.1 1} x ↔ v.2 0 = v.2 1 :=
  (mem_verticalSpace_linear
    { toFun := fun e => e.2.1 0 - e.2.1 1
      map_add' := fun _ _ => add_sub_add_comm _ _ _ _
      map_smul' := fun _ _ => (mul_sub _ _ _).symm }
    (fun _ => sub_eq_zero.symm) (u := (0, ![1, 0])) (sub_zero 1) hx v).trans sub_eq_zero

end Published2.BordismFamily
