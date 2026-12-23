/-
The filtered complex of a cube of groups and maps.
-/
import Canon.Lemmas.GaugeAnalysis.CubePages
import Canon.Lemmas.FurtherProofs.SingularCube.Total

/-!
# The complex of a cube of maps

Let a group with a differential be given at every vertex of a cube and a map for every pair of
vertices.  If the composites with the signs of the cube add up to zero, then there is a cube complex
with these differentials and maps, with `d ∘ d = 0`.

## Main definitions

* `FurtherProofs.SingularCube.signedMap D m`: the differentials and the maps with their signs.

## Main results

* `FurtherProofs.SingularCube.exists_isCubeComplexOf`: the cube complex.
-/

open SingularInstanton Finset

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ} {M : (Fin N → Fin 2) → Type} [∀ v, AddCommGroup (M v)]
  (D : ∀ v, M v →+ M v) (m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u)

open Classical in
/-- The differentials at the vertices and the maps of the pairs, with the signs of the cube. -/
def signedMap (v u : Fin N → Fin 2) : M v →+ M u :=
  if h : u < v then (-1 : ℤ) ^ cubeExponent v u • m v u h
  else if h : v = u then (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • h ▸ D v else 0

variable {D m}

theorem signedMap_of_lt {v u : Fin N → Fin 2} (h : u < v) :
    signedMap D m v u = (-1 : ℤ) ^ cubeExponent v u • m v u h := dif_pos h

theorem signedMap_self (v : Fin N → Fin 2) :
    signedMap D m v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v := by
  rw [signedMap, dif_neg (lt_irrefl v), dif_pos rfl]

theorem signedMap_eq_zero {v u : Fin N → Fin 2} (h : ¬u ≤ v) : signedMap D m v u = 0 := by
  rw [signedMap, dif_neg fun h' => h h'.le, dif_neg fun h' => h h'.ge]

/-- The sum of the images of one element. -/
theorem total_single (f : ∀ v w, M v →+ M w) (v : Fin N → Fin 2) (c : M v) (w : Fin N → Fin 2) :
    total f univ (Pi.single v c) w = f v w c := by
  rw [total, sum_eq_single v (fun u _ hu => by rw [Pi.single_eq_of_ne hu, map_zero])
    fun h => absurd (mem_univ v) h, Pi.single_eq_same]

/-- **The cube complex** of a cube of groups, if the composites of the maps add up to zero. -/
theorem exists_isCubeComplexOf (h : IsComplexOn (signedMap D m) univ) :
    ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C) (_ : d ∘ₗ d = 0) (F : ℤ → Submodule ℤ C),
      IsCubeComplexOf D m d F ∧
        Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
          Homology (signedMap D m) univ) := by
  let δ : (∀ v, M v) →+ ∀ v, M v :=
    { toFun := total (signedMap D m) univ
      map_zero' := funext fun w => total_zero w
      map_add' := fun x y => funext fun w => total_add x y w }
  let F (q : ℤ) : Submodule ℤ (∀ v, M v) := AddSubgroup.toIntSubmodule
    { carrier := {x | ∀ v : Fin N → Fin 2, -q < ∑ k, ((v k : ℕ) : ℤ) → x v = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy v hv => by rw [Pi.add_apply, hx v hv, hy v hv, add_zero]
      neg_mem' := fun hx v hv => by rw [Pi.neg_apply, hx v hv, neg_zero] }
  have he (v : Fin N → Fin 2) (c : M v) :
      (DirectSum.addEquivProd M).symm.symm (DirectSum.of M v c) = Pi.single v c := by
    ext w
    rcases eq_or_ne v w with rfl | h
    · exact (DirectSum.of_eq_same v c).trans (Pi.single_eq_same v c).symm
    · exact (DirectSum.of_eq_of_ne v w c h.symm).trans (Pi.single_eq_of_ne h.symm _).symm
  refine ⟨∀ v, M v, inferInstance, δ.toIntLinearMap, LinearMap.ext fun x => funext fun w =>
    h.total_total x (mem_univ w), F, ⟨(DirectSum.addEquivProd M).symm, fun q x => Iff.rfl,
      fun v u c hvu => ?_, fun v c => ?_, fun v u hvu c => ?_⟩, ?_⟩
  · rw [he]
    show total (signedMap D m) univ (Pi.single v c) u = 0
    rw [total_single, signedMap_eq_zero hvu, AddMonoidHom.zero_apply]
  · rw [he]
    show total (signedMap D m) univ (Pi.single v c) v = _
    rw [total_single, signedMap_self, AddMonoidHom.smul_apply]
  · rw [he]
    show total (signedMap D m) univ (Pi.single v c) u = _
    rw [total_single, signedMap_of_lt hvu, AddMonoidHom.smul_apply]
  · let E : ↥(LinearMap.ker δ.toIntLinearMap) ≃+ cycles (signedMap D m) univ :=
      { toFun := fun x => ⟨x.1, fun v hv => absurd (mem_univ v) hv, fun w _ => congrFun x.2 w⟩
        invFun := fun x => ⟨x.1, funext fun w => x.2.2 w (mem_univ w)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    refine ⟨QuotientAddGroup.congr
      ((LinearMap.range δ.toIntLinearMap).submoduleOf _).toAddSubgroup _ E ?_⟩
    ext x
    constructor
    · rintro ⟨z, ⟨y, hy⟩, rfl⟩
      exact ⟨fun v hv => absurd (mem_univ v) hv, y, fun w _ => congrFun hy w⟩
    · rintro ⟨-, y, hy⟩
      exact ⟨E.symm x, ⟨y, funext fun w => hy w (mem_univ w)⟩, rfl⟩

end FurtherProofs.SingularCube
