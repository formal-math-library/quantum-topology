import Canon.LanglandsStatement.SquareRootGerbe

/-!
# Square roots of a trivialised line

A trivialisation of a line gives a section of its gerbe of square roots. Every root with a vector
whose square is the trivialisation is isomorphic to the root of the section, and the automorphisms
of that root over a point are the elements that square to one, so the gerbe is then the product of
the prestack with the classifying stack of `μ₂`. This applies to the determinant line by which
D-modules on the stack of bundles for a torus are twisted.

* `LanglandsStatement.sqrtSection`: the section.
* `LanglandsStatement.exists_hom_sqrtSection`: roots with a trivialising vector.
* `LanglandsStatement.sqrtSection_endomorphism`: the automorphisms.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

/-- The trivialisation at a point, on the algebra of the point. -/
def trivialisationAt (a : X.obj) : X.p.obj a ≃ₗ[X.p.obj a] L.module a :=
  e.app a

/-- The unit section of the trivialisation at a point. -/
def trivialisingVector (a : X.obj) : L.module a :=
  trivialisationAt e a 1

/-- The value of a trivialisation is the multiple of its unit section. -/
theorem app_eq_smul_trivialisingVector (a : X.obj) (r : X.p.obj a) :
    trivialisationAt e a r = r • trivialisingVector e a := by
  rw [trivialisingVector, ← map_smul, smul_eq_mul, mul_one]

/-- The trivial root of a trivialised line at a point. -/
def sqrtSectionPoint (a : X.obj) : SquareRootPoint L where
  point := a
  root := ModuleCat.of _ (X.p.obj a)
  invertible := inferInstanceAs (Module.Invertible _ (X.p.obj a))
  square := (LinearMap.mul (X.p.obj a) (X.p.obj a)).compr₂ (trivialisationAt e a).toLinearMap
  square_surjective y := by
    obtain ⟨r, rfl⟩ := (trivialisationAt e a).surjective y
    exact ⟨r ⊗ₜ (1 : X.p.obj a), congrArg (trivialisationAt e a) (mul_one r)⟩

/-- The section of the gerbe of square roots given by a trivialisation of the line. -/
def sqrtSection : X.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory where
  obj := sqrtSectionPoint e
  map {a b} φ :=
    { point := φ
      root := (X.p.map φ).hom.toRingHom.toAddMonoidHom
      root_smul := fun r x => map_mul (X.p.map φ).hom r x
      span_range_root := (StackLine.trivial X).span_range_map φ
      map_square := fun x y =>
        let x' : X.p.obj a := x
        let y' : X.p.obj a := y
        (e.naturality φ (x' * y')).symm.trans
          (congrArg (trivialisationAt e b) (map_mul (X.p.map φ).hom x' y')) }
  map_id a := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun x => by
    exact (StackLine.trivial X).map_id a x)
  map_comp φ ψ := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun x => by
    exact (StackLine.trivial X).map_comp φ ψ x)
  w := rfl

/-- The section lifts every point to itself. -/
theorem sqrtSection_proj :
    (sqrtSection e).toFunctor ⋙ (squareRootGerbeProj L).toFunctor = 𝟭 X.obj :=
  rfl

/-- A root with a vector squaring to the trivialisation receives a morphism over the identity
from the trivial root sending one to that vector. -/
theorem exists_hom_sqrtSection (P : SquareRootPoint L) (u : P.root)
    (hu : P.square u u = trivialisingVector e P.point) :
    ∃ f : (sqrtSection e).obj P.point ⟶ P,
      f.point = 𝟙 P.point ∧ ∀ r : X.p.obj P.point, f.root r = r • u := by
  let R := X.p.obj P.point
  have hm : Function.Surjective (P.square.flip u) := fun y => by
    obtain ⟨r, rfl⟩ := (trivialisationAt e P.point).surjective y
    exact ⟨r • u, by simp [hu, app_eq_smul_trivialisingVector]⟩
  have hspan : ∀ x : P.root, ∃ r : R, r • u = x := fun x => by
    obtain ⟨r, hr⟩ := (trivialisationAt e P.point).surjective (P.square.flip u x)
    exact ⟨r, (Module.Invertible.bijective_of_surjective hm).1
      (by simp [← hr, hu, app_eq_smul_trivialisingVector])⟩
  refine ⟨{ point := 𝟙 P.point
            root := (LinearMap.toSpanSingleton R P.root u).toAddMonoidHom
            root_smul := fun (r : R) (x : R) => ?_
            span_range_root := Submodule.eq_top_iff'.2 fun x => ?_
            map_square := fun (x : R) (y : R) => ?_ }, rfl, fun r => rfl⟩
  · change (r * x) • u = (X.p.map (𝟙 P.point)).hom r • (x • u)
    rw [X.p.map_id, mul_smul]
    rfl
  · exact Submodule.subset_span (hspan x)
  · refine (L.map_id _ _).trans ?_
    change trivialisationAt e P.point (x * y) = P.square (x • u) (y • u)
    simp [hu, app_eq_smul_trivialisingVector, smul_smul, mul_comm, R]

/-- An automorphism of the trivial root over a point is multiplication by an element whose square
is one. -/
theorem sqrtSection_endomorphism {a : X.obj} (f : (sqrtSection e).obj a ⟶ (sqrtSection e).obj a)
    (hf : f.point = 𝟙 a) :
    ∃ r : X.p.obj a, r * r = 1 ∧ ∀ x : X.p.obj a, f.root x = x * r := by
  refine ⟨f.root (1 : X.p.obj a), ?_, fun x => ?_⟩
  · refine (trivialisationAt e a).injective ?_
    have h := f.map_square (1 : X.p.obj a) (1 : X.p.obj a)
    rw [hf] at h
    exact ((L.map_id _ _).symm.trans h).symm.trans
      (congrArg (trivialisationAt e a) (one_mul (1 : X.p.obj a)))
  · have h := f.root_smul x (1 : X.p.obj a)
    rw [hf] at h
    refine ((congrArg f.root (mul_one x).symm).trans h).trans ?_
    change (X.p.map (𝟙 a)).hom x * _ = _
    rw [X.p.map_id]
    rfl

end LanglandsStatement
