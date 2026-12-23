import Canon.Lemmas.LanglandsSpectral.HK.SquareRootHom

/-!
# The image of a square root along a map of points

A square root of a line at a point has an image at the target of every map of points: the base
change of the module, with the pairing extended.  The target is the given point, not only an
isomorphic one, so roots can be pushed along maps of families of points.

## Main results

* `LanglandsSpectral.exists_squareRootPoint_push`: the image, with its map.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct LanglandsStatement DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- A square root is pushed along a map of points to a root at exactly its target. -/
theorem exists_squareRootPoint_push (P : SquareRootPoint L) {b : X.obj} (φ : P.point ⟶ b) :
    ∃ (N : ModuleCat.{u} (X.p.obj b)) (hN : Module.Invertible (X.p.obj b) N)
      (sq : N →ₗ[X.p.obj b] N →ₗ[X.p.obj b] L.module b)
      (hs : Function.Surjective (TensorProduct.lift sq)),
      ∃ m : P ⟶ (⟨b, N, hN, sq, hs⟩ : SquareRootPoint L), m.point = φ := by
  let σ : X.p.obj P.point →+* X.p.obj b := (X.p.map φ).hom.toRingHom
  let _ : Algebra (X.p.obj P.point) (X.p.obj b) := σ.toAlgebra
  let _ : Module (X.p.obj P.point) (L.module b) := Module.compHom _ σ
  have : IsScalarTower (X.p.obj P.point) (X.p.obj b) (L.module b) :=
    .of_algebraMap_smul fun _ _ => rfl
  let Lφ : L.module P.point →ₗ[X.p.obj P.point] L.module b :=
    { toFun := L.map φ, map_add' := (L.map φ).map_add, map_smul' := L.map_smul φ }
  let N := ModuleCat.of (X.p.obj b) ((X.p.obj b) ⊗[X.p.obj P.point] P.root)
  have hN : Module.Invertible (X.p.obj b) N :=
    inferInstanceAs (Module.Invertible _ (_ ⊗[_] _))
  let one : P.root →ₗ[X.p.obj P.point] ((X.p.obj b) ⊗[X.p.obj P.point] P.root) :=
    TensorProduct.mk (X.p.obj P.point) (X.p.obj b) P.root 1
  let inner : P.root →ₗ[X.p.obj P.point] (N →ₗ[X.p.obj b] L.module b) :=
    { toFun := fun x => (P.square.compr₂ Lφ x).liftBaseChange (X.p.obj b)
      map_add' := fun x y => by ext z; simp
      map_smul' := fun r x => by ext z; simp }
  let sq : N →ₗ[X.p.obj b] N →ₗ[X.p.obj b] L.module b := inner.liftBaseChange (X.p.obj b)
  have key : ∀ x y, sq (one x) (one y) = L.map φ (P.square x y) := fun x y => by
    simp [sq, inner, one, Lφ, N]
  have hs : Function.Surjective (TensorProduct.lift sq) := by
    refine LinearMap.range_eq_top.1 (top_unique ?_)
    rw [← L.span_range_map φ, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := P.square_surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact ⟨one x ⊗ₜ one y, (lift.tmul _ _).trans (key x y)⟩
    | add u v hu hv => simpa using Submodule.add_mem _ hu hv
  refine ⟨N, hN, sq, hs, ?_⟩
  obtain ⟨m, hm, -⟩ := exists_squareRootPoint_hom (P := P) (Q := ⟨b, N, hN, sq, hs⟩) φ
    one.toAddMonoidHom (fun r x => (by
      change (1 : X.p.obj b) ⊗ₜ[X.p.obj P.point] (r • x) = σ r • ((1 : X.p.obj b) ⊗ₜ x)
      rw [tmul_smul, smul_tmul', smul_tmul']
      rfl))
    fun x y => (key x y).symm
  exact ⟨m, hm⟩

end LanglandsSpectral
