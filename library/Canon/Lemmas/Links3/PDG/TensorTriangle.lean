import Canon.Lemmas.Links3.PDG.TriangleIso
import Canon.Lemmas.PDG.Derived.ShiftK0
import Canon.Lemmas.PDG.Morita.TensorCone

/-!
# Tensoring with a p-DG module is a triangulated functor

Tensoring with a p-DG module commutes with the suspension, on modules, on homotopy categories and on
derived categories, and takes exact triangles of derived categories to exact triangles.

## Main results

* `PDG.Mod.derivedTensorSuspension P`: the isomorphism of `P ⊗ (V[1])` with `(P ⊗ V)[1]`.
* `PDG.Mod.isExactTriple_derivedTensor`: the image of an exact triangle is exact.
* `PDG.Mod.exists_isExactTriple_of_isEquivalence`: exact triangles lift along an equivalence.
-/

noncomputable section

open CategoryTheory TensorProduct FurtherTheory.PDGTriangle

namespace PDG.Mod

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ} [Fact p.Prime] [CharP k p]
  (P : Mod A)

/-- Morphisms out of a tensor product agree if they do on pure tensors. -/
theorem hom_ext_tmul {N : Mod A} {V : Mod B} {f g : P.tensorFunctor.obj V ⟶ N}
    (h : ∀ (m : P.carrier) (v : V.carrier),
      f.toLinearMap (m ⊗ₜ[k] v) = g.toLinearMap (m ⊗ₜ[k] v)) : f = g := by
  refine hom_ext fun x => ?_
  change P.carrier ⊗[k] V.carrier at x
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero f.toLinearMap).trans (map_zero g.toLinearMap).symm
  | tmul m v => exact h m v
  | add x y hx hy =>
    exact (map_add f.toLinearMap x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add g.toLinearMap x y).symm)

/-- The cone of a morphism to zero is the suspension of its source. -/
def coneSuspensionIso {M N : Mod A} (u : M ⟶ N) [Subsingleton N.carrier] :
    cone u ≅ suspension M where
  hom := coneProj u
  inv :=
    { toLinearMap := (0 : (zero A).carrier →ₗ[A.carrier] N.carrier).prodMap LinearMap.id
      map_mem := fun _ _ hx => Submodule.mem_prod.2 ⟨zero_mem _, (Submodule.mem_prod.1 hx).2⟩
      map_d := fun _ => Prod.ext (Subsingleton.elim (α := N.carrier) _ _) rfl }
  hom_inv_id := hom_ext fun _ => Prod.ext (Subsingleton.elim (α := N.carrier) _ _) rfl
  inv_hom_id := hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl

instance (V : Mod B) [Subsingleton V.carrier] : Subsingleton (P.tensorFunctor.obj V).carrier :=
  inferInstanceAs (Subsingleton (P.carrier ⊗[k] V.carrier))

/-- The isomorphism of `P ⊗ cone g` with the cone of `id ⊗ g`. -/
def tensorFunctorConeIso {V W : Mod B} (g : V ⟶ W) :
    P.tensorFunctor.obj (cone g) ≅ cone (P.tensorFunctor.map g) :=
  P.tensorConeIso g

/-- The isomorphism of `P ⊗ (V[1])` with `(P ⊗ V)[1]`. -/
def tensorSuspension (V : Mod B) :
    P.tensorFunctor.obj (suspension V) ≅ suspension (P.tensorFunctor.obj V) :=
  P.tensorFunctorConeIso (0 : V ⟶ zero B) ≪≫ coneSuspensionIso _

/-- The suspension and the tensor product commute naturally. -/
theorem tensorSuspension_naturality {V W : Mod B} (g : V ⟶ W) :
    P.tensorFunctor.map (suspensionMap g) ≫ (P.tensorSuspension W).hom =
      (P.tensorSuspension V).hom ≫ suspensionMap (P.tensorFunctor.map g) :=
  P.hom_ext_tmul fun _ _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl

/-- The projection of a cone to the suspension is compatible with tensoring. -/
theorem map_coneProj_tensorSuspension {V W : Mod B} (g : V ⟶ W) :
    P.tensorFunctor.map (coneProj g) ≫ (P.tensorSuspension V).hom =
      (P.tensorFunctorConeIso g).hom ≫ coneProj (P.tensorFunctor.map g) :=
  P.hom_ext_tmul fun _ _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl

/-- The inclusion in a cone is compatible with tensoring. -/
theorem map_coneIncl_tensorFunctorConeIso {V W : Mod B} (g : V ⟶ W) :
    P.tensorFunctor.map (coneIncl g) ≫ (P.tensorFunctorConeIso g).hom =
      coneIncl (P.tensorFunctor.map g) :=
  P.hom_ext_tmul fun m _ => Prod.ext rfl (funext fun _ => TensorProduct.tmul_zero _ m)

omit [Fact p.Prime] [CharP k p] in
/-- The morphism under the isomorphism of images in the derived category. -/
theorem toDerivedIso_hom {M N : Mod A} (e : M ≅ N) : (toDerivedIso e).hom = toDerivedMap e.hom :=
  rfl

/-- The value of the derived tensor functor at the image of a module. -/
def derivedTensorObjIso (V : Mod B) :
    P.derivedTensor.obj (toDerived V) ≅ toDerived (P.tensorFunctor.obj V) :=
  P.derivedTensorIso V

/-- The value of the derived tensor functor at the image of a module is natural. -/
theorem derivedTensorObjIso_naturality {V W : Mod B} (g : V ⟶ W) :
    P.derivedTensor.map (toDerivedMap g) ≫ (P.derivedTensorObjIso W).hom =
      (P.derivedTensorObjIso V).hom ≫ toDerivedMap (P.tensorFunctor.map g) :=
  (Localization.fac (P.homotopyTensor ⋙ derivedQ A) P.homotopyTensor_inverts
    (derivedQ B)).hom.naturality ((toHomotopy B).map g)

/-- The isomorphism of `P ⊗ (X[1])` with `(P ⊗ X)[1]` at the image of a module. -/
def derivedTensorSuspensionApp (V : Mod B) :
    P.derivedTensor.obj (toDerived (suspension V)) ≅
      (DerivedCategory.suspension A).obj (P.derivedTensor.obj (toDerived V)) :=
  P.derivedTensorObjIso (suspension V) ≪≫ toDerivedIso (P.tensorSuspension V) ≪≫
    (DerivedCategory.suspensionIso _).symm ≪≫
      (DerivedCategory.suspension A).mapIso (P.derivedTensorObjIso V).symm

/-- The isomorphism of `P ⊗ (X[1])` with `(P ⊗ X)[1]` is natural for the morphisms of modules. -/
theorem derivedTensorSuspensionApp_naturality {V W : Mod B} (g : V ⟶ W) :
    P.derivedTensor.map (toDerivedMap (suspensionMap g)) ≫ (P.derivedTensorSuspensionApp W).hom =
      (P.derivedTensorSuspensionApp V).hom ≫
        (DerivedCategory.suspension A).map (P.derivedTensor.map (toDerivedMap g)) := by
  have h₁ := P.derivedTensorObjIso_naturality (suspensionMap g)
  have h₂ := congrArg toDerivedMap (P.tensorSuspension_naturality g)
  rw [toDerivedMap_comp, toDerivedMap_comp] at h₂
  have h₃ : (P.derivedTensorObjIso V).inv ≫ P.derivedTensor.map (toDerivedMap g) =
      toDerivedMap (P.tensorFunctor.map g) ≫ (P.derivedTensorObjIso W).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, P.derivedTensorObjIso_naturality]
  have h₄ : toDerivedMap (suspensionMap (P.tensorFunctor.map g)) ≫
      (DerivedCategory.suspensionIso (P.tensorFunctor.obj W)).inv =
        (DerivedCategory.suspensionIso (P.tensorFunctor.obj V)).inv ≫
          (DerivedCategory.suspension A).map (toDerivedMap (P.tensorFunctor.map g)) :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  simp only [derivedTensorSuspensionApp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, toDerivedIso_hom]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₄, ← Functor.map_comp, ← Functor.map_comp, h₃]

/-- Tensoring with `P` commutes with the suspension of derived categories. -/
def derivedTensorSuspension :
    DerivedCategory.suspension B ⋙ P.derivedTensor ≅
      P.derivedTensor ⋙ DerivedCategory.suspension A :=
  Localization.liftNatIso (derivedQ B) (quasiIso B)
    (derivedQ B ⋙ DerivedCategory.suspension B ⋙ P.derivedTensor)
    (derivedQ B ⋙ P.derivedTensor ⋙ DerivedCategory.suspension A) _ _
    (NatIso.ofComponents (fun X => P.derivedTensorSuspensionApp X.as) fun φ => by
      obtain ⟨g, rfl⟩ := (toHomotopy B).map_surjective φ
      exact P.derivedTensorSuspensionApp_naturality g)

/-- The isomorphism of `P ⊗ (X[1])` with `(P ⊗ X)[1]` at the image of a module. -/
theorem derivedTensorSuspension_hom_app (V : Mod B) :
    P.derivedTensorSuspension.hom.app (toDerived V) =
      P.derivedTensor.map (DerivedCategory.suspensionIso V).hom ≫
        (P.derivedTensorSuspensionApp V).hom := by
  refine (Localization.liftNatTrans_app (derivedQ B) (quasiIso B) _ _ _ _ _ _).trans ?_
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
  exact ((congrArg (· ≫ (P.derivedTensorSuspensionApp V).hom) (P.derivedTensor.map_id _)).trans
    (Category.id_comp _)).symm

/-- **Tensoring with a p-DG module takes exact triangles to exact triangles.** -/
theorem isExactTriple_derivedTensor {X Y Z : DerivedCategory B} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : Z ⟶ (DerivedCategory.suspension B).obj X} (h : IsExactTriple f g w) :
    IsExactTriple (P.derivedTensor.map f) (P.derivedTensor.map g)
      (P.derivedTensor.map w ≫ P.derivedTensorSuspension.hom.app X) := by
  obtain ⟨M, N, u, a, b, c, hf, hg, hw⟩ := h
  refine ⟨P.tensorFunctor.obj M, P.tensorFunctor.obj N, P.tensorFunctor.map u,
    P.derivedTensor.mapIso a ≪≫ P.derivedTensorObjIso M,
    P.derivedTensor.mapIso b ≪≫ P.derivedTensorObjIso N,
    P.derivedTensor.mapIso c ≪≫ P.derivedTensorObjIso _ ≪≫
      toDerivedIso (P.tensorFunctorConeIso u), ?_, ?_, ?_⟩
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← P.derivedTensorObjIso_naturality, ← Functor.map_comp_assoc, hf, Functor.map_comp_assoc]
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, toDerivedIso_hom]
    rw [← Functor.map_comp_assoc, hg, Functor.map_comp_assoc,
      reassoc_of% P.derivedTensorObjIso_naturality (coneIncl u), ← toDerivedMap_comp,
      map_coneIncl_tensorFunctorConeIso]
  · have hφ := P.derivedTensorSuspension.hom.naturality a.hom
    simp only [Functor.comp_map] at hφ
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, toDerivedIso_hom]
    rw [Functor.map_comp, Category.assoc, ← reassoc_of% hφ, derivedTensorSuspension_hom_app,
      Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hw]
    have hs : (P.derivedTensorSuspensionApp M).hom ≫
        (DerivedCategory.suspension A).map (P.derivedTensorObjIso M).hom ≫
          (DerivedCategory.suspensionIso (P.tensorFunctor.obj M)).hom =
        (P.derivedTensorObjIso (suspension M)).hom ≫ toDerivedMap (P.tensorSuspension M).hom := by
      simp only [derivedTensorSuspensionApp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        Category.assoc, toDerivedIso_hom]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    rw [hs, Functor.map_comp_assoc, reassoc_of% P.derivedTensorObjIso_naturality (coneProj u),
      ← toDerivedMap_comp, ← toDerivedMap_comp, map_coneProj_tensorSuspension]

/-- If tensoring with a p-DG module is an equivalence of derived categories, the terms of every
exact triangle are the images of those of an exact triangle. -/
theorem exists_isExactTriple_of_isEquivalence (hP : (P.derivedTensor (B := B)).IsEquivalence)
    {X Y Z : DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : Z ⟶ (DerivedCategory.suspension A).obj X} (h : IsExactTriple f g w) :
    ∃ X' Y' Z' : DerivedCategory B,
      (∃ f' g' w', IsExactTriple (X := X') (Y := Y') (Z := Z') f' g' w') ∧
        Nonempty (P.derivedTensor.obj X' ≅ X) ∧ Nonempty (P.derivedTensor.obj Y' ≅ Y) ∧
          Nonempty (P.derivedTensor.obj Z' ≅ Z) := by
  let F := P.derivedTensor (B := B)
  let a := F.objObjPreimageIso X
  let b := F.objObjPreimageIso Y
  obtain ⟨Z', g', w', h'⟩ := exists_isExactTriple_first (F.preimage (a.hom ≫ f ≫ b.inv))
  exact ⟨_, _, Z', ⟨_, g', w', h'⟩, ⟨a⟩, ⟨b⟩,
    nonempty_iso_of_isExactTriple (P.isExactTriple_derivedTensor h') h a b (by simp [F])⟩

end PDG.Mod
