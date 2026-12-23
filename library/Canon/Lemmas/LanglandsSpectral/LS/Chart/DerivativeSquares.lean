import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.LanglandsSpectral.LS.Chart.SplitCospanFamily
import Canon.Lemmas.LanglandsSpectral.LS.Chart.TensorModules
import Canon.Lemmas.LanglandsSpectral.LS.Chart.ThickeningDerivative
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.SeriesLevels.Index
import Mathlib.Algebra.Module.PUnit

/-!
# The squares of the derivative on the levels of the series resolution

For a module `N` over an algebra `T` and a level `(z, m)` write `z[j]T = z[e]/e^j ⊗ T` and
`z[j]N` for its extension of `N`.  The sequences `z[m+i]N → z[m+i]N → 0` over `zT → z[m+i]T` and
`zN → z[m+2]N → z[m+1]N` over `zT`, the second by the derivative, are split and natural in the
level, so their squares of split extensions form families of cones over the levels.

## Main definitions

* `LanglandsSpectral.extensionEdges`: the split extensions `zT ⊕ zN[n] → zT` of the points.
* `LanglandsSpectral.ThickenedModule`: `z[m+i]N` over `zT`.
* `LanglandsSpectral.thickenedSequence`, `LanglandsSpectral.derivativeSequence`: the sequences.
* `LanglandsSpectral.thickenedCones`, `LanglandsSpectral.derivativeCones`: the families.
-/

universe u

open CategoryTheory Limits
open DerivedGeometry DerivedGeometry.DeRhamLine LanglandsStatement.FormalLine CommDGAlgCat
open scoped TensorProduct

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} (T : Type u) [CommRing T] [Algebra k T]
  (N : Type u) [AddCommGroup N] [Module T N]

/-- The algebra `z ⊗ T` of a point with a sheet. -/
abbrev sheetTensor (z : SheetsOf J) : Type u := sheetAlg z ⊗[k] T

/-- The map of algebras `z ⊗ T` of a map of points. -/
abbrev sheetTensorMap {z w : SheetsOf J} (f : z ⟶ w) : sheetTensor T z →ₐ[k] sheetTensor T w :=
  Algebra.TensorProduct.map (sheetAlgHom f) (AlgHom.id k T)

/-- The extension of `N` to `z ⊗ T`. -/
abbrev SheetModule (z : SheetsOf J) : Type u := TensorModule k (sheetAlg z) T N

/-- The map of extensions of `N` of a map of points. -/
abbrev sheetModuleMap {z w : SheetsOf J} (f : z ⟶ w) : SheetModule T N z →+ SheetModule T N w :=
  ExtendedModule.map (sheetTensorMap T f) (map_id_comp_rightHom _)

variable {T N}

/-- The map of algebras of an identity. -/
theorem sheetTensorMap_id (z : SheetsOf J) (r : sheetTensor T z) :
    sheetTensorMap T (𝟙 z) r = r := by
  induction r using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add r r' hr hr' => rw [map_add, hr, hr']
  | tmul a t =>
    refine (Algebra.TensorProduct.map_tmul _ _ a t).trans (congrArg (· ⊗ₜ[k] t) ?_)
    exact AlgHom.congr_fun (congrArg LinePoint.Hom.toAlgHom ((sheetsIncl J).map_id z)) a

/-- The map of algebras of a composite. -/
theorem sheetTensorMap_comp {z w v : SheetsOf J} (f : z ⟶ w) (g : w ⟶ v) (r : sheetTensor T z) :
    sheetTensorMap T (f ≫ g) r = sheetTensorMap T g (sheetTensorMap T f r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add r r' hr hr' => simp only [map_add, hr, hr']
  | tmul a t =>
    refine (Algebra.TensorProduct.map_tmul _ _ a t).trans (congrArg (· ⊗ₜ[k] t) ?_)
    exact AlgHom.congr_fun (congrArg LinePoint.Hom.toAlgHom ((sheetsIncl J).map_comp f g)) a

/-- The map of extensions of a map of points on generators. -/
theorem sheetModuleMap_gen {z w : SheetsOf J} (f : z ⟶ w) (a : sheetAlg z) (x : N) :
    sheetModuleMap T N f (TensorModule.gen k (sheetAlg z) T N a x) =
      TensorModule.gen k (sheetAlg w) T N (sheetAlgHom f a) x :=
  TensorModule.extendedModule_map_gen _ a x

variable (J T N)

/-- **The split extensions of the points, over the points.** -/
def extensionEdges (n : ℤ) : SheetsOf J ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1 where
  obj z := ComposableArrows.mk₁ (splitAugment k (sheetTensor T z) (SheetModule T N z) n)
  map f := ComposableArrows.homMk₁
    (shiftNat (sheetTensorMap T f) (sheetModuleMap T N f) (ExtendedModule.map_smul _ _) n)
    (CommDGAlgCat.ofAlgebraMap (sheetTensorMap T f))
    (hom_ext_apply fun x => (fst_extensionMap (sheetTensorMap T f) (sheetModuleMap T N f)
      (ExtendedModule.map_smul _ _) x).symm)
  map_id z := ComposableArrows.hom_ext₁
    (shiftNat_eq_id _ _ _ (sheetTensorMap_id z)
      (fun x => ExtendedModule.map_id (sheetTensorMap_id z) _ x) n)
    (hom_ext_apply (sheetTensorMap_id z))
  map_comp f g := ComposableArrows.hom_ext₁
    (shiftNat_eq_comp _ _ _ (sheetTensorMap_comp f g)
      (fun x => ExtendedModule.map_comp _ _ _ (sheetTensorMap_comp f g) _ _ _ x) n)
    (hom_ext_apply (sheetTensorMap_comp f g))

/-- The split extensions of the points are connective. -/
theorem extensionEdges_connective {n : ℤ} (hn : 0 ≤ n) (z : SheetsOf J) (j : Fin 2) :
    ∀ i < 0, (((extensionEdges J T N n).obj z).obj j).obj.deg i = ⊥ := by
  match j with
  | 0 => exact squareZeroShift_connective k _ _ hn
  | 1 =>
    exact fun i hi => (Submodule.eq_bot_iff _).2 fun _ hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx

end

section Thickenings

variable {k : Type u} [CommRing k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module T N]
  (i : ℕ) (a : SeriesLevel J)

/-- The point `z[m+i]` of a level `(z, m)`. -/
abbrev thickened : SheetsOf J := thickPoint hQ a.point (a.order + i)

/-- The map `zT → z[m+i]T`. -/
abbrev toThickened : sheetTensor T a.point →ₐ[k] sheetTensor T (thickened hQ i a) :=
  sheetTensorMap T (toThickPoint hQ a.point (a.order + i))

/-- The extension of `N` to `z[m+i]T`, as a module over `zT`. -/
def ThickenedModule : Type u := SheetModule T N (thickened hQ i a)

namespace ThickenedModule

instance : AddCommGroup (ThickenedModule hQ T N i a) :=
  inferInstanceAs (AddCommGroup (SheetModule T N (thickened hQ i a)))

instance : Module (sheetTensor T a.point) (ThickenedModule hQ T N i a) :=
  Module.compHom (SheetModule T N (thickened hQ i a)) (toThickened hQ T i a).toRingHom

instance : Module k (ThickenedModule hQ T N i a) :=
  Module.compHom _ (algebraMap k (sheetTensor T a.point))

instance : Module (sheetTensor T a.point)ᵐᵒᵖ (ThickenedModule hQ T N i a) :=
  Module.compHom _
    ((RingHom.id (sheetTensor T a.point)).fromOpposite fun x y => mul_comm x y)

instance : IsCentralScalar (sheetTensor T a.point) (ThickenedModule hQ T N i a) :=
  ⟨fun _ _ => rfl⟩

instance : IsScalarTower k (sheetTensor T a.point) (ThickenedModule hQ T N i a) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The extension to `z[m+i]T` as one over `zT`. -/
def of : SheetModule T N (thickened hQ i a) ≃+ ThickenedModule hQ T N i a :=
  AddEquiv.refl _

/-- Scalars act through the map to the thickening. -/
theorem smul_def (r : sheetTensor T a.point) (x : SheetModule T N (thickened hQ i a)) :
    r • of hQ T N i a x = of hQ T N i a (toThickened hQ T i a r • x) :=
  rfl

end ThickenedModule

/-- **The sequence `z[m+i]N = z[m+i]N` over `zT → z[m+i]T`.** -/
def thickenedSequence : SplitSemilinearSequence (toThickened hQ T i a)
    (ThickenedModule hQ T N i a) (SheetModule T N (thickened hQ i a)) PUnit.{u + 1} where
  incl := (ThickenedModule.of hQ T N i a).symm.toAddMonoidHom
  incl_smul _ _ := rfl
  proj := 0
  proj_smul _ _ := rfl
  retraction := (ThickenedModule.of hQ T N i a).toAddMonoidHom
  retraction_smul _ _ := rfl
  lift := 0
  lift_smul _ _ := (smul_zero _).symm
  retraction_incl _ := rfl
  proj_lift _ := rfl
  incl_retraction_add_lift_proj _ := add_zero _

variable (t : SheetsOf J) {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)

/-- The map of thickenings of a map of levels. -/
abbrev thickenedMap {a b : SeriesLevel J} (f : a ⟶ b) : thickened hQ i a ⟶ thickened hQ i b :=
  ((levelThickening t hQ hp hext i).map f).right

/-- The thickenings commute with the maps of levels. -/
theorem toThickened_thickenedMap {a b : SeriesLevel J} (f : a ⟶ b) (r : sheetTensor T a.point) :
    sheetTensorMap T (thickenedMap hQ i t hp hext f) (toThickened hQ T i a r) =
      toThickened hQ T i b (sheetTensorMap T f.hom r) := by
  rw [← sheetTensorMap_comp, ← sheetTensorMap_comp]
  exact congrArg (fun g => sheetTensorMap T g r)
    ((levelToThick t hQ hp hext i).naturality f).symm

/-- The map of a map of levels fixes the constants up to the map of points. -/
theorem thickenedMap_algebraMap {a b : SeriesLevel J} (f : a ⟶ b) (c : sheetAlg a.point) :
    sheetAlgHom (thickenedMap hQ i t hp hext f) (algebraMap _ (Thickening k _ (a.order + i)) c) =
      algebraMap _ (Thickening k _ (b.order + i)) (sheetAlgHom f.hom c) := by
  have h := ((levelToThick t hQ hp hext i).naturality f).symm
  have h' := congrArg (fun g => sheetAlgHom g c) h
  exact h'

/-- The map of a map of levels moves the generator by the displacement. -/
theorem thickenedMap_eps {a b : SeriesLevel J} (f : a ⟶ b) :
    sheetAlgHom (thickenedMap hQ i t hp hext f) (Thickening.eps k _ (a.order + i)) =
      Thickening.eps k _ (b.order + i) +
        algebraMap _ (Thickening k _ (b.order + i)) (shift ((sheetsIncl J).map f.hom)) := by
  let g := thickenedMap hQ i t hp hext f
  have hw : p a.point (a.order + i) ≫ g = p b.point (b.order + i) :=
    Under.w ((levelThickening t hQ hp hext i).map f)
  have hc := congrArg (fun h => sheetAlgHom h (coord k (sheetAlg t))) hw
  simp only [sheetAlgHom, (sheetsIncl J).map_comp, LinePoint.comp_toAlgHom,
    AlgHom.comp_apply, hp] at hc
  have ha := thickenedMap_algebraMap hQ i t hp hext f (coord k (sheetAlg a.point))
  rw [LinePoint.coord_thickening, Thickening.coord_eq] at hc
  have hc' := (map_add (sheetAlgHom g) _ _).symm.trans hc
  rw [ha, LinePoint.coord_thickening, Thickening.coord_eq] at hc'
  simp only [shift, map_sub]
  exact eq_sub_of_add_eq' hc' |>.trans (by abel)

/-- The thickened maps of rings of identities. -/
theorem thickenedMap_id (a : SeriesLevel J) (r : sheetTensor T (thickened hQ i a)) :
    sheetTensorMap T (thickenedMap hQ i t hp hext (𝟙 a)) r = r :=
  (congrArg (fun g => sheetTensorMap T g r)
    (congrArg CommaMorphism.right ((levelThickening t hQ hp hext i).map_id a))).trans
      (sheetTensorMap_id _ r)

/-- The thickened maps of rings of composites. -/
theorem thickenedMap_comp {a b c : SeriesLevel J} (f : a ⟶ b) (g : b ⟶ c)
    (r : sheetTensor T (thickened hQ i a)) :
    sheetTensorMap T (thickenedMap hQ i t hp hext (f ≫ g)) r =
      sheetTensorMap T (thickenedMap hQ i t hp hext g)
        (sheetTensorMap T (thickenedMap hQ i t hp hext f) r) :=
  (congrArg (fun g' => sheetTensorMap T g' r)
    (congrArg CommaMorphism.right ((levelThickening t hQ hp hext i).map_comp f g))).trans
      (sheetTensorMap_comp _ _ r)

/-- The map of thickened modules of a map of levels. -/
def thickenedModuleMap {a b : SeriesLevel J} (f : a ⟶ b) :
    ThickenedModule hQ T N i a →+ ThickenedModule hQ T N i b :=
  (ThickenedModule.of hQ T N i b).toAddMonoidHom.comp
    ((sheetModuleMap T N (thickenedMap hQ i t hp hext f)).comp
      (ThickenedModule.of hQ T N i a).symm.toAddMonoidHom)

/-- The map of thickened modules is semilinear. -/
theorem thickenedModuleMap_smul {a b : SeriesLevel J} (f : a ⟶ b)
    (r : sheetTensor T a.point) (x : ThickenedModule hQ T N i a) :
    thickenedModuleMap hQ T N i t hp hext f (r • x) =
      sheetTensorMap T f.hom r • thickenedModuleMap hQ T N i t hp hext f x :=
  (ExtendedModule.map_smul _ _ (toThickened hQ T i a r)
    ((ThickenedModule.of hQ T N i a).symm x)).trans
      (congrArg (fun c => c • sheetModuleMap T N (thickenedMap hQ i t hp hext f)
        ((ThickenedModule.of hQ T N i a).symm x)) (toThickened_thickenedMap hQ T i t hp hext f r))

/-- The maps of thickened modules of identities. -/
theorem thickenedModuleMap_id (a : SeriesLevel J) (x : ThickenedModule hQ T N i a) :
    thickenedModuleMap hQ T N i t hp hext (𝟙 a) x = x :=
  ExtendedModule.map_id (thickenedMap_id hQ T i t hp hext a) (map_id_comp_rightHom _)
    ((ThickenedModule.of hQ T N i a).symm x)

/-- The maps of thickened modules of composites. -/
theorem thickenedModuleMap_comp {a b c : SeriesLevel J} (f : a ⟶ b) (g : b ⟶ c)
    (x : ThickenedModule hQ T N i a) :
    thickenedModuleMap hQ T N i t hp hext (f ≫ g) x =
      thickenedModuleMap hQ T N i t hp hext g (thickenedModuleMap hQ T N i t hp hext f x) :=
  ExtendedModule.map_comp _ _ _ (thickenedMap_comp hQ T i t hp hext f g) (map_id_comp_rightHom _)
    (map_id_comp_rightHom _) (map_id_comp_rightHom _) ((ThickenedModule.of hQ T N i a).symm x)

/-- **The family of the squares of the thickened sequences.** -/
def thickenedCones (n : ℤ) : SeriesLevel J ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k) where
  obj a := coneFunctor ((thickenedSequence hQ T N i a).cone n)
  map {a b} f := SplitSemilinearSequence.coneNatOfMaps _ _ (sheetTensorMap T f.hom)
    (sheetTensorMap T (thickenedMap hQ i t hp hext f)) (toThickened_thickenedMap hQ T i t hp hext f)
    (thickenedModuleMap hQ T N i t hp hext f) (thickenedModuleMap_smul hQ T N i t hp hext f)
    (sheetModuleMap T N (thickenedMap hQ i t hp hext f)) (ExtendedModule.map_smul _ _)
    0 (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) n
  map_id a := by
    refine NatTrans.ext (funext fun l => ?_)
    match l with
    | WithInitial.star =>
      exact shiftNat_eq_id (sheetTensorMap T (SeriesLevel.Hom.hom (𝟙 a)))
        (thickenedModuleMap hQ T N i t hp hext (𝟙 a)) (thickenedModuleMap_smul hQ T N i t hp hext _)
        (sheetTensorMap_id a.point) (thickenedModuleMap_id hQ T N i t hp hext a) _
    | WithInitial.of WalkingCospan.left =>
      exact shiftNat_eq_id _ _ _ (thickenedMap_id hQ T i t hp hext a)
        (fun x => ExtendedModule.map_id (thickenedMap_id hQ T i t hp hext a) _ x) _
    | WithInitial.of WalkingCospan.one =>
      exact shiftNat_eq_id _ _ _ (thickenedMap_id hQ T i t hp hext a) (fun _ => rfl) _
    | WithInitial.of WalkingCospan.right => exact hom_ext_apply (sheetTensorMap_id a.point)
  map_comp {a b c} f g := by
    refine NatTrans.ext (funext fun l => ?_)
    match l with
    | WithInitial.star =>
      exact shiftNat_eq_comp (thickenedModuleMap_smul hQ T N i t hp hext f)
        (thickenedModuleMap_smul hQ T N i t hp hext g)
        (thickenedModuleMap_smul hQ T N i t hp hext (f ≫ g)) (sheetTensorMap_comp f.hom g.hom)
        (thickenedModuleMap_comp hQ T N i t hp hext f g) _
    | WithInitial.of WalkingCospan.left =>
      exact shiftNat_eq_comp _ _ _ (thickenedMap_comp hQ T i t hp hext f g)
        (fun x => ExtendedModule.map_comp _ _ _ (thickenedMap_comp hQ T i t hp hext f g) _ _ _ x) _
    | WithInitial.of WalkingCospan.one =>
      exact shiftNat_eq_comp _ _ _ (thickenedMap_comp hQ T i t hp hext f g) (fun _ => rfl) _
    | WithInitial.of WalkingCospan.right => exact hom_ext_apply (sheetTensorMap_comp f.hom g.hom)

/-- The squares of the thickened sequences are connective. -/
theorem thickenedCones_connective {n : ℤ} (hn : 0 ≤ n) (a : SeriesLevel J)
    (l : WithInitial WalkingCospan) :
    ∀ q < 0, (((thickenedCones hQ T N i t hp hext n).obj a).obj l).obj.deg q = ⊥ := by
  match l with
  | WithInitial.star => exact squareZeroShift_connective k _ _ hn
  | WithInitial.of WalkingCospan.left => exact squareZeroShift_connective k _ _ hn
  | WithInitial.of WalkingCospan.one => exact squareZeroShift_connective k _ _ hn
  | WithInitial.of WalkingCospan.right =>
    exact fun q hq => (Submodule.eq_bot_iff _).2 fun _ hx => eq_zero_of_mem_degreeZeroDeg hq.ne hx

end Thickenings

section Derivative

variable {k : Type u} [Field k] [CharZero k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module T N]

/-- The derivative `z[m+2] → z[m+1]`, over the ground field. -/
abbrev levelDerivative (a : SeriesLevel J) :
    sheetAlg (thickened hQ 2 a) →ₗ[k] sheetAlg (thickened hQ 1 a) :=
  (Thickening.derivative k (sheetAlg a.point) (a.order + 1)).restrictScalars k

/-- The constant term `z[m+2] → z`, over the ground field. -/
abbrev levelConstant (a : SeriesLevel J) : sheetAlg (thickened hQ 2 a) →ₗ[k] sheetAlg a.point :=
  (Thickening.coeff k (sheetAlg a.point) (a.order + 2) 0).restrictScalars k

/-- The antiderivative `z[m+1] → z[m+2]`, over the ground field. -/
abbrev levelAntiderivative (a : SeriesLevel J) :
    sheetAlg (thickened hQ 1 a) →ₗ[k] sheetAlg (thickened hQ 2 a) :=
  (Thickening.antiderivative k (sheetAlg a.point) (a.order + 1)).restrictScalars k

/-- **The sequence `zN → z[m+2]N → z[m+1]N` of the derivative, over `zT`.** -/
def derivativeSequence (a : SeriesLevel J) :
    SplitSemilinearSequence (AlgHom.id k (sheetTensor T a.point)) (SheetModule T N a.point)
      (ThickenedModule hQ T N 2 a) (ThickenedModule hQ T N 1 a) where
  incl := (ThickenedModule.of hQ T N 2 a).toAddMonoidHom.comp
    (sheetModuleMap T N (toThickPoint hQ a.point (a.order + 2)))
  incl_smul r x := ExtendedModule.map_smul _ (map_id_comp_rightHom _) r x
  proj := (ThickenedModule.of hQ T N 1 a).toAddMonoidHom.comp
    ((TensorModule.map (levelDerivative hQ a)).comp
      (ThickenedModule.of hQ T N 2 a).symm.toAddMonoidHom)
  proj_smul r x := TensorModule.map_smul (sheetAlgHom (toThickPoint hQ a.point (a.order + 2)))
    (sheetAlgHom (toThickPoint hQ a.point (a.order + 1))) (levelDerivative hQ a)
    (fun c (y : Thickening k (sheetAlg a.point) (a.order + 1 + 1)) => by
      show Thickening.derivative k (sheetAlg a.point) (a.order + 1) (algebraMap _ _ c * y) =
        algebraMap _ _ c * Thickening.derivative k (sheetAlg a.point) (a.order + 1) y
      rw [← Algebra.smul_def, map_smul, Algebra.smul_def])
    r ((ThickenedModule.of hQ T N 2 a).symm x)
  retraction := (TensorModule.map (levelConstant hQ a)).comp
    (ThickenedModule.of hQ T N 2 a).symm.toAddMonoidHom
  retraction_smul r x := (TensorModule.map_smul
    (sheetAlgHom (toThickPoint hQ a.point (a.order + 2))) (AlgHom.id k (sheetAlg a.point))
    (levelConstant hQ a)
    (fun c (y : Thickening k (sheetAlg a.point) (a.order + 2)) => by
      show Thickening.coeff k (sheetAlg a.point) (a.order + 2) 0 (algebraMap _ _ c * y) =
        c * Thickening.coeff k (sheetAlg a.point) (a.order + 2) 0 y
      rw [← Algebra.smul_def, map_smul, smul_eq_mul])
    r ((ThickenedModule.of hQ T N 2 a).symm x)).trans (by
      rw [Algebra.TensorProduct.map_id]
      rfl)
  lift := (ThickenedModule.of hQ T N 2 a).toAddMonoidHom.comp
    ((TensorModule.map (levelAntiderivative hQ a)).comp
      (ThickenedModule.of hQ T N 1 a).symm.toAddMonoidHom)
  lift_smul r x := TensorModule.map_smul (sheetAlgHom (toThickPoint hQ a.point (a.order + 1)))
    (sheetAlgHom (toThickPoint hQ a.point (a.order + 2))) (levelAntiderivative hQ a)
    (fun c (y : Thickening k (sheetAlg a.point) (a.order + 1)) => by
      show Thickening.antiderivative k (sheetAlg a.point) (a.order + 1) (algebraMap _ _ c * y) =
        algebraMap _ _ c * Thickening.antiderivative k (sheetAlg a.point) (a.order + 1) y
      rw [← Algebra.smul_def, map_smul, Algebra.smul_def])
    r ((ThickenedModule.of hQ T N 1 a).symm x)
  retraction_incl x := by
    show TensorModule.map (levelConstant hQ a) (sheetModuleMap T N _ x) = x
    induction x using TensorModule.induction_on with
    | h₀ => simp only [map_zero]
    | ha x y hx hy => simp only [map_add, hx, hy]
    | ht c y =>
      rw [sheetModuleMap_gen, TensorModule.map_gen]
      congr 2
      show Thickening.coeff k (sheetAlg a.point) (a.order + 2) 0 (algebraMap _ _ c) = c
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← pow_zero (Thickening.eps k _ (a.order + 2)),
        Thickening.coeff_eps_pow (Nat.succ_pos _), if_pos rfl, smul_eq_mul, mul_one]
  proj_lift x := by
    show TensorModule.map (levelDerivative hQ a) (TensorModule.map (levelAntiderivative hQ a)
      ((ThickenedModule.of hQ T N 1 a).symm x)) = (ThickenedModule.of hQ T N 1 a).symm x
    generalize (ThickenedModule.of hQ T N 1 a).symm x = y
    induction y using TensorModule.induction_on with
    | h₀ => simp only [map_zero]
    | ha x y hx hy => simp only [map_add, hx, hy]
    | ht c y =>
      rw [TensorModule.map_gen, TensorModule.map_gen]
      congr 2
      exact Thickening.derivative_antiderivative (k := k) c
  incl_retraction_add_lift_proj x := by
    show sheetModuleMap T N (toThickPoint hQ a.point (a.order + 2))
        (TensorModule.map (levelConstant hQ a) ((ThickenedModule.of hQ T N 2 a).symm x)) +
      TensorModule.map (levelAntiderivative hQ a) (TensorModule.map (levelDerivative hQ a)
        ((ThickenedModule.of hQ T N 2 a).symm x)) = (ThickenedModule.of hQ T N 2 a).symm x
    generalize (ThickenedModule.of hQ T N 2 a).symm x = y
    induction y using TensorModule.induction_on with
    | h₀ => simp only [map_zero, add_zero]
    | ha x y hx hy => rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy]
    | ht c y =>
      rw [TensorModule.map_gen, TensorModule.map_gen, TensorModule.map_gen, sheetModuleMap_gen,
        ← AddMonoidHom.add_apply, ← map_add]
      congr 2
      exact Thickening.algebraMap_coeff_add_antiderivative (k := k) c

variable (t : SheetsOf J) {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)

/-- The derivative commutes with the maps of levels. -/
theorem derivativeSequence_proj_natural {a b : SeriesLevel J} (f : a ⟶ b)
    (x : ThickenedModule hQ T N 2 a) :
    thickenedModuleMap hQ T N 1 t hp hext f ((derivativeSequence hQ T N a).proj x) =
      (derivativeSequence hQ T N b).proj (thickenedModuleMap hQ T N 2 t hp hext f x) := by
  show sheetModuleMap T N (thickenedMap hQ 1 t hp hext f) (TensorModule.map (levelDerivative hQ a)
      ((ThickenedModule.of hQ T N 2 a).symm x)) =
    TensorModule.map (levelDerivative hQ b) (sheetModuleMap T N (thickenedMap hQ 2 t hp hext f)
      ((ThickenedModule.of hQ T N 2 a).symm x))
  generalize (ThickenedModule.of hQ T N 2 a).symm x = y
  induction y using TensorModule.induction_on with
  | h₀ => simp only [map_zero]
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht c y =>
    rw [TensorModule.map_gen, sheetModuleMap_gen, sheetModuleMap_gen, TensorModule.map_gen]
    congr 2
    exact (Thickening.derivative_map (k := k) (sheetAlgHom f.hom).toRingHom
      (shift ((sheetsIncl J).map f.hom))
      (sheetAlgHom (thickenedMap hQ 2 t hp hext f)).toRingHom
      (sheetAlgHom (thickenedMap hQ 1 t hp hext f)).toRingHom
      (thickenedMap_algebraMap hQ 2 t hp hext f) (thickenedMap_algebraMap hQ 1 t hp hext f)
      (thickenedMap_eps hQ 2 t hp hext f) (thickenedMap_eps hQ 1 t hp hext f) c).symm

/-- The constants commute with the maps of levels. -/
theorem derivativeSequence_incl_natural {a b : SeriesLevel J} (f : a ⟶ b)
    (x : SheetModule T N a.point) :
    thickenedModuleMap hQ T N 2 t hp hext f ((derivativeSequence hQ T N a).incl x) =
      (derivativeSequence hQ T N b).incl (sheetModuleMap T N f.hom x) := by
  show sheetModuleMap T N (thickenedMap hQ 2 t hp hext f) (sheetModuleMap T N _ x) =
    sheetModuleMap T N _ (sheetModuleMap T N f.hom x)
  induction x using TensorModule.induction_on with
  | h₀ => simp only [map_zero]
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht c y =>
    rw [sheetModuleMap_gen, sheetModuleMap_gen, sheetModuleMap_gen, sheetModuleMap_gen]
    congr 2
    exact thickenedMap_algebraMap hQ 2 t hp hext f c

/-- **The family of the squares of the derivative.** -/
def derivativeCones (n : ℤ) :
    SeriesLevel J ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k) where
  obj a := coneFunctor ((derivativeSequence hQ T N a).cone n)
  map {a b} f := SplitSemilinearSequence.coneNatOfMaps _ _ (sheetTensorMap T f.hom)
    (sheetTensorMap T f.hom) (fun _ => rfl)
    (sheetModuleMap T N f.hom) (ExtendedModule.map_smul _ _)
    (thickenedModuleMap hQ T N 2 t hp hext f) (thickenedModuleMap_smul hQ T N 2 t hp hext f)
    (thickenedModuleMap hQ T N 1 t hp hext f) (thickenedModuleMap_smul hQ T N 1 t hp hext f)
    (derivativeSequence_incl_natural hQ T N t hp hext f)
    (derivativeSequence_proj_natural hQ T N t hp hext f) n
  map_id a := by
    refine NatTrans.ext (funext fun l => ?_)
    match l with
    | WithInitial.star =>
      exact shiftNat_eq_id _ _ _ (sheetTensorMap_id a.point)
        (fun x => ExtendedModule.map_id (sheetTensorMap_id a.point) _ x) _
    | WithInitial.of WalkingCospan.left =>
      exact shiftNat_eq_id (sheetTensorMap T (SeriesLevel.Hom.hom (𝟙 a)))
        (thickenedModuleMap hQ T N 2 t hp hext (𝟙 a)) (thickenedModuleMap_smul hQ T N 2 t hp hext _)
        (sheetTensorMap_id a.point) (thickenedModuleMap_id hQ T N 2 t hp hext a) _
    | WithInitial.of WalkingCospan.one =>
      exact shiftNat_eq_id (sheetTensorMap T (SeriesLevel.Hom.hom (𝟙 a)))
        (thickenedModuleMap hQ T N 1 t hp hext (𝟙 a)) (thickenedModuleMap_smul hQ T N 1 t hp hext _)
        (sheetTensorMap_id a.point) (thickenedModuleMap_id hQ T N 1 t hp hext a) _
    | WithInitial.of WalkingCospan.right => exact hom_ext_apply (sheetTensorMap_id a.point)
  map_comp {a b c} f g := by
    refine NatTrans.ext (funext fun l => ?_)
    match l with
    | WithInitial.star =>
      exact shiftNat_eq_comp _ _ _ (sheetTensorMap_comp f.hom g.hom)
        (fun x => ExtendedModule.map_comp _ _ _ (sheetTensorMap_comp f.hom g.hom) _ _ _ x) _
    | WithInitial.of WalkingCospan.left =>
      exact shiftNat_eq_comp (thickenedModuleMap_smul hQ T N 2 t hp hext f)
        (thickenedModuleMap_smul hQ T N 2 t hp hext g)
        (thickenedModuleMap_smul hQ T N 2 t hp hext (f ≫ g)) (sheetTensorMap_comp f.hom g.hom)
        (thickenedModuleMap_comp hQ T N 2 t hp hext f g) _
    | WithInitial.of WalkingCospan.one =>
      exact shiftNat_eq_comp (thickenedModuleMap_smul hQ T N 1 t hp hext f)
        (thickenedModuleMap_smul hQ T N 1 t hp hext g)
        (thickenedModuleMap_smul hQ T N 1 t hp hext (f ≫ g)) (sheetTensorMap_comp f.hom g.hom)
        (thickenedModuleMap_comp hQ T N 1 t hp hext f g) _
    | WithInitial.of WalkingCospan.right => exact hom_ext_apply (sheetTensorMap_comp f.hom g.hom)

/-- The squares of the derivative are connective. -/
theorem derivativeCones_connective {n : ℤ} (hn : 0 ≤ n) (a : SeriesLevel J)
    (l : WithInitial WalkingCospan) :
    ∀ q < 0, (((derivativeCones hQ T N t hp hext n).obj a).obj l).obj.deg q = ⊥ := by
  match l with
  | WithInitial.star => exact squareZeroShift_connective k _ _ hn
  | WithInitial.of WalkingCospan.left => exact squareZeroShift_connective k _ _ hn
  | WithInitial.of WalkingCospan.one => exact squareZeroShift_connective k _ _ hn
  | WithInitial.of WalkingCospan.right =>
    exact fun q hq => (Submodule.eq_bot_iff _).2 fun _ hx => eq_zero_of_mem_degreeZeroDeg hq.ne hx

end Derivative

end LanglandsSpectral

end
