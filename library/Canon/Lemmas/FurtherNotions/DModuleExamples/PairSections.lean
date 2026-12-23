import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPair
import Canon.Lemmas.FurtherNotions.DModuleExamples.PairStalk

/-!
# The stalks of pairs of modules

The tensor product over the base field of two D-modules has at a point the tensor product of the two
stalks as its stalk.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm ringGerm)

open SatakePackage.LanglandsSatake

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkFunctionModule stalkConstants

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (x : X.left)
  (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

/-- The stalk of a D-module as a vector space. -/
@[implicit_reducible]
def stalkScalarModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Module k ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  Module.compHom _ (algebraMap k (X.left.presheaf.stalk x))

attribute [local instance] stalkScalarModule

instance (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsScalarTower k (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {x} in
/-- The germs of sections, linearly over the constants. -/
def moduleGermLinear (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U : X.left.Opens}
    (hx : x ∈ U) :
    (linearSections X U).obj M →ₗ[k] ↑(TopCat.Presheaf.stalk M.val.presheaf x) where
  toFun m := moduleGerm M.val U x hx (show M.val.obj (op U) from m)
  map_add' := map_add (moduleGerm M.val U x hx)
  map_smul' c m := by
    refine Eq.trans ?_ ((germ_smul_moduleGerm M hx (algebraMap k Γ(X.left, U) c) m).symm.trans
      (congrArg (fun r : X.left.presheaf.stalk x =>
        r • (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from moduleGerm M.val U x hx m))
          (germ_algebraMap hx c)))
    exact congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op U) =>
      moduleGerm M.val U x hx (P • (show M.val.obj (op U) from m))) (mulOn_algebraMap U c).symm

variable {x} in
theorem externalPairGerm_restrict {U V : X.left.Opens} (h : V ≤ U) (hx : x ∈ V)
    (z : sectionsPair K L U) :
    externalPairGerm K L hx (restrictSectionsPair K L h z) = externalPairGerm K L (h hx) z :=
  (congrArg (moduleGerm _ V x hx) (externalPairSection_restrict K L h z)).trans
    (DerivedTensor.moduleGerm_res h hx _)

/-- Two germs have representatives on one open. -/
theorem exists_moduleGerm_pair (M N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) (b : ↑(TopCat.Presheaf.stalk N.val.presheaf x)) :
    ∃ (U : X.left.Opens) (hx : x ∈ U) (m : (linearSections X U).obj M)
      (n : (linearSections X U).obj N),
      moduleGermLinear M hx m = a ∧ moduleGermLinear N hx n = b := by
  obtain ⟨U, hx, m, n, -, hm, hn, -⟩ := exists_two_germs M N a b 0
  exact ⟨U, hx, m, n, hm, hn⟩

variable {x} in
/-- Restriction does not change germs. -/
theorem moduleGermLinear_restrict (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U V : X.left.Opens} (h : V ≤ U) (hx : x ∈ V) (m : (linearSections X U).obj M) :
    moduleGermLinear M hx ((linearRestrict h).app M m) = moduleGermLinear M (h hx) m :=
  DerivedTensor.moduleGerm_res (M := M.val) h hx _

variable {x} in
theorem map_moduleGermLinear_restrict {U V : X.left.Opens} (h : V ≤ U) (hx : x ∈ V)
    (z : sectionsPair K L U) :
    TensorProduct.map (moduleGermLinear (K.X 0) hx) (moduleGermLinear (L.X 0) hx)
        (restrictSectionsPair K L h z) =
      TensorProduct.map (moduleGermLinear (K.X 0) (h hx)) (moduleGermLinear (L.X 0) (h hx)) z := by
  refine (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) z).symm.trans ?_
  refine congrArg₂ (fun f g => TensorProduct.map f g z) ?_ ?_
  · exact LinearMap.ext (moduleGermLinear_restrict (K.X 0) h hx)
  · exact LinearMap.ext (moduleGermLinear_restrict (L.X 0) h hx)

variable {x} in
/-- Sections with the same germ agree near the point. -/
theorem exists_linearRestrict_eq (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U V : X.left.Opens} {hU : x ∈ U} {hV : x ∈ V} {m : (linearSections X U).obj M}
    {m' : (linearSections X V).obj M} (h : moduleGermLinear M hU m = moduleGermLinear M hV m') :
    ∃ (W : X.left.Opens) (i : W ≤ U) (j : W ≤ V), x ∈ W ∧ ∀ {W' : X.left.Opens} (h : W' ≤ W),
      (linearRestrict (h.trans i)).app M m = (linearRestrict (h.trans j)).app M m' := by
  obtain ⟨W, hxW, i, j, hij⟩ := TopCat.Presheaf.germ_eq M.val.presheaf x hU hV m m' h
  exact ⟨W, i.le, j.le, hxW, fun {W'} h => (M.val.map_comp_apply i.op (homOfLE h).op m).trans
    ((congrArg (M.val.map (homOfLE h).op) hij).trans
      (M.val.map_comp_apply j.op (homOfLE h).op m').symm)⟩

variable {x} in
/-- The germ of a tensor depends on the germs of the factors only. -/
theorem externalPairGerm_tmul_congr {U V : X.left.Opens} (hU : x ∈ U) (hV : x ∈ V)
    {m : (linearSections X U).obj (K.X 0)} {m' : (linearSections X V).obj (K.X 0)}
    {n : (linearSections X U).obj (L.X 0)} {n' : (linearSections X V).obj (L.X 0)}
    (hm : moduleGermLinear (K.X 0) hU m = moduleGermLinear (K.X 0) hV m')
    (hn : moduleGermLinear (L.X 0) hU n = moduleGermLinear (L.X 0) hV n') :
    externalPairGerm K L hU (m ⊗ₜ n) = externalPairGerm K L hV (m' ⊗ₜ n') := by
  obtain ⟨W₁, i₁, j₁, hx₁, h₁⟩ := exists_linearRestrict_eq (K.X 0) hm
  obtain ⟨W₂, i₂, j₂, hx₂, h₂⟩ := exists_linearRestrict_eq (L.X 0) hn
  have hx : x ∈ W₁ ⊓ W₂ := ⟨hx₁, hx₂⟩
  refine (externalPairGerm_restrict K L (inf_le_left.trans i₁) hx (m ⊗ₜ n)).symm.trans
    (Eq.trans (congrArg (externalPairGerm K L hx) ?_)
      (externalPairGerm_restrict K L (inf_le_left.trans j₁) hx (m' ⊗ₜ n')))
  exact congrArg₂ (· ⊗ₜ[k] ·) (h₁ inf_le_left) (h₂ inf_le_right)

theorem directed_range_moduleGermLinear (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Directed (· ≤ ·) fun U : {U : X.left.Opens // x ∈ U} =>
      (LinearMap.range (moduleGermLinear M U.2), LinearMap.range (moduleGermLinear N U.2)) := by
  have key : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U V : X.left.Opens}
      (h : V ≤ U) (hx : x ∈ V), LinearMap.range (moduleGermLinear M (h hx)) ≤
        LinearMap.range (moduleGermLinear M hx) := fun M U V h hx => by
    rintro _ ⟨m, rfl⟩
    exact ⟨(linearRestrict h).app M m, moduleGermLinear_restrict M h hx m⟩
  exact fun U V => ⟨⟨U.1 ⊓ V.1, U.2, V.2⟩, ⟨key M inf_le_left _, key N inf_le_left _⟩,
    ⟨key M inf_le_right _, key N inf_le_right _⟩⟩

/-- Germs have sections. -/
theorem exists_moduleGermLinear_eq (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) :
    ∃ (U : {U : X.left.Opens // x ∈ U}) (m : (linearSections X U.1).obj M),
      moduleGermLinear M U.2 m = a := by
  obtain ⟨U, hx, m, hm⟩ := DerivedTensor.exists_moduleGerm_eq (M := M.val) a
  exact ⟨⟨U, hx⟩, m, hm⟩

variable (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p))

include hK in
/-- **The stalk of the tensor product over `k` is the tensor product of the stalks.** -/
theorem exists_pairStalk_equiv :
    ∃ e : ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) ⊗[k]
        ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) ≃+ stalkObj (pairs K L).val x,
      ∀ (U : X.left.Opens) (hx : x ∈ U) (z : sectionsPair K L U),
        e (TensorProduct.map (moduleGermLinear (K.X 0) hx) (moduleGermLinear (L.X 0) hx) z) =
          externalPairGerm K L hx z := by
  obtain ⟨θ, hθ⟩ := SatakePackage.ClassicalLanglands.SectionModel.exists_stalkHom
    (α := toBiOperatorSheaf X) (σ := pairModel K L) rfl (externalPairSection_heq K L)
    (isPresheaf_pairModel K L hK) (x := x)
    (g := fun {U} hx => (TensorProduct.map (moduleGermLinear (K.X 0) hx)
      (moduleGermLinear (L.X 0) hx)).toAddMonoidHom) (map_moduleGermLinear_restrict K L)
  obtain ⟨e, he⟩ := exists_addEquiv_of_germs (k := k) (ι := {U : X.left.Opens // x ∈ U})
    (F := fun U => (linearSections X U.1).obj (K.X 0))
    (G := fun U => (linearSections X U.1).obj (L.X 0))
    (f := fun U => moduleGermLinear (K.X 0) U.2) (g := fun U => moduleGermLinear (L.X 0) U.2)
    (h := fun U => externalPairGerm K L U.2) (directed_range_moduleGermLinear x (K.X 0) (L.X 0))
    (exists_moduleGermLinear_eq x (K.X 0)) (exists_moduleGermLinear_eq x (L.X 0))
    (fun U V m m' n n' hm hn => externalPairGerm_tmul_congr K L U.2 V.2 hm hn)
    (fun U z hz => (hθ U.1 U.2 z).symm.trans ((congrArg θ hz).trans (map_zero θ)))
    (fun y => by
      obtain ⟨V, -, hxV, z, hz⟩ := exists_externalPairGerm_eq K L hK (Opens.mem_top x) y
      exact ⟨⟨V, hxV⟩, z, hz⟩)
  exact ⟨e, fun U hx => he ⟨U, hx⟩⟩

end ClassicalLanglands
