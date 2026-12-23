import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.BundleLines

/-!
# Families of lines on two charts

Let `F` be a functor of two variables whose values at `a` are lines on the two charts of a curve and
on their overlap.  When these lines are the sections of line bundles, and the maps of line bundles
are those of `F`, every map of the lines at two objects that commutes with restriction comes from a
morphism of the objects.

## Main results

* `LanglandsStatement.exists_map_of_bundleLines`
-/

universe u

open CategoryTheory ClassicalLanglands.Picard

noncomputable section

namespace LanglandsStatement

/-- A functor on two charts and their overlap is the diagram of its values. -/
theorem CoverVertex.eq_diagram {D : Type*} [Category* D] (F : CoverVertex.{u} ⥤ D) :
    F = CoverVertex.diagram (F.map CoverVertex.fromFirst) (F.map CoverVertex.fromSecond) :=
  CategoryTheory.Functor.ext (fun v => by cases v <;> rfl) fun v w f => by
    change CoverArrow v w at f
    cases f <;> first
      | exact (F.map_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
      | exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A square of lines commutes when it does on algebras and on elements. -/
theorem LinePoint.comp_eq_comp {k : Type u} [CommRing k] {M N P Q : LinePoint k} {f : M ⟶ N}
    {g : N ⟶ Q} {f' : M ⟶ P} {g' : P ⟶ Q} {a : M.module → N.module} {b : M.module → P.module}
    {c : N.module → Q.module}
    (hb : (LinePoint.forget k).map f ≫ (LinePoint.forget k).map g =
      (LinePoint.forget k).map f' ≫ (LinePoint.forget k).map g')
    (hf : ∀ x, LinePoint.Hom.map f x = a x) (hf' : ∀ x, LinePoint.Hom.map f' x = b x)
    (hg : ∀ y, LinePoint.Hom.map g y = c y) (h : ∀ x, LinePoint.Hom.map g' (b x) = c (a x)) :
    f ≫ g = f' ≫ g' :=
  LinePoint.Hom.ext_apply hb fun x => (congrArg (LinePoint.Hom.map g) (hf x)).trans
    ((hg _).trans ((h x).symm.trans (congrArg (LinePoint.Hom.map g') (hf' x).symm)))

/-- Composites of isomorphisms that are identities on algebras. -/
theorem LinePoint.forget_map_trans {k : Type u} [CommRing k]
    {F G H S : CoverVertex.{u} ⥤ LinePoint k} (a : F ≅ G) (b : G ≅ H) (c : H ≅ S)
    (v : CoverVertex.{u}) {h₁ h₂ h₃}
    (ha : (LinePoint.forget k).map (a.hom.app v) = eqToHom h₁)
    (hb : (LinePoint.forget k).map (b.hom.app v) = eqToHom h₂)
    (hc : (LinePoint.forget k).map (c.hom.app v) = eqToHom h₃) :
    (LinePoint.forget k).map ((a ≪≫ b ≪≫ c).hom.app v) = eqToHom (h₁.trans (h₂.trans h₃)) := by
  change (LinePoint.forget k).map (a.hom.app v ≫ b.hom.app v ≫ c.hom.app v) = _
  rw [Functor.map_comp, Functor.map_comp, ha, hb, hc, eqToHom_trans, eqToHom_trans]

open TwoChartLines

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R R' : CommAlgCat.{u} k}
  {A : Type (u + 1)} [Category.{u} A] {F : A × CoverVertex.{u} ⥤ LinePoint k} {a b : A}

/-- The lines of a family at an object are the sections of a line bundle. -/
def bundleLinesIsoCurry {L : C.Bundle R} (i₀ : first L ≅ F.obj (a, .first))
    (i₁ : second L ≅ F.obj (a, .second)) (i : overlap L ≅ F.obj (a, .overlap))
    (w₀ : fromFirst L ≫ i.hom = i₀.hom ≫
      F.map ((𝟙 a, CoverVertex.fromFirst) : (a, CoverVertex.first) ⟶ (a, CoverVertex.overlap)))
    (w₁ : fromSecond L ≫ i.hom = i₁.hom ≫
      F.map ((𝟙 a, CoverVertex.fromSecond) : (a, CoverVertex.second) ⟶ (a, CoverVertex.overlap))) :
    bundleLines L ≅ (Functor.curry.obj F).obj a :=
  CoverVertex.isoOfSquares i₀ i₁ i w₀ w₁

/-- A map of line bundles is a map of the family when it is one on each chart. -/
theorem bundleLinesMap_comp_isoCurry {L : C.Bundle R} {L' : C.Bundle R'} {σ : R ⟶ R'}
    (G : TwoChartCurve.Bundle.SemilinearMap σ.hom L L') (φ : a ⟶ b)
    {i₀ : first L ≅ F.obj (a, .first)} {i₁ : second L ≅ F.obj (a, .second)}
    {i : overlap L ≅ F.obj (a, .overlap)} {j₀ : first L' ≅ F.obj (b, .first)}
    {j₁ : second L' ≅ F.obj (b, .second)} {j : overlap L' ≅ F.obj (b, .overlap)} {w₀ w₁ v₀ v₁}
    (s₀ : firstMap G ≫ j₀.hom = i₀.hom ≫
      F.map ((φ, 𝟙 CoverVertex.first) : (a, CoverVertex.first) ⟶ (b, CoverVertex.first)))
    (s₁ : secondMap G ≫ j₁.hom = i₁.hom ≫
      F.map ((φ, 𝟙 CoverVertex.second) : (a, CoverVertex.second) ⟶ (b, CoverVertex.second)))
    (s : overlapMap G ≫ j.hom = i.hom ≫
      F.map ((φ, 𝟙 CoverVertex.overlap) : (a, CoverVertex.overlap) ⟶ (b, CoverVertex.overlap))) :
    bundleLinesMap G ≫ (bundleLinesIsoCurry j₀ j₁ j v₀ v₁).hom =
      (bundleLinesIsoCurry i₀ i₁ i w₀ w₁).hom ≫ (Functor.curry.obj F).map φ := by
  ext v
  cases v
  exacts [s₀, s₁, s]

/-- **Maps of the lines of a family over a map of algebras are those of the family**, when the maps
of line bundles are. -/
theorem exists_map_of_bundleLines {L : C.Bundle R} {L' : C.Bundle R'} {σ : R ⟶ R'}
    {P : (a ⟶ b) → Prop} (κ : bundleLines L ≅ (Functor.curry.obj F).obj a)
    (κ' : bundleLines L' ≅ (Functor.curry.obj F).obj b)
    (hF : ∀ G : TwoChartCurve.Bundle.SemilinearMap σ.hom L L', ∃ φ, P φ ∧
      bundleLinesMap G ≫ κ'.hom = κ.hom ≫ (Functor.curry.obj F).map φ)
    (θ : ∀ v, F.obj (a, v) ⟶ F.obj (b, v))
    (hθ : ∀ {v w : CoverVertex.{u}} (f : v ⟶ w), F.map ((𝟙 a, f) : (a, v) ⟶ (a, w)) ≫ θ w =
      θ v ≫ F.map ((𝟙 b, f) : (b, v) ⟶ (b, w)))
    (h₀ : (LinePoint.forget k).map (κ.hom.app .first ≫ θ .first ≫ κ'.inv.app .first) =
      CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A₀))
    (h₁ : (LinePoint.forget k).map (κ.hom.app .second ≫ θ .second ≫ κ'.inv.app .second) =
      CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A₁))
    (h : (LinePoint.forget k).map (κ.hom.app .overlap ≫ θ .overlap ≫ κ'.inv.app .overlap) =
      CommAlgCat.ofHom (TwoChartCurve.paramMap σ.hom C.A)) :
    ∃ φ, P φ ∧ ∀ v, F.map ((φ, 𝟙 v) : (a, v) ⟶ (b, v)) = θ v := by
  let T : (Functor.curry.obj F).obj a ⟶ (Functor.curry.obj F).obj b :=
    { app := θ
      naturality := fun _ _ f => hθ f }
  obtain ⟨G, hG⟩ := exists_bundleLinesMap_eq (κ.hom ≫ T ≫ κ'.inv) h₀ h₁ h
  obtain ⟨φ, hφ, e⟩ := hF G
  refine ⟨φ, hφ, fun v => ?_⟩
  rw [hG, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.cancel_iso_hom_left]
    at e
  exact (NatTrans.congr_app e v).symm

end LanglandsStatement

end
