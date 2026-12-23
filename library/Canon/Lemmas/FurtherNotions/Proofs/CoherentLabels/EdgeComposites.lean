/-
Composites in a diagram of categories over labelled simplices, read off simplices with given edges.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.DiagramMap

/-!
# Composites read off simplices

In a diagram of categories over labelled simplices with the Segal condition the long edge of a
2-simplex is the composite of its short edges. For named edges this comparison is natural in the
2-simplex, and the comparisons at the four faces of a 3-simplex are compatible with the associator.

## Main definitions and results

* `CobordismLurie.IsSegalDiagram.edgeComp`: the comparison.
* `CobordismLurie.IsSegalDiagram.edgeComp_naturality`, `edgeComp_assoc`
-/

universe v u w

open CategoryTheory CategoryTheory.Prod Simplicial Opposite

namespace CobordismLurie.IsSegalDiagram

open LabelledSimplex StatementNotions.DiagramMap

variable {O : Type w} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} (hP : IsSegalDiagram P)
  {a b c d : O}

/-- The long edge `z` of a 2-simplex is the composite of its short edges `x` and `y`. -/
noncomputable def edgeComp (T : level P (triple a b c)) {x : level P (pair a b)}
    {y : level P (pair b c)} {z : level P (pair a c)} (hx : (pr P (edge₀₁ a b c)).obj T = x)
    (hy : (pr P (edge₁₂ a b c)).obj T = y) (hz : (pr P (edge₀₂ a b c)).obj T = z) :
    (hP.compFunctor a b c).obj (x, y) ≅ z :=
  hP.foldIso (selfTriangle a b c) (eqToIso hx.symm) (eqToIso hy.symm) ≪≫ eqToIso hz

/-- The comparison is natural in the 2-simplex. -/
theorem edgeComp_naturality {T T' : level P (triple a b c)} {x x' : level P (pair a b)}
    {y y' : level P (pair b c)} {z z' : level P (pair a c)}
    (hx : (pr P (edge₀₁ a b c)).obj T = x) (hy : (pr P (edge₁₂ a b c)).obj T = y)
    (hz : (pr P (edge₀₂ a b c)).obj T = z) (hx' : (pr P (edge₀₁ a b c)).obj T' = x')
    (hy' : (pr P (edge₁₂ a b c)).obj T' = y') (hz' : (pr P (edge₀₂ a b c)).obj T' = z')
    (ω : T ⟶ T') {α : x ⟶ x'} {β : y ⟶ y'} {γ : z ⟶ z'}
    (hα : (pr P (edge₀₁ a b c)).map ω = eqToHom hx ≫ α ≫ eqToHom hx'.symm)
    (hβ : (pr P (edge₁₂ a b c)).map ω = eqToHom hy ≫ β ≫ eqToHom hy'.symm)
    (hγ : (pr P (edge₀₂ a b c)).map ω = eqToHom hz ≫ γ ≫ eqToHom hz'.symm) :
    (hP.compFunctor a b c).map (α ×ₘ β) ≫ (hP.edgeComp T' hx' hy' hz').hom =
      (hP.edgeComp T hx hy hz).hom ≫ γ := by
  subst hx hy hz hx' hy' hz'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hα hβ hγ
  subst hα hβ hγ
  simp only [edgeComp, foldIso, eqToIso_refl, Iso.trans_refl, asIso_hom, Iso.refl_hom]
  rw [hP.map_comp_fold, hP.fold_comp_map]
  simp

/-- The comparison at a 2-simplex of a larger simplex. -/
theorem edgeComp_face {t : LabelledSimplex O} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
    {ec : pair a c ⟶ t} (s : TriangleOn ea eb ec) {U : level P t} {T : level P (triple a b c)}
    (hT : (pr P s.map).obj U = T) {x : level P (pair a b)} {y : level P (pair b c)}
    {z : level P (pair a c)} (hx : (pr P (edge₀₁ a b c)).obj T = x)
    (hy : (pr P (edge₁₂ a b c)).obj T = y) (hz : (pr P (edge₀₂ a b c)).obj T = z)
    (hx' : (pr P ea).obj U = x) (hy' : (pr P eb).obj U = y) (hz' : (pr P ec).obj U = z) :
    (hP.edgeComp T hx hy hz).hom =
      hP.fold s (eqToHom hx'.symm) (eqToHom hy'.symm) ≫ eqToHom hz' := by
  subst hT hx hy hz
  have h := hP.fold_comp (selfTriangle a b c) s.map s.fst_eq s.snd_eq s.long_eq s
    (eqToHom hx'.symm) (eqToHom hy'.symm)
  simp only [cmp, Iso.app_hom, eqToIso.hom, eqToHom_app, eqToHom_trans] at h
  simp only [edgeComp, foldIso, eqToIso_refl, Iso.trans_refl, asIso_hom, Iso.refl_hom]
  exact h.symm

/-- The comparisons at the four faces of a 3-simplex are compatible with the associator. -/
theorem edgeComp_assoc (U : level P (quadruple a b c d)) {T₀₁₂ : level P (triple a b c)}
    {T₁₂₃ : level P (triple b c d)} {T₀₂₃ : level P (triple a c d)}
    {T₀₁₃ : level P (triple a b d)} (h₃ : (pr P (face₀₁₂ a b c d).map).obj U = T₀₁₂)
    (h₀ : (pr P (face₁₂₃ a b c d).map).obj U = T₁₂₃)
    (h₁ : (pr P (face₀₂₃ a b c d).map).obj U = T₀₂₃)
    (h₂ : (pr P (face₀₁₃ a b c d).map).obj U = T₀₁₃)
    {x : level P (pair a b)} {y : level P (pair b c)} {z : level P (pair c d)}
    {xy : level P (pair a c)} {yz : level P (pair b d)} {xyz : level P (pair a d)}
    (e₀₁ : (pr P (edge₀₁ a b c)).obj T₀₁₂ = x) (e₁₂ : (pr P (edge₁₂ a b c)).obj T₀₁₂ = y)
    (e₀₂ : (pr P (edge₀₂ a b c)).obj T₀₁₂ = xy) (f₁₂ : (pr P (edge₀₁ b c d)).obj T₁₂₃ = y)
    (f₂₃ : (pr P (edge₁₂ b c d)).obj T₁₂₃ = z) (f₁₃ : (pr P (edge₀₂ b c d)).obj T₁₂₃ = yz)
    (g₀₂ : (pr P (edge₀₁ a c d)).obj T₀₂₃ = xy) (g₂₃ : (pr P (edge₁₂ a c d)).obj T₀₂₃ = z)
    (g₀₃ : (pr P (edge₀₂ a c d)).obj T₀₂₃ = xyz) (k₀₁ : (pr P (edge₀₁ a b d)).obj T₀₁₃ = x)
    (k₁₃ : (pr P (edge₁₂ a b d)).obj T₀₁₃ = yz) (k₀₃ : (pr P (edge₀₂ a b d)).obj T₀₁₃ = xyz) :
    (hP.compFunctor a c d).map ((hP.edgeComp T₀₁₂ e₀₁ e₁₂ e₀₂).hom ×ₘ 𝟙 z) ≫
        (hP.edgeComp T₀₂₃ g₀₂ g₂₃ g₀₃).hom =
      (hP.assocIso x y z).hom ≫
        (hP.compFunctor a b d).map (𝟙 x ×ₘ (hP.edgeComp T₁₂₃ f₁₂ f₂₃ f₁₃).hom) ≫
          (hP.edgeComp T₀₁₃ k₀₁ k₁₃ k₀₃).hom := by
  have key : ∀ {s t r : LabelledSimplex O} (f : s ⟶ t) (g : t ⟶ r) {c : s ⟶ r} (_ : f ≫ g = c)
      {W : level P r} {V : level P t} (_ : (pr P g).obj W = V) {x : level P s}
      (_ : (pr P f).obj V = x), (pr P c).obj W = x := fun f g _ h W _ hV _ hx => by
    subst hV hx
    exact Functor.congr_obj (pr_comp f g h) W
  have u₀₁ := key _ _ (face₀₁₂ a b c d).fst_eq h₃ e₀₁
  have u₁₂ := key _ _ (face₀₁₂ a b c d).snd_eq h₃ e₁₂
  have u₂₃ := key _ _ (face₁₂₃ a b c d).snd_eq h₀ f₂₃
  have u₀₂ := key _ _ (face₀₁₂ a b c d).long_eq h₃ e₀₂
  have u₁₃ := key _ _ (face₁₂₃ a b c d).long_eq h₀ f₁₃
  have u₀₃ := key _ _ (face₀₂₃ a b c d).long_eq h₁ g₀₃
  rw [hP.edgeComp_face (face₀₁₂ a b c d) h₃ e₀₁ e₁₂ e₀₂ u₀₁ u₁₂ u₀₂,
    hP.edgeComp_face (face₁₂₃ a b c d) h₀ f₁₂ f₂₃ f₁₃ u₁₂ u₂₃ u₁₃,
    hP.edgeComp_face (face₀₂₃ a b c d) h₁ g₀₂ g₂₃ g₀₃ u₀₂ u₂₃ u₀₃,
    hP.edgeComp_face (face₀₁₃ a b c d) h₂ k₀₁ k₁₃ k₀₃ u₀₁ u₁₃ u₀₃]
  subst u₀₁ u₁₂ u₂₃ u₀₂ u₁₃ u₀₃
  simp only [eqToHom_refl, Category.comp_id]
  rw [hP.map_comp_fold, hP.map_comp_fold]
  simp only [Category.comp_id]
  rw [hP.assocIso_fold (face₀₁₂ a b c d) (face₁₂₃ a b c d) (face₀₂₃ a b c d) (face₀₁₃ a b c d)]

end CobordismLurie.IsSegalDiagram
