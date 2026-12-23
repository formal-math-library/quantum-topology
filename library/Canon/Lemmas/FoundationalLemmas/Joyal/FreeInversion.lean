import Canon.AlgebraicTopology.Quasicategory.Joyal

/-!
# The universal property of the free inversion of an edge

A map out of `X[f⁻¹]` is a map out of `X` with a chosen left inverse triangle and, independently,
a chosen right inverse triangle of the image of `f`.
-/

universe u

open CategoryTheory Limits Simplicial SSet

namespace FoundationalLemmas.Joyal

/-- `X[f⁻¹]` is free: a map out of `X` with a left and a right inverse triangle of the image of
`f` extends uniquely along `X ⟶ X[f⁻¹]`, and the two triangles are not tied to each other. -/
theorem existsUnique_desc_freeInversion {X Y : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y)
    (φ : X ⟶ Y) (G H : Δ[2] ⟶ Y) (p q : Δ[0] ⟶ Y)
    (hG : stdSimplex.δ 2 ≫ G = yonedaEquiv.symm f.edge ≫ φ)
    (hG' : stdSimplex.δ 1 ≫ G = stdSimplex.isTerminalObj₀.from _ ≫ p)
    (hH : stdSimplex.δ 0 ≫ H = yonedaEquiv.symm f.edge ≫ φ)
    (hH' : stdSimplex.δ 1 ≫ H = stdSimplex.isTerminalObj₀.from _ ≫ q) :
    ∃! ψ : freeInversion f ⟶ Y, freeInversion.ι f ≫ ψ = φ ∧
      freeInversion.leftInvSimplex f ≫ ψ = G ∧ freeInversion.rightInvSimplex f ≫ ψ = H := by
  let cG : collapsedTriangle.{u} ⟶ Y := pushout.desc G p hG'
  let cH : collapsedTriangle.{u} ⟶ Y := pushout.desc H q hH'
  have eG : collapsedTriangle.σ ≫ cG = G := pushout.inl_desc _ _ _
  have eH : collapsedTriangle.σ ≫ cH = H := pushout.inl_desc _ _ _
  let j : freeInversionInterval.{u} ⟶ Y := pushout.desc cG cH (by
    rw [Category.assoc, Category.assoc, eG, eH, hG, hH])
  have je : freeInversionInterval.edge ≫ j = yonedaEquiv.symm f.edge ≫ φ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans eG))).trans hG)
  refine ⟨pushout.desc φ j je.symm, ⟨pushout.inl_desc _ _ _,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pushout.inr_desc _ _ _)).trans (pushout.inl_desc _ _ _)))).trans eG),
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pushout.inr_desc _ _ _)).trans (pushout.inr_desc _ _ _)))).trans eH)⟩,
    ?_⟩
  rintro ψ ⟨h, hl, hr⟩
  refine pushout.hom_ext (h.trans (pushout.inl_desc _ _ _).symm) ?_
  rw [pushout.inr_desc]
  have point (g : collapsedTriangle.{u} ⟶ Y) (t : Δ[2] ⟶ Y) (r : Δ[0] ⟶ Y)
      (ht : collapsedTriangle.σ ≫ g = t)
      (htr : stdSimplex.δ 1 ≫ t = stdSimplex.isTerminalObj₀.from _ ≫ r) :
      pushout.inr _ _ ≫ g = r := by
    have e := congrArg ((stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ ·)
      ((pushout.condition_assoc g).symm.trans ((congrArg (stdSimplex.δ 1 ≫ ·) ht).trans htr))
    simpa only [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      ((stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      Category.id_comp] using e
  have hl' : collapsedTriangle.σ ≫ pushout.inl _ _ ≫ pushout.inr _ _ ≫ ψ = G :=
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans hl)
  have hr' : collapsedTriangle.σ ≫ pushout.inr _ _ ≫ pushout.inr _ _ ≫ ψ = H :=
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans hr)
  refine pushout.hom_ext ?_ ?_
  · rw [pushout.inl_desc]
    exact pushout.hom_ext (hl'.trans eG.symm)
      ((point _ G p hl' hG').trans (pushout.inr_desc _ _ _).symm)
  · rw [pushout.inr_desc]
    exact pushout.hom_ext (hr'.trans eH.symm)
      ((point _ H q hr' hH').trans (pushout.inr_desc _ _ _).symm)

end FoundationalLemmas.Joyal
