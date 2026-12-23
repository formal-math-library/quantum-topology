/-
Exact triangles of a block: every map starts one, and two on isomorphic maps are isomorphic.
-/
import Canon.Lemmas.FloerLinks.Homology.ConeResolution
import Canon.Lemmas.FloerLinks.Webster.BlockExact
import Canon.Lemmas.FloerLinks.Webster.DerivedExists
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Completing maps to exact triangles

With resolutions by complexes of projectives in `C↑`, every morphism of a block of `𝒱^λ` is the
first one of an exact triangle, and an isomorphism of the first morphisms of two exact triangles
extends to the triangles.

## Main results

* `FloerLinks.Webster.exists_isBlockTriangle`
* `FloerLinks.Webster.exists_iso_of_isBlockTriangle`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

attribute [local instance] HasDerivedCategory.standard

variable (C Q D ls ν) in
/-- The block maps to the derived category of all complexes of its modules. -/
def toFullDerived : ScaledDerivedCategory C Q D ls ν ⥤ DerivedCategory (Mod C Q D ls ν) :=
  Localization.Construction.lift ((scaledComplexes C Q D ls ν).ι ⋙ DerivedCategory.Q)
    fun _ _ f hf => (DerivedCategory.isIso_Q_map_iff_quasiIso _ f.hom).2
      ((scaledQuasiIso_iff C Q D ls ν f).1 hf)

/-- The third map of a standard triangle, into the shift of the class of the source. -/
abbrev coneδ {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D f) ⟶
      (shift C Q D ls ν 0 1).obj ((scaledQuasiIso C Q D ls ν).Q.obj K) :=
  (scaledQuasiIso C Q D ls ν).Q.map (coneToShift C Q D f)

/-- A map of complexes that becomes invertible is a quasi-isomorphism. -/
theorem quasiIso_of_isIso_Q_map {K L : Cplx C Q D ls ν} (a : K ⟶ L)
    [IsIso ((scaledQuasiIso C Q D ls ν).Q.map a)] : QuasiIso a.hom := by
  have h : IsIso ((toFullDerived C Q D ls ν).map ((scaledQuasiIso C Q D ls ν).Q.map a)) :=
    inferInstance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ a.hom).1 h

/-- Maps out of a complex of projectives that become equal are homotopic. -/
theorem homotopy_of_Q_map_eq {R K : Cplx C Q D ls ν} (hR : IsProjectiveCplx R) (a b : R ⟶ K)
    (h : (scaledQuasiIso C Q D ls ν).Q.map a = (scaledQuasiIso C Q D ls ν).Q.map b) :
    Nonempty (Homotopy a.hom b.hom) := by
  have := hR.isKProjective
  have h' : DerivedCategory.Q.map a.hom = DerivedCategory.Q.map b.hom :=
    congrArg (toFullDerived C Q D ls ν).map h
  let e := DerivedCategory.quotientCompQhIso (Mod C Q D ls ν)
  refine ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKProjective.Qh_map_bijective R.obj _).1 ?_)⟩
  exact (cancel_mono (e.hom.app K.obj)).1
    ((e.hom.naturality a.hom).trans
      ((congrArg (e.hom.app R.obj ≫ ·) h').trans (e.hom.naturality b.hom).symm))

/-- A square with invertible verticals out of a complex of projectives gives an isomorphism of
the cones. -/
theorem exists_cone_iso {R S K L : Cplx C Q D ls ν} (hR : IsProjectiveCplx R) (g : R ⟶ S)
    (f : K ⟶ L) (a : R ⟶ K) (b : S ⟶ L) [IsIso ((scaledQuasiIso C Q D ls ν).Q.map a)]
    [IsIso ((scaledQuasiIso C Q D ls ν).Q.map b)]
    (h : (scaledQuasiIso C Q D ls ν).Q.map g ≫ (scaledQuasiIso C Q D ls ν).Q.map b =
      (scaledQuasiIso C Q D ls ν).Q.map a ≫ (scaledQuasiIso C Q D ls ν).Q.map f) :
    ∃ c : (scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D g) ≅
        (scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D f),
      (scaledQuasiIso C Q D ls ν).Q.map (coneInr C Q D g) ≫ c.hom =
          (scaledQuasiIso C Q D ls ν).Q.map b ≫
            (scaledQuasiIso C Q D ls ν).Q.map (coneInr C Q D f) ∧
        coneδ g ≫ (shift C Q D ls ν 0 1).map ((scaledQuasiIso C Q D ls ν).Q.map a) =
          c.hom ≫ coneδ f := by
  let W := scaledQuasiIso C Q D ls ν
  obtain ⟨H⟩ := homotopy_of_Q_map_eq hR (g ≫ b) (a ≫ f)
    ((W.Q.map_comp _ _).trans (h.trans (W.Q.map_comp _ _).symm))
  let H' : Homotopy (g.hom ≫ b.hom) (a.hom ≫ f.hom) := H
  have := quasiIso_of_isIso_Q_map a
  have := quasiIso_of_isIso_Q_map b
  let c : cone C Q D g ⟶ cone C Q D f :=
    ObjectProperty.homMk (CochainComplex.mappingCone.mapOfHomotopy H')
  have : IsIso (W.Q.map c) := Localization.inverts _ W _
    ((scaledQuasiIso_iff C Q D ls ν c).2 (FloerLinks.quasiIso_mapOfHomotopy H'))
  refine ⟨asIso (W.Q.map c), ?_, ?_⟩
  · exact (W.Q.map_comp _ _).symm.trans ((congrArg W.Q.map (ObjectProperty.hom_ext _
      (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂ H'))).trans (W.Q.map_comp _ _))
  · refine (W.Q.map_comp _ _).symm.trans ((congrArg W.Q.map (ObjectProperty.hom_ext _ ?_)).trans
      (W.Q.map_comp _ _))
    let τ := NatTrans.mapHomologicalComplex (toGradingShiftZero C Q D (ls := ls) (ν := ν))
      (ComplexShape.up ℤ)
    have hτ : a.hom⟦(1 : ℤ)⟧' ≫ τ.app (K.obj⟦(1 : ℤ)⟧) =
        τ.app (R.obj⟦(1 : ℤ)⟧) ≫
          ((shiftComplex C Q D ls ν 0 1).map a).hom := τ.naturality (a.hom⟦(1 : ℤ)⟧' )
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hτ.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.app (K.obj⟦(1 : ℤ)⟧))
      (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₃ H').symm).trans
        (Category.assoc _ _ _))

/-- Two exact triangles of a block are isomorphic when their first morphisms are. -/
theorem exists_iso_of_isBlockTriangle (hres : HasUpperResolutions C Q D ls ν)
    {X Y Z X' Y' Z' : ScaledDerivedCategory C Q D ls ν}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ (shift C Q D ls ν 0 1).obj X}
    {u' : X' ⟶ Y'} {v' : Y' ⟶ Z'} {w' : Z' ⟶ (shift C Q D ls ν 0 1).obj X'}
    (hT : IsBlockTriangle C Q D u v w) (hT' : IsBlockTriangle C Q D u' v' w')
    (a : X ≅ X') (b : Y ≅ Y') (hab : u ≫ b.hom = a.hom ≫ u') :
    ∃ c : Z ≅ Z', v ≫ c.hom = b.hom ≫ v' ∧
      w ≫ (shift C Q D ls ν 0 1).map a.hom = c.hom ≫ w' := by
  obtain ⟨K, L, f, eX, eY, eZ, h1, h2, h3⟩ := hT
  obtain ⟨K', L', f', eX', eY', eZ', h1', h2', h3'⟩ := hT'
  let W := scaledQuasiIso C Q D ls ν
  let S := shift C Q D ls ν 0 1
  obtain ⟨R, εK, hR, hεK⟩ := exists_resolution_cplx C Q D ls ν hres K
  obtain ⟨P, εL, hP, hεL⟩ := exists_resolution_cplx C Q D ls ν hres L
  have : IsIso (W.Q.map εK) := Localization.inverts _ W _ ((scaledQuasiIso_iff C Q D ls ν εK).2 hεK)
  have : IsIso (W.Q.map εL) := Localization.inverts _ W _ ((scaledQuasiIso_iff C Q D ls ν εL).2 hεL)
  let pK : W.Q.obj R ≅ X := asIso (W.Q.map εK) ≪≫ eX.symm
  let pL : W.Q.obj P ≅ Y := asIso (W.Q.map εL) ≪≫ eY.symm
  obtain ⟨g, hg⟩ := exists_map_eq_of_isProjectiveCplx hR (pK.hom ≫ u ≫ pL.inv)
  obtain ⟨a', ha'⟩ := exists_map_eq_of_isProjectiveCplx hR (pK.hom ≫ a.hom ≫ eX'.hom)
  obtain ⟨b', hb'⟩ := exists_map_eq_of_isProjectiveCplx hP (pL.hom ≫ b.hom ≫ eY'.hom)
  have : IsIso (W.Q.map a') := ha' ▸ inferInstance
  have : IsIso (W.Q.map b') := hb' ▸ inferInstance
  have hu : W.Q.map g ≫ W.Q.map εL = W.Q.map εK ≫ W.Q.map f := by
    rw [hg]
    simp only [pK, pL, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, asIso_hom,
      asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [h1, eX.inv_hom_id_assoc]
  have hu' : W.Q.map g ≫ W.Q.map b' = W.Q.map a' ≫ W.Q.map f' := by
    rw [hg, hb', ha']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← h1', reassoc_of% hab]
  obtain ⟨c₁, hc₁, hd₁⟩ := exists_cone_iso hR g f εK εL hu
  obtain ⟨c₂, hc₂, hd₂⟩ := exists_cone_iso hR g f' a' b' hu'
  refine ⟨eZ ≪≫ c₁.symm ≪≫ c₂ ≪≫ eZ'.symm, ?_, ?_⟩
  · have hinv : W.Q.map (coneInr C Q D f) ≫ c₁.inv =
        CategoryTheory.inv (W.Q.map εL) ≫ W.Q.map (coneInr C Q D g) := by
      rw [Iso.comp_inv_eq, Category.assoc, hc₁, IsIso.inv_hom_id_assoc]
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [reassoc_of% h2, reassoc_of% hinv, reassoc_of% hc₂, hb']
    simp only [pL, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
      IsIso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% h2', eZ'.hom_inv_id, Category.comp_id]
  · have h3 : w ≫ S.map eX.hom = eZ.hom ≫ coneδ f := h3
    have h3' : w' ≫ S.map eX'.hom = eZ'.hom ≫ coneδ f' := h3'
    have hw' : eZ'.inv ≫ w' = coneδ f' ≫ S.map eX'.inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% h3', ← S.map_comp, eX'.hom_inv_id, S.map_id,
        Category.comp_id]
    have hd₁' : c₁.inv ≫ coneδ g ≫ S.map (W.Q.map εK) = coneδ f := by
      rw [hd₁, Iso.inv_hom_id_assoc]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hw', ← reassoc_of% hd₂, ha']
    simp only [pK, Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.map_comp, Category.assoc]
    rw [reassoc_of% hd₁', ← reassoc_of% h3]
    simp [S, ← Functor.map_comp]

/-- Every morphism of a block is the first one of an exact triangle. -/
theorem exists_isBlockTriangle (hres : HasUpperResolutions C Q D ls ν)
    {X Y : ScaledDerivedCategory C Q D ls ν} (u : X ⟶ Y) :
    ∃ (Z : ScaledDerivedCategory C Q D ls ν) (v : Y ⟶ Z) (w : Z ⟶ (shift C Q D ls ν 0 1).obj X),
      IsBlockTriangle C Q D u v w := by
  let W := scaledQuasiIso C Q D ls ν
  obtain ⟨R, ε, hR, hε⟩ := exists_resolution_cplx C Q D ls ν hres X.as.obj
  have : IsIso (W.Q.map ε) := Localization.inverts _ W _ ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  let e : W.Q.obj R ≅ X := @asIso _ _ _ _ (W.Q.map ε) this
  obtain ⟨f, hf⟩ := exists_map_eq_of_isProjectiveCplx (K := Y.as.obj) hR (e.hom ≫ u)
  refine ⟨W.Q.obj (cone C Q D f), W.Q.map (coneInr C Q D f),
    W.Q.map (coneToShift C Q D f) ≫ (shift C Q D ls ν 0 1).map e.hom,
    R, Y.as.obj, f, e.symm, Iso.refl _, Iso.refl _, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg (e.inv ≫ ·) hf).symm
    exact (Category.comp_id u).trans (Iso.inv_hom_id_assoc e u).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans ?_
    have h : (shift C Q D ls ν 0 1).map e.hom ≫ (shift C Q D ls ν 0 1).map e.inv = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (congrArg (_ ≫ ·) h).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

end FloerLinks.Webster
