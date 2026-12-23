import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.InfinityCat.KanFibrewise
import Canon.Lemmas.LanglandsSpectral.LS.HomotopyTransport

/-!
# Preimages with a prescribed value at a point

A weak equivalence `Φ` of Kan complexes over another `Φ'`, along a Kan fibration `P` and a map
`Q`, has, over every point of the target, a preimage with prescribed image under `P` and prescribed
class of paths, and two preimages with the same image are joined by an edge over a degenerate one
when a class of paths between their images lies over the identity.

## Main results

* `LanglandsSpectral.exists_point_over_vertex`
* `LanglandsSpectral.exists_edge_over_degenerate`
* `LanglandsSpectral.exists_edge_of_classes`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace LanglandsSpectral

section

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D'] {F : C ⥤ D}
  {F' : C' ⥤ D'} {P : C ⥤ C'} {Q : D ⥤ D'} (sq : P ⋙ F' = F ⋙ Q)

include sq in
/-- A class moved along a lift of a morphism keeps its image. -/
theorem exists_hom_of_lift (hD : ∀ {a b : D} (m : a ⟶ b), IsIso m)
    (hD' : ∀ {a b : D'} (m : a ⟶ b), IsIso m) {x g : C} {s : D} {y : C'} (L : x ⟶ g)
    (δ : P.obj x ⟶ y) (hg : P.obj g = y) (hL : P.map L = δ ≫ eqToHom hg.symm)
    (d₁ : F.obj x ⟶ s) (c : F'.obj y ⟶ Q.obj s)
    (hδ : F'.map δ ≫ c = eqToHom (Functor.congr_obj sq x) ≫ Q.map d₁) :
    ∃ d : F.obj g ⟶ s, eqToHom ((congrArg F'.obj hg).symm.trans (Functor.congr_obj sq g)) ≫
      Q.map d = c := by
  subst hg
  rw [eqToHom_refl, Category.comp_id] at hL
  have := hD (F.map L)
  have := hD' (F'.map δ)
  refine ⟨inv (F.map L) ≫ d₁, (cancel_epi (F'.map δ)).1 ?_⟩
  rw [hδ, ← hL]
  have h := Functor.congr_hom sq L
  dsimp at h
  rw [h]
  simp

include sq in
/-- A morphism over an identity. -/
theorem map_eq_eqToHom_of_square [F'.Faithful] {g g' : C} (h : P.obj g = P.obj g') (ε : g ⟶ g')
    (hε : Q.map (F.map ε) = eqToHom ((Functor.congr_obj sq g).symm.trans
      ((congrArg F'.obj h).trans (Functor.congr_obj sq g')))) :
    P.map ε = eqToHom h :=
  F'.map_injective (by
    have h' := Functor.congr_hom sq ε
    dsimp at h'
    rw [h', hε, eqToHom_trans, eqToHom_trans, eqToHom_map])

/-- Classes that agree after a functor differ by a morphism over the identity. -/
theorem map_comp_inv_eq_eqToHom {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {a a' u v : C}
    (f : a ⟶ u) (f' : a' ⟶ v) (t : u ⟶ v) [IsIso f'] (h : HEq (G.map f ≫ G.map t) (G.map f'))
    (e : G.obj a = G.obj a') : G.map ((f ≫ t) ≫ inv f') = eqToHom e := by
  rw [Functor.map_comp, Functor.map_inv, IsIso.comp_inv_eq, Functor.map_comp]
  exact eq_of_heq (h.trans (eqToHom_comp_heq _ _).symm)

end

variable {M S M' S' : SSet.{u}} [SSet.KanComplex M] [SSet.KanComplex S] [SSet.KanComplex M']
  [SSet.KanComplex S'] {Φ : M ⟶ S} {Φ' : M' ⟶ S'} {P : M ⟶ M'} {Q : S ⟶ S'} [Fibration P]
  (sq : P ≫ Φ' = Φ ≫ Q)

omit [SSet.KanComplex M] [SSet.KanComplex S] [SSet.KanComplex M'] [SSet.KanComplex S']
  [Fibration P] in
include sq in
/-- The square on vertices. -/
theorem square_app_vertex (x : M _⦋0⦌) :
    Φ'.app _ (P.app _ x) = Q.app _ (Φ.app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app sq _) x

omit [SSet.KanComplex M] [SSet.KanComplex S] [SSet.KanComplex M'] [SSet.KanComplex S']
  [Fibration P] in
include sq in
/-- The square of homotopy categories. -/
theorem square_hoMap : hoMap P ⋙ hoMap Φ' = hoMap Φ ⋙ hoMap Q :=
  (hoMap_comp P Φ').symm.trans ((congrArg hoMap sq).trans (hoMap_comp Φ Q))

include sq in
/-- **A preimage with prescribed image and class.** -/
theorem exists_point_over_vertex (hΦ : HigherCat.IsWeakEquivalence Φ)
    (hΦ' : HigherCat.IsWeakEquivalence Φ') (s : S _⦋0⦌) (y : M' _⦋0⦌)
    (c : hoVertex (Φ'.app _ y) ⟶ hoVertex (Q.app _ s)) :
    ∃ (g : M _⦋0⦌) (hg : P.app _ g = y) (d : hoVertex (Φ.app _ g) ⟶ hoVertex s),
      eqToHom (congrArg hoVertex
          ((congrArg (Φ'.app _) hg).symm.trans (square_app_vertex sq g))) ≫
        (hoMap Q).map d = c := by
  have := isEquivalence_hoMap hΦ
  have := isEquivalence_hoMap hΦ'
  obtain ⟨z, hz⟩ := hΦ.bijective_mapπ₀.2 (SSet.π₀.mk s)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
  rw [SSet.mapπ₀_mk] at hz
  obtain ⟨d₁⟩ := π₀_mk_eq_iff_nonempty_hom.1 hz
  let b : (hoMap Φ').obj (hoVertex (P.app _ x)) ⟶ hoVertex (Q.app _ s) :=
    eqToHom (Functor.congr_obj (square_hoMap sq) (hoVertex x)) ≫ (hoMap Q).map d₁
  let ci := @inv _ _ _ _ c (isIso_hom c)
  obtain ⟨δ, hδ⟩ := (hoMap Φ').map_surjective (X := hoVertex (P.app _ x)) (Y := hoVertex y) (b ≫ ci)
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq δ
  obtain ⟨W, hW₁, hPW⟩ := InfinityCat.exists_edge_of_fibration P x e.edge e.src_eq
  have hg : P.app _ (M.δ 0 W) = y :=
    (SSet.δ_naturality_apply P 0 W).trans ((congrArg (M'.δ 0) hPW).trans e.tgt_eq)
  let L : SSet.Edge x (M.δ 0 W) := SSet.Edge.mk W hW₁ rfl
  have hL : (hoMap P).map (edgeHom L) = edgeHom e ≫ eqToHom (congrArg hoVertex hg).symm := by
    have key : ∀ {y' : M' _⦋0⦌} (hy : y' = y) (e₁ : SSet.Edge (P.app _ x) y'), e₁.edge = e.edge →
        edgeHom e₁ = edgeHom e ≫ eqToHom (congrArg hoVertex hy).symm := by
      intro y' hy e₁ he
      subst hy
      rw [SSet.Edge.ext he, eqToHom_refl, Category.comp_id]
    exact key hg (L.map P) hPW
  obtain ⟨d, hd⟩ := exists_hom_of_lift (square_hoMap sq) (fun m => isIso_hom m)
    (fun m => isIso_hom m) (edgeHom L) (edgeHom e) (congrArg hoVertex hg) hL d₁ c (by
      refine (congrArg (· ≫ c) hδ).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
        (@IsIso.inv_hom_id _ _ _ _ c (isIso_hom c))).trans (Category.comp_id _)))
  exact ⟨M.δ 0 W, hg, d, hd⟩

include sq in
/-- **An edge over a degenerate one.** -/
theorem exists_edge_over_degenerate (hΦ : HigherCat.IsWeakEquivalence Φ)
    (hΦ' : HigherCat.IsWeakEquivalence Φ') {g g' : M _⦋0⦌} (h : P.app _ g = P.app _ g')
    (γ : hoVertex (Φ.app _ g) ⟶ hoVertex (Φ.app _ g'))
    (hγ : (hoMap Q).map γ = eqToHom (congrArg hoVertex ((square_app_vertex sq g).symm.trans
      ((congrArg (Φ'.app _) h).trans (square_app_vertex sq g'))))) :
    ∃ e : SSet.Edge g g', P.app _ e.edge = M'.σ 0 (P.app _ g) := by
  have := isEquivalence_hoMap hΦ
  have := isEquivalence_hoMap hΦ'
  have : SSet.InnerFibration P :=
    ⟨fun _ _ i hi => (SSet.modelCategoryQuillen.fibration_iff P).1 inferInstance i
      (SSet.innerHornInclusions_le_J _ hi)⟩
  obtain ⟨ε, rfl⟩ := (hoMap Φ).map_surjective (X := hoVertex g) (Y := hoVertex g') γ
  have hε : (hoMap P).map ε = eqToHom (congrArg hoVertex h) :=
    map_eq_eqToHom_of_square (square_hoMap sq) (g := hoVertex g) (g' := hoVertex g')
      (congrArg hoVertex h) ε hγ
  let e' : SSet.Edge (P.app _ g) (P.app _ g') := (SSet.Edge.id (P.app _ g)).ofEq rfl h
  have he' : edgeHom e' = eqToHom (congrArg hoVertex h) := by
    have key : ∀ {x y : M' _⦋0⦌} (hxy : x = y),
        edgeHom ((SSet.Edge.id x).ofEq rfl hxy) = eqToHom (congrArg hoVertex hxy) := by
      intro x y hxy
      subst hxy
      exact SSet.Truncated.HomotopyCategory.homMk_id _
    exact key h
  obtain ⟨e, -, he⟩ := InfinityCat.exists_homMk_eq_and_map_eq P ε e' (hε.trans he'.symm)
  exact ⟨e, he⟩

include sq in
/-- Two points with classes to two points joined by a class are joined over a degenerate edge when
the classes agree over it. -/
theorem exists_edge_of_classes (hΦ : HigherCat.IsWeakEquivalence Φ)
    (hΦ' : HigherCat.IsWeakEquivalence Φ') {x₁ x₂ : M _⦋0⦌} (h : P.app _ x₁ = P.app _ x₂)
    {s₁ s₂ : S _⦋0⦌} (a₁ : hoVertex (Φ.app _ x₁) ⟶ hoVertex s₁)
    (a₂ : hoVertex (Φ.app _ x₂) ⟶ hoVertex s₂) (t : hoVertex s₁ ⟶ hoVertex s₂)
    (hQ : HEq ((hoMap Q).map a₁ ≫ (hoMap Q).map t) ((hoMap Q).map a₂)) :
    ∃ e : SSet.Edge x₁ x₂, P.app _ e.edge = M'.σ 0 (P.app _ x₁) := by
  have := isIso_hom a₂
  exact exists_edge_over_degenerate sq hΦ hΦ' h ((a₁ ≫ t) ≫ inv a₂)
    (map_comp_inv_eq_eqToHom (hoMap Q) a₁ a₂ t hQ _)

end LanglandsSpectral

end
