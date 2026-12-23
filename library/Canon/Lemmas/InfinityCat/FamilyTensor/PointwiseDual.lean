import Canon.Lemmas.CategoryTheory.Monoidal.DualOfUniversalPairings
import Canon.Lemmas.InfinityCat.FamilyTensor.InternalHom

/-!
# Sections with duals at every vertex have duals

In the coCartesian sections of a family of symmetric monoidal infinity-categories, an object
with a dual at every vertex of the parameters has a dual.  The right adjoint of tensoring with
it preserves coCartesian edges, so it acts on the sections and its counit gives universal
pairings there that stay universal at every vertex, and the values at the vertices detect
isomorphisms.

## Main results

* `InfinityCat.familyOver.exists_exactPairing_of_hasPointwiseDuals`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {X S P K L : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S]
  {hq : IsCoCartesianFamily q} {f : P ⟶ S}

/-- Transformations acting on sections commute with restriction. -/
theorem IsRestriction.comp_transformation {h : K ⟶ P} {h' : L ⟶ P} {a : L ⟶ K}
    {ρ : (sectionsCategory hq f h).total ⟶ (sectionsCategory hq f h').total}
    (hρ : IsRestriction hq f h h' a ρ) (ha : a ≫ h = h')
    {Ξ : familyOver q f (NFin.pt 1) ⊗ Δ[1] ⟶ familyOver q f (NFin.pt 1)}
    {H : (underlying (sectionsCategory hq f h).proj : SSet.{u}) ⊗ Δ[1] ⟶
      (underlying (sectionsCategory hq f h).proj : SSet.{u})}
    (hH : K ◁ H ≫ sectionFamily q f (NFin.pt 1) h =
      (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ Ξ)
    {H' : (underlying (sectionsCategory hq f h').proj : SSet.{u}) ⊗ Δ[1] ⟶
      (underlying (sectionsCategory hq f h').proj : SSet.{u})}
    (hH' : L ◁ H' ≫ sectionFamily q f (NFin.pt 1) h' =
      (α_ L _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h' ▷ Δ[1] ≫ Ξ) :
    (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ▷ Δ[1] ≫ H' =
      H ≫ (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom := by
  refine sectionFamily_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, hH', hρ.family_underlyingFunctor ha, whisker_exchange_assoc, hH,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    hρ.family_underlyingFunctor ha, comp_whiskerRight_assoc,
    associator_inv_naturality_left_assoc]

/-- A pairing with the simplex of a component of a counit is universal. -/
theorem isTransposeUniversal_of_edge_eq {C : SymmetricMonoidalInfinityCategory.{u}}
    {φ g : C.underlyingQCat ⟶ C.underlyingQCat} {b : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (th : TensorHomotopies C φ b)
    {η ε : (underlying C.proj : SSet.{u}) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})}
    (h : HoCat.IsTransposing φ g η ε) {r w : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hr : r = g.hom.app _ w) (γ : Edge (φ.hom.app _ r) w)
    (hγ : γ.edge = (TensorHomotopies.counitEdge h w).edge) :
    IsTransposeUniversal (th.edgePairing γ) := by
  subst hr
  rw [Edge.ext hγ]
  exact th.isTransposeUniversal_counit h w

/-- Maps that commute with two homotopies carry component edges to component edges. -/
theorem app_component_of_comp_eq {A B : SSet.{u}} (ρ : A ⟶ B) {ε : A ⊗ Δ[1] ⟶ A}
    {ε' : B ⊗ Δ[1] ⟶ B} (h : ρ ▷ Δ[1] ≫ ε' = ε ≫ ρ) (w : A _⦋0⦌) :
    ρ.app _ (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const w) (𝟙 Δ[1]) ≫ ε)) =
      SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const (ρ.app _ w)) (𝟙 Δ[1]) ≫ ε') := by
  rw [← HoCat.component_comp_map, ← h, HoCat.component_whiskerRight]

variable [Quasicategory P]

/-- A morphism of sections with invertible restriction to a vertex has an invertible value
there. -/
theorem isIso_evalSection_of_restriction {h : K ⟶ P} {k : K _⦋0⦌}
    {ρ : (sectionsCategory hq f h).total ⟶
      (sectionsCategory hq f (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P)).total}
    (hρ : IsRestriction hq f h (SSet.const (h.app _ k)) (SSet.const k) ρ)
    {x y : UnderlyingHo (sectionsCategory hq f h)} (n : x ⟶ y)
    (hn : IsIso ((HoCat.functor (underlyingFunctor hρ.isSymmetricMonoidalFunctor)).map n)) :
    IsIso ((Truncated.mapHomotopyCategory
      ((truncation 2).map (evalSection q f (NFin.pt 1) h k))).map n) := by
  have : Quasicategory (underlying (sectionsCategory hq f h).proj : SSet.{u}) :=
    quasicategory_fibre_proj (sectionsCategory hq f h) _
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq n
  let ρA := (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let ev := evalSection q f (NFin.pt 1) (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P) o
  have hev : ρA ≫ ev = evalSection q f (NFin.pt 1) h k :=
    (hρ.comp_evalSection (const_comp k h) o).trans (congrArg _ (const_app_vertex k o))
  have : Quasicategory (familyOver q f (NFin.pt 1)) :=
    (familyQCat hq.1 f (NFin.pt 1)).property
  have h₄ : IsIso ((Truncated.mapHomotopyCategory ((truncation 2).map ev)).map
      ((HoCat.functor (underlyingFunctor hρ.isSymmetricMonoidalFunctor)).map
        (Truncated.HomotopyCategory.homMk e.toTruncated))) := inferInstance
  refine (SSet.isInvertibleEdge_iff_isIso_homMk (e.map (evalSection q f (NFin.pt 1) h k))).1 ?_
  refine (congrArg _ ?_).mp ((SSet.isInvertibleEdge_iff_isIso_homMk ((e.map ρA).map ev)).2 h₄)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hev _) e.edge

/-- Restrictions to the vertices detect isomorphisms of colours. -/
theorem isIso_of_forall_colourFunctor {h : K ⟶ P}
    {ρ : ∀ k : K _⦋0⦌, (sectionsCategory hq f h).total ⟶
      (sectionsCategory hq f (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P)).total}
    (hρ : ∀ k, IsRestriction hq f h (SSet.const (h.app _ k)) (SSet.const k) (ρ k))
    {A B : Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f h))} (m : A ⟶ B)
    (hm : ∀ k, IsIso ((colourFunctor (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex _) (ofSymMon (hρ k).isSymmetricMonoidalFunctor)).map m)) :
    IsIso m := by
  have hU := isEquivalence_underlyingToColours (sectionsCategory hq f h)
  let U := underlyingToColours (sectionsCategory hq f h)
  let iA := U.objObjPreimageIso A
  let iB := U.objObjPreimageIso B
  let n := U.preimage (iA.hom ≫ m ≫ iB.inv)
  suffices IsIso n by
    have hn : m = iA.inv ≫ U.map n ≫ iB.hom := by simp [n]
    rw [hn]
    infer_instance
  have : Quasicategory (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) :=
    quasicategory_fibre_proj (sectionsCategory hq f h) _
  refine isIso_of_forall_evalSection hq.1 h n fun k => ?_
  let C' := sectionsCategory hq f (SSet.const (h.app _ k) : (Δ[0] : SSet.{u}) ⟶ P)
  let F := colourFunctor (isOperatorCategory_homotopyIndex (sectionsCategory hq f h))
    (isOperatorCategory_homotopyIndex C') (ofSymMon (hρ k).isSymmetricMonoidalFunctor)
  have : IsIso (F.map m) := hm k
  have h₁ : IsIso ((U ⋙ F).map n) := by
    simp only [Functor.comp_map, n, Functor.map_preimage, Functor.map_comp]
    infer_instance
  have hU' := isEquivalence_underlyingToColours C'
  have : IsIso ((underlyingToColours C').map
      ((HoCat.functor (underlyingFunctor (hρ k).isSymmetricMonoidalFunctor)).map n)) :=
    (NatIso.isIso_map_iff (underlyingToColoursIso (hρ k).isSymmetricMonoidalFunctor) n).1 h₁
  have h₂ : IsIso ((HoCat.functor (underlyingFunctor (hρ k).isSymmetricMonoidalFunctor)).map n) :=
    isIso_of_reflects_iso _ (underlyingToColours C')
  exact isIso_evalSection_of_restriction (hρ k) n h₂

/-- **An object with a dual at every vertex has a dual.** -/
theorem exists_exactPairing_of_hasPointwiseDuals
    (b : (sectionsAt q ((𝟙 P) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌)
    (hd : HasPointwiseDuals hq (sectionMap q f (NFin.pt 1) (𝟙 P) b)) :
    ∃ d, Nonempty (ExactPairing (colourAt (sectionsCategory hq f (𝟙 P)) b) d) := by
  let x := sectionMap q f (NFin.pt 1) (𝟙 P) b
  have hx : x ≫ proj q f (NFin.pt 1) = 𝟙 P := sectionMap_proj _ _
  have hxc : ∀ e, IsCoCartesianEdge (proj q f (NFin.pt 1)) (x.app _ e) :=
    isCoCartesianEdge_sectionMap hq.1 _ _
  obtain ⟨τ⟩ := nonempty_tensoring hq x hx hxc
  obtain ⟨G, adj, hG, hu, hc⟩ := exists_adjunction τ hx hxc hd
  let C := sectionsCategory hq f (𝟙 P)
  obtain ⟨φ₀, hφ₀⟩ := exists_map hq.1 τ.map τ.map_proj τ.isCoCartesianEdge_map (𝟙 P)
  obtain ⟨g₀, hg₀⟩ := exists_map hq.1 G.hom hG
    (isCoCartesianEdge_rightAdjoint τ G adj hG hu hc hx hxc hd) (𝟙 P)
  obtain ⟨φ, hφ⟩ : ∃ φ : C.underlyingQCat ⟶ C.underlyingQCat,
      P ◁ φ.hom ≫ sectionFamily q f (NFin.pt 1) (𝟙 P) =
        sectionFamily q f (NFin.pt 1) (𝟙 P) ≫ τ.map := ⟨ObjectProperty.homMk φ₀, hφ₀⟩
  obtain ⟨g, hg⟩ : ∃ g : C.underlyingQCat ⟶ C.underlyingQCat,
      P ◁ g.hom ≫ sectionFamily q f (NFin.pt 1) (𝟙 P) =
        sectionFamily q f (NFin.pt 1) (𝟙 P) ≫ G.hom := ⟨ObjectProperty.homMk g₀, hg₀⟩
  have hb : sectionMap q f (NFin.pt 1) (𝟙 P) b = 𝟙 P ≫ x := (Category.id_comp _).symm
  obtain ⟨th, hth⟩ : ∃ th : TensorHomotopies C φ b, τ.IsInduced th :=
    τ.exists_tensorHomotopies hq (𝟙 P) hφ hb
  obtain ⟨η, ε, -, hε, htr⟩ := exists_counit τ G adj (φ := φ) (g := g) hφ hg hu hc
  choose ρ hρ φ' g' th' η' ε' hφ' hg' hh _ hε' htr' using
    fun p : P _⦋0⦌ => exists_point τ G adj hG hu hc (h := 𝟙 P) p hb hth
  have ha : ∀ p : P _⦋0⦌, (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P) ≫ 𝟙 P = SSet.const p :=
    fun p => Category.comp_id _
  let F := fun p : P _⦋0⦌ => colourFunctor (isOperatorCategory_homotopyIndex C)
    (isOperatorCategory_homotopyIndex _) (ofSymMon (hρ p).isSymmetricMonoidalFunctor)
  have hM : ∀ p, ∃ d, Nonempty (ExactPairing ((F p).obj (colourAt C b)) d) := fun p =>
    hd p ((underlyingFunctor (hρ p).isSymmetricMonoidalFunctor).hom.app _ b)
      ((hρ p).sectionMap_underlyingFunctor (ha p) b)
  refine exists_exactPairing_of_jointlyConservative F
    (fun m hm => isIso_of_forall_colourFunctor hρ m hm) hM fun W => ?_
  have hU := isEquivalence_underlyingToColours C
  obtain ⟨w, hw⟩ := Truncated.HomotopyCategory.mk_surjective
    ((underlyingToColours C).objPreimage W)
  let j : colourAt C w ≅ W :=
    eqToIso (congrArg (underlyingToColours C).obj hw) ≪≫ (underlyingToColours C).objObjPreimageIso W
  let γ := TensorHomotopies.counitEdge htr w
  refine ⟨_, th.edgePairing γ ≫ j.hom,
    (th.isTransposeUniversal_counit htr w).of_iso (𝟙 _) j.hom
      (by rw [id_whiskerRight, Category.id_comp]), fun p => ?_⟩
  suffices IsTransposeUniversal (mapPairing (F p) (th.edgePairing γ)) from
    this.of_iso (𝟙 _) ((F p).map j.hom)
      (by rw [id_whiskerRight, Category.id_comp, mapPairing, mapPairing, Category.assoc,
        Functor.map_comp])
  obtain ⟨e₀, e₁, e₂⟩ := hh p
  let ρA := (underlyingFunctor (hρ p).isSymmetricMonoidalFunctor).hom
  have hsrc : ρA.app _ (φ.hom.app _ (g.hom.app _ w)) = (φ' p).hom.app _ (ρA.app _ (g.hom.app _ w)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((hρ p).comp_action (ha p) hφ (hφ' p))
      (op ⦋0⦌)) (g.hom.app _ w)).symm
  let γ' : Edge ((φ' p).hom.app _ (ρA.app _ (g.hom.app _ w))) (ρA.app _ w) :=
    Edge.mk (γ.map ρA).edge ((γ.map ρA).src_eq.trans hsrc) (γ.map ρA).tgt_eq
  rw [th.mapPairing_edge (hρ p).isSymmetricMonoidalFunctor (th' p) e₀ e₁ e₂ γ γ' rfl]
  have hr : ρA.app (op ⦋0⦌) (g.hom.app (op ⦋0⦌) w) = (g' p).hom.app (op ⦋0⦌) (ρA.app _ w) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((hρ p).comp_action (ha p) hg (hg' p))
      (op ⦋0⦌)) w).symm
  refine isTransposeUniversal_of_edge_eq (th' p) (htr' p) (r := ρA.app _ (g.hom.app _ w))
    (w := ρA.app _ w) hr γ' ?_
  exact app_component_of_comp_eq (ε := ε) (ε' := ε' p) ρA
    ((hρ p).comp_transformation (ha p) hε (hε' p)) w

end InfinityCat.familyOver
