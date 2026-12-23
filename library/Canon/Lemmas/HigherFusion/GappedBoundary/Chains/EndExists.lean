import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainFunctors
import Canon.Lemmas.HigherFusion.GappedBoundary.ChainCategory

/-!
# The category of endomorphisms exists

For an object `y` of a complete fold Segal space the homotopy categories of the chains of
endomorphisms form a chain diagram, so the chains of length one carry a monoidal structure, and
this monoidal category is the category of endomorphisms of `y`.

## Main results

* `HigherFusion.endChainDiagram`: the chain diagram.
* `HigherFusion.endComparisonsOfChains`: its monoidal category exhibits the endomorphisms.
* `HigherFusion.exists_endComparisons`: a category of endomorphisms exists.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

/-- A conjugate of a natural square of products is natural. -/
theorem natural_composite {B : Type*} [Category B] [MonoidalCategory B]
    {a₀ a₀' b₀ b₀' c₀ c₀' d₀ d₀' e₀ e₀' g₀ g₀' : B}
    (f : a₀ ⟶ a₀') (g : b₀ ⟶ b₀') (i : a₀ ⟶ c₀) (j : b₀ ⟶ d₀) (i' : a₀' ⟶ c₀') (j' : b₀' ⟶ d₀')
    (t : c₀ ⊗ d₀ ⟶ e₀) (t' : c₀' ⊗ d₀' ⟶ e₀') (k : e₀ ⟶ g₀) (k' : e₀' ⟶ g₀')
    (m : e₀ ⟶ e₀') (o : g₀ ⟶ g₀') {f' : c₀ ⟶ c₀'} {g' : d₀ ⟶ d₀'}
    (hi : f ≫ i' = i ≫ f') (hj : g ≫ j' = j ≫ g') (ht : (f' ⊗ₘ g') ≫ t' = t ≫ m)
    (hk : m ≫ k' = k ≫ o) :
    (f ⊗ₘ g) ≫ (i' ⊗ₘ j') ≫ t' ≫ k' = ((i ⊗ₘ j) ≫ t ≫ k) ≫ o := by
  rw [tensorHom_comp_tensorHom_assoc, hi, hj, ← tensorHom_comp_tensorHom_assoc, reassoc_of% ht,
    hk]
  simp only [Category.assoc]

/-- Moving a composition along identifications of its three edges. -/
theorem conjugate_composite {B : Type*} [Category B] [MonoidalCategory B]
    {p p' p₀ p₁ q q' q₀ q₁ r r' r₀ r₁ : B}
    (ep : p ≅ p') (eq : q ≅ q') (er : r ≅ r') (np : p₀ ≅ p') (nq : q₀ ≅ q') (nr : r₀ ≅ r')
    (mp : p₁ ≅ p) (mq : q₁ ≅ q) (mr : r₁ ≅ r)
    (c : p₁ ⊗ q₁ ⟶ r₁) (c₀ : p₀ ⊗ q₀ ⟶ r₀) (cp : p₁ = p₀) (cq : q₁ = q₀) (cr : r₁ = r₀)
    (hp : mp.hom ≫ ep.hom = eqToHom cp ≫ np.hom) (hq : mq.hom ≫ eq.hom = eqToHom cq ≫ nq.hom)
    (hr : mr.hom ≫ er.hom = eqToHom cr ≫ nr.hom)
    (hc : (eqToHom cp.symm ⊗ₘ eqToHom cq.symm) ≫ c = c₀ ≫ eqToHom cr.symm) :
    (ep.hom ⊗ₘ eq.hom) ≫ ((np.inv ⊗ₘ nq.inv) ≫ c₀ ≫ nr.hom) ≫ er.inv =
      (mp.inv ⊗ₘ mq.inv) ≫ c ≫ mr.hom := by
  subst cp cq cr
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_tensorHom_id] at hp hq hr hc
  subst hc
  have hp' : ep.hom ≫ np.inv = mp.inv := by
    rw [Iso.comp_inv_eq, ← hp, Iso.inv_hom_id_assoc]
  have hq' : eq.hom ≫ nq.inv = mq.inv := by
    rw [Iso.comp_inv_eq, ← hq, Iso.inv_hom_id_assoc]
  have hr' : nr.hom ≫ er.inv = mr.hom := by rw [Iso.comp_inv_eq, hr]
  simp [tensorHom_comp_tensorHom_assoc, hp', hq', hr']

/-- An associativity law moved along identifications of the edges. -/
theorem conjugate_associator {B : Type*} [Category B] [MonoidalCategory B]
    {a b c ab bc abc a' b' c' ab' bc' abc' : B} (na : a ≅ a') (nb : b ≅ b') (nc : c ≅ c')
    (nab : ab ≅ ab') (nbc : bc ≅ bc') (nabc : abc ≅ abc') (x : b ⊗ c ⟶ bc) (z : a ⊗ bc ⟶ abc)
    (u : a ⊗ b ⟶ ab) (w : ab ⊗ c ⟶ abc) (h : (α_ a b c).hom ≫ a ◁ x ≫ z = u ▷ c ≫ w) :
    (α_ a' b' c').hom ≫ a' ◁ ((nb.inv ⊗ₘ nc.inv) ≫ x ≫ nbc.hom) ≫
        (na.inv ⊗ₘ nbc.inv) ≫ z ≫ nabc.hom =
      ((na.inv ⊗ₘ nb.inv) ≫ u ≫ nab.hom) ▷ c' ≫ (nab.inv ⊗ₘ nc.inv) ≫ w ≫ nabc.hom := by
  have hl : a' ◁ ((nb.inv ⊗ₘ nc.inv) ≫ x ≫ nbc.hom) ≫ (na.inv ⊗ₘ nbc.inv) =
      (na.inv ⊗ₘ (nb.inv ⊗ₘ nc.inv)) ≫ a ◁ x := by
    simp [← id_tensorHom, tensorHom_comp_tensorHom]
  have hr : ((na.inv ⊗ₘ nb.inv) ≫ u ≫ nab.hom) ▷ c' ≫ (nab.inv ⊗ₘ nc.inv) =
      ((na.inv ⊗ₘ nb.inv) ⊗ₘ nc.inv) ≫ u ▷ c := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Iso.hom_inv_id,
      Category.id_comp, Category.comp_id]
  rw [reassoc_of% hl, reassoc_of% hr, ← associator_naturality_assoc, reassoc_of% h]

/-- A left unit law moved along identifications of the edges. -/
theorem conjugate_leftUnitor {B : Type*} [Category B] [MonoidalCategory B] {a a' d d' : B}
    (na : a ≅ a') (nd : d ≅ d') (β : 𝟙_ B ⟶ d) (c : d ⊗ a ⟶ a) (h : (λ_ a).hom = β ▷ a ≫ c) :
    (λ_ a').hom = (β ≫ nd.hom) ▷ a' ≫ (nd.inv ⊗ₘ na.inv) ≫ c ≫ na.hom := by
  have h' : (β ≫ nd.hom) ▷ a' ≫ (nd.inv ⊗ₘ na.inv) = (𝟙_ B) ◁ na.inv ≫ β ▷ a := by
    simp [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]
  rw [reassoc_of% h', ← reassoc_of% h, leftUnitor_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- A right unit law moved along identifications of the edges. -/
theorem conjugate_rightUnitor {B : Type*} [Category B] [MonoidalCategory B] {a a' d d' : B}
    (na : a ≅ a') (nd : d ≅ d') (β : 𝟙_ B ⟶ d) (c : a ⊗ d ⟶ a) (h : (ρ_ a).hom = a ◁ β ≫ c) :
    (ρ_ a').hom = a' ◁ (β ≫ nd.hom) ≫ (na.inv ⊗ₘ nd.inv) ≫ c ≫ na.hom := by
  have h' : a' ◁ (β ≫ nd.hom) ≫ (na.inv ⊗ₘ nd.inv) = na.inv ▷ 𝟙_ B ≫ a ◁ β := by
    simp [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]
  rw [reassoc_of% h', ← reassoc_of% h, rightUnitor_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- A conjugate of a cone is a cone. -/
theorem unit_composite {B : Type*} [Category B] {o c c' d d' : B} (u : o ⟶ c) (u' : o ⟶ c')
    (k : c ⟶ d) (k' : c' ⟶ d') {m : c ⟶ c'} {q : d ⟶ d'} (hu : u' = u ≫ m)
    (hk : m ≫ k' = k ≫ q) : 𝟙 o ≫ u' ≫ k' = (u ≫ k) ≫ q := by
  rw [hu, Category.id_comp, Category.assoc, hk, Category.assoc]

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} (y : Y.Obj)

/-- The homotopy categories of the chains of endomorphisms. -/
def chainCats : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj a := Cat.of (hoCat (endChainSpace Y y a.unop))
  map φ := (hoCat.map (endChainsMap y φ.unop)).toCatHom
  map_id a := by
    refine Cat.Hom.ext ?_
    exact (congrArg hoCat.map ((endChains Y y).map_id a)).trans (hoCat.map_id _)
  map_comp φ ψ := by
    refine Cat.Hom.ext ?_
    exact (congrArg hoCat.map ((endChains Y y).map_comp φ ψ)).trans (hoCat.map_comp _ _)

/-- The last edge, read through the chains of length one. -/
theorem edgeArrow_eq {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    edgeArrow Y y f = hoCat.map (endChainsMap y f) ⋙ hoCat.map (endChainsOneToHom y) :=
  hoCat.map_comp _ _

/-- Arrows are chains of length one. -/
theorem isEquivalence_map_endChainsOneToHom :
    (hoCat.map (endChainsOneToHom y)).IsEquivalence := by
  have h := isEquivalence_edgeSingle y
  rwa [edgeArrow_eq, show endChainsMap y (𝟙 ⦋1⦌) = 𝟙 _ from (endChains Y y).map_id (op ⦋1⦌),
    hoCat.map_id, Functor.id_comp] at h

/-- An equivalence to a triple product may be rotated. -/
theorem isEquivalence_prod'_rotate {C D : Type u} [Category.{u} C] [Category.{u} D]
    (A B G : C ⥤ D) [(A.prod' (B.prod' G)).IsEquivalence] :
    (B.prod' (G.prod' A)).IsEquivalence :=
  Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
    A.prod' (B.prod' G) ⋙ CategoryTheory.Prod.swap D (D × D) ⋙
      (CategoryTheory.prod.associativity D D D).functor ≅ B.prod' (G.prod' A))

/-- The objects of two functors that differ by the equivalence with arrows. -/
theorem edgeArrow_obj {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) (T : hoCat (endChainSpace Y y a)) :
    (edgeArrow Y y f).obj T =
      (hoCat.map (endChainsOneToHom y)).obj ((hoCat.map (endChainsMap y f)).obj T) :=
  Functor.congr_obj (edgeArrow_eq y f) T

/-- The components of an isomorphism in a product. -/
theorem isos_of_prod {C D : Type u} [Category.{u} C] [Category.{u} D] {p q : C × D} (e : p ≅ q) :
    Nonempty (p.1 ≅ q.1) ∧ Nonempty (p.2 ≅ q.2) :=
  ⟨⟨(CategoryTheory.Prod.fst C D).mapIso e⟩, ⟨(CategoryTheory.Prod.snd C D).mapIso e⟩⟩

variable (hY : IsCompleteNFoldSegal Y)

include hY

/-- Chains of two are pairs of chains of one. -/
theorem isEquivalence_of_edgePair
    (F : hoCat (endChainSpace Y y ⦋2⦌) ⥤
      hoCat (endChainSpace Y y ⦋1⦌) × hoCat (endChainSpace Y y ⦋1⦌))
    (hF : F = (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3)))).prod'
      (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3))))) : F.IsEquivalence := by
  subst hF
  have h := isEquivalence_edgePair y hY
  rw [edgePair, edgeArrow_eq, edgeArrow_eq] at h
  have := isEquivalence_map_endChainsOneToHom y
  let S := hoCat.map (endChainsOneToHom y)
  have : (S.prod S).IsEquivalence :=
    (S.asEquivalence.prod S.asEquivalence).isEquivalence_functor
  have : ((hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3)))).prod'
      (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3)))) ⋙ S.prod S).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (F := (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3))) ⋙ S).prod'
        (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3))) ⋙ S))
      (NatIso.ofComponents (fun _ => Iso.refl _))
  exact Functor.isEquivalence_of_comp_right _ (S.prod S)

/-- Chains of three are triples of chains of one, the last first. -/
theorem isEquivalence_spineThree :
    ((hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3) ≫
        SimplexCategory.δ (0 : Fin 4)))).prod'
      ((hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3) ≫
          SimplexCategory.δ (0 : Fin 4)))).prod'
        (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3) ≫
          SimplexCategory.δ (3 : Fin 4)))))).IsEquivalence := by
  have h := isEquivalence_edgeTriple y hY
  rw [edgeArrow_eq, edgeArrow_eq, edgeArrow_eq] at h
  have := isEquivalence_map_endChainsOneToHom y
  let S := hoCat.map (endChainsOneToHom y)
  have h' := isEquivalence_prod'_rotate
    (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))) ⋙ S)
    (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))) ⋙ S)
    (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))) ⋙ S)
  have : (S.prod (S.prod S)).IsEquivalence :=
    (S.asEquivalence.prod (S.asEquivalence.prod S.asEquivalence)).isEquivalence_functor
  let F := (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4)))).prod'
    ((hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.δ (0 : Fin 4)))).prod'
      (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)))))
  have : (F ⋙ S.prod (S.prod S)).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (F := (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3) ≫
          SimplexCategory.δ (0 : Fin 4))) ⋙ S).prod'
        ((hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3) ≫
            SimplexCategory.δ (0 : Fin 4))) ⋙ S).prod'
          (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3) ≫
            SimplexCategory.δ (3 : Fin 4))) ⋙ S)))
      (G := F ⋙ S.prod (S.prod S)) (NatIso.ofComponents (fun _ => Iso.refl _))
  exact Functor.isEquivalence_of_comp_right F (S.prod (S.prod S))

omit hY in
/-- A chain of one with the arrow of an edge of an image is that edge. -/
theorem nonempty_iso_of_edgeArrow (f : ⦋1⦌ ⟶ ⦋3⦌) (v : hoCat (endChainSpace Y y ⦋1⦌))
    (W : hoCat (endChainSpace Y y ⦋4⦌))
    (i : (edgeArrow Y y f).obj
        ((hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 5)))).obj W) ≅
      (hoCat.map (endChainsOneToHom y)).obj v) :
    Nonempty ((hoCat.map (endChainsMap y (f ≫ SimplexCategory.δ (0 : Fin 5)))).obj W ≅ v) :=
  haveI := isEquivalence_map_endChainsOneToHom y
  ⟨(hoCat.map (endChainsOneToHom y)).preimageIso
    (eqToIso ((edgeArrow_obj y (f ≫ SimplexCategory.δ (0 : Fin 5)) W).symm.trans
      (edgeArrow_obj_map (f := f) (SimplexCategory.δ (0 : Fin 5)) rfl W)) ≪≫ i)⟩

/-- Every four chains of one are the edges of a chain of four. -/
theorem exists_chainFour (w x z t : hoCat (endChainSpace Y y ⦋1⦌)) :
    ∃ W : hoCat (endChainSpace Y y ⦋4⦌),
    Nonempty ((hoCat.map (endChainsMap y ((SimplexCategory.δ (0 : Fin 3) ≫
        SimplexCategory.δ (0 : Fin 4)) ≫ SimplexCategory.δ (0 : Fin 5)))).obj W ≅ w) ∧
    Nonempty ((hoCat.map (endChainsMap y ((SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.δ (0 : Fin 4)) ≫ SimplexCategory.δ (0 : Fin 5)))).obj W ≅ x) ∧
    Nonempty ((hoCat.map (endChainsMap y ((SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.δ (0 : Fin 4)) ≫ SimplexCategory.δ (4 : Fin 5)))).obj W ≅ z) ∧
    Nonempty ((hoCat.map (endChainsMap y ((SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.δ (3 : Fin 4)) ≫ SimplexCategory.δ (4 : Fin 5)))).obj W ≅ t) := by
  have h := isEquivalence_edgeQuadruple y hY
  have := isEquivalence_map_endChainsOneToHom y
  let S := hoCat.map (endChainsOneToHom y)
  obtain ⟨W, ⟨e⟩⟩ := h.essSurj.mem_essImage (S.obj t, S.obj z, S.obj w, S.obj x)
  obtain ⟨e', rest⟩ := isos_of_prod e
  obtain ⟨rest⟩ := rest
  obtain ⟨ez, rest⟩ := isos_of_prod rest
  obtain ⟨rest⟩ := rest
  obtain ⟨⟨ew⟩, ⟨ex⟩⟩ := isos_of_prod rest
  obtain ⟨e'⟩ := e'
  obtain ⟨ez⟩ := ez
  refine ⟨W, nonempty_iso_of_edgeArrow y _ w W ew, nonempty_iso_of_edgeArrow y _ x W ex, ?_, ?_⟩
  · rw [show (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) ≫
        SimplexCategory.δ (4 : Fin 5) =
      (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) ≫
        SimplexCategory.δ (0 : Fin 5) from ChainDiagram.edge_ext rfl rfl]
    exact nonempty_iso_of_edgeArrow y _ z W ez
  · rw [show (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) ≫
        SimplexCategory.δ (4 : Fin 5) = SimplexCategory.mkOfSucc (0 : Fin 4) from
      ChainDiagram.edge_ext rfl rfl]
    exact ⟨S.preimageIso (eqToIso (edgeArrow_obj y _ W).symm ≪≫ e')⟩

/-- The chain diagram of the endomorphisms of `y`. -/
def endChainDiagram : ChainDiagram.{u, u} where
  diagram := chainCats y
  nonempty_zero := ⟨hoCat.mk (idChain Y y ⦋0⦌)⟩
  unique_zero W W' :=
    ⟨@uniqueOfSubsingleton _ (subsingleton_hom_chainZero y hY.1 W W')
      (nonempty_hom_chainZero y hY.1 W W').some⟩
  segal_two := by
    let F := (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 3)))).prod'
      (hoCat.map (endChainsMap y (SimplexCategory.δ (2 : Fin 3))))
    exact isEquivalence_of_edgePair y hY F rfl
  essSurj_three := (isEquivalence_spineThree y hY).essSurj
  full_three := (isEquivalence_spineThree y hY).full
  exists_four := exists_chainFour y hY

omit hY in
/-- The comparison of arrows with chains of one. -/
def fromArrow : hoCat (Y.homSpace y y) ⥤ hoCat (endChainSpace Y y ⦋1⦌) :=
  haveI := isEquivalence_map_endChainsOneToHom y
  (hoCat.map (endChainsOneToHom y)).inv

omit hY in
/-- The comparison of arrows with chains of one is an equivalence. -/
theorem isEquivalence_fromArrow : (fromArrow y).IsEquivalence :=
  haveI := isEquivalence_map_endChainsOneToHom y
  (hoCat.map (endChainsOneToHom y)).asEquivalence.symm.isEquivalence_functor

omit hY in
/-- An edge is the value at that edge. -/
def edgeValueIso {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    hoCat.map (endChainsMap y f) ≅ edgeFunctor Y y (fromArrow y) f :=
  haveI := isEquivalence_map_endChainsOneToHom y
  (hoCat.map (endChainsMap y f)).rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft _ (hoCat.map (endChainsOneToHom y)).asEquivalence.unitIso ≪≫
      eqToIso (by
        rw [edgeFunctor, chainEdge, hoCat.map_comp]
        rfl)

omit hY in
/-- The edge of an image, as a chain of one. -/
theorem map_endChainsMap_obj {a b : SimplexCategory} (φ : b ⟶ a) {f : ⦋1⦌ ⟶ b} {c : ⦋1⦌ ⟶ a}
    (h : f ≫ φ = c) (T : hoCat (endChainSpace Y y a)) :
    (hoCat.map (endChainsMap y f)).obj ((hoCat.map (endChainsMap y φ)).obj T) =
      (hoCat.map (endChainsMap y c)).obj T := by
  subst h
  exact (Functor.congr_obj (hoCat.map_comp _ _) T).symm.trans
    (Functor.congr_obj (congrArg hoCat.map ((endChains Y y).map_comp φ.op f.op).symm) T)

omit hY in
/-- The values at edges are compatible with maps of chains. -/
theorem edgeValueIso_comp {a b : SimplexCategory} (φ : b ⟶ a) {f : ⦋1⦌ ⟶ b} {c : ⦋1⦌ ⟶ a}
    (h : f ≫ φ = c) (T : hoCat (endChainSpace Y y a)) :
    ((edgeValueIso y c).app T).hom ≫ (edgeCompIso Y y (fromArrow y) φ h T).hom =
      eqToHom (map_endChainsMap_obj y φ h T).symm ≫
        ((edgeValueIso y f).app ((hoCat.map (endChainsMap y φ)).obj T)).hom := by
  have aux : ∀ {C : Type u} [Category.{u} C] {K : C ⥤ C} (η : 𝟭 C ≅ K) {x z : C} (hxz : x = z)
      {U V : C} (h₁ : K.obj x = U) (h₂ : U = V) (h₃ : K.obj z = V),
      η.hom.app x ≫ eqToHom h₁ ≫ eqToHom h₂ = eqToHom hxz ≫ η.hom.app z ≫ eqToHom h₃ := by
    intro C _ K η x z hxz U V h₁ h₂ h₃
    subst hxz h₁ h₂
    simp
  have := isEquivalence_map_endChainsOneToHom y
  simp only [edgeValueIso, edgeCompIso, Iso.app_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.rightUnitor_inv_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    eqToIso.hom, eqToHom_app, Category.id_comp, Category.assoc]
  exact aux _ _ _ _ _

/-- Composition makes the chains of one monoidal. -/
@[implicit_reducible]
def endMonoidal : MonoidalCategory (hoCat (endChainSpace Y y ⦋1⦌)) :=
  (endChainDiagram y hY).monoidalCategory

/-- Composition is the product of the values at the two sides of a chain of two. -/
def endTensorIso : letI := endMonoidal y hY
    (edgeFunctor Y y (fromArrow y) (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y (fromArrow y) (SimplexCategory.δ (2 : Fin 3))) ⋙
          tensor (hoCat (endChainSpace Y y ⦋1⦌)) ≅
      edgeFunctor Y y (fromArrow y) (SimplexCategory.δ (1 : Fin 3)) :=
  letI := endMonoidal y hY
  NatIso.ofComponents (fun T =>
    MonoidalCategory.tensorIso ((edgeValueIso y (SimplexCategory.δ (0 : Fin 3))).app T).symm
        ((edgeValueIso y (SimplexCategory.δ (2 : Fin 3))).app T).symm ≪≫
      ChainDiagram.compIso (P := endChainDiagram y hY) (𝟙 ⦋2⦌)
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T ≪≫
        (edgeValueIso y (SimplexCategory.δ (1 : Fin 3))).app T)
    (fun {T T'} f => by
      have h₀ := (edgeValueIso y (SimplexCategory.δ (0 : Fin 3))).inv.naturality f
      have h₂ := (edgeValueIso y (SimplexCategory.δ (2 : Fin 3))).inv.naturality f
      have h₁ := (edgeValueIso y (SimplexCategory.δ (1 : Fin 3))).hom.naturality f
      have hc := ChainDiagram.compIso_naturality (P := endChainDiagram y hY) (𝟙 ⦋2⦌)
        (p := SimplexCategory.δ (0 : Fin 3)) (q := SimplexCategory.δ (2 : Fin 3))
        (r := SimplexCategory.δ (1 : Fin 3))
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) f
      exact natural_composite _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₂ hc h₁)

/-- The comparison at a triangle is the composition of the diagram at it. -/
theorem compositeIsoAt_endTensorIso {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a)) :
    letI := endMonoidal y hY
    (compositeIsoAt Y y (fromArrow y) (endTensorIso y hY) φ hp hq hr T).hom =
      (((edgeValueIso y p).app T).inv ⊗ₘ ((edgeValueIso y q).app T).inv) ≫
        (ChainDiagram.compIso (P := endChainDiagram y hY) φ hp hq hr T).hom ≫
          ((edgeValueIso y r).app T).hom := by
  let := endMonoidal y hY
  have hcomp := ChainDiagram.compIso_levelFunctor (P := endChainDiagram y hY) (𝟙 ⦋2⦌)
    (p := SimplexCategory.δ (0 : Fin 3)) (q := SimplexCategory.δ (2 : Fin 3))
    (r := SimplexCategory.δ (1 : Fin 3))
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) φ φ (Category.id_comp φ)
    hp hq hr hp hq hr T
  erw [ChainDiagram.cmp_hom_app, ChainDiagram.cmp_hom_app, ChainDiagram.cmp_hom_app] at hcomp
  have key := fun c c₀ => conjugate_composite
    (edgeCompIso Y y (fromArrow y) φ hp T) (edgeCompIso Y y (fromArrow y) φ hq T)
    (edgeCompIso Y y (fromArrow y) φ hr T)
    ((edgeValueIso y (SimplexCategory.δ (0 : Fin 3))).app
      ((hoCat.map (endChainsMap y φ)).obj T))
    ((edgeValueIso y (SimplexCategory.δ (2 : Fin 3))).app
      ((hoCat.map (endChainsMap y φ)).obj T))
    ((edgeValueIso y (SimplexCategory.δ (1 : Fin 3))).app
      ((hoCat.map (endChainsMap y φ)).obj T))
    ((edgeValueIso y p).app T) ((edgeValueIso y q).app T) ((edgeValueIso y r).app T) c c₀
    (map_endChainsMap_obj y φ hp T).symm (map_endChainsMap_obj y φ hq T).symm
    (map_endChainsMap_obj y φ hr T).symm
    (edgeValueIso_comp y φ hp T) (edgeValueIso_comp y φ hq T) (edgeValueIso_comp y φ hr T)
  refine Eq.trans ?_ (key (ChainDiagram.compIso (P := endChainDiagram y hY) φ hp hq hr T).hom
    (ChainDiagram.compIso (P := endChainDiagram y hY) (𝟙 ⦋2⦌) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) ((hoCat.map (endChainsMap y φ)).obj T)).hom ?_)
  · simp only [compositeIsoAt, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
      endTensorIso, Iso.app_hom]
    rfl
  · exact hcomp

/-- The unit is the degenerate edge. -/
def endUnitIso : letI := endMonoidal y hY
    (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ (hoCat (endChainSpace Y y ⦋1⦌))) ≅
      edgeFunctor Y y (fromArrow y) (SimplexCategory.σ (0 : Fin 1)) :=
  letI := endMonoidal y hY
  NatIso.ofComponents (fun W =>
    ((endChainDiagram y hY).pr (SimplexCategory.σ (0 : Fin 1))).mapIso
        (ChainDiagram.zeroIso (endChainDiagram y hY).zeroObj W) ≪≫
      (edgeValueIso y (SimplexCategory.σ (0 : Fin 1))).app W)
    (fun {W W'} f => unit_composite _ _ _ _
      (m := ((endChainDiagram y hY).pr (SimplexCategory.σ (0 : Fin 1))).map f)
      ((congrArg ((endChainDiagram y hY).pr (SimplexCategory.σ (0 : Fin 1))).map
        (ChainDiagram.zero_hom_ext (P := endChainDiagram y hY)
          (ChainDiagram.zeroIso (endChainDiagram y hY).zeroObj W').hom
          ((ChainDiagram.zeroIso (endChainDiagram y hY).zeroObj W).hom ≫ f))).trans
        (Functor.map_comp _ _ _))
      ((edgeValueIso y (SimplexCategory.σ (0 : Fin 1))).hom.naturality f))

/-- The unit at a vertex of a chain is the degenerate edge there. -/
theorem endUnitIso_vertex {a : SimplexCategory} (i : ⦋0⦌ ⟶ a) {c : ⦋1⦌ ⟶ a}
    (hc : SimplexCategory.σ (0 : Fin 1) ≫ i = c) (T : hoCat (endChainSpace Y y a)) :
    letI := endMonoidal y hY
    (endUnitIso y hY).hom.app ((hoCat.map (endChainsMap y i)).obj T) ≫
        (edgeCompIso Y y (fromArrow y) i hc T).inv =
      (ChainDiagram.baseIso (P := endChainDiagram y hY) i hc T).hom ≫
        ((edgeValueIso y c).app T).hom := by
  let := endMonoidal y hY
  refine (Iso.comp_inv_eq _).2 (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (edgeValueIso_comp y i hc T)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_ (congrArg (fun h => (_ ≫ h) ≫ _) (ChainDiagram.cmp_hom_app
    (P := endChainDiagram y hY) i (SimplexCategory.σ (0 : Fin 1)) hc T)).symm
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
    (Category.comp_id _))).symm

/-- The associator is read off chains of three. -/
theorem endAssociator_eq :
    letI := endMonoidal y hY
    ∀ T : hoCat (endChainSpace Y y ⦋3⦌),
    (α_ ((edgeFunctor Y y (fromArrow y)
        (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T)
        ((edgeFunctor Y y (fromArrow y)
            (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T)
        ((edgeFunctor Y y (fromArrow y)
            (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).obj T)).hom ≫
      ((edgeFunctor Y y (fromArrow y)
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T ◁
        (compositeIsoAt Y y (fromArrow y) (endTensorIso y hY) (SimplexCategory.δ (3 : Fin 4))
          (p := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (by ext i; fin_cases i <;> rfl) rfl rfl T).hom) ≫
        (compositeIsoAt Y y (fromArrow y) (endTensorIso y hY) (SimplexCategory.δ (1 : Fin 4))
          (p := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (q := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom =
    ((compositeIsoAt Y y (fromArrow y) (endTensorIso y hY) (SimplexCategory.δ (0 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          rfl rfl rfl T).hom ▷
        (edgeFunctor Y y (fromArrow y)
            (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).obj T) ≫
      (compositeIsoAt Y y (fromArrow y) (endTensorIso y hY) (SimplexCategory.δ (2 : Fin 4))
          (p := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T).hom := by
  let := endMonoidal y hY
  intro T
  rw [compositeIsoAt_endTensorIso, compositeIsoAt_endTensorIso, compositeIsoAt_endTensorIso,
    compositeIsoAt_endTensorIso]
  refine conjugate_associator
    ((edgeValueIso y (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).app T)
    ((edgeValueIso y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).app T)
    ((edgeValueIso y (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).app T)
    ((edgeValueIso y (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).app T)
    ((edgeValueIso y (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).app T)
    ((edgeValueIso y (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))).app T)
    _ _ _ _ ?_
  exact ChainDiagram.assocIso_eq (P := endChainDiagram y hY) (𝟙 ⦋3⦌)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    T

/-- The left unitor is read off degenerate chains. -/
theorem endLeftUnitor_eq :
    letI := endMonoidal y hY
    ∀ T : hoCat (endChainSpace Y y ⦋1⦌),
    (λ_ ((edgeFunctor Y y (fromArrow y) (𝟙 ⦋1⦌)).obj T)).hom =
      (((endUnitIso y hY).hom.app
        ((hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 2)))).obj T) ≫
          (edgeCompIso Y y (fromArrow y) (SimplexCategory.δ (0 : Fin 2)) rfl T).inv) ▷
            (edgeFunctor Y y (fromArrow y) (𝟙 ⦋1⦌)).obj T) ≫
        (compositeIsoAt Y y (fromArrow y) (endTensorIso y hY) (SimplexCategory.σ (1 : Fin 2))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom := by
  let := endMonoidal y hY
  intro T
  rw [compositeIsoAt_endTensorIso, endUnitIso_vertex]
  refine conjugate_leftUnitor ((edgeValueIso y _).app T) ((edgeValueIso y _).app T) _ _ ?_
  exact ChainDiagram.leftIso_eq (P := endChainDiagram y hY) (φ := SimplexCategory.σ (1 : Fin 2))
    (i := SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) (Category.comp_id _) (Category.comp_id _)
    _ _ _ T

/-- The right unitor is read off degenerate chains. -/
theorem endRightUnitor_eq :
    letI := endMonoidal y hY
    ∀ T : hoCat (endChainSpace Y y ⦋1⦌),
    (ρ_ ((edgeFunctor Y y (fromArrow y) (𝟙 ⦋1⦌)).obj T)).hom =
      ((edgeFunctor Y y (fromArrow y) (𝟙 ⦋1⦌)).obj T ◁
          ((endUnitIso y hY).hom.app
            ((hoCat.map (endChainsMap y (SimplexCategory.δ (1 : Fin 2)))).obj T) ≫
            (edgeCompIso Y y (fromArrow y) (SimplexCategory.δ (1 : Fin 2)) rfl T).inv)) ≫
        (compositeIsoAt Y y (fromArrow y) (endTensorIso y hY) (SimplexCategory.σ (0 : Fin 2))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom := by
  let := endMonoidal y hY
  intro T
  rw [compositeIsoAt_endTensorIso, endUnitIso_vertex]
  refine conjugate_rightUnitor ((edgeValueIso y _).app T) ((edgeValueIso y _).app T) _ _ ?_
  exact ChainDiagram.rightIso_eq (P := endChainDiagram y hY) (φ := SimplexCategory.σ (0 : Fin 2))
    (i := SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) (Category.comp_id _) (Category.comp_id _)
    _ _ _ T

/-- The chains of one under composition are the category of endomorphisms of `y`. -/
def endComparisonsOfChains :
    letI := endMonoidal y hY
    EndComparisons Y y (hoCat (endChainSpace Y y ⦋1⦌)) :=
  letI := endMonoidal y hY
  { realize := fromArrow y
    isEquivalence := isEquivalence_fromArrow y
    tensorIso := endTensorIso y hY
    unitIso := endUnitIso y hY
    associator_eq := endAssociator_eq y hY
    leftUnitor_eq := endLeftUnitor_eq y hY
    rightUnitor_eq := endRightUnitor_eq y hY }

include hY in
/-- Every object of a complete fold Segal space has a category of endomorphisms. -/
theorem exists_endComparisons :
    ∃ (B : Type u) (_ : Category.{u} B) (_ : MonoidalCategory B),
      Nonempty (EndComparisons Y y B) :=
  ⟨_, inferInstance, endMonoidal y hY, ⟨endComparisonsOfChains y hY⟩⟩

end HigherFusion
