import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The universal property of localizations of simplicial sets

Let `i : X ⟶ L` be a localization of a simplicial set at a class `S` of edges, with `L` a
quasicategory, in the sense of the homotopy categories of maps.  Then for every quasicategory `E`
restriction along `i` is an equivalence of quasicategories from the maps `L ⟶ E` to the full
simplicial subset of the maps `X ⟶ E` that invert `S`.

## Main results

* `InfinityCat.exists_isEquivalence_restriction`.
* `InfinityCat.isLocalizationAt_iff_isEquivalence_restriction`: this universal property
  characterises the localizations between quasicategories.

See more: Lurie, *Higher algebra*, Definition 1.3.4.1.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

variable {A B X L E : SSet.{u}}

/-- Exchange of the two variables of a map into a complex of maps. -/
def swapVariables (h : A ⟶ (ihom B).obj E) : B ⟶ (ihom A).obj E :=
  curry ((β_ A B).hom ≫ uncurry h)

theorem swapVariables_swapVariables (h : A ⟶ (ihom B).obj E) :
    swapVariables (swapVariables h) = h := by
  simp [swapVariables]

theorem swapVariables_comp_pre (i : X ⟶ L) (h : A ⟶ (ihom L).obj E) :
    swapVariables (h ≫ (pre i).app E) = i ≫ swapVariables h := by
  apply uncurry_injective
  simp [swapVariables, uncurry_natural_left]
  rw [uncurry_eq, ← MonoidalCategory.whisker_exchange_assoc]

theorem natEquiv_swapVariables {f g : A ⟶ (ihom B).obj E} (h : NatEquiv f g) :
    NatEquiv (swapVariables f) (swapVariables g) :=
  natEquiv_curry (natEquiv_comp_left _ (natEquiv_uncurry h))

/-- An edge between two vertices in `P` lies in the full simplicial subset on `P`. -/
theorem mem_fullSubcomplex_of_edge {P : Set (X _⦋0⦌)} {a b : X _⦋0⦌} (g : Edge a b) (ha : a ∈ P)
    (hb : b ∈ P) : g.edge ∈ (fullSubcomplex X P).obj (op ⦋1⦌) := by
  intro w
  obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero w
  fin_cases j
  · have hg : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op g.edge ∈ P := by
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))]
      exact g.src_eq.symm ▸ ha
    exact hg
  · have hg : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op g.edge ∈ P := by
      rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))]
      exact g.tgt_eq.symm ▸ hb
    exact hg

/-- An edge of a full simplicial subset is invertible if it is invertible in the whole simplicial
set. -/
theorem isInvertibleEdge_fullSubcomplex {P : Set (X _⦋0⦌)}
    (e : (fullSubcomplex X P : SSet.{u}) _⦋1⦌)
    (h : IsInvertibleEdge (Edge.mk' e.1)) : IsInvertibleEdge (Edge.mk' e) := by
  obtain ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩ := h
  have hP : ∀ j : Fin 2, X.δ j e.1 ∈ P := fun j => e.2 _
  have h₀ := mem_fullSubcomplex_of_edge g (hP 0) (hP 1)
  have h₁ := mem_fullSubcomplex_of_edge l (hP 0) (hP 1)
  refine ⟨Edge.mk ⟨g.edge, h₀⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq),
    Edge.mk ⟨l.edge, h₁⟩ (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq),
    ⟨Edge.CompStruct.mk ⟨cg.simplex, CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero P _
      (cg.d₂ ▸ e.2) (cg.d₀ ▸ h₀)⟩ (Subtype.ext cg.d₂) (Subtype.ext cg.d₀) (Subtype.ext cg.d₁)⟩,
    ⟨Edge.CompStruct.mk ⟨cl.simplex, CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero P _
      (cl.d₂ ▸ h₁) (cl.d₀ ▸ e.2)⟩ (Subtype.ext cl.d₂) (Subtype.ext cl.d₀) (Subtype.ext cl.d₁)⟩⟩

/-- Maps into a full simplicial subset are naturally equivalent if their composites with its
inclusion are. -/
theorem areNaturallyEquivalent_of_comp_ι {P : Set (X _⦋0⦌)}
    {f g : A ⟶ (fullSubcomplex X P : SSet.{u})}
    (h : AreNaturallyEquivalent (f ≫ (fullSubcomplex X P).ι) (g ≫ (fullSubcomplex X P).ι)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hle : Subcomplex.range H ≤ fullSubcomplex X P := by
    refine range_le_fullSubcomplex H fun x => ?_
    obtain ⟨a, t⟩ := x
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · have h := congrArg (fun φ : A ⟶ X => φ.app _ a) h₀
      exact h ▸ (vertex_mem_fullSubcomplex_iff _).1 (f.app _ a).2
    · have h := congrArg (fun φ : A ⟶ X => φ.app _ a) h₁
      exact h ▸ (vertex_mem_fullSubcomplex_iff _).1 (g.app _ a).2
  refine ⟨Subcomplex.lift H hle, ?_, ?_, fun a => isInvertibleEdge_fullSubcomplex _ (hH a)⟩
  · rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι, h₁]

/-- For a localization `i : X ⟶ L` at `S` with `L` a quasicategory and every quasicategory `E`,
restriction along `i` is an equivalence from the maps `L ⟶ E` to the maps `X ⟶ E` that invert
`S`. -/
theorem exists_isEquivalence_restriction [Quasicategory L] [Quasicategory E]
    {S : X _⦋1⦌ → Prop} {i : X ⟶ L} (hi : IsLocalizationAt S i) :
    ∃ P : (ihom L).obj E ⟶ (fullSubcomplex ((ihom X).obj E)
        {G | InvertsEdges S (homOfVertex G)} : SSet.{u}),
      P ≫ (fullSubcomplex _ _).ι = (pre i).app E ∧ IsEquivalence P := by
  set F := fullSubcomplex ((ihom X).obj E) {G | InvertsEdges S (homOfVertex G)}
  have hle : Subcomplex.range ((pre i).app E) ≤ F := by
    refine range_le_fullSubcomplex _ fun w e he => ?_
    rw [homOfVertex_pre_app_vertex]
    exact isInvertibleEdge_app (homOfVertex w) (hi.1 e he)
  let P : (ihom L).obj E ⟶ (F : SSet.{u}) := Subcomplex.lift ((pre i).app E) hle
  have hP : P ≫ F.ι = (pre i).app E := Subcomplex.lift_ι _ _
  have hinv : ∀ e, S e → ((ihom (F : SSet.{u})).obj E).IsInvertibleEdge
      ((swapVariables F.ι).app _ e) := fun e he => isInvertibleEdge_of_components _ fun k => by
    have hk := (vertex_mem_fullSubcomplex_iff _).1 k.2
    refine Eq.subst (motive := fun z => E.IsInvertibleEdge z) ?_ (hk e he)
    rw [homOfVertex, uncurry_eq, lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, comp_const]
    change _ = ((β_ (F : SSet.{u}) X).hom ≫ uncurry F.ι).app (op ⦋1⦌)
      ((F : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k, X.map (𝟙 _) e)
    rw [Functor.map_id_apply]
    rfl
  obtain ⟨ĝ, hĝ⟩ := exists_extension hi inferInstance (swapVariables F.ι) hinv
  let G : (F : SSet.{u}) ⟶ (ihom L).obj E := swapVariables ĝ
  have hG : NatEquiv (G ≫ (pre i).app E) F.ι := by
    rw [← swapVariables_swapVariables (G ≫ (pre i).app E), ← swapVariables_swapVariables F.ι,
      swapVariables_comp_pre, swapVariables_swapVariables]
    exact natEquiv_swapVariables hĝ
  have hGP : AreNaturallyEquivalent (G ≫ P) (𝟙 _) := by
    refine areNaturallyEquivalent_of_comp_ι (areNaturallyEquivalent_of_natEquiv ?_)
    rw [Category.assoc, hP, Category.id_comp]
    exact hG
  have hPG : NatEquiv (𝟙 ((ihom L).obj E)) (P ≫ G) := by
    rw [← swapVariables_swapVariables (𝟙 ((ihom L).obj E)),
      ← swapVariables_swapVariables (P ≫ G)]
    refine natEquiv_swapVariables (natEquiv_of_comp hi inferInstance ?_)
    rw [← swapVariables_comp_pre, ← swapVariables_comp_pre, Category.id_comp, Category.assoc]
    refine natEquiv_swapVariables (natEquiv_symm ?_)
    have := natEquiv_comp_left P hG
    rwa [hP] at this
  exact ⟨P, hP, inferInstance, inferInstance, G, areNaturallyEquivalent_of_natEquiv hPG, hGP⟩

/-- Vertices of a full simplicial subset are isomorphic in its homotopy category when they are
isomorphic in the homotopy category of the whole quasicategory. -/
theorem vertexIso_fullSubcomplex [Quasicategory X] {P : Set (X _⦋0⦌)}
    {a b : (fullSubcomplex X P : SSet.{u}) _⦋0⦌} (h : X.VertexIso a.1 b.1) :
    (fullSubcomplex X P : SSet.{u}).VertexIso a b := by
  obtain ⟨m⟩ := h
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
  have hinv : X.IsInvertibleEdge ε.edge := by
    rw [isInvertibleEdge_iff_isIso_homMk, hε]
    exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
  have hmem : ε.edge ∈ (fullSubcomplex X P).obj (op ⦋1⦌) := mem_fullSubcomplex_of_edge ε
    ((vertex_mem_fullSubcomplex_iff _).1 a.2) ((vertex_mem_fullSubcomplex_iff _).1 b.2)
  exact nonempty_hoIso_of_edge (Edge.mk ⟨ε.edge, hmem⟩ (Subtype.ext ε.src_eq)
      (Subtype.ext ε.tgt_eq))
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (X := (fullSubcomplex X P : SSet.{u}))
      ⟨ε.edge, hmem⟩) rfl (isInvertibleEdge_fullSubcomplex ⟨ε.edge, hmem⟩ (isInvertibleEdge_mk' hinv)))

/-- Naturally equivalent maps of quasicategories have isomorphic values at every vertex. -/
theorem vertexIso_app_of_areNaturallyEquivalent [Quasicategory A] [Quasicategory B]
    {f g : A ⟶ B} (h : AreNaturallyEquivalent f g) (a : A _⦋0⦌) :
    B.VertexIso (f.app _ a) (g.app _ a) :=
  nonempty_hoIso_app_of_diagramVertex (natEquiv_of_areNaturallyEquivalent h) a

/-- A map of quasicategories is a localization at `S` if and only if it inverts `S` and for every
quasicategory `E` restriction along it is an equivalence from the maps out of its target to the
maps out of its source that invert `S`. -/
theorem isLocalizationAt_iff_isEquivalence_restriction [Quasicategory X] [Quasicategory L]
    {S : X _⦋1⦌ → Prop} {i : X ⟶ L} :
    IsLocalizationAt S i ↔ InvertsEdges S i ∧ ∀ (E : SSet.{u}) [Quasicategory E],
      ∃ P : (ihom L).obj E ⟶ (fullSubcomplex ((ihom X).obj E)
          {G | InvertsEdges S (homOfVertex G)} : SSet.{u}),
        P ≫ (fullSubcomplex _ _).ι = (pre i).app E ∧ IsEquivalence P := by
  refine ⟨fun hi => ⟨hi.1, fun E _ => exists_isEquivalence_restriction hi⟩, fun ⟨hS, hQ⟩ => ?_⟩
  have hext : ∀ (E : SSet.{u}) [Quasicategory E] (f : X ⟶ E), InvertsEdges S f →
      ∃ g : L ⟶ E, NatEquiv (i ≫ g) f := by
    intro E _ f hf
    obtain ⟨P, hP, -, -, G, -, hGP⟩ := hQ E
    let v : (fullSubcomplex ((ihom X).obj E) {G | InvertsEdges S (homOfVertex G)} : SSet.{u}) _⦋0⦌ :=
      ⟨diagramVertex f, (vertex_mem_fullSubcomplex_iff _).2
        (show InvertsEdges S (homOfVertex (diagramVertex f)) by
          rwa [homOfVertex_diagramVertex_eq])⟩
    have h := nonempty_hoIso_map (fullSubcomplex ((ihom X).obj E) _).ι
      (vertexIso_app_of_areNaturallyEquivalent hGP v)
    refine ⟨homOfVertex (G.app _ v), (natEquiv_iff_vertexIso _ _).2 ?_⟩
    rw [← pre_app_diagramVertex, diagramVertex_homOfVertex_eq, ← hP]
    exact h
  have hinj : ∀ (E : SSet.{u}) [Quasicategory E] (f g : L ⟶ E),
      NatEquiv (i ≫ f) (i ≫ g) → NatEquiv f g := by
    intro E _ f g hfg
    obtain ⟨P, hP, -, -, G, hPG, -⟩ := hQ E
    have h' : ((ihom X).obj E).VertexIso (P.app _ (diagramVertex f)).1
        (P.app _ (diagramVertex g)).1 := by
      have hv : ∀ k : L ⟶ E, (P.app _ (diagramVertex k)).1 = diagramVertex (i ≫ k) := fun k => by
        rw [← pre_app_diagramVertex, ← hP]
        rfl
      rw [hv, hv]
      exact hfg
    obtain ⟨m⟩ := nonempty_hoIso_map G (vertexIso_fullSubcomplex h')
    obtain ⟨p⟩ := vertexIso_app_of_areNaturallyEquivalent hPG (diagramVertex f)
    obtain ⟨q⟩ := vertexIso_app_of_areNaturallyEquivalent hPG (diagramVertex g)
    exact ⟨p ≪≫ m ≪≫ q.symm⟩
  obtain ⟨L₀, i₀, hL₀, hi₀⟩ := InfinityCat.exists_isLocalizationAt S
  obtain ⟨e, he⟩ := exists_extension hi₀ ‹Quasicategory L› i hS
  obtain ⟨g, hg⟩ := hext L₀ i₀ hi₀.1
  have h₁ : NatEquiv (e ≫ g) (𝟙 L₀) := natEquiv_of_comp hi₀ hL₀ (by
    rw [Category.comp_id, ← Category.assoc]
    exact natEquiv_trans (natEquiv_comp_right he g) hg)
  have h₂ : NatEquiv (g ≫ e) (𝟙 L) := hinj L _ _ (by
    rw [Category.comp_id, ← Category.assoc]
    exact natEquiv_trans (natEquiv_comp_right hg e) he)
  exact isLocalizationAt_of_natEquiv ‹Quasicategory X› ‹Quasicategory L›
    (isLocalizationAt_comp_of_isEquivalence hi₀ ⟨hL₀, ‹Quasicategory L›, g,
      areNaturallyEquivalent_of_natEquiv (natEquiv_symm h₁),
      areNaturallyEquivalent_of_natEquiv h₂⟩) he

end InfinityCat
