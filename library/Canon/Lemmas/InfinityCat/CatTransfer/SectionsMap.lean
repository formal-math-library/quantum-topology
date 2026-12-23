import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianSectionsHomotopy
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace

/-!
# The coCartesian sections of equivalent coCartesian fibrations

A map over `K` that preserves coCartesian edges acts on the coCartesian sections over `K`,
commuting with the evaluations.  Naturally equivalent such maps act by naturally equivalent maps,
because a vertical homotopy of sections is an invertible edge of `Fun(K, X)`.  Hence coCartesian
fibrations that are equivalent over `K` have equivalent ∞-categories of coCartesian sections.

## Main results

* `InfinityCat.CatTransfer.isInvertibleEdge_curry_of_isVerticalHomotopy`
* `InfinityCat.CatTransfer.sectionsMap`, `InfinityCat.CatTransfer.sectionsMap_eval`
* `InfinityCat.CatTransfer.exists_isEquivalence_sectionsMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite


namespace InfinityCat.CatTransfer

open Straightening (IsVerticalHomotopy)

variable {K L X Y Z S : SSet.{u}}

/-- A vertical homotopy is an invertible edge of the simplicial set of maps. -/
theorem isInvertibleEdge_curry_of_isVerticalHomotopy {q : Y ⟶ S} (hq : IsCoCartesianFibration q)
    {b : L ⟶ S} {H : L ⊗ Δ[1] ⟶ Y} (hH : IsVerticalHomotopy q b H) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (MonoidalClosed.curry H))) := by
  have hM : Straightening.PreservesMarked (∅ : Set (L _⦋1⦌)) q H := by
    rintro ⟨a, j⟩ (ha | ⟨x, rfl⟩)
    · exact ha.elim
    · obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective j
      have hc := hH.component x
      obtain rfl | ⟨v, rfl⟩ : f = 𝟙 _ ∨ ∃ v, f = SimplexCategory.σ 0 ≫ v := by
        by_cases h : f.toOrderHom 0 = f.toOrderHom 1
        · refine Or.inr ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ (f.toOrderHom 0), ?_⟩
          ext i
          fin_cases i
          exacts [rfl, congrArg Fin.val h.symm]
        · refine Or.inl ?_
          have hv : ∀ a b : Fin 2, a ≤ b → ¬ a = b → a = 0 ∧ b = 1 := by decide
          obtain ⟨h₀, h₁⟩ := hv _ _ (f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) h
          ext i
          fin_cases i
          exacts [congrArg Fin.val h₀, congrArg Fin.val h₁]
      · refine (congrArg (IsCoCartesianEdge q) ?_).mp hc
        rw [component_eq]
        refine congrArg (H.app _) (Prod.ext ?_ ?_)
        · exact congrArg (fun r => L.map (Quiver.Hom.op r) x)
            (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
        · exact (Equiv.apply_symm_apply _ _).symm ▸ rfl
      · refine (congrArg (IsCoCartesianEdge q) ?_).mp
          (Straightening.isCoCartesianEdge_degenerateEdge hq
            (H.app _ (x, stdSimplex.objEquiv.symm v)))
        exact (σ_naturality_apply H (0 : Fin 1)
          ((x, stdSimplex.objEquiv.symm v) : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌)).symm
  have := Straightening.kanComplex_mapMarked (b := b) hq (∅ : Set (L _⦋1⦌))
  let z := Straightening.mapMarked.curry b q ∅ H hH.comp_eq hM
  have h := (Straightening.isInvertibleEdge_of_kan (Edge.mk' (SSet.yonedaEquiv z))).map
    (MonoidalClosed.curry (Straightening.mapMarked.ev b q (∅ : Set (L _⦋1⦌))))
  refine isInvertibleEdge_of_edge_eq ?_ h
  change (MonoidalClosed.curry (Straightening.mapMarked.ev b q (∅ : Set (L _⦋1⦌)))).app (op ⦋1⦌)
    (SSet.yonedaEquiv z) = SSet.yonedaEquiv (MonoidalClosed.curry H)
  rw [← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_left,
    Straightening.mapMarked.whiskerLeft_curry_ev]

variable {p : X ⟶ K} {q : Y ⟶ K} {r : Z ⟶ K}

/-- The coCartesian sections of a map over the whole base, as a simplicial set. -/
noncomputable abbrev Sections (p : X ⟶ K) : SSet.{u} :=
  coCartesianSections p (fst K (Δ[0] : SSet.{u}))

/-- The tautological family of coCartesian sections. -/
noncomputable abbrev family (p : X ⟶ K) : K ⊗ Sections p ⟶ X :=
  MonoidalClosed.uncurry ((coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _)

/-- The tautological family lies over the base. -/
theorem family_comp (p : X ⟶ K) : family p ≫ p = fst _ _ := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, coCartesianSectionsFamily_comp,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_fst]

/-- A simplex of `Fun(K, X)` over the identity, all of whose vertices preserve coCartesian edges,
gives one of the coCartesian sections. -/
theorem range_lift_le_coCartesianSections (p : X ⟶ K) (a : L ⟶ (ihom K).obj X)
    (ha : a ≫ (ihom K).map p = MonoidalClosed.curry (fst K L))
    (hv : ∀ (y : L _⦋0⦌) (e : K _⦋1⦌),
      IsCoCartesianEdge p (((homVertexEquiv K X).symm (a.app _ y)).app _ e)) :
    Subcomplex.range (lift a (stdSimplex.isTerminalObj₀.from L)) ≤
      coCartesianSections p (fst K (Δ[0] : SSet.{u})) := by
  rintro Δ _ ⟨y, rfl⟩
  refine ⟨?_, range_le_fullSubcomplex (P := {s | ∀ e : K _⦋1⦌,
    IsCoCartesianEdge p (((homVertexEquiv K X).symm s).app _ e)}) a hv Δ ⟨y, rfl⟩⟩
  have h : a ≫ (ihom K).map p = stdSimplex.isTerminalObj₀.from L ≫
      MonoidalClosed.curry (fst K (Δ[0] : SSet.{u})) := by
    rw [← MonoidalClosed.curry_natural_left, whiskerLeft_fst, ha]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) y

/-- The vertices of the family of coCartesian sections are coCartesian sections. -/
theorem isCoCartesianEdge_section (p : X ⟶ K) (s : Sections p _⦋0⦌) (e : K _⦋1⦌) :
    IsCoCartesianEdge p (((homVertexEquiv K X).symm
      (((coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _).app _ s)).app _ e) :=
  (vertex_mem_fullSubcomplex_iff _).1 s.2.2 e

/-- The range condition for the action of a map over the base on coCartesian sections. -/
theorem range_sectionsMap_le (F : X ⟶ Y) (hF : F ≫ q = p)
    (hFc : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (F.app _ a)) :
    Subcomplex.range (lift (((coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) ≫
      (ihom K).map F) (stdSimplex.isTerminalObj₀.from (Sections p))) ≤
      coCartesianSections q (fst K (Δ[0] : SSet.{u})) := by
  refine range_lift_le_coCartesianSections q _ ?_ fun s e => ?_
  · rw [Category.assoc, ← (ihom K).map_comp, hF, ← family_comp p,
      MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]
  · rw [NatTrans.comp_app_apply, homVertexEquiv_symm_map_app, NatTrans.comp_app_apply]
    exact hFc _ (isCoCartesianEdge_section p s e)

/-- The map of coCartesian sections given by a map over the base that preserves coCartesian
edges. -/
noncomputable def sectionsMap (F : X ⟶ Y) (hF : F ≫ q = p)
    (hFc : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (F.app _ a)) :
    Sections p ⟶ Sections q :=
  Subcomplex.lift _ (range_sectionsMap_le F hF hFc)

/-- The map of sections is composition with the map. -/
theorem sectionsMap_ι (F : X ⟶ Y) (hF : F ≫ q = p)
    (hFc : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (F.app _ a)) :
    sectionsMap F hF hFc ≫ (coCartesianSections q (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _ =
      (coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _ ≫ (ihom K).map F := by
  rw [sectionsMap, Subcomplex.lift_ι_assoc, lift_fst, Category.assoc]

/-- Maps into coCartesian sections over the whole base are determined by their families. -/
theorem sections_hom_ext {a b : L ⟶ Sections p}
    (h : a ≫ (coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _ =
      b ≫ (coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) : a = b := by
  rw [← cancel_mono (coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Evaluation commutes with the map of sections. -/
theorem sectionsMap_eval (F : X ⟶ Y) (hF : F ≫ q = p)
    (hFc : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (F.app _ a)) (k : K _⦋0⦌) :
    sectionsMap F hF hFc ≫ coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u})) k =
      coCartesianSectionsEval p (fst K (Δ[0] : SSet.{u})) k ≫ F := by
  rw [coCartesianSectionsEval, coCartesianSectionsEval, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, comp_lift_const_assoc,
    ← MonoidalClosed.uncurry_natural_left, sectionsMap_ι, Category.assoc]

/-- The identity acts as the identity. -/
theorem sectionsMap_id (p : X ⟶ K) :
    sectionsMap (p := p) (𝟙 X) (Category.id_comp p) (fun _ h => h) = 𝟙 (Sections p) := by
  refine sections_hom_ext ((sectionsMap_ι (𝟙 X) (Category.id_comp p) fun _ h => h).trans ?_)
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- A composite acts as the composite. -/
theorem sectionsMap_comp (F : X ⟶ Y) (hF : F ≫ q = p)
    (hFc : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (F.app _ a)) (G : Y ⟶ Z)
    (hG : G ≫ r = q) (hGc : ∀ a, IsCoCartesianEdge q a → IsCoCartesianEdge r (G.app _ a)) :
    sectionsMap (p := p) (q := r) (F ≫ G) (by rw [Category.assoc, hG, hF])
      (fun a ha => hGc _ (hFc a ha)) = sectionsMap F hF hFc ≫ sectionsMap G hG hGc := by
  refine sections_hom_ext ((sectionsMap_ι (F ≫ G) _ fun a ha => hGc _ (hFc a ha)).trans ?_)
  rw [Category.assoc, sectionsMap_ι, (ihom K).map_comp, reassoc_of% (sectionsMap_ι F hF hFc)]

/-- The end of a family of homotopies of sections. -/
theorem ι₀_comp_sectionsHomotopy (h : X ⊗ Δ[1] ⟶ Y) :
    ι₀ ≫ MonoidalClosed.curry ((α_ K (Sections p) Δ[1]).inv ≫ family p ▷ Δ[1] ≫ h) =
      ((coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) ≫
        (ihom K).map (ι₀ ≫ h) := by
  rw [← MonoidalClosed.curry_natural_left,
    show K ◁ (ι₀ : Sections p ⟶ _) ≫ (α_ K (Sections p) Δ[1]).inv ≫ family p ▷ Δ[1] ≫ h =
      family p ≫ ι₀ ≫ h from ?_,
    MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]
  rw [← ι₀_comp_assoc]
  rfl

/-- The other end of a family of homotopies of sections. -/
theorem ι₁_comp_sectionsHomotopy (h : X ⊗ Δ[1] ⟶ Y) :
    ι₁ ≫ MonoidalClosed.curry ((α_ K (Sections p) Δ[1]).inv ≫ family p ▷ Δ[1] ≫ h) =
      ((coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) ≫
        (ihom K).map (ι₁ ≫ h) := by
  rw [← MonoidalClosed.curry_natural_left,
    show K ◁ (ι₁ : Sections p ⟶ _) ≫ (α_ K (Sections p) Δ[1]).inv ≫ family p ▷ Δ[1] ≫ h =
      family p ≫ ι₁ ≫ h from ?_,
    MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]
  rw [← ι₁_comp_assoc]
  rfl

/-- The component at a section of a family of homotopies of sections. -/
theorem component_sectionsHomotopy (h : X ⊗ Δ[1] ⟶ Y) (s : Sections p _⦋0⦌) :
    lift (SSet.const s) (𝟙 Δ[1]) ≫
        MonoidalClosed.curry ((α_ K (Sections p) Δ[1]).inv ≫ family p ▷ Δ[1] ≫ h) =
      MonoidalClosed.curry ((lift (𝟙 K) (SSet.const s) ≫ family p) ▷ Δ[1] ≫ h) := by
  rw [← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  ext Δ x
  rfl

/-- An edge of coCartesian sections that is a vertical homotopy of sections is invertible. -/
theorem isInvertibleEdge_sections_of_isVerticalHomotopy (hq : IsCoCartesianFibration q)
    {H : K ⊗ Δ[1] ⟶ Y} (hH : IsVerticalHomotopy q (𝟙 K) H) (ε : Sections q _⦋1⦌)
    (hε : ε.1.1 = SSet.yonedaEquiv (MonoidalClosed.curry H)) :
    IsInvertibleEdge (Edge.mk' ε) := by
  have := hq.1
  have hfun : IsInvertibleEdge
      ((Edge.mk' ε).map (coCartesianSections q (fst K (Δ[0] : SSet.{u}))).ι) :=
    isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' (SSet.yonedaEquiv (MonoidalClosed.curry H))).map
        (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)))
      (Prod.ext hε.symm (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
      ((isInvertibleEdge_curry_of_isVerticalHomotopy hq hH).map _)
  have : InnerFibration (((ihom K).map q) ▷ (Δ[0] : SSet.{u})) := innerFibration_whiskerRight _ _
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine isInvertibleEdge_subcomplex ((ihom K).map q ▷ (Δ[0] : SSet.{u}))
    (coCartesianSections q (fst K (Δ[0] : SSet.{u}))) (Edge.mk' ε)
    (s := (homVertexEquiv K K (𝟙 K), z)) (Prod.ext ?_
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
    (fun {n} a ha hv => ⟨?_, fun v => ?_⟩) hfun
  · change ((ihom K).map q).app _ ε.1.1 = _
    rw [hε, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, hH.comp_eq,
      Category.comp_id]
    rfl
  · refine ((congrArg Prod.fst ha :)).trans ?_
    rfl
  · change ((ihom K).obj Y).map v.op a.1 ∈ _
    rcases hv v with hv | hv
    · rw [show ((ihom K).obj Y).map v.op a.1 = _ from congrArg Prod.fst hv]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((Sections q).δ 1 ε).2.2
    · rw [show ((ihom K).obj Y).map v.op a.1 = _ from congrArg Prod.fst hv]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((Sections q).δ 0 ε).2.2

/-- A property of the vertices of a cylinder holds if it holds at both ends. -/
theorem vertices_of_ends {A W : SSet.{u}} (a : A ⊗ Δ[1] ⟶ W) {P : W _⦋0⦌ → Prop}
    (h₀ : ∀ s, P ((ι₀ ≫ a).app _ s)) (h₁ : ∀ s, P ((ι₁ ≫ a).app _ s))
    (y : (A ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : P (a.app _ y) := by
  obtain ⟨s, v⟩ := y
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  exacts [h₀ s, h₁ s]

/-- **Naturally equivalent maps act on coCartesian sections by naturally equivalent maps.** -/
theorem areNaturallyEquivalent_sectionsMap (hq : IsCoCartesianFibration q) {F G : X ⟶ Y}
    (hF : F ≫ q = p) (hG : G ≫ q = p)
    (hFc : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (F.app _ a))
    (hGc : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (G.app _ a))
    (hFG : AreNaturallyEquivalentOver q F G) :
    AreNaturallyEquivalent (sectionsMap F hF hFc) (sectionsMap G hG hGc) := by
  obtain ⟨h, hh, h₀, h₁⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 hFG
  obtain ⟨Ω, hΩeq⟩ : ∃ Ω, Ω =
    MonoidalClosed.curry ((α_ K (Sections p) Δ[1]).inv ≫ family p ▷ Δ[1] ≫ h) := ⟨_, rfl⟩
  have end₀ : ι₀ ≫ Ω = ((coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) ≫
      (ihom K).map F := by rw [hΩeq, ι₀_comp_sectionsHomotopy, h₀]
  have end₁ : ι₁ ≫ Ω = ((coCartesianSections p (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) ≫
      (ihom K).map G := by rw [hΩeq, ι₁_comp_sectionsHomotopy, h₁]
  have hΩ : Subcomplex.range (lift Ω (stdSimplex.isTerminalObj₀.from _)) ≤
      coCartesianSections q (fst K (Δ[0] : SSet.{u})) := by
    refine range_lift_le_coCartesianSections q _ ?_ (vertices_of_ends Ω (P := fun w => ∀ e,
      IsCoCartesianEdge q (((homVertexEquiv K Y).symm w).app _ e))
      (fun s e => ?_) (fun s e => ?_))
    · rw [hΩeq, ← MonoidalClosed.curry_natural_right, Category.assoc, Category.assoc, hh.comp_eq,
        hF, whiskerRight_fst_assoc, family_comp]
      rfl
    · rw [end₀, NatTrans.comp_app_apply, homVertexEquiv_symm_map_app]
      exact hFc _ (isCoCartesianEdge_section p s e)
    · rw [end₁, NatTrans.comp_app_apply, homVertexEquiv_symm_map_app]
      exact hGc _ (isCoCartesianEdge_section p s e)
  refine ⟨Subcomplex.lift _ hΩ, sections_hom_ext ?_, sections_hom_ext ?_, fun s => ?_⟩
  · rw [Category.assoc, Subcomplex.lift_ι_assoc, lift_fst, sectionsMap_ι, end₀, Category.assoc]
  · rw [Category.assoc, Subcomplex.lift_ι_assoc, lift_fst, sectionsMap_ι, end₁, Category.assoc]
  -- a component is a vertical homotopy of sections
  have hσ : (lift (𝟙 K) (SSet.const s) ≫ family p) ≫ F ≫ q = 𝟙 K := by
    rw [hF, Category.assoc, family_comp, lift_fst]
  refine isInvertibleEdge_sections_of_isVerticalHomotopy hq
    (hσ ▸ hh.whiskerRight (lift (𝟙 K) (SSet.const s) ≫ family p)) _ ?_
  rw [← component_sectionsHomotopy h s, ← hΩeq]
  rfl

/-- **Equivalent coCartesian fibrations have equivalent coCartesian sections**, compatibly with
the evaluations. -/
theorem exists_isEquivalence_sectionsMap (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) {e : X ⟶ Y} (h : IsEquivalenceOver p q e) :
    ∃ θ : Sections p ⟶ Sections q, IsEquivalence θ ∧ ∀ k : K _⦋0⦌,
      θ ≫ coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u})) k =
        coCartesianSectionsEval p (fst K (Δ[0] : SSet.{u})) k ≫ e := by
  have := hp.1
  have := hq.1
  obtain ⟨he, hec, g, hg, hgc, hX, hY⟩ := exists_inverse_preserving hp hq h
  refine ⟨sectionsMap e he hec, ⟨quasicategory_coCartesianSections_point p _,
    quasicategory_coCartesianSections_point q _, sectionsMap g hg hgc, ?_, ?_⟩,
    sectionsMap_eval e he hec⟩
  · rw [← sectionsMap_id p, ← sectionsMap_comp e he hec g hg hgc]
    exact areNaturallyEquivalent_sectionsMap hp _ _ _ _ hX
  · rw [← sectionsMap_id q, ← sectionsMap_comp g hg hgc e he hec]
    exact areNaturallyEquivalent_sectionsMap hq _ _ _ _ hY

end InfinityCat.CatTransfer
