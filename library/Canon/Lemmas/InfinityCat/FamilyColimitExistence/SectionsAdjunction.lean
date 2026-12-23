import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianSections
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# An adjunction over the base gives one of sections

Let `p : R ⟶ S` be a map to a simplicial set in which simplices are determined by their edges,
as in the nerve of a category, let `F : R ⟶ E` be a map and `G : S × E ⟶ R` a right adjoint of
`(p, F)` with unit and counit over `S`.  Then composition with `F` from all sections of `p` to
`Fun(S, E)` has the right adjoint `f ↦ G ∘ (id, f)` (Lurie, *Higher algebra*, Proposition
7.3.2.6).

## Main results

* `InfinityCat.exists_adjunction_allSections`: the adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

open TwoCells (timesQCat)

variable {S E R : SSet.{u}}

/-- A map on a prism whose three sides are constant in the prism variable is constant, when
simplices of the target are determined by their edges. -/
theorem prism_eq_fst_comp_of_edges {X : SSet.{u}}
    (hS : ∀ ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ S⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    {σ : X ⊗ Δ[2] ⟶ S} {f : X ⟶ S}
    (h : ∀ k : Fin 3, (X ◁ stdSimplex.δ k) ≫ σ = fst X Δ[1] ≫ f) : σ = fst X Δ[2] ≫ f := by
  refine hS fun ⟨x, t⟩ => ?_
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  obtain ⟨k, ψ, rfl⟩ : ∃ k ψ, φ = ψ ≫ SimplexCategory.δ k :=
    SimplexCategory.eq_comp_δ_of_not_surjective φ (fun hs => by
      have := Fintype.card_le_of_surjective _ hs
      simp at this)
  exact congrArg (fun τ : X ⊗ Δ[1] ⟶ S => τ.app _ (x, stdSimplex.objEquiv.symm ψ)) (h k)

/-- A map to the simplicial set of maps from `S` as its graph. -/
abbrev graphFunctor (S E : SSet.{u}) : (ihom S).obj E ⟶ (ihom S).obj (S ⊗ E) :=
  curry (lift (fst S _) ((ihom.ev S).app E))

/-- The graph has the map as second component. -/
theorem graphFunctor_map_snd (S E : SSet.{u}) :
    graphFunctor S E ≫ (ihom S).map (snd S E) = 𝟙 _ := by
  rw [← curry_natural_right, lift_snd, curry_eq_iff, uncurry_id_eq_ev]

/-- The graph lies over the base. -/
theorem uncurry_graphFunctor_fst (S E : SSet.{u}) :
    uncurry (graphFunctor S E) ≫ fst S E = fst S _ := by
  rw [uncurry_curry, lift_fst]

/-- A family of maps over the base is a family of sections. -/
theorem range_le_allSections {T : SSet.{u}} {p : R ⟶ S} {f : T ⟶ (ihom S).obj R}
    (hf : uncurry f ≫ p = fst S T) :
    Subcomplex.range f ≤ sectionsWith p (𝟙 S) fun _ => True := by
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := p) (m := 𝟙 S) (P := fun _ => True) (uncurry f)
    (by rw [hf, Category.comp_id]) fun _ => trivial
  rw [← uncurry_injective hg]
  rintro Δ _ ⟨v, rfl⟩
  exact (g.app Δ v).2

/-- A transformation over the base applied to a family of maps over the base. -/
theorem uncurry_whiskerRight_postcompTransformation {T P X : SSet.{u}} {a : T ⟶ (ihom S).obj X}
    {h : X ⊗ P ⟶ R} {p : R ⟶ S} {q : X ⟶ S} (hh : h ≫ p = fst X P ≫ q)
    (ha : uncurry a ≫ q = fst S T) :
    uncurry ((a ▷ P) ≫ postcompTransformation S h) ≫ p = fst S (T ⊗ P) := by
  rw [postcompTransformation, ← curry_natural_left, uncurry_curry,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
    Category.assoc, Category.assoc, hh]
  refine Eq.trans (congrArg ((α_ S T P).inv ≫ ·) ((whiskerRight_fst_assoc (uncurry a) P q).trans
    (congrArg (fst (S ⊗ T) P ≫ ·) ha))) ?_
  exact CartesianMonoidalCategory.associator_inv_fst_fst S T P

/-- All sections, as a subcomplex of the maps from the base. -/
private abbrev W (p : R ⟶ S) : ((ihom S).obj R).Subcomplex :=
  sectionsWith p (𝟙 S) fun _ => True

/-- Sections are families of maps over the base. -/
private theorem uncurry_ι_comp (p : R ⟶ S) : uncurry (W p).ι ≫ p = fst S (W p : SSet.{u}) :=
  (uncurry_sections_comp (Subcomplex.homOfLE
    (inf_le_left : W p ≤ sections p (𝟙 S)))).trans (Category.comp_id _)

/-- The images of sections under `(p, f)` are graphs. -/
private theorem ι_map_lift (p : R ⟶ S) (f : R ⟶ E) :
    (W p).ι ≫ (ihom S).map (lift p f) = ((W p).ι ≫ (ihom S).map f) ≫ graphFunctor S E := by
  refine uncurry_injective ?_
  rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, comp_lift, comp_lift,
    whiskerLeft_fst, uncurry_ι_comp, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id,
    uncurry_natural_right]

/-- A transformation over the base of graphs is the graph of its second component. -/
private theorem graph_postcompTransformation {c : (S ⊗ E) ⊗ Δ[1] ⟶ S ⊗ E}
    (hc : c ≫ fst S E = fst _ Δ[1] ≫ fst S E) :
    (graphFunctor S E ▷ Δ[1]) ≫ postcompTransformation S c =
      ((graphFunctor S E ▷ Δ[1]) ≫ postcompTransformation S (c ≫ snd S E)) ≫
        graphFunctor S E := by
  refine uncurry_injective ?_
  conv_rhs => rw [uncurry_natural_left, uncurry_curry, comp_lift, whiskerLeft_fst]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst]
    exact uncurry_whiskerRight_postcompTransformation (p := fst S E) hc
      (uncurry_graphFunctor_fst S E)
  · rw [lift_snd, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id,
      ← uncurry_natural_right, Category.assoc, postcompTransformation_comp]

/-- The data of the adjunction of sections. -/
private theorem exists_sectionsData
    (hS : ∀ ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ S⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    {p : R ⟶ S} {f : R ⟶ E} {g : S ⊗ E ⟶ R} {u : R ⊗ Δ[1] ⟶ R}
    {c : (S ⊗ E) ⊗ Δ[1] ⟶ S ⊗ E} (hg : g ≫ p = fst S E) (hu : u ≫ p = fst R Δ[1] ≫ p)
    (hc : c ≫ fst S E = fst _ Δ[1] ≫ fst S E) (u₀ : ι₀ ≫ u = 𝟙 R)
    (u₁ : ι₁ ≫ u = lift p f ≫ g) (c₀ : ι₀ ≫ c = g ≫ lift p f) (c₁ : ι₁ ≫ c = 𝟙 _)
    {σ : R ⊗ Δ[2] ⟶ S ⊗ E} (σ₂ : (R ◁ stdSimplex.δ 2) ≫ σ = u ≫ lift p f)
    (σ₀ : (R ◁ stdSimplex.δ 0) ≫ σ = (lift p f ▷ Δ[1]) ≫ c)
    (σ₁ : (R ◁ stdSimplex.δ 1) ≫ σ = fst R Δ[1] ≫ lift p f)
    {τ : (S ⊗ E) ⊗ Δ[2] ⟶ R} (τ₂ : ((S ⊗ E) ◁ stdSimplex.δ 2) ≫ τ = (g ▷ Δ[1]) ≫ u)
    (τ₀ : ((S ⊗ E) ◁ stdSimplex.δ 0) ≫ τ = c ≫ g)
    (τ₁ : ((S ⊗ E) ◁ stdSimplex.δ 1) ≫ τ = fst _ Δ[1] ≫ g) :
    ∃ (g' : (ihom S).obj E ⟶ (W p : SSet.{u})) (u' : (W p : SSet.{u}) ⊗ Δ[1] ⟶ (W p : SSet.{u})),
      let f' := (W p).ι ≫ (ihom S).map f
      let c' := (graphFunctor S E ▷ Δ[1]) ≫ postcompTransformation S (c ≫ snd S E)
      g' ≫ (W p).ι = graphFunctor S E ≫ (ihom S).map g ∧
      u' ≫ (W p).ι = ((W p).ι ▷ Δ[1]) ≫ postcompTransformation S u ∧
      ι₀ ≫ u' = 𝟙 _ ∧ ι₁ ≫ u' = f' ≫ g' ∧ ι₀ ≫ c' = g' ≫ f' ∧ ι₁ ≫ c' = 𝟙 _ ∧
      (∃ σ', (_ ◁ stdSimplex.δ 2) ≫ σ' = u' ≫ f' ∧
        (_ ◁ stdSimplex.δ 0) ≫ σ' = (f' ▷ Δ[1]) ≫ c' ∧
        (_ ◁ stdSimplex.δ 1) ≫ σ' = fst _ Δ[1] ≫ f') ∧
      ∃ τ', (_ ◁ stdSimplex.δ 2) ≫ τ' = (g' ▷ Δ[1]) ≫ u' ∧
        (_ ◁ stdSimplex.δ 0) ≫ τ' = c' ≫ g' ∧
        (_ ◁ stdSimplex.δ 1) ≫ τ' = fst _ Δ[1] ≫ g' := by
  have hgr := uncurry_graphFunctor_fst S E
  have hW := uncurry_ι_comp p
  have key := ι_map_lift p f
  let u' : (W p : SSet.{u}) ⊗ Δ[1] ⟶ (W p : SSet.{u}) :=
    Subcomplex.lift (((W p).ι ▷ Δ[1]) ≫ postcompTransformation S u)
      (range_le_allSections (uncurry_whiskerRight_postcompTransformation hu hW))
  have hu' : u' ≫ (W p).ι = ((W p).ι ▷ Δ[1]) ≫ postcompTransformation S u :=
    Subcomplex.lift_ι _ _
  let g' : (ihom S).obj E ⟶ (W p : SSet.{u}) :=
    Subcomplex.lift (graphFunctor S E ≫ (ihom S).map g) (range_le_allSections (p := p) (by
      rw [uncurry_natural_right, Category.assoc, hg, hgr]))
  have hg' : g' ≫ (W p).ι = graphFunctor S E ≫ (ihom S).map g := Subcomplex.lift_ι _ _
  refine ⟨g', u', hg', hu', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (cancel_mono (W p).ι).1 ?_
    rw [Category.assoc, hu', ι₀_comp_assoc, ι₀_postcompTransformation S u₀,
      (ihom S).map_id, Category.comp_id, Category.id_comp]
  · refine (cancel_mono (W p).ι).1 ?_
    rw [Category.assoc, hu', ι₁_comp_assoc, ι₁_postcompTransformation S u₁, (ihom S).map_comp,
      reassoc_of% key, Category.assoc, Category.assoc, hg']
  · rw [ι₀_comp_assoc, ι₀_postcompTransformation S (f := g ≫ f)
      (by rw [← Category.assoc, c₀, Category.assoc, lift_snd]), (ihom S).map_comp,
      reassoc_of% hg']
  · rw [ι₁_comp_assoc, ι₁_postcompTransformation S (f := snd S E)
      (by rw [← Category.assoc, c₁, Category.id_comp])]
    exact graphFunctor_map_snd _ _
  · refine ⟨((W p).ι ▷ Δ[2]) ≫ postcompTransformation S (σ ≫ snd S E), ?_, ?_, ?_⟩
    all_goals rw [whisker_exchange_assoc, whiskerLeft_postcompTransformation, ← Category.assoc]
    · rw [σ₂, Category.assoc, lift_snd, reassoc_of% hu', postcompTransformation_comp]
    · rw [σ₀, Category.assoc, ← comp_whiskerRight_assoc, ← key, comp_whiskerRight_assoc,
        whiskerRight_postcompTransformation]
    · rw [σ₁, Category.assoc, lift_snd, postcompTransformation_fst_comp, whiskerRight_fst_assoc]
  · have hτ : τ ≫ p = fst _ Δ[2] ≫ fst S E :=
      prism_eq_fst_comp_of_edges hS fun k => by
        rw [← Category.assoc]
        fin_cases k
        · erw [τ₀]
          rw [Category.assoc, hg, hc]
        · erw [τ₁]
          rw [Category.assoc, hg]
        · erw [τ₂]
          rw [Category.assoc, hu, whiskerRight_fst_assoc, hg]
    refine ⟨Subcomplex.lift ((graphFunctor S E ▷ Δ[2]) ≫ postcompTransformation S τ)
      (range_le_allSections (uncurry_whiskerRight_postcompTransformation hτ hgr)), ?_, ?_, ?_⟩
    all_goals refine (cancel_mono (W p).ι).1 ?_
    all_goals rw [Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc,
      whiskerLeft_postcompTransformation]
    · rw [τ₂, Category.assoc, hu', ← comp_whiskerRight_assoc, hg', comp_whiskerRight_assoc,
        whiskerRight_postcompTransformation]
    · rw [τ₀, Category.assoc, hg', ← postcompTransformation_comp]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (ihom S).map g) (graph_postcompTransformation hc)).trans
          (Category.assoc _ _ _))
    · rw [τ₁, Category.assoc, hg', postcompTransformation_fst_comp, whiskerRight_fst_assoc]

end InfinityCat

namespace InfinityCat

open TwoCells (timesQCat)

/-- **The adjunction of sections** of an adjunction over the base. -/
theorem exists_adjunction_allSections {S E R : SSet.QCat.{u}}
    (hS : ∀ ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ S.obj⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    {p : R.obj ⟶ S.obj} [InnerFibration p] (F : R ⟶ E) {G : timesQCat S E ⟶ R}
    (adj : Adjunction (ObjectProperty.homMk (lift p F.hom) : R ⟶ timesQCat S E) G)
    (hG : G.hom ≫ p = fst S.obj E.obj) (hu : adj.unit ≫ p = fst R.obj Δ[1] ≫ p)
    (hc : adj.counit ≫ fst S.obj E.obj = fst (timesQCat S E).obj Δ[1] ≫ fst S.obj E.obj) :
    ∃ (F' : allSectionsQCat p ⟶ funQCat S.obj E) (G' : funQCat S.obj E ⟶ allSectionsQCat p)
      (adj' : Adjunction F' G'),
      F'.hom = (sectionsWith p (𝟙 S.obj) fun _ => True).ι ≫ (ihom S.obj).map F.hom ∧
      G'.hom ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι =
        graphFunctor S.obj E.obj ≫ (ihom S.obj).map G.hom ∧
      adj'.counit = (graphFunctor S.obj E.obj ▷ Δ[1]) ≫
        postcompTransformation S.obj (adj.counit ≫ snd S.obj E.obj) ∧
      adj'.unit ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι =
        ((sectionsWith p (𝟙 S.obj) fun _ => True).ι ▷ Δ[1]) ≫
          postcompTransformation S.obj adj.unit := by
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := adj.left_triangle
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := adj.right_triangle
  obtain ⟨g', u', hg', hu', i₁, i₂, i₃, i₄, hl, hr⟩ := exists_sectionsData (S := S.obj) (E := E.obj)
    (R := R.obj) hS (p := p) (f := F.hom) (g := G.hom) (u := adj.unit) (c := adj.counit) hG hu hc
    adj.ι₀_unit adj.ι₁_unit adj.ι₀_counit adj.ι₁_counit σ₂ σ₀ σ₁ τ₂ τ₀ τ₁
  exact ⟨ObjectProperty.homMk ((W p).ι ≫ (ihom S.obj).map F.hom), ObjectProperty.homMk g',
    ⟨u', _, i₁, i₂, i₃, i₄, hl, hr⟩, rfl, hg', rfl, hu'⟩

end InfinityCat
