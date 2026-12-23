import Canon.Lemmas.InfinityCat.MappingSimplexExtension
import Canon.Lemmas.InfinityCat.MarkedDescent.Equivalence

/-!
# Restriction of coCartesian sections to two disjoint parts lifts invertible edges

For a coCartesian fibration, restriction of sections along two monomorphisms with disjoint images
lifts a pair of invertible edges to one invertible edge: the two families glue on the union of
the images and extend by transport.

See more: Lurie, *Higher Topos Theory*, 3.1.5 and 2.4.6.5.

## Main results

* `LanglandsTheory.exists_lift_invertible_pair`: the lift.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.MarkedPair

noncomputable section

namespace LanglandsTheory

variable {X S T K L C₁ C₂ : SSet.{u}} {i₁ : C₁ ⟶ K} {i₂ : C₂ ⟶ K}

/-- Maps on two disjoint parts times a parameter glue on the union. -/
theorem exists_desc_pair [Mono i₁] [Mono i₂]
    (hdisj : ∀ (d : SimplexCategoryᵒᵖ) a b, i₁.app d a ≠ i₂.app d b)
    (G₁ : C₁ ⊗ L ⟶ X) (G₂ : C₂ ⊗ L ⟶ X) :
    ∃ G : ((Subcomplex.range i₁ ⊔ Subcomplex.range i₂ : K.Subcomplex) : SSet.{u}) ⊗ L ⟶ X,
      (∀ (d : SimplexCategoryᵒᵖ) a s,
        G.app d (⟨i₁.app d a, Or.inl ⟨a, rfl⟩⟩, s) = G₁.app d (a, s)) ∧
      ∀ (d : SimplexCategoryᵒᵖ) b s,
        G.app d (⟨i₂.app d b, Or.inr ⟨b, rfl⟩⟩, s) = G₂.app d (b, s) := by
  obtain ⟨g₁, -, hg₁⟩ := exists_desc_sup_range ⊥ (i₁ ▷ L) (Subcomplex.isInitialBot.to X) G₁
    (fun d a h => h.elim) fun d a a' h _ =>
      Prod.ext ((mono_iff_injective (i₁.app d)).1 inferInstance (congrArg Prod.fst h))
        (congrArg (fun z : (K ⊗ L).obj d => z.2) h)
  obtain ⟨g₂, hg₂, hg₂'⟩ := exists_desc_sup_range (⊥ ⊔ Subcomplex.range (i₁ ▷ L)) (i₂ ▷ L)
    g₁ G₂
    (fun d b h => by
      obtain h | ⟨a, ha⟩ := h
      · exact h.elim
      · exact (hdisj d a.1 b.1 (congrArg Prod.fst ha)).elim)
    fun d b b' h _ =>
      Prod.ext ((mono_iff_injective (i₂.app d)).1 inferInstance (congrArg Prod.fst h))
        (congrArg (fun z : (K ⊗ L).obj d => z.2) h)
  refine ⟨Subcomplex.lift
    ((Subcomplex.range i₁ ⊔ Subcomplex.range i₂ : K.Subcomplex).ι ▷ L) ?_ ≫ g₂,
    fun d a s => ?_, fun d b s => ?_⟩
  · rintro d _ ⟨⟨⟨z, hz | hz⟩, s⟩, rfl⟩
    · obtain ⟨a, rfl⟩ := hz
      exact Or.inl (Or.inr ⟨(a, s), rfl⟩)
    · obtain ⟨b, rfl⟩ := hz
      exact Or.inr ⟨(b, s), rfl⟩
  · exact (hg₂ d _ (Or.inr ⟨(a, s), rfl⟩)).trans (hg₁ d (a, s))
  · exact hg₂' d (b, s)

variable {q : X ⟶ S}

/-- Families over `Δ[1]` on two disjoint parts with coCartesian components, starting at the
restrictions of a family on `K`, extend together to `K` by transport. -/
theorem exists_transport_pair [Mono i₁] [Mono i₂] [Quasicategory S]
    (hq : IsCoCartesianFibration q)
    (hdisj : ∀ (d : SimplexCategoryᵒᵖ) a b, i₁.app d a ≠ i₂.app d b) {v : K ⟶ S}
    (a : K ⊗ Δ[0] ⟶ X) (ha : a ≫ q = fst _ _ ≫ v)
    (hae : ∀ (e : K _⦋1⦌) (y : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge q (a.app _ (e, (Δ[0] : SSet.{u}).σ 0 y)))
    (G₁ : C₁ ⊗ Δ[1] ⟶ X) (h₁q : G₁ ≫ q = fst _ _ ≫ i₁ ≫ v)
    (h₁₀ : C₁ ◁ stdSimplex.δ (1 : Fin 2) ≫ G₁ = i₁ ▷ _ ≫ a)
    (h₁c : ∀ c : C₁ _⦋0⦌,
      IsCoCartesianEdge q (G₁.app _ (C₁.σ 0 c, stdSimplex.objEquiv.symm (𝟙 _))))
    (G₂ : C₂ ⊗ Δ[1] ⟶ X) (h₂q : G₂ ≫ q = fst _ _ ≫ i₂ ≫ v)
    (h₂₀ : C₂ ◁ stdSimplex.δ (1 : Fin 2) ≫ G₂ = i₂ ▷ _ ≫ a)
    (h₂c : ∀ c : C₂ _⦋0⦌,
      IsCoCartesianEdge q (G₂.app _ (C₂.σ 0 c, stdSimplex.objEquiv.symm (𝟙 _)))) :
    ∃ w : K ⊗ Δ[1] ⟶ X, w ≫ q = fst _ _ ≫ v ∧
      (∀ (e : K _⦋1⦌) (s : (Δ[1] : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge q (w.app _ (e, (Δ[1] : SSet.{u}).σ 0 s))) ∧
      (∀ k : K _⦋0⦌,
        IsCoCartesianEdge q (w.app _ (K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 _)))) ∧
      K ◁ stdSimplex.δ (1 : Fin 2) ≫ w = a ∧ i₁ ▷ _ ≫ w = G₁ ∧ i₂ ▷ _ ≫ w = G₂ := by
  obtain ⟨G, hG₁, hG₂⟩ := exists_desc_pair hdisj G₁ G₂
  let C : K.Subcomplex := Subcomplex.range i₁ ⊔ Subcomplex.range i₂
  obtain ⟨w, hwq, hwe, hwc, hw₀, hwG⟩ := exists_transport_family (i := C.ι) hq a ha hae G
    (by
      ext d ⟨⟨z, hz | hz⟩, s⟩
      · obtain ⟨b, rfl⟩ := hz
        exact (congrArg (q.app d) (hG₁ d b s)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₁q d) ((b, s) : (C₁ ⊗ Δ[1]).obj d))
      · obtain ⟨b, rfl⟩ := hz
        exact (congrArg (q.app d) (hG₂ d b s)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₂q d) ((b, s) : (C₂ ⊗ Δ[1]).obj d)))
    (by
      ext d ⟨⟨z, hz | hz⟩, s⟩
      · obtain ⟨b, rfl⟩ := hz
        exact (hG₁ d b _).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₁₀ d) ((b, s) : (C₁ ⊗ Δ[0]).obj d))
      · obtain ⟨b, rfl⟩ := hz
        exact (hG₂ d b _).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₂₀ d) ((b, s) : (C₂ ⊗ Δ[0]).obj d)))
    (by
      rintro ⟨z, hz | hz⟩
      · obtain ⟨b, rfl⟩ := hz
        refine (congrArg (IsCoCartesianEdge q) ?_).mpr (h₁c b)
        refine Eq.trans ?_ (hG₁ _ (C₁.σ 0 b) _)
        exact congrArg (fun c => G.app _ (c, _)) (Subtype.ext (σ_naturality_apply i₁ 0 b).symm)
      · obtain ⟨b, rfl⟩ := hz
        refine (congrArg (IsCoCartesianEdge q) ?_).mpr (h₂c b)
        refine Eq.trans ?_ (hG₂ _ (C₂.σ 0 b) _)
        exact congrArg (fun c => G.app _ (c, _)) (Subtype.ext (σ_naturality_apply i₂ 0 b).symm))
  refine ⟨w, hwq, hwe, hwc, hw₀, ?_, ?_⟩
  · ext d ⟨b, s⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hwG d)
      ((⟨i₁.app d b, Or.inl ⟨b, rfl⟩⟩, s) : ((C : SSet.{u}) ⊗ Δ[1]).obj d)).trans (hG₁ d b s)
  · ext d ⟨b, s⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hwG d)
      ((⟨i₂.app d b, Or.inr ⟨b, rfl⟩⟩, s) : ((C : SSet.{u}) ⊗ Δ[1]).obj d)).trans (hG₂ d b s)

variable {g : K ⊗ T ⟶ S} {g₁ : C₁ ⊗ T ⟶ S} {g₂ : C₂ ⊗ T ⟶ S} {t : T _⦋0⦌}
  {F₁ : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g₁ t : SSet.{u})}
  {F₂ : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g₂ t : SSet.{u})}

/-- **Invertible edges of the restrictions to two disjoint parts lift to one invertible edge.** -/
theorem exists_lift_invertible_pair [Mono i₁] [Mono i₂] [Quasicategory S] [Quasicategory T]
    (hq : IsCoCartesianFibration q)
    (hdisj : ∀ (d : SimplexCategoryᵒᵖ) a b, i₁.app d a ≠ i₂.app d b)
    (hg₁ : i₁ ▷ T ≫ g = g₁)
    (hF₁ : C₁ ◁ F₁ ≫ sectionFamily q g₁ t = i₁ ▷ _ ≫ sectionFamily q g t)
    (hg₂ : i₂ ▷ T ≫ g = g₂)
    (hF₂ : C₂ ◁ F₂ ≫ sectionFamily q g₂ t = i₂ ▷ _ ≫ sectionFamily q g t)
    (x : (sectionsAt q g t : SSet.{u}) _⦋0⦌)
    {y₁ : (sectionsAt q g₁ t : SSet.{u}) _⦋0⦌} (f₁ : Edge (F₁.app _ x) y₁)
    (hf₁ : Nonempty f₁.InvStruct)
    {y₂ : (sectionsAt q g₂ t : SSet.{u}) _⦋0⦌} (f₂ : Edge (F₂.app _ x) y₂)
    (hf₂ : Nonempty f₂.InvStruct) :
    ∃ (x' : (sectionsAt q g t : SSet.{u}) _⦋0⦌) (e : Edge x x'),
      Nonempty e.InvStruct ∧ F₁.app _ e.edge = f₁.edge ∧ F₂.app _ e.edge = f₂.edge := by
  have hu₁ := (whiskerLeft_sectionFamily_spec (SSet.yonedaEquiv.symm f₁.edge)).1.trans
    (show _ = fst _ _ ≫ i₁ ≫ baseAt g t by rw [← hg₁, baseAt_whiskerRight])
  have hu₂ := (whiskerLeft_sectionFamily_spec (SSet.yonedaEquiv.symm f₂.edge)).1.trans
    (show _ = fst _ _ ≫ i₂ ≫ baseAt g t by rw [← hg₂, baseAt_whiskerRight])
  have hs₁ : C₁ ◁ stdSimplex.δ (1 : Fin 2) ≫ C₁ ◁ SSet.yonedaEquiv.symm f₁.edge ≫
      sectionFamily q g₁ t = i₁ ▷ _ ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionFamily q g t := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, yonedaEquiv_symm_δ, f₁.src_eq,
      ← SSet.yonedaEquiv_symm_comp, whiskerLeft_restrict_sectionFamily hF₁]
  have hs₂ : C₂ ◁ stdSimplex.δ (1 : Fin 2) ≫ C₂ ◁ SSet.yonedaEquiv.symm f₂.edge ≫
      sectionFamily q g₂ t = i₂ ▷ _ ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionFamily q g t := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, yonedaEquiv_symm_δ, f₂.src_eq,
      ← SSet.yonedaEquiv_symm_comp, whiskerLeft_restrict_sectionFamily hF₂]
  obtain ⟨hxq, hxe⟩ := whiskerLeft_sectionFamily_spec (SSet.yonedaEquiv.symm x)
  obtain ⟨w, hwq, hwe, hwc, hw₀, hw₁, hw₂⟩ := exists_transport_pair hq hdisj _ hxq hxe _ hu₁ hs₁
    (isCoCartesianEdge_component_sectionsAt hq.1 f₁ hf₁) _ hu₂ hs₂
    (isCoCartesianEdge_component_sectionsAt hq.1 f₂ hf₂)
  obtain ⟨h, hh⟩ := exists_hom_sectionsAt w hwq hwe
  obtain ⟨E, rfl⟩ := SSet.yonedaEquiv.symm.surjective h
  have hsrc : (sectionsAt q g t : SSet.{u}).δ 1 E = x := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← yonedaEquiv_symm_δ]
    refine sectionsAt_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hh, hw₀]
  obtain ⟨J⟩ := nonempty_invStruct_sectionsAt hq.1 E fun k => by
    rw [hh]
    exact hwc k
  refine ⟨_, Edge.mk E hsrc rfl, ⟨J.ofEq rfl⟩, SSet.yonedaEquiv.symm.injective ?_,
    SSet.yonedaEquiv.symm.injective ?_⟩
  all_goals
    rw [← SSet.yonedaEquiv_symm_comp]
    refine sectionsAt_hom_ext ?_
  · rw [whiskerLeft_restrict_sectionFamily hF₁]
    exact (congrArg (i₁ ▷ _ ≫ ·) hh).trans hw₁
  · rw [whiskerLeft_restrict_sectionFamily hF₂]
    exact (congrArg (i₂ ▷ _ ≫ ·) hh).trans hw₂

end LanglandsTheory

end
