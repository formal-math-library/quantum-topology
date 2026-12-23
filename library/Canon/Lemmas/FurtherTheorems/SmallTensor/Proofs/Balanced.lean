import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.Proofs.CompositionTensor
import Canon.Lemmas.InfinityCat.Proofs.IndBicocontinuous
import Canon.Lemmas.InfinityCat.Proofs.TensorRestriction
import Canon.Lemmas.LanglandsTheory.Main.Proofs.ExtensionUnique
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.IndRestriction

/-!
# Balanced functors and Ind-completions

Balanced functors out of a family of infinity-categories invert its coCartesian edges and are, on
one fibre, functors of two variables.  If the family is a fibrewise Ind-completion of a family of
small stable infinity-categories, then restriction identifies the balanced functors that preserve
colimits in each variable with those on the small family that are exact in each variable.

## Main results

* `FurtherTheorems.SmallTensor.isEquivalenceBetween_balancedWithin`: restriction of balanced functors.
-/

universe w u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.SmallTensor

open FunctorFamilies

attribute [local instance] InfinityCat.quasicategory_tensorObj

/-- A functor of two variables preserves finite colimits in each of them. -/
def IsRightExactInEachVariable {X Y Z : SSet.{u}} (G : X ⊗ Y ⟶ Z) : Prop :=
  (∀ y : Y _⦋0⦌, SSet.IsRightExact (lift (𝟙 X) (SSet.const y) ≫ G)) ∧
    ∀ x : X _⦋0⦌, SSet.IsRightExact (lift (SSet.const x) (𝟙 Y) ≫ G)

/-- The functors that invert the coCartesian edges and are, on one fibre, functors of two variables
with a given property. -/
def balancedWithin {S Y U V E : SSet.{u}} (q : Y ⟶ S) {s₀ : S _⦋0⦌}
    (e : (fibre q s₀ : SSet.{u}) ⟶ U ⊗ V) (P : (U ⊗ V ⟶ E) → Prop) :
    Set (((ihom Y).obj E) _⦋0⦌) :=
  {G | G ∈ invertingFunctors {x | IsCoCartesianEdge q x} E ∧ ∃ H : U ⊗ V ⟶ E, P H ∧
    AreNaturallyEquivalent ((fibre q s₀).ι ≫ homOfVertex G) (e ≫ H)}

section

variable {S Y E U V : SSet.{u}} {q : Y ⟶ S} {s₀ : S _⦋0⦌}

theorem mem_invertingFunctors_iff_homOfVertex (W : Set (Y _⦋1⦌)) (G : ((ihom Y).obj E) _⦋0⦌) :
    G ∈ invertingFunctors W E ↔ ∀ a ∈ W, InvertsEdge (homOfVertex G) a := by
  rw [CatTransfer.mem_invertingFunctors_iff, InfinityCat.homVertexEquiv_symm_eq_homOfVertex]

/-- A functor that inverts coCartesian edges is, up to equivalence, the same on a fibre as on its
transport. -/
theorem areNaturallyEquivalent_of_inverting {a b : S _⦋0⦌}
    {f : Edge a b} {F : (fibre q a : SSet.{u}) ⟶ (fibre q b : SSet.{u})}
    (hF : IsAssociatedFunctor q f F) {G : ((ihom Y).obj E) _⦋0⦌}
    (hG : G ∈ invertingFunctors {x | IsCoCartesianEdge q x} E) :
    AreNaturallyEquivalent ((fibre q a).ι ≫ homOfVertex G)
      (F ≫ (fibre q b).ι ≫ homOfVertex G) := by
  obtain ⟨h, ⟨-, hc⟩, h₀, h₁⟩ := hF
  refine ⟨h ≫ homOfVertex G, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, h₀]
  · rw [← Category.assoc, h₁, Category.assoc]
  · exact isInvertibleEdge_of_edge_eq (SSet.yonedaEquiv_comp _ _).symm
      ((mem_invertingFunctors_iff_homOfVertex _ G).1 hG _ (hc k))

variable [Quasicategory E]

/-- These classes of functors are closed under equivalence. -/
theorem mem_balancedWithin_of_vertexIso [Quasicategory Y] (e : (fibre q s₀ : SSet.{u}) ⟶ U ⊗ V)
    (P : (U ⊗ V ⟶ E) → Prop) {G G' : ((ihom Y).obj E) _⦋0⦌}
    (h : ((ihom Y).obj E).VertexIso G G') (hG : G ∈ balancedWithin q e P) :
    G' ∈ balancedWithin q e P := by
  have h' := areNaturallyEquivalent_homOfVertex h
  rw [InfinityCat.homVertexEquiv_symm_eq_homOfVertex,
    InfinityCat.homVertexEquiv_symm_eq_homOfVertex] at h'
  obtain ⟨h₁, H, hH, h₂⟩ := hG
  refine ⟨?_, H, hH, (h'.comp_left _).symm.trans h₂⟩
  rw [mem_invertingFunctors_iff_homOfVertex] at h₁ ⊢
  exact fun a ha => isInvertibleEdge_of_edge_eq (f := (Edge.mk' a).map (homOfVertex G')) rfl
    ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent h' (Edge.mk' a)).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' ((homOfVertex G).app _ a)) rfl (h₁ a ha)))

end

section IndCompletion

variable {S X Y E U V U' V' : SSet.{w + 1}} {p : X ⟶ S} {q : Y ⟶ S} {i : X ⟶ Y} {s₀ : S _⦋0⦌}
  [Quasicategory E]

/-- **Balanced functors on a fibrewise Ind-completion** of essentially small stable
infinity-categories. -/
theorem isEquivalenceBetween_balancedWithin [Quasicategory S]
    (hS : ∀ s : S _⦋0⦌, Nonempty (Edge s s₀))
    (hi : IsFibrewiseIndCompletion.{w} p q i)
    (hs : ∀ s, ∃ (C₀ : SSet.{w + 1}) (e : C₀ ⟶ (fibre p s : SSet.{w + 1})),
      (∀ n, Small.{w} (C₀.obj n)) ∧ IsEquivalence e)
    {m : U' ⟶ U} {n : V' ⟶ V} (hm : IsIndCompletion.{w} m) (hn : IsIndCompletion.{w} n)
    (hU' : IsStableCategory U') (hV' : IsStableCategory V')
    (hUs : ∃ (C₀ : SSet.{w + 1}) (e : C₀ ⟶ U'), (∀ n, Small.{w} (C₀.obj n)) ∧ IsEquivalence e)
    (hVs : ∃ (C₀ : SSet.{w + 1}) (e : C₀ ⟶ V'), (∀ n, Small.{w} (C₀.obj n)) ∧ IsEquivalence e)
    {e : (fibre q s₀ : SSet.{w + 1}) ⟶ U ⊗ V} {e' : (fibre p s₀ : SSet.{w + 1}) ⟶ U' ⊗ V'}
    (he : IsEquivalence e)
    (hc : ∀ h : i ≫ q = p,
      AreNaturallyEquivalent (InfinityCat.fibreMap i h s₀ ≫ e) (e' ≫ (m ⊗ₘ n)))
    (hE : InfinityCat.IsPresentable.{w} E) :
    IsEquivalenceBetween ((pre i).app E)
      (balancedWithin q e fun H => PreservesColimitsInEachVariable.{w} H)
      (balancedWithin p e' fun H => IsRightExactInEachVariable H) := by
  have := hm.choose
  have := hm.choose_spec.choose
  have := hn.choose
  have := hn.choose_spec.choose
  obtain ⟨C₀, c, hC₀, hc₀⟩ := hUs
  obtain ⟨D₀, d, hD₀, hd₀⟩ := hVs
  have hmr := (hm.hasColimitsOfShape_isRightExact hc₀ hU').2
  have hnr := (hn.hasColimitsOfShape_isRightExact hd₀ hV').2
  have hEf : HasFilteredColimits.{w} E := fun K hK _ p => hE.1 K hK p
  have hmain := isEquivalenceBetween_pre_of_isFibrewiseIndCompletion hi hs hEf
  obtain ⟨hp, hq, hcc, ⟨h, hind⟩, hpres⟩ := hi
  have := hp.1
  have := hq.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  have hfib : ∀ s, Quasicategory (fibre q s : SSet.{w + 1}) := quasicategory_fibre q
  have hpre : ∀ H : U ⊗ V ⟶ E, PreservesColimitsInEachVariable.{w} H →
      InfinityCat.PreservesFilteredColimits.{w} (e ≫ H) := fun H hH =>
    he.preservesFilteredColimits.comp_preserves
      (preservesFilteredColimits_of_eachVariable hm.hasFilteredColimits hn.hasFilteredColimits
        hEf hH)
  refine isEquivalenceBetween_restrict hmain ?_ ?_ ?_ ?_
  · rintro G ⟨hG, H, hH, e₁⟩
    refine ⟨hG, fun s => ?_⟩
    obtain ⟨f⟩ := hS s
    obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor f
    change InfinityCat.PreservesFilteredColimits.{w} _
    rw [homOfVertex_pre_app_vertex]
    have e₂ := areNaturallyEquivalent_of_inverting hF hG
    exact ((hpres _ _ f F hF).comp_preserves ((hpre H hH).of_areNaturallyEquivalent
      e₁.symm)).of_areNaturallyEquivalent e₂.symm
  · exact fun G hG => hG.1
  · intro G hG
    have hι : ∀ H : Y ⟶ E, (fibre p s₀).ι ≫ i ≫ H =
        InfinityCat.fibreMap i h s₀ ≫ (fibre q s₀).ι ≫ H := fun H => by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ H) (Subcomplex.lift_ι _ _).symm
    refine ⟨fun ⟨_, H, hH, e₁⟩ => ⟨?_, (m ⊗ₘ n) ≫ H, ⟨fun y => ?_, fun x => ?_⟩, ?_⟩,
      fun ⟨_, H', hH', e₁⟩ => ?_⟩
    · rw [mem_invertingFunctors_iff_homOfVertex, homOfVertex_pre_app_vertex]
      exact fun a ha => (mem_invertingFunctors_iff_homOfVertex _ G).1 hG.1 _ (hcc a ha)
    · have h₁ : lift (𝟙 U') (SSet.const y) ≫ (m ⊗ₘ n) ≫ H =
          m ≫ lift (𝟙 U) (SSet.const (n.app _ y)) ≫ H := by
        rw [lift_map_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id, comp_const,
          SSet.const_comp]
      rw [h₁]
      exact isRightExact_comp hmr fun K _ p c hc => hH.1 _ K (fun _ => inferInstance) p c hc
    · have h₁ : lift (SSet.const x) (𝟙 V') ≫ (m ⊗ₘ n) ≫ H =
          n ≫ lift (SSet.const (m.app _ x)) (𝟙 V) ≫ H := by
        rw [lift_map_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id, comp_const,
          SSet.const_comp]
      rw [h₁]
      exact isRightExact_comp hnr fun K _ p c hc => hH.2 _ K (fun _ => inferInstance) p c hc
    · rw [homOfVertex_pre_app_vertex, hι]
      simpa only [Category.assoc] using (e₁.comp_left _).trans ((hc h).comp_right H)
    · obtain ⟨H, hH, e₂⟩ := exists_isBicocontinuousExtension hn hm hE.1
        (isEquivalenceBetween_pre_rightExact hn hD₀ hd₀ hV' hE)
        (isEquivalenceBetween_pre_rightExact hm hC₀ hc₀ hU' hE) H' hH'.1 hH'.2
      refine ⟨hG.1, H, hH, ?_⟩
      obtain ⟨B₀, b, hB₀, hb₀⟩ := hs s₀
      refine LanglandsTheory.areNaturallyEquivalent_of_restriction hb₀ (hind s₀) hEf ?_ (hpre H hH) ?_
      · have := hG.2 s₀
        change InfinityCat.PreservesFilteredColimits.{w} _ at this
        rwa [homOfVertex_pre_app_vertex] at this
      · rw [homOfVertex_pre_app_vertex, hι] at e₁
        refine e₁.trans (.trans ?_ (by
          simpa only [Category.assoc] using ((hc h).comp_right H).symm))
        exact ((areNaturallyEquivalent_iff_natEquiv.2 e₂).symm.comp_left e')
  · exact fun a b hab ha => mem_balancedWithin_of_vertexIso e' _ hab ha

end IndCompletion

end FurtherTheorems.SmallTensor
