import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Fibrewise equivalences on coCartesian sections

A map over the base that preserves coCartesian edges acts on coCartesian sections over any map
`g : K ⊗ T ⟶ B`.  A trivial fibration over the base acts by a trivial fibration, since its
coCartesian edges correspond; hence a map of coCartesian fibrations that is an equivalence on every
fibre acts by an equivalence.  This compares two limits of families of infinity-categories
pointwise.

## Main results

* `InfinityCat.exists_coCartesianSections_map`: the induced map.
* `InfinityCat.trivialFibrations_coCartesianSections_map`: trivial fibrations.
* `InfinityCat.isEquivalence_coCartesianSections_map`: fibrewise equivalences.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y B K T : SSet.{u}} {F : X ⟶ Y} {q : Y ⟶ B} {g : K ⊗ T ⟶ B}

/-- A map that preserves coCartesian edges acts on coCartesian sections. -/
theorem exists_coCartesianSections_map
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e)) :
    ∃ Φ : (coCartesianSections (F ≫ q) g : SSet.{u}) ⟶ coCartesianSections q g,
      Φ ≫ (coCartesianSections q g).ι =
        (coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map F ▷ T := by
  refine ⟨Subcomplex.lift ((coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map F ▷ T) ?_,
    Subcomplex.lift_ι _ _⟩
  rintro d _ ⟨x, rfl⟩
  refine ⟨?_, fun v e => ?_⟩
  · have h := x.2.1
    rw [Functor.map_comp] at h
    exact h
  · have h := hF _ (x.2.2 v e)
    change IsCoCartesianEdge q (((homVertexEquiv K Y).symm (((ihom K).obj Y).map _
      (((ihom K).map F).app d ((fst _ T).app d x.1)))).app _ e)
    rw [← NatTrans.naturality_apply]
    exact h

/-- The map induced by a trivial fibration over the base is a trivial fibration. -/
theorem trivialFibrations_coCartesianSections_map (hF : trivialFibrations F)
    {Φ : (coCartesianSections (F ≫ q) g : SSet.{u}) ⟶ coCartesianSections q g}
    (hΦ : Φ ≫ (coCartesianSections q g).ι =
      (coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map F ▷ T) :
    trivialFibrations Φ := by
  intro A C i hi
  refine ⟨fun {σ τ} sq => ?_⟩
  have hσ : σ ≫ (coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map F ▷ T =
      i ≫ τ ≫ (coCartesianSections q g).ι := by
    rw [← hΦ, reassoc_of% sq.w]
  have := trivialFibrations_ihom_map hF K i hi
  have sq' : CommSq (σ ≫ (coCartesianSections (F ≫ q) g).ι ≫ fst _ _) i ((ihom K).map F)
      (τ ≫ (coCartesianSections q g).ι ≫ fst _ _) := ⟨by
    simpa using congrArg (· ≫ fst ((ihom K).obj Y) T) hσ⟩
  have hr : Subcomplex.range (lift sq'.lift (τ ≫ (coCartesianSections q g).ι ≫ snd _ _)) ≤
      coCartesianSections (F ≫ q) g := by
    rintro d _ ⟨c, rfl⟩
    have hc : ((ihom K).map F).app d (sq'.lift.app d c) =
        (fst ((ihom K).obj Y) T).app d (τ.app d c).1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right d) c
    refine ⟨?_, fun v e => ?_⟩
    · rw [Functor.map_comp]
      refine Eq.trans ?_ (τ.app d c).2.1
      exact congrArg (((ihom K).map q).app d) hc
    · refine (isCoCartesianEdge_comp_iff_of_rlp hF q _).2 ?_
      have h := (τ.app d c).2.2 v e
      rw [← hc, ← NatTrans.naturality_apply] at h
      exact h
  refine ⟨⟨⟨Subcomplex.lift _ hr, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (coCartesianSections (F ≫ q) g).ι, Category.assoc, Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, sq'.fac_left, Category.assoc]
    · rw [Category.assoc, lift_snd]
      simpa using (congrArg (· ≫ snd ((ihom K).obj Y) T) hσ).symm
  · rw [← cancel_mono (coCartesianSections q g).ι, Category.assoc, hΦ, Subcomplex.lift_ι_assoc,
      lift_whiskerRight]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [sq'.fac_right]) (by simp)

/-- **A fibrewise equivalence of coCartesian fibrations acts on coCartesian sections by an
equivalence.** -/
theorem isEquivalence_coCartesianSections_map [Quasicategory B] [Quasicategory T]
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hfib : ∀ s, IsEquivalence (fibreMap F (rfl : F ≫ q = F ≫ q) s))
    {Φ : (coCartesianSections (F ≫ q) g : SSet.{u}) ⟶ coCartesianSections q g}
    (hΦ : Φ ≫ (coCartesianSections q g).ι =
      (coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map F ▷ T) :
    IsEquivalence Φ := by
  obtain ⟨Z, a, b, i, ha, hb, hab, hia, hib⟩ :=
    exists_trivialFibrations_of_fibrewise_equivalence hq hp hF hfib
  have := hq.1
  have := hp.1
  have : InnerFibration (b ≫ q) := ⟨MorphismProperty.comp_mem _ _ _ (fun _ _ j hj => by
    obtain ⟨_, _, _⟩ := hj
    exact hb _ (MorphismProperty.monomorphisms.infer_property _)) hq.1.mem⟩
  -- the three induced maps
  have hbc : ∀ e, IsCoCartesianEdge (b ≫ q) e → IsCoCartesianEdge q (b.app _ e) :=
    fun e he => (isCoCartesianEdge_comp_iff_of_rlp hb q e).1 he
  have hac : ∀ e, IsCoCartesianEdge (a ≫ F ≫ q) e → IsCoCartesianEdge (F ≫ q) (a.app _ e) :=
    fun e he => (isCoCartesianEdge_comp_iff_of_rlp ha _ e).1 he
  obtain ⟨Φb, hΦb⟩ := exists_coCartesianSections_map (g := g) hbc
  obtain ⟨Φa, hΦa⟩ := exists_coCartesianSections_map (g := g) hac
  have hq' : Quasicategory (coCartesianSections (F ≫ q) g : SSet.{u}) :=
    quasicategory_coCartesianSections_of_innerFibration _ g
  have := quasicategory_coCartesianSections_of_innerFibration q g
  have hZ : Quasicategory (coCartesianSections (b ≫ q) g : SSet.{u}) :=
    quasicategory_coCartesianSections_of_innerFibration _ g
  have heq : coCartesianSections (a ≫ F ≫ q) g = coCartesianSections (b ≫ q) g := by rw [hab]
  have : Quasicategory (coCartesianSections (a ≫ F ≫ q) g : SSet.{u}) := heq ▸ hZ
  let c : (coCartesianSections (a ≫ F ≫ q) g : SSet.{u}) ⟶ coCartesianSections (b ≫ q) g :=
    Subcomplex.homOfLE heq.le
  have hc : IsIso c := ⟨Subcomplex.homOfLE heq.ge, rfl, rfl⟩
  have hbdy : ∀ {U V : SSet.{u}} {f : U ⟶ V}, trivialFibrations f →
      ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f :=
    fun hf n => hf _ (MorphismProperty.monomorphisms.infer_property _)
  have hEa := isEquivalence_of_trivialFibration Φa
    (hbdy (trivialFibrations_coCartesianSections_map ha hΦa))
  have hEb : IsEquivalence (c ≫ Φb) := isEquivalence_of_trivialFibration _
    (hbdy (MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u}).rlp _ _
      (fun _ _ _ _ => inferInstance)
      (trivialFibrations_coCartesianSections_map hb hΦb)))
  -- the section of the span
  have hic : ∀ e, IsCoCartesianEdge (i ≫ a ≫ F ≫ q) e →
      IsCoCartesianEdge (a ≫ F ≫ q) (i.app _ e) := fun e he => by
    rw [isCoCartesianEdge_comp_iff_of_rlp ha, ← NatTrans.comp_app_apply, hia]
    rwa [← Category.assoc, hia, Category.id_comp] at he
  obtain ⟨Φi, hΦi⟩ := exists_coCartesianSections_map (g := g) hic
  have hid : coCartesianSections (F ≫ q) g = coCartesianSections (i ≫ a ≫ F ≫ q) g := by
    rw [← Category.assoc i, hia, Category.id_comp]
  let d : (coCartesianSections (F ≫ q) g : SSet.{u}) ⟶ coCartesianSections (a ≫ F ≫ q) g :=
    Subcomplex.homOfLE hid.le ≫ Φi
  have hd : d ≫ (coCartesianSections (a ≫ F ≫ q) g).ι =
      (coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map i ▷ T := by
    rw [Category.assoc, hΦi, ← Category.assoc, Subcomplex.homOfLE_ι]
  have hda : d ≫ Φa = 𝟙 _ := by
    rw [← cancel_mono (coCartesianSections (F ≫ q) g).ι, Category.assoc, hΦa, reassoc_of% hd,
      ← comp_whiskerRight, ← Functor.map_comp, hia]
    simp
  have hΦd : Φ = d ≫ c ≫ Φb := by
    rw [← cancel_mono (coCartesianSections q g).ι]
    simp only [Category.assoc]
    rw [hΦ, hΦb, ← Category.assoc c, Subcomplex.homOfLE_ι, reassoc_of% hd, ← comp_whiskerRight,
      ← Functor.map_comp, hib]
  rw [hΦd]
  refine IsEquivalence.comp (hEa.of_comp_right ?_) hEb
  rw [hda]
  exact ⟨hq', hq', 𝟙 _, by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
    by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩

end InfinityCat
