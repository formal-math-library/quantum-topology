import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.Transport.UliftCocone
import Canon.Lemmas.InfinityCat.Transport.UliftComma
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.UliftHomSpace
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Presentability in a larger universe

Compactness of an object and presentability of a quasicategory are about small diagrams, and do
not change when the sets of simplices are lifted to a larger universe.

## Main results

* `InfinityCat.isCardinalCompact_ulift_iff`, `InfinityCat.isPresentable_ulift_iff`.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

/-- Lifting preserves finite limits of simplicial sets. -/
instance preservesLimitsOfSize_ulift : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{v, u} :=
  inferInstanceAs (PreservesLimitsOfSize.{0, 0}
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{v, u}))

variable {B E F G K X : SSet.{u}}

/-- Comma objects of maps out of isomorphic sources are isomorphic over their sources. -/
theorem exists_commaIso {E₁ F₁ : SSet.{u}} (e : E₁ ≅ E) (f : F₁ ≅ F) {p₁ : E₁ ⟶ B} {q₁ : F₁ ⟶ B}
    {p : E ⟶ B} {q : F ⟶ B} (hp : e.hom ≫ p = p₁) (hq : f.hom ≫ q = q₁) :
    ∃ r : comma p₁ q₁ ≅ comma p q,
      r.hom ≫ comma.toProd p q = comma.toProd p₁ q₁ ≫ (e.hom ⊗ₘ f.hom) := by
  subst hp hq
  let r : comma (e.hom ≫ p) (f.hom ≫ q) ⟶ comma p q :=
    pullback.map _ _ _ _ (𝟙 _) (e.hom ⊗ₘ f.hom) (𝟙 _) (by simp) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, Category.comp_id, tensorHom_fst, tensorHom_snd,
          tensorHom_fst_assoc, tensorHom_snd_assoc])
  have : IsIso r := pullback.map_isIso ..
  exact ⟨asIso r, pullback.lift_snd _ _ _⟩

/-- Base changes of the projections of corresponding comma objects are weak equivalences
together. -/
theorem isWeakEquivalence_fst_comma_ulift_iff {E' F' G' : SSet.{max u v}}
    (e : SSet.uliftFunctor.{v}.obj E ≅ E') (f : SSet.uliftFunctor.{v}.obj F ≅ F')
    (g : SSet.uliftFunctor.{v}.obj G ≅ G') {p : E ⟶ B} {q : F ⟶ B} {ι : G ⟶ E ⊗ F}
    {p' : E' ⟶ SSet.uliftFunctor.{v}.obj B} {q' : F' ⟶ SSet.uliftFunctor.{v}.obj B} {ι' : G' ⟶ E' ⊗ F'}
    (hp : e.hom ≫ p' = SSet.uliftFunctor.{v}.map p) (hq : f.hom ≫ q' = SSet.uliftFunctor.{v}.map q)
    (hι : g.hom ≫ ι' = SSet.uliftFunctor.{v}.map ι ≫ (Ulift.tensorIso E F).hom ≫ (e.hom ⊗ₘ f.hom)) :
    SSet.IsWeakEquivalence (pullback.fst (comma.toProd p' q') ι') ↔
      SSet.IsWeakEquivalence (pullback.fst (comma.toProd p q) ι) := by
  obtain ⟨r, hr⟩ := exists_commaIso e f hp hq
  let j : SSet.uliftFunctor.{v}.obj (comma p q) ≅ comma p' q' := asIso (uliftCommaMap p q) ≪≫ r
  let k : SSet.uliftFunctor.{v}.obj (E ⊗ F) ≅ E' ⊗ F' := Ulift.tensorIso E F ≪≫ (e ⊗ᵢ f)
  have hj : SSet.uliftFunctor.{v}.map (comma.toProd p q) ≫ k.hom = j.hom ≫ comma.toProd p' q' := by
    change _ ≫ _ ≫ (e.hom ⊗ₘ f.hom) = (uliftCommaMap p q ≫ r.hom) ≫ _
    rw [Category.assoc, hr, uliftCommaMap_toProd_assoc]
  have sq : IsPullback (SSet.uliftFunctor.{v}.map (pullback.fst (comma.toProd p q) ι) ≫ j.hom)
      (SSet.uliftFunctor.{v}.map (pullback.snd (comma.toProd p q) ι) ≫ g.hom)
      (comma.toProd p' q') ι' :=
    ((IsPullback.of_hasPullback (comma.toProd p q) ι).map SSet.uliftFunctor.{v}).of_iso (Iso.refl _)
      j g k (Category.id_comp _).symm (Category.id_comp _).symm hj hι.symm
  have e₁ : pullback.fst (comma.toProd p' q') ι' =
      sq.isoPullback.symm.hom ≫ SSet.uliftFunctor.{v}.map (pullback.fst _ _) ≫ j.hom := by
    rw [Iso.symm_hom, sq.isoPullback_inv_fst]
  rw [e₁]
  refine Iff.trans ?_ (Ulift.isWeakEquivalence_map_iff.{v} _)
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_iso_comp_iso _ j⟩
  have := h.of_iso_comp_iso sq.isoPullback j.symm
  simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using this

/-- For corresponding cocones the two compactness conditions are the same. -/
theorem isWeakEquivalence_compact_ulift_iff {K' : SSet.{max u v}} {e : SSet.uliftFunctor.{v}.obj K ≅ K'}
    {p : K ⟶ X} {p' : K' ⟶ SSet.uliftFunctor.{v}.obj X} {c : (coconeSpace p) _⦋0⦌}
    {c' : (coconeSpace p') _⦋0⦌}
    (hc : uliftCylinder.{v} (coconeCylinder c) = (e.hom ▷ Δ[1]) ≫ coconeCylinder c')
    (x : X _⦋0⦌) :
    SSet.IsWeakEquivalence (pullback.fst
        (comma.toProd (const (X := Δ[0]) (ULift.up x : (SSet.uliftFunctor.{v}.obj X) _⦋0⦌))
          (coconeHomotopy c'))
        (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K'))) ↔
      SSet.IsWeakEquivalence (pullback.fst
        (comma.toProd (const (X := Δ[0]) x) (coconeHomotopy c))
        (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) := by
  refine isWeakEquivalence_fst_comma_ulift_iff (Ulift.simplexIso ⦋0⦌)
    (Ulift.intervalTensorIso K ≪≫ whiskerLeftIso _ e)
    (Ulift.tensorIso _ _ ≪≫ (Ulift.simplexIso ⦋0⦌ ⊗ᵢ e)) rfl ?_ rfl
  rw [coconeHomotopy_eq_braiding_coconeCylinder, coconeHomotopy_eq_braiding_coconeCylinder,
    Functor.map_comp, ← Iso.hom_inv_id_assoc (uliftCylinderIso.{v} K)
      (SSet.uliftFunctor.{v}.map (coconeCylinder c))]
  change _ = _ ≫ _ ≫ uliftCylinder.{v} (coconeCylinder c)
  rw [hc]
  rfl

/-- An object is compact exactly when its lift is. -/
theorem isCardinalCompact_ulift_iff [UnivLE.{w, u}] [Quasicategory X] (κ : Cardinal.{w})
    (x : X _⦋0⦌) :
    IsCardinalCompact.{w} κ (X := SSet.uliftFunctor.{v}.obj X) (ULift.up x) ↔
      IsCardinalCompact.{w} κ x := by
  constructor
  · intro h K hK p c hf hc
    obtain ⟨c', hc', hx⟩ := exists_cocone_ulift (Iso.refl _) c
      (p' := SSet.uliftFunctor.{v}.map p) (Category.id_comp _)
    exact (isWeakEquivalence_compact_ulift_iff hc' x).1 (h _
      (fun m ↦ (Ulift.small_obj_iff K m).2 (hK m)) _ c'
      ((isCardinalFiltered_ulift_iff (Iso.refl _) κ).2 hf) ((isColimitCocone_sset_ulift_iff hc' hx).2 hc))
  · intro h A hA p' c' hf hc'
    obtain ⟨K, hK, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w} A
    obtain ⟨p, hp⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ p')
    obtain ⟨c, hc, hx⟩ := exists_cocone_of_ulift e hp.symm c'
    exact (isWeakEquivalence_compact_ulift_iff hc x).2 (h K hK p c
      ((isCardinalFiltered_ulift_iff e κ).1 hf)
      ((isColimitCocone_sset_ulift_iff hc hx).1 hc'))

/-- A mapping space is weakly small exactly when that of the lift is. -/
theorem exists_small_homSpace_ulift_iff [UnivLE.{w, u}] (a b : X _⦋0⦌) :
    (∃ (Y : SSet.{max u v}) (_ : ∀ n, Small.{w} (Y.obj n))
        (f : Y ⟶ homSpace (SSet.uliftFunctor.{v}.obj X) (ULift.up a) (ULift.up b)),
      SSet.IsWeakEquivalence f) ↔
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (f : Y ⟶ homSpace X a b),
      SSet.IsWeakEquivalence f := by
  obtain ⟨i⟩ := Ulift.nonempty_homSpace_iso.{v} a b
  constructor
  · rintro ⟨A, hA, f', hf'⟩
    obtain ⟨Y, hY, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w} A
    obtain ⟨f, hf⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ f' ≫ i.inv)
    exact ⟨Y, hY, f, (Ulift.isWeakEquivalence_map_iff.{v} f).1
      (hf ▸ hf'.of_iso_comp_iso e i.symm)⟩
  · rintro ⟨Y, hY, f, hf⟩
    exact ⟨_, fun m ↦ (Ulift.small_obj_iff Y m).2 (hY m), 𝟙 _ ≫ SSet.uliftFunctor.{v}.map f ≫ i.hom,
      ((Ulift.isWeakEquivalence_map_iff.{v} f).2 hf).of_iso_comp_iso (Iso.refl _) i⟩

/-- A quasicategory is presentable exactly when its lift is. -/
theorem isPresentable_ulift_iff [UnivLE.{w, u}] [Quasicategory X] :
    IsPresentable.{w} (SSet.uliftFunctor.{v}.obj X) ↔ IsPresentable.{w} X := by
  refine and_congr (hasSmallColimits_ulift_iff (X := X)) (and_congr ?_ ?_)
  · exact ⟨fun h a b ↦ (exists_small_homSpace_ulift_iff a b).1 (h ⟨a⟩ ⟨b⟩),
      fun h a b ↦ (exists_small_homSpace_ulift_iff a.down b.down).2 (h a.down b.down)⟩
  constructor
  · rintro ⟨κ, S, hκ, hS, hcomp, hgen⟩
    refine ⟨κ, ULift.up ⁻¹' S, hκ, small_of_injective (β := S) (f := fun s ↦ ⟨⟨s.1⟩, s.2⟩)
      fun s t h ↦ Subtype.ext (congrArg (fun z ↦ z.1.down) h),
      fun s hs ↦ (isCardinalCompact_ulift_iff κ s).1 (hcomp _ hs), fun x ↦ ?_⟩
    obtain ⟨A, hA, p', c', hf, hmem, hc', hx'⟩ := hgen ⟨x⟩
    obtain ⟨K, hK, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w} A
    obtain ⟨p, hp⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ p')
    obtain ⟨c, hc, hx⟩ := exists_cocone_of_ulift e hp.symm c'
    refine ⟨K, hK, p, c, (isCardinalFiltered_ulift_iff e κ).1 hf, fun k ↦ ?_,
      (isColimitCocone_sset_ulift_iff hc hx).1 hc', congrArg ULift.down (hx.symm.trans hx')⟩
    have h₁ : (ULift.up (p.app _ k) : (SSet.uliftFunctor.{v}.obj X) _⦋0⦌) =
        p'.app _ (e.hom.app _ ⟨k⟩) := congrArg (fun φ ↦ φ.app _ ⟨k⟩) hp
    exact (congrArg (· ∈ S) h₁).mpr (hmem _)
  · rintro ⟨κ, S, hκ, hS, hcomp, hgen⟩
    refine ⟨κ, ULift.down ⁻¹' S, hκ, small_of_injective (β := S) (f := fun s ↦ ⟨s.1.down, s.2⟩)
      fun s t h ↦ Subtype.ext (ULift.ext _ _ (congrArg Subtype.val h)),
      fun s hs ↦ (isCardinalCompact_ulift_iff κ s.down).2 (hcomp _ hs), fun x ↦ ?_⟩
    obtain ⟨K, hK, p, c, hf, hmem, hc, hx⟩ := hgen x.down
    obtain ⟨c', hc', hx'⟩ := exists_cocone_ulift (Iso.refl _) c
      (p' := SSet.uliftFunctor.{v}.map p) (Category.id_comp _)
    exact ⟨_, fun m ↦ (Ulift.small_obj_iff K m).2 (hK m), _, c',
      (isCardinalFiltered_ulift_iff (Iso.refl _) κ).2 hf, fun k ↦ hmem k.down,
      (isColimitCocone_sset_ulift_iff hc' hx').2 hc, hx'.trans (congrArg ULift.up hx)⟩

end InfinityCat
