import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.TensorPresentable
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationLift
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Presentability along trivial fibrations

Diagrams, cocones, comma objects and mapping spaces lift along a trivial fibration of
quasicategories, so compact objects, small colimits and presentability correspond.

## Main results

* `InfinityCat.isCardinalCompact_iff_of_trivialFibration`
* `InfinityCat.hasSmallColimits_iff_of_trivialFibration`
* `InfinityCat.isPresentableRelativeTo_iff_of_trivialFibration`,
  `InfinityCat.isPresentable_iff_of_trivialFibration`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {X Y K E F G : SSet.{u}} [Quasicategory X] [Quasicategory Y] {π : X ⟶ Y}

omit [Quasicategory X] [Quasicategory Y] in
/-- Base changes of the projection of a comma object along a trivial fibration are weak
equivalences together. -/
theorem isWeakEquivalence_fst_comma_iff_of_trivialFibration (hπ : trivialFibrations π)
    {a : E ⟶ X} {q : F ⟶ X} {a' : E ⟶ Y} {q' : F ⟶ Y} (ha : a ≫ π = a') (hq : q ≫ π = q')
    (ι : G ⟶ E ⊗ F) :
    SSet.IsWeakEquivalence (pullback.fst (comma.toProd a q) ι) ↔
      SSet.IsWeakEquivalence (pullback.fst (comma.toProd a' q') ι) := by
  subst ha hq
  let m := commaMap π a q
  let m' : pullback (comma.toProd a q) ι ⟶ pullback (comma.toProd (a ≫ π) (q ≫ π)) ι :=
    pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _)
      (by rw [Category.assoc, commaMap_toProd, pullback.condition])
  have sq : IsPullback (pullback.fst (comma.toProd a q) ι) m' m
      (pullback.fst (comma.toProd (a ≫ π) (q ≫ π)) ι) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    rw [commaMap_toProd, pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  have hm : trivialFibrations m := trivialFibrations_commaMap hπ a q
  have hm' : trivialFibrations m' :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) sq hm
  have w₁ := (Ulift.isWeakEquivalence_iff_higherCat m).1 (isWeakEquivalence_of_trivialFibrations hm)
  have w₂ := (Ulift.isWeakEquivalence_iff_higherCat m').1
    (isWeakEquivalence_of_trivialFibrations hm')
  rw [Ulift.isWeakEquivalence_iff_higherCat, Ulift.isWeakEquivalence_iff_higherCat]
  refine ⟨fun h ↦ w₂.of_comp_left (sq.w ▸ h.comp w₁), fun h ↦ w₁.of_comp_right ?_⟩
  rw [sq.w]
  exact w₂.comp h

/-- Cocones that correspond along a trivial fibration are colimit cocones together. -/
theorem isColimitCocone_sset_iff_of_trivialFibration (hπ : trivialFibrations π) {p : K ⟶ X}
    {q : K ⟶ Y} {c : (coconeSpace p) _⦋0⦌} {c' : (coconeSpace q) _⦋0⦌}
    (hc : coconeCylinder c ≫ π = coconeCylinder c') (hx : π.app _ (coconeApex c) = coconeApex c') :
    SSet.IsColimitCocone c' ↔ SSet.IsColimitCocone c := by
  have h := isColimitCocone_comp_iff_of_trivialFibration hπ (ι₁_coconeCylinder c)
  rw [hc, hx] at h
  exact ⟨fun k ↦ (h.1 (isColimitCocone_of_sset k)).sset,
    fun k ↦ (h.2 (isColimitCocone_of_sset k)).sset⟩

omit [Quasicategory X] [Quasicategory Y] in
/-- A cocone goes down along a map. -/
theorem exists_cocone_map (π : X ⟶ Y) {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    ∃ c' : (coconeSpace (p ≫ π)) _⦋0⦌,
      coconeCylinder c ≫ π = coconeCylinder c' ∧ π.app _ (coconeApex c) = coconeApex c' :=
  ⟨(coconeSpaceMap π p).app _ c, (coconeCylinder_coconeSpaceMap π p c).symm,
    (coconeApex_coconeSpaceMap π p c).symm⟩

omit [Quasicategory X] [Quasicategory Y] in
/-- A cocone comes up along a trivial fibration, over a lift of its diagram and to every vertex
over its apex. -/
theorem exists_cocone_lift (hπ : trivialFibrations π) {p : K ⟶ X} {q : K ⟶ Y} (hpq : p ≫ π = q)
    (c' : (coconeSpace q) _⦋0⦌) (x : X _⦋0⦌) (hx : π.app _ x = coconeApex c') :
    ∃ c : (coconeSpace p) _⦋0⦌, coconeCylinder c ≫ π = coconeCylinder c' ∧ coconeApex c = x := by
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cocone_lift_of_trivialFibrations hπ (p := p)
    (h := coconeCylinder c') (x := x) (by rw [ι₀_coconeCylinder, hpq])
    (by rw [ι₁_coconeCylinder, hx])
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x h₀ h₁
  exact ⟨c, by rw [hc, hh], ha⟩

/-- A trivial fibration carries colimit cocones to colimit cocones. -/
theorem mapsToColimit_iff_of_trivialFibration (hπ : trivialFibrations π) {p : K ⟶ X}
    (c : (coconeSpace p) _⦋0⦌) : MapsToColimit π c ↔ SSet.IsColimitCocone c := by
  obtain ⟨c', hc, hx⟩ := exists_cocone_map π c
  rw [mapsToColimit_iff_isColimitCocone, hc, hx,
    ← isColimitCocone_sset_iff_of_trivialFibration hπ hc hx]
  exact ⟨IsColimitCocone.sset, isColimitCocone_of_sset⟩

/-- Quasicategories joined by a trivial fibration have small colimits together. -/
theorem hasSmallColimits_iff_of_trivialFibration (hπ : trivialFibrations π) :
    HasSmallColimits.{w} X ↔ HasSmallColimits.{w} Y := by
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations hπ
  constructor
  · intro h K hK q
    obtain ⟨c, hc⟩ := h K hK (q ≫ s)
    obtain ⟨c', hc', hx⟩ := exists_cocone_map π c
    have hc'' := (isColimitCocone_sset_iff_of_trivialFibration hπ hc' hx).2 hc
    have e : (q ≫ s) ≫ π = q := by rw [Category.assoc, hs, Category.comp_id]
    exact e ▸ ⟨c', hc''⟩
  · intro h K hK p
    obtain ⟨c', hc'⟩ := h K hK (p ≫ π)
    have hx : π.app _ (s.app _ (coconeApex c')) = coconeApex c' :=
      congrArg (fun φ : Y ⟶ Y ↦ φ.app _ (coconeApex c')) hs
    obtain ⟨c, hc, ha⟩ := exists_cocone_lift hπ rfl c' _ hx
    exact ⟨c, (isColimitCocone_sset_iff_of_trivialFibration hπ hc (ha ▸ hx)).1 hc'⟩

/-- An object is compact exactly when its image under a trivial fibration is. -/
theorem isCardinalCompact_iff_of_trivialFibration (hπ : trivialFibrations π)
    (κ : Cardinal.{w}) (x : X _⦋0⦌) :
    SSet.IsCardinalCompact.{w} κ (π.app _ x) ↔ SSet.IsCardinalCompact.{w} κ x := by
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations hπ
  have key : ∀ {K : SSet.{u}} {p : K ⟶ X} {q : K ⟶ Y} {c : (coconeSpace p) _⦋0⦌}
      {c' : (coconeSpace q) _⦋0⦌}, coconeCylinder c ≫ π = coconeCylinder c' →
      coconeHomotopy c ≫ π = coconeHomotopy c' := fun {K p q c c'} hc ↦ by
    rw [coconeHomotopy_eq_braiding_coconeCylinder, coconeHomotopy_eq_braiding_coconeCylinder,
      Category.assoc, hc]
  constructor
  · intro h K hK p c hf hc
    obtain ⟨c', hc', hx⟩ := exists_cocone_map π c
    exact (isWeakEquivalence_fst_comma_iff_of_trivialFibration hπ (const_comp x π) (key hc') _).2
      (h K hK _ c' hf ((isColimitCocone_sset_iff_of_trivialFibration hπ hc' hx).2 hc))
  · intro h K hK q c' hf hc'
    have hx : π.app _ (s.app _ (coconeApex c')) = coconeApex c' :=
      congrArg (fun φ : Y ⟶ Y ↦ φ.app _ (coconeApex c')) hs
    obtain ⟨c, hc, ha⟩ := exists_cocone_lift hπ (p := q ≫ s)
      (by rw [Category.assoc, hs, Category.comp_id]) c' _ hx
    exact (isWeakEquivalence_fst_comma_iff_of_trivialFibration hπ (const_comp x π) (key hc) _).1
      (h K hK _ c hf ((isColimitCocone_sset_iff_of_trivialFibration hπ hc (ha ▸ hx)).1 hc'))

omit [Quasicategory X] [Quasicategory Y] in
/-- A mapping space is weakly small exactly when that of the images is. -/
theorem exists_small_homSpace_iff_of_trivialFibration (hπ : trivialFibrations π) (a b : X _⦋0⦌) :
    (∃ (Z : SSet.{u}) (_ : ∀ n, Small.{w} (Z.obj n)) (f : Z ⟶ homSpace X a b),
      SSet.IsWeakEquivalence f) ↔
    ∃ (Z : SSet.{u}) (_ : ∀ n, Small.{w} (Z.obj n))
        (f : Z ⟶ homSpace Y (π.app _ a) (π.app _ b)), SSet.IsWeakEquivalence f := by
  have hm := trivialFibrations_homSpaceCongrHom hπ a b
  have wm := (Ulift.isWeakEquivalence_iff_higherCat _).1 (isWeakEquivalence_of_trivialFibrations hm)
  obtain ⟨t, ht⟩ := SSet.exists_section_of_trivialFibrations hm
  simp only [Ulift.isWeakEquivalence_iff_higherCat]
  constructor
  · rintro ⟨Z, hZ, f, hf⟩
    exact ⟨Z, hZ, _, hf.comp wm⟩
  · rintro ⟨Z, hZ, f, hf⟩
    refine ⟨Z, hZ, f ≫ t, wm.of_comp_right ?_⟩
    rwa [Category.assoc, ht, Category.comp_id]

/-- Quasicategories joined by a trivial fibration are presentable relative to the same
cardinals. -/
theorem isPresentableRelativeTo_iff_of_trivialFibration (hπ : trivialFibrations π)
    (κ : Cardinal.{w}) : IsPresentableRelativeTo κ X ↔ IsPresentableRelativeTo κ Y := by
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations hπ
  have hsv : ∀ y : Y _⦋0⦌, π.app _ (s.app _ y) = y := fun y ↦
    congrArg (fun φ : Y ⟶ Y ↦ φ.app _ y) hs
  refine and_congr (hasSmallColimits_iff_of_trivialFibration hπ) (and_congr ?_ ?_)
  · refine ⟨fun h a b ↦ ?_,
      fun h a b ↦ (exists_small_homSpace_iff_of_trivialFibration hπ a b).2 (h _ _)⟩
    have := (exists_small_homSpace_iff_of_trivialFibration hπ (s.app _ a) (s.app _ b)).1 (h _ _)
    rwa [hsv, hsv] at this
  constructor
  · rintro ⟨S, hS, hcomp, hgen⟩
    refine ⟨(fun x ↦ π.app _ x) '' S,
      @small_of_surjective _ _ hS _ Set.imageFactorization_surjective, ?_, fun y ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (isCardinalCompact_iff_of_trivialFibration hπ κ x).2 (hcomp x hx)
    obtain ⟨K, hK, p, c, hf, hmem, hc, hx⟩ := hgen (s.app _ y)
    obtain ⟨c', hc', hx'⟩ := exists_cocone_map π c
    exact ⟨K, hK, _, c', hf, fun k ↦ ⟨_, hmem k, rfl⟩,
      (isColimitCocone_sset_iff_of_trivialFibration hπ hc' hx').2 hc,
      by rw [← hx', hx, hsv]⟩
  · rintro ⟨S, hS, hcomp, hgen⟩
    refine ⟨(fun y ↦ s.app _ y) '' S,
      @small_of_surjective _ _ hS _ Set.imageFactorization_surjective, ?_, fun x ↦ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [← isCardinalCompact_iff_of_trivialFibration hπ κ, hsv]
      exact hcomp y hy
    obtain ⟨K, hK, q, c', hf, hmem, hc', hy⟩ := hgen (π.app _ x)
    obtain ⟨c, hc, ha⟩ := exists_cocone_lift hπ (p := q ≫ s)
      (by rw [Category.assoc, hs, Category.comp_id]) c' x hy.symm
    exact ⟨K, hK, _, c, hf, fun k ↦ ⟨_, hmem k, rfl⟩,
      (isColimitCocone_sset_iff_of_trivialFibration hπ hc (by rw [ha, hy])).1 hc', ha⟩

/-- Quasicategories joined by a trivial fibration are presentable together. -/
theorem isPresentable_iff_of_trivialFibration (hπ : trivialFibrations π) :
    IsPresentable.{w} X ↔ IsPresentable.{w} Y := by
  constructor <;> rintro ⟨h₁, h₂, κ, S, hκ, h⟩
  · obtain ⟨g₁, g₂, S', g⟩ :=
      (isPresentableRelativeTo_iff_of_trivialFibration hπ κ).1 ⟨h₁, h₂, S, h⟩
    exact ⟨g₁, g₂, κ, S', hκ, g⟩
  · obtain ⟨g₁, g₂, S', g⟩ :=
      (isPresentableRelativeTo_iff_of_trivialFibration hπ κ).2 ⟨h₁, h₂, S, h⟩
    exact ⟨g₁, g₂, κ, S', hκ, g⟩

end InfinityCat
