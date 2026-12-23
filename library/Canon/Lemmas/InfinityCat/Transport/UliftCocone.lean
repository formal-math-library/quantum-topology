import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityFoundations.SmallColimits
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.SmallClosure
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Transport.UliftColimit

/-!
# Small colimits in a larger universe

A diagram in a lifted quasicategory whose shape is a lift comes from a diagram below, with the same
colimit cocones.  Every small simplicial set is a lift, so having small colimits and preserving
small filtered colimits do not depend on the universe of the quasicategory.

## Main results

* `InfinityCat.isColimitCocone_sset_ulift_iff`: colimit cocones on corresponding diagrams.
* `InfinityCat.isCardinalFiltered_ulift_iff`, `InfinityCat.hasSmallColimits_ulift_iff`,
  `InfinityCat.isAccessibleFunctor_ulift_iff`.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A simplicial set with `w`-small sets of simplices is a lift from any universe holding the
universe `w`. -/
theorem exists_iso_ulift_of_small [UnivLE.{w, u}] (A : SSet.{max u v})
    [∀ m, Small.{w} (A.obj m)] :
    ∃ K : SSet.{u}, (∀ m, Small.{w} (K.obj m)) ∧ Nonempty (uliftFunctor.{v}.obj K ≅ A) := by
  have : ∀ m, Small.{u} (A.obj m) := fun m ↦
    (small_congr (equivShrink.{w} (A.obj m))).2 (UnivLE.small _)
  obtain ⟨K, ⟨e⟩⟩ := Ulift.exists_iso A
  exact ⟨K, fun m ↦ (Ulift.small_obj_iff K m).1 ((small_congr (e.app m).toEquiv).2 inferInstance),
    ⟨e⟩⟩

variable {K X Y : SSet.{u}} {K' : SSet.{max u v}} (e : uliftFunctor.{v}.obj K ≅ K')

/-- Colimit cylinders on corresponding diagrams of a simplicial set and of its lift. -/
theorem isColimitCocone_iff_of_uliftCylinder_eq {h : K ⊗ Δ[1] ⟶ X}
    {h' : K' ⊗ Δ[1] ⟶ uliftFunctor.{v}.obj X}
    (hh : uliftCylinder.{v} h = (e.hom ▷ Δ[1]) ≫ h') (x : X _⦋0⦌) :
    IsColimitCocone h' (ULift.up x) ↔ IsColimitCocone h x := by
  rw [← isColimitCocone_ulift_iff, hh]
  refine ⟨fun hc ↦ hc.iso_comp e, fun hc ↦ ?_⟩
  simpa only [Iso.symm_hom, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp] using hc.iso_comp e.symm

/-- A cocone in a simplicial set gives one on every corresponding diagram in the lift. -/
theorem exists_cocone_ulift {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    {p' : K' ⟶ uliftFunctor.{v}.obj X} (hp : e.hom ≫ p' = uliftFunctor.{v}.map p) :
    ∃ c' : (coconeSpace p') _⦋0⦌,
      uliftCylinder.{v} (coconeCylinder c) = (e.hom ▷ Δ[1]) ≫ coconeCylinder c' ∧
        coconeApex c' = ULift.up (coconeApex c) := by
  obtain ⟨c', hc', hx⟩ := exists_coconeCylinder_eq (p := p')
    ((e.inv ▷ Δ[1]) ≫ uliftCylinder.{v} (coconeCylinder c)) (ULift.up (coconeApex c))
    (by rw [ι₀_comp_assoc, ι₀_uliftCylinder, ι₀_coconeCylinder, ← hp, Iso.inv_hom_id_assoc])
    (by rw [ι₁_comp_assoc, ι₁_uliftCylinder, ι₁_coconeCylinder]; rfl)
  exact ⟨c', by rw [hc', ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp], hx⟩

/-- A cocone in a lift comes from a cocone below. -/
theorem exists_cocone_of_ulift {p : K ⟶ X} {p' : K' ⟶ uliftFunctor.{v}.obj X}
    (hp : e.hom ≫ p' = uliftFunctor.{v}.map p) (c' : (coconeSpace p') _⦋0⦌) :
    ∃ c : (coconeSpace p) _⦋0⦌,
      uliftCylinder.{v} (coconeCylinder c) = (e.hom ▷ Δ[1]) ≫ coconeCylinder c' ∧
        coconeApex c' = ULift.up (coconeApex c) := by
  obtain ⟨h, hh⟩ := exists_uliftCylinder_eq ((e.hom ▷ Δ[1]) ≫ coconeCylinder c')
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := p) h (coconeApex c').down
    (Ulift.fullyFaithful.map_injective (by
      rw [← ι₀_uliftCylinder, hh, ι₀_comp_assoc, ι₀_coconeCylinder, hp]))
    (Ulift.fullyFaithful.map_injective (by
      rw [← ι₁_uliftCylinder, hh, ι₁_comp_assoc, ι₁_coconeCylinder]; rfl))
  exact ⟨c, by rw [hc, hh], by rw [hx]; rfl⟩

variable {e} {p : K ⟶ X} {p' : K' ⟶ uliftFunctor.{v}.obj X} {c : (coconeSpace p) _⦋0⦌}
  {c' : (coconeSpace p') _⦋0⦌}
  (hc : uliftCylinder.{v} (coconeCylinder c) = (e.hom ▷ Δ[1]) ≫ coconeCylinder c')
  (hx : coconeApex c' = ULift.up (coconeApex c))

include hc hx

/-- Corresponding cocones are colimit cocones together. -/
theorem isColimitCocone_sset_ulift_iff [Quasicategory X] :
    SSet.IsColimitCocone c' ↔ SSet.IsColimitCocone c := by
  have h := isColimitCocone_iff_of_uliftCylinder_eq e hc (coconeApex c)
  rw [← hx] at h
  exact ⟨fun k ↦ (h.1 (isColimitCocone_of_sset k)).sset,
    fun k ↦ (h.2 (isColimitCocone_of_sset k)).sset⟩

/-- A map carries corresponding cocones to colimits together with its lift. -/
theorem mapsToColimit_ulift_iff [Quasicategory Y] (F : X ⟶ Y) :
    MapsToColimit (uliftFunctor.{v}.map F) c' ↔ MapsToColimit F c := by
  rw [mapsToColimit_iff_isColimitCocone, mapsToColimit_iff_isColimitCocone, hx]
  exact isColimitCocone_iff_of_uliftCylinder_eq e
    (by rw [uliftCylinder_comp, hc, Category.assoc]) _

omit hc hx

/-- A simplex is nondegenerate exactly when its lift is. -/
theorem mem_nonDegenerate_ulift_iff {n : ℕ} (x : X _⦋n⦌) :
    (ULift.up x : (uliftFunctor.{v}.obj X) _⦋n⦌) ∈ (uliftFunctor.{v}.obj X).nonDegenerate n ↔
      x ∈ X.nonDegenerate n := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨m, hm, f, ⟨y⟩, hy⟩
    exact ⟨m, hm, f, y, congrArg ULift.down hy⟩
  · rintro ⟨m, hm, f, y, hy⟩
    exact ⟨m, hm, f, ⟨y⟩, congrArg ULift.up hy⟩

lemma hasCardinalLT_nonDegenerate_ulift_iff (A : SSet.{u}) (κ : Cardinal.{w}) :
    HasCardinalLT (Σ n, (uliftFunctor.{v}.obj A).nonDegenerate n) κ ↔
      HasCardinalLT (Σ n, A.nonDegenerate n) κ :=
  (hasCardinalLT_iff_of_equiv (Equiv.sigmaCongrRight fun _ ↦
    Equiv.subtypeEquiv Equiv.ulift fun x ↦ (mem_nonDegenerate_ulift_iff x.down)) κ)

/-- A simplicial set is filtered exactly when a simplicial set isomorphic to its lift is. -/
theorem isCardinalFiltered_ulift_iff {K : SSet.{u}} {K' : SSet.{max u v}}
    (e : uliftFunctor.{v}.obj K ≅ K') (κ : Cardinal.{w}) :
    SSet.IsCardinalFiltered.{w} κ K' ↔ SSet.IsCardinalFiltered.{w} κ K := by
  constructor
  · rintro ⟨hq, h⟩
    have : InnerFibration e.hom := ⟨MorphismProperty.of_isIso innerFibrations e.hom⟩
    refine ⟨(Ulift.quasicategory_iff K).1 (quasicategory_of_innerFibration e.hom), fun A p hA ↦ ?_⟩
    obtain ⟨c'⟩ := h _ (uliftFunctor.{v}.map p ≫ e.hom)
      ((hasCardinalLT_nonDegenerate_ulift_iff A κ).2 hA)
    obtain ⟨d, -⟩ := exists_coconeCylinder_eq (p := uliftFunctor.{v}.map p)
      (coconeCylinder c' ≫ e.inv) (e.inv.app _ (coconeApex c'))
      (by rw [← Category.assoc, ι₀_coconeCylinder, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
      (by rw [← Category.assoc, ι₁_coconeCylinder, const_comp])
    obtain ⟨c, -⟩ := exists_cocone_of_ulift (Iso.refl _) (p := p) (Category.id_comp _) d
    exact ⟨c⟩
  · rintro ⟨hq, h⟩
    have : InnerFibration e.inv := ⟨MorphismProperty.of_isIso innerFibrations e.inv⟩
    refine ⟨quasicategory_of_innerFibration e.inv, fun A p hA ↦ ?_⟩
    let R : (uliftFunctor.{v}.obj K).Subcomplex := Subcomplex.range (p ≫ e.inv)
    have : ∀ m, Small.{u} ((R : SSet.{max u v}).obj m) := fun m ↦
      small_of_injective (β := K.obj m) (f := fun z ↦ z.1.down)
        fun _ _ e ↦ Subtype.ext (ULift.ext _ _ e)
    obtain ⟨B, ⟨i⟩⟩ := Ulift.exists_iso (R : SSet.{max u v})
    obtain ⟨f, hf⟩ := Ulift.fullyFaithful.{v}.map_surjective (i.hom ≫ R.ι)
    have hB : HasCardinalLT (Σ n, B.nonDegenerate n) κ :=
      (hasCardinalLT_nonDegenerate_ulift_iff B κ).1
        ((hasCardinalLT_iff_of_equiv
          (Equiv.sigmaCongrRight fun n ↦ nonDegenerateEquivOfIso i (n := n)) κ).2
          (hasCardinalLT_nonDegenerate_range (p ≫ e.inv) hA))
    obtain ⟨c⟩ := h B f hB
    obtain ⟨c', -⟩ := exists_cocone_ulift i c (p' := R.ι) hf.symm
    obtain ⟨d, -⟩ := exists_coconeCylinder_eq (p := p)
      ((Subcomplex.toRange (p ≫ e.inv) ▷ Δ[1]) ≫ coconeCylinder c' ≫ e.hom)
      (e.hom.app _ (coconeApex c'))
      (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_coconeCylinder, ← Category.assoc,
        Subcomplex.toRange_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (by rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_coconeCylinder, const_comp, comp_const])
    exact ⟨d⟩

/-- Having all small colimits does not depend on the universe. -/
theorem hasSmallColimits_ulift_iff [UnivLE.{w, u}] [Quasicategory X] :
    HasSmallColimits.{w} (uliftFunctor.{v}.obj X) ↔ HasSmallColimits.{w} X := by
  constructor
  · intro h K hK p
    obtain ⟨c', hc'⟩ := h _ (fun m ↦ (Ulift.small_obj_iff K m).2 (hK m)) (uliftFunctor.{v}.map p)
    obtain ⟨c, hc, hx⟩ := exists_cocone_of_ulift (Iso.refl _) (p := p) (Category.id_comp _) c'
    exact ⟨c, (isColimitCocone_sset_ulift_iff hc hx).1 hc'⟩
  · intro h A hA p'
    obtain ⟨K, hK, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w} A
    obtain ⟨p, hp⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ p')
    obtain ⟨c, hc⟩ := h K hK p
    obtain ⟨c', hc', hx⟩ := exists_cocone_ulift e c hp.symm
    exact ⟨c', (isColimitCocone_sset_ulift_iff hc' hx).2 hc⟩

/-- Being an accessible functor does not depend on the universe. -/
theorem isAccessibleFunctor_ulift_iff [UnivLE.{w, u}] [Quasicategory X] [Quasicategory Y]
    (F : X ⟶ Y) :
    IsAccessibleFunctor.{w} (uliftFunctor.{v}.map F) ↔ IsAccessibleFunctor.{w} F := by
  constructor
  · rintro ⟨κ, hκ, h⟩
    refine ⟨κ, hκ, fun K hK p c hf hc ↦ ?_⟩
    obtain ⟨c', hc', hx⟩ := exists_cocone_ulift (Iso.refl _) c
      (p' := uliftFunctor.{v}.map p) (Category.id_comp _)
    exact (mapsToColimit_ulift_iff hc' hx F).1 (h _ (fun m ↦ (Ulift.small_obj_iff K m).2 (hK m))
      _ c' ((isCardinalFiltered_ulift_iff (Iso.refl _) κ).2 hf)
      ((isColimitCocone_sset_ulift_iff hc' hx).2 hc))
  · rintro ⟨κ, hκ, h⟩
    refine ⟨κ, hκ, fun A hA p' c' hf hc' ↦ ?_⟩
    obtain ⟨K, hK, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w} A
    obtain ⟨p, hp⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ p')
    obtain ⟨c, hc, hx⟩ := exists_cocone_of_ulift e hp.symm c'
    exact (mapsToColimit_ulift_iff hc hx F).2 (h K hK p c
      ((isCardinalFiltered_ulift_iff e κ).1 hf)
      ((isColimitCocone_sset_ulift_iff hc hx).1 hc'))

end InfinityCat
