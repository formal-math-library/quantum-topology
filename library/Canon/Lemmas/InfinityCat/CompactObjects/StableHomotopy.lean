import Canon.Lemmas.CategoryTheory.Triangulated.HomCommutes
import Canon.Lemmas.InfinityCat.CompactObjects.HomotopyCocone
import Canon.Lemmas.InfinityCat.CompactObjects.StableCriterion
import Canon.Lemmas.InfinityCat.Stable.ConeSquare
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Compact objects of a stable ∞-category seen in its homotopy category

Let `C` be a stable ∞-category with colimits of spans, whose homotopy category is additive with
the shift identified with suspension. An object is compact as soon as the maps out of each of its
shifts in the homotopy category commute with filtered colimits (Lurie, *Higher algebra*,
Proposition 1.4.4.1).

## Main results

* `InfinityCat.isCardinalCompact_aleph0_of_homCommutes`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityFoundations CategoryTheory.Triangulated

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- An initial object is zero in an additive homotopy category. -/
theorem isZero_hoObj_of_isHomInitial [Preadditive (hoFunctor.obj C)] {o : C _⦋0⦌}
    (ho : IsHomInitial C o) : IsZero (hoObj o) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := C) (𝟙 (hoObj o))
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := C) (0 : hoObj o ⟶ hoObj o)
  rw [← ha, ← hb]
  exact homMk_eq_of_isHomInitial ho a b

/-- The pushout of a span from `a` to two zero objects is a suspension of `a`. -/
theorem isSuspension_of_edgeSpan {a o o' c : C _⦋0⦌} (q : Edge a o) (q' : Edge a o')
    {h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ h = edgeSpan q q')
    (hh : IsColimitCocone h c) (ho : IsZeroVertex C o) (ho' : IsZeroVertex C o') :
    IsSuspension C a c := by
  have hh' := (isColimitCocone_whiskerRight_iff squareSpanIsoHorn h c hh.1).2 hh
  obtain ⟨z, hzs, hzc, hpo⟩ := exists_pushoutSquare hh'
  rw [ι₀_comp_assoc, h₀] at hzs
  have hspan : hornSpan ((unitSquareEdge 0 0 1 0).map z) ((unitSquareEdge 0 0 0 1).map z) =
      edgeSpan q q' := by
    rw [← ι₀_spanCollapse_comp, ← Category.assoc, ι₀_spanCollapse, Category.assoc, hzs,
      Iso.inv_hom_id_assoc]
  have e₁ : ((unitSquareEdge 0 0 1 0).map z).edge = q.edge := by
    refine SSet.yonedaEquiv.symm.injective ?_
    refine Eq.trans ?_ ((congrArg (horn₂₀.ι₀₁ ≫ ·) hspan).trans (ι₀₁_edgeSpan q q'))
    exact (horn₂₀.isPushout.inl_desc _ _ _).symm
  have e₂ : ((unitSquareEdge 0 0 0 1).map z).edge = q'.edge := by
    refine SSet.yonedaEquiv.symm.injective ?_
    refine Eq.trans ?_ ((congrArg (horn₂₀.ι₀₂ ≫ ·) hspan).trans (ι₀₂_edgeSpan q q'))
    exact (horn₂₀.isPushout.inr_desc _ _ _).symm
  have ha : z.app _ (unitSquareVertex 0 0) = a :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (C.δ 1) e₁).trans q.src_eq)
  have h₁₀ : z.app _ (unitSquareVertex 1 0) = o :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) e₁).trans q.tgt_eq)
  have h₀₁ : z.app _ (unitSquareVertex 0 1) = o' :=
    ((unitSquareEdge 0 0 0 1).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) e₂).trans q'.tgt_eq)
  exact ha ▸ hzc ▸ isSuspension_of_square z (h₀₁.symm ▸ ho') (h₁₀.symm ▸ ho) hpo

/-- Every suspension is the pushout of a span to two zero objects. -/
theorem IsSuspension.exists_edgeSpan {a c : C _⦋0⦌} (hac : IsSuspension C a c) :
    ∃ (o o' : C _⦋0⦌) (q : Edge a o) (q' : Edge a o') (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      IsZeroVertex C o ∧ IsZeroVertex C o' ∧ ι₀ ≫ h = edgeSpan q q' ∧ IsColimitCocone h c := by
  obtain ⟨F, hF, rfl, rfl⟩ := hac
  rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at hF
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := hF
  exact ⟨_, _, (unitSquareEdge 0 0 1 0).map (homOfVertex F),
    (unitSquareEdge 0 0 0 1).map (homOfVertex F), spanCollapse ≫ homOfVertex F, h₁₀, h₀₁,
    ι₀_spanCollapse_comp _, (isPushoutSquare_iff_isColimitCocone _).1 hpo⟩

variable [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))

include φ in
/-- **Compactness is seen in the homotopy category**: an object of a stable ∞-category is compact
if the maps out of its shifts commute with filtered colimits. -/
theorem isCardinalCompact_aleph0_of_homCommutes (hC : IsStableCategory C)
    (hcol : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) {x : C _⦋0⦌}
    (hx : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K → ∀ (h : K ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌)
      (hh : IsColimitCocone h y) (n : ℤ),
      HomCommutes (𝟭 (hoFunctor.obj C)) (hoCocone h hh.1) ((hoObj x)⟦n⟧)) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x := by
  obtain ⟨z, hz⟩ := hC.exists_zero
  have hzero : ∀ {o : C _⦋0⦌}, IsHomInitial C o → IsZeroVertex C o := fun ho =>
    isZeroVertex_of_isStronglyInitial ⟨z, hz⟩ (isStronglyInitial_of_isHomInitial ho)
  refine isCardinalCompact_aleph0_of_homMk (fun x => ∀ (K : SSet.{u}),
    (∀ n, Small.{w} (K.obj n)) → SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K →
    ∀ (h : K ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌) (hh : IsColimitCocone h y) (n : ℤ),
      HomCommutes (𝟭 (hoFunctor.obj C)) (hoCocone h hh.1) ((hoObj x)⟦n⟧))
    ⟨z, hz.1⟩ ?_ ?_ ?_ ?_ hx
  · intro a o o' q q' ha ho ho'
    obtain ⟨h, c, hh₀, hh⟩ := hcol (edgeSpan q q')
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ
      (isSuspension_of_edgeSpan q q' hh₀ hh (hzero ho) (hzero ho'))
    exact ⟨h, c, hh₀, hh, fun K hKs hK g y hg n => .of_iso
      ((shiftFunctorAdd _ (1 : ℤ) n).app (hoObj a) ≪≫ (shiftFunctor _ n).mapIso e)
      (ha K hKs hK g y hg _)⟩
  · intro c hc
    obtain ⟨a, hac⟩ := exists_isSuspension_to hC c
    obtain ⟨o, o', q, q', h, ho, ho', hh₀, hh⟩ := hac.exists_edgeSpan
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hac
    refine ⟨a, o, o', q, q', h, fun K hKs hK g y hg n => .of_iso ?_ (hc K hKs hK g y hg (n - 1)),
      ho.1, ho'.1, hh₀, hh⟩
    exact (shiftFunctor _ (n - 1)).mapIso e.symm ≪≫
      ((shiftFunctorAdd' _ (1 : ℤ) (n - 1) n (by omega)).app (hoObj a)).symm
  · intro K hKs hK h y hh a ha f
    have := hK.1
    obtain ⟨k₀, g₀, hg⟩ := (HomCommutes.of_iso ((shiftFunctorZero _ ℤ).app (hoObj a))
      (ha K hKs hK h y hh 0)).1 (Truncated.HomotopyCategory.homMk f.toTruncated)
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective k₀
    obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq (E := C) g₀
    exact ⟨k, g, cylinderLeg h hh.1 k, rfl, hg⟩
  · intro K hKs hK h y hh a o ha ho k g ℓ q r hℓ e
    have := hK.1
    obtain rfl : ℓ = cylinderLeg h hh.1 k := Edge.ext hℓ
    have h0 : ∀ (v : hoObj a ⟶ hoObj o), v = 0 := fun v =>
      (isZero_hoObj_of_isHomInitial ho).eq_of_tgt _ _
    obtain ⟨k₁, l₀, hl⟩ := (HomCommutes.of_iso ((shiftFunctorZero _ ℤ).app (hoObj a))
      (ha K hKs hK h y hh 0)).2 (Truncated.HomotopyCategory.mk k)
      (Truncated.HomotopyCategory.homMk g.toTruncated)
      (e.trans ((congrArg (· ≫ _) (h0 (Truncated.HomotopyCategory.homMk q.toTruncated))).trans
        (zero_comp (C := hoFunctor.obj C))))
    obtain ⟨k', rfl⟩ := Truncated.HomotopyCategory.mk_surjective k₁
    obtain ⟨l, rfl⟩ := TwoCells.exists_homMk_eq (E := K) l₀
    obtain ⟨j⟩ := (isStronglyInitial_of_isHomInitial ho).nonempty_edge ((ι₀ ≫ h).app _ k')
    exact ⟨k', l, o, q, j, ho, hl.trans ((zero_comp (C := hoFunctor.obj C)).symm.trans
      (congrArg (· ≫ _) (h0 (Truncated.HomotopyCategory.homMk q.toTruncated)).symm))⟩

end InfinityCat
