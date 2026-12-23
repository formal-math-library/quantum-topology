import Canon.Lemmas.InfinityCat.ColimitSkeleta.Preservation
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed

/-!
# Closure under colimits from coproducts and pushouts

A set of objects of a quasicategory that is closed under equivalence and contains a vertex of a
colimit of each small discrete diagram and of each span in it is closed under all small colimits:
the full subcategory on it has all small colimits and its inclusion preserves them.

## Main results

* `InfinityCat.isClosedUnderSmallColimits_of_small`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)}

omit [Quasicategory C] in
/-- A diagram in a full subcategory has a colimit preserved by the inclusion when its image has
one with vertex in the subcategory. -/
theorem hasPreservedColimit_fullSubcomplex_ι {K : SSet.{u}}
    (p : K ⟶ (fullSubcomplex C P : SSet.{u}))
    (h : ∃ c : (altSlice (p ≫ (fullSubcomplex C P).ι)) _⦋0⦌, IsStronglyInitial c ∧
      (altSlice.forget (p ≫ (fullSubcomplex C P).ι)).app _ c ∈ P) :
    HasPreservedColimit (fullSubcomplex C P).ι p := by
  obtain ⟨c, hc, hcP⟩ := h
  let i := (fullSubcomplex C P).ι
  obtain ⟨g, x, hp, hx, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
  replace hcP : x ∈ P := (SSet.yonedaEquiv_const _ : _ = x) ▸ hcP
  have hg : ∀ a, g.app _ a ∈ P := by
    rintro ⟨k, t⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · exact (congrArg (fun φ : K ⟶ C => φ.app (op ⦋0⦌) k) hp).symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2
    · refine Set.mem_of_eq_of_mem ?_ hcP
      exact (congrArg (fun φ : K ⟶ C => φ.app (op ⦋0⦌) k) hx).trans (const_app_vertex _ _)
  let g' : K ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}) :=
    Subcomplex.lift g (range_le_fullSubcomplex g hg)
  let x' : (fullSubcomplex C P : SSet.{u}) _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hcP⟩
  have hp' : ι₀ ≫ g' = p := by
    rw [← cancel_mono i, Category.assoc]
    exact hp
  have hx' : ι₁ ≫ g' = const x' := by
    rw [← cancel_mono i, Category.assoc, const_comp]
    exact hx
  have hcol : IsColimitCocone g x :=
    (isColimitCocone_iff_isStronglyInitial_coconeVertexOf g x hp hx).2 hc
  refine ⟨_, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf g' x' hp' hx').1
    (isColimitCocone_of_comp_fullSubcomplex_ι g' x' hcol), ?_⟩
  rw [altSlice.postcomp_app_coconeVertexOf]
  exact hc

/-- **Closure under colimits from coproducts and pushouts.** -/
theorem isClosedUnderSmallColimits_of_small
    (hiso : ∀ (x y : C _⦋0⦌) (e : Edge x y), IsInvertibleEdge e → x ∈ P → y ∈ P)
    (hcoprod : ∀ (J : Type u) [Small.{w} J] (p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C),
      (∀ v, p.app _ v ∈ P) → ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
        (altSlice.forget p).app _ c ∈ P)
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C, (∀ v, σ.app _ v ∈ P) →
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c ∧ (altSlice.forget σ).app _ c ∈ P) :
    IsClosedUnderSmallColimits.{w} C P := by
  have := quasicategory_fullSubcomplex P
  let i := (fullSubcomplex C P).ι
  have hmem : ∀ {L : SSet.{u}} (p : L ⟶ (fullSubcomplex C P : SSet.{u})) v,
      (p ≫ i).app _ v ∈ P := fun p v => (vertex_mem_fullSubcomplex_iff _).1 (p.app _ v).2
  have hc : ∀ (J : Type u) [Small.{w} J]
      (p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ (fullSubcomplex C P : SSet.{u})),
      HasPreservedColimit i p := fun J _ p =>
    hasPreservedColimit_fullSubcomplex_ι p (hcoprod J (p ≫ i) (hmem p))
  have hs : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ (fullSubcomplex C P : SSet.{u}),
      HasPreservedColimit i σ := fun σ =>
    hasPreservedColimit_fullSubcomplex_ι σ (hpush (σ ≫ i) (hmem σ))
  intro K hK p c hp hcol
  obtain ⟨p', rfl⟩ : ∃ p', p' ≫ i = p :=
    ⟨Subcomplex.lift p (range_le_fullSubcomplex p hp), Subcomplex.lift_ι _ _⟩
  have hK' : ∀ n, Small.{w} (K.obj n) := hK
  obtain ⟨g, x, hg, hgx⟩ := hasColimitsOfShape_iff_altSlice.2
    (fun q => exists_isStronglyInitial_of_small
      (fun J _ r => (hc J r).imp fun _ => And.left) (fun σ => (hs σ).imp fun _ => And.left) K q) p'
  obtain ⟨e, he⟩ := (preservesColimitsOfShape_of_small hc hs K hK g x hgx).exists_isInvertibleEdge
    (isColimitCocone_of_sset hcol) (by rw [← Category.assoc, hg, ι₀_coconeCylinder])
  exact hiso _ _ e he ((vertex_mem_fullSubcomplex_iff _).1 x.2)

end InfinityCat
