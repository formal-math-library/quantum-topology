import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Where the initial vertices of fibre products lie

A fibre product of left fibrations over `C` with strongly initial vertices has one that lies over
a colimit of the span of their images.  So if a set of vertices of `C` is closed under pushouts
and holds the three images, it holds the image of the initial vertex of the fibre product.

## Main results

* `InfinityCat.exists_isStronglyInitial_of_isPullback_mem`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- A map out of the interval with given ends has only these two vertices. -/
theorem app_mem_of_ends {Φ : Set (C _⦋0⦌)} {h : (Δ[1] : SSet.{u}) ⟶ C} {x y : C _⦋0⦌}
    (h₀ : intervalZero ≫ h = SSet.const x) (h₁ : intervalOne ≫ h = SSet.const y) (hx : x ∈ Φ)
    (hy : y ∈ Φ) (t : (Δ[1] : SSet.{u}) _⦋0⦌) : h.app _ t ∈ Φ := by
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases j
  · have e := congrArg (fun f : Δ[0] ⟶ C => f.app _ (stdSimplex.obj₀Equiv.symm 0)) h₀
    exact (show h.app _ (stdSimplex.obj₀Equiv.symm 0) = x from e.trans (yonedaEquiv_const x)) ▸ hx
  · have e := congrArg (fun f : Δ[0] ⟶ C => f.app _ (stdSimplex.obj₀Equiv.symm 0)) h₁
    exact (show h.app _ (stdSimplex.obj₀Equiv.symm 1) = y from e.trans (yonedaEquiv_const y)) ▸ hy

variable [Quasicategory C]

/-- **Gluing colimits inside a class of vertices**: if the colimit of a span with vertices in `Φ`
lies in `Φ`, a fibre product of left fibrations with strongly initial vertices over `Φ` has one
over `Φ`. -/
theorem exists_isStronglyInitial_of_isPullback_mem (Φ : Set (C _⦋0⦌))
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C, (∀ i, σ.app _ i ∈ Φ) →
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c ∧ (altSlice.forget σ).app _ c ∈ Φ)
    {E TA TB TD : SSet.{u}} {πA : TA ⟶ C} {πB : TB ⟶ C} {πD : TD ⟶ C} (hA : leftFibrations πA)
    (hB : leftFibrations πB) (hD : leftFibrations πD) {pA : TA ⟶ TB} {pD : TD ⟶ TB}
    (wA : pA ≫ πB = πA) (wD : pD ≫ πB = πD) (hpD : leftFibrations pD) {a : TA _⦋0⦌}
    (ha : IsStronglyInitial a) {b : TB _⦋0⦌} (hb : IsStronglyInitial b) {d : TD _⦋0⦌}
    (hd : IsStronglyInitial d) {e₁ : E ⟶ TA} {e₂ : E ⟶ TD} (sqE : IsPullback e₁ e₂ pA pD)
    (haΦ : πA.app _ a ∈ Φ) (hbΦ : πB.app _ b ∈ Φ) (hdΦ : πD.app _ d ∈ Φ) :
    ∃ e : E _⦋0⦌, IsStronglyInitial e ∧ (e₁ ≫ πA).app _ e ∈ Φ := by
  have := hA.innerFibration
  have := hB.innerFibration
  have := hD.innerFibration
  have : Quasicategory TA := quasicategory_of_innerFibration πA
  have : Quasicategory TB := quasicategory_of_innerFibration πB
  have : Quasicategory TD := quasicategory_of_innerFibration πD
  obtain ⟨f, hf₀, hf₁⟩ := exists_edge_of_isStronglyInitial hb (const a ≫ pA)
  obtain ⟨g, hg₀, hg₁⟩ := exists_edge_of_isStronglyInitial hb (const d ≫ pD)
  have h₀ : ∀ (h : (Δ[1] : SSet.{u}) ⟶ TB), intervalZero ≫ h = const b →
      intervalZero ≫ h ≫ πB = const (πB.app _ b) := fun h e => by
    rw [← Category.assoc, e, const_comp]
  have hl : pushout.inl intervalZero.{u} intervalZero.{u} ≫ gluing.span πB hf₀ hg₀ = f ≫ πB :=
    pushout.inl_desc _ _ _
  have hr : pushout.inr intervalZero.{u} intervalZero.{u} ≫ gluing.span πB hf₀ hg₀ = g ≫ πB :=
    pushout.inr_desc _ _ _
  have hend : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, (f ≫ πB).app _ t ∈ Φ ∧ (g ≫ πB).app _ t ∈ Φ :=
    fun t => ⟨app_mem_of_ends (h₀ f hf₀) (by rw [reassoc_of% hf₁, wA, const_comp]) hbΦ haΦ t,
      app_mem_of_ends (h₀ g hg₀) (by rw [reassoc_of% hg₁, wD, const_comp]) hbΦ hdΦ t⟩
  obtain ⟨c, hc, hcΦ⟩ := hpush (gluing.span πB hf₀ hg₀) fun i => by
    have hk := (IsPushout.of_hasPushout intervalZero.{u} intervalZero.{u}).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ :
        (∃ t, (pushout.inl intervalZero.{u} intervalZero.{u}).app _ t = i) ∨
          ∃ t, (pushout.inr intervalZero.{u} intervalZero.{u}).app _ t = i := by
      obtain ⟨(_ | _ | _), t, ht⟩ := Types.jointly_surjective_of_isColimit hk.isColimit i
      · exact Or.inl ⟨intervalZero.app _ t, ht⟩
      · exact Or.inl ⟨t, ht⟩
      · exact Or.inr ⟨t, ht⟩
    · rw [← NatTrans.comp_app_apply, hl]
      exact (hend t).1
    · rw [← NatTrans.comp_app_apply, hr]
      exact (hend t).2
  have hcyl := gluing.trivialFibrations_pairCylinder πB hf₀ hf₁ hg₀ hg₁ (wA ▸ hA) hB (wD ▸ hD) hpD
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations hcyl
  let z := s.app _ c
  have hz : (gluing.pairCylinder πB hf₀ hf₁ hg₀ hg₁).app _ z = c :=
    congrArg (fun φ => φ.app (op ⦋0⦌) c) hs
  have hzi : IsStronglyInitial z :=
    (isStronglyInitial_app_iff_of_trivialFibration hcyl z).1 (hz.symm ▸ hc)
  have hv := gluing.trivialFibrations_pairVertex hf₀ hf₁ hg₀ hg₁ hpD ha hb hd sqE
  refine ⟨_, (isStronglyInitial_app_iff_of_trivialFibration hv z).2 hzi, ?_⟩
  have e : gluing.pairVertex hf₀ hf₁ hg₀ hg₁ sqE ≫ e₁ ≫ πA =
      gluing.pairCylinder πB hf₀ hf₁ hg₀ hg₁ ≫ altSlice.forget _ := by
    rw [IsPullback.lift_fst_assoc, ← wA, Category.assoc, ← Category.assoc (gluing.legVertex pA hf₁),
      ← gluing.legSource_forget pA hf₁ hf₀, Category.assoc,
      ← altSlice.postcomp_forget πB (rfl : const b ≫ πB = _), ← Category.assoc (gluing.legSource _ _ _),
      gluing.legSource_postcomp pA hf₁ hf₀ rfl, Category.assoc,
      altSlice.restrictTo_forget,
      ← altSlice.restrictTo_forget _ (pushout.inl_desc _ _ _ :
        _ ≫ gluing.span πB hf₀ hg₀ = f ≫ πB),
      ← Category.assoc (gluing.pairCylinder _ _ _ _ _), IsPullback.lift_fst]
    simp only [gluing.legCylinder, Category.assoc]
  refine (show (gluing.pairVertex hf₀ hf₁ hg₀ hg₁ sqE ≫ e₁ ≫ πA).app _ z ∈ Φ from ?_)
  rw [e]
  exact show (altSlice.forget _).app _ ((gluing.pairCylinder πB hf₀ hf₁ hg₀ hg₁).app _ z) ∈ Φ from
    hz.symm ▸ hcΦ

end InfinityCat
