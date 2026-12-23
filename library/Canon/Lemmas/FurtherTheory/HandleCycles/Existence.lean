import Canon.Lemmas.FurtherTheory.HandleCycles.Curves
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.HandleCycles

/-!
# The cycles of the handles exist

Every closed surface of genus `g` has a disc and cycles of the handles, and without the disc it is
a surface of genus `g` with one boundary circle.

## Main results

* `FurtherTheory.IsHandleCycles.isOfType`, `FurtherTheory.IsHandleCycles.isOfType_compl`
* `FurtherTheory.IsHandleCycles.preimage`: homeomorphisms carry cycles of the handles to such.
* `FurtherTheory.exists_isHandleCycles`
-/

open Set Metric Topology Surface Surface.StandardCut

noncomputable section

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- The surface is closed of genus `g`. -/
theorem IsHandleCycles.isOfType {U : Set S} {a b d e : Fin g → Set S}
    (h : IsHandleCycles U a b d e) : IsOfType S g 0 0 :=
  isOfType_of_homeomorph_standard h.choose

/-- Without the disc it has genus `g` and one boundary circle. -/
theorem IsHandleCycles.isOfType_compl {U : Set S} {a b d e : Fin g → Set S}
    (h : IsHandleCycles U a b d e) : IsOfType ↥Uᶜ g 1 0 := by
  obtain ⟨F, D, hD, rfl, -⟩ := h
  refine ⟨fun _ => F ∘ D, ∅, fun _ => F.isOpenEmbedding.comp hD,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl,
    ⟨(F.image _).trans (Homeomorph.setCongr ?_)⟩⟩
  rw [image_compl_eq F.bijective, iUnion_const, Finset.coe_empty, union_empty, image_comp]

/-- Homeomorphisms carry cycles of the handles to cycles of the handles. -/
theorem IsHandleCycles.preimage {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {g : ℕ}
    {U : Set S} {a b d e : Fin g → Set S} (h : IsHandleCycles U a b d e) (f : T ≃ₜ S) :
    IsHandleCycles (f ⁻¹' U) (fun k => f ⁻¹' a k) (fun k => f ⁻¹' b k) (fun k => f ⁻¹' d k)
      fun k => f ⁻¹' e k := by
  obtain ⟨F, D, hD, rfl, hU, h⟩ := h
  refine ⟨f.trans F, f.symm ∘ D, f.symm.isOpenEmbedding.comp hD, ?_, ?_, fun k => ?_⟩
  · rw [image_comp, f.symm.image_eq_preimage_symm, f.symm_symm]
  · rintro _ ⟨v, hv, rfl⟩ k
    simpa using hU _ ⟨v, hv, rfl⟩ k
  · obtain ⟨h0, h1, h2, h3⟩ := h k
    exact ⟨congrArg (Set.preimage f) h0, congrArg (Set.preimage f) h1,
      fun hk => (h2 hk).imp (congrArg (Set.preimage f)) (congrArg (Set.preimage f)),
      fun hk => (h3 hk).imp (congrArg (Set.preimage f)) (congrArg (Set.preimage f))⟩

/-- A closed surface of genus `g` is the standard one up to homeomorphism. -/
theorem nonempty_homeomorph_standard (h : IsOfType S g 0 0) : Nonempty (S ≃ₜ standard g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨f⟩⟩ := h
  rw [Finset.card_eq_zero] at hP
  subst hP
  exact ⟨f.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))⟩

/-- **The cycles of the handles exist** on every closed surface. -/
theorem exists_isHandleCycles (h : IsOfType S g 0 0) :
    ∃ (U : Set S) (a b d e : Fin g → Set S), IsHandleCycles U a b d e := by
  obtain ⟨F⟩ := nonempty_homeomorph_standard h
  obtain ⟨D, hD, -, hcl, -⟩ := exists_isOpenEmbedding_cap g
  refine ⟨_, fun k => if (k : ℕ) = 0 then F ⁻¹' HandleCycles.across g k 1 else
    F ⁻¹' HandleCycles.gap g k, fun k => F ⁻¹' HandleCycles.rim g k,
    fun k => F ⁻¹' HandleCycles.across g k 1, fun k => if (k : ℕ) = 0 then
      F ⁻¹' HandleCycles.across g k 1 else F ⁻¹' HandleCycles.across g k (-1),
    F, F.symm ∘ D, F.symm.isOpenEmbedding.comp hD, rfl, ?_, fun k => ⟨rfl, ?_, fun hk => ?_,
      fun hk => ?_⟩⟩
  · rintro _ ⟨v, hv, rfl⟩ k
    have h1 : level g ≤ (D v : EuclideanSpace ℝ (Fin 3)) 0 := by
      have : D v ∈ D '' closedBall 0 1 := ⟨v, hv, rfl⟩
      rwa [hcl] at this
    change holeCentre g k + holeRadius g < (F (F.symm (D v)) : EuclideanSpace ℝ (Fin 3)) 0
    rw [F.apply_symm_apply]
    exact (holeCentre_add_holeRadius_lt_level k).trans_le h1
  · ext p
    simp [HandleCycles.across, holeCentre]
  · exact ⟨if_pos hk, if_pos hk⟩
  · refine ⟨(if_neg hk).trans ?_, if_neg hk⟩
    ext p
    simp [HandleCycles.across, holeCentre]

end FurtherTheory

end
