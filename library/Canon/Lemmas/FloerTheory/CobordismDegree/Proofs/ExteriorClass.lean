/-
Classes of first cohomology of a Heegaard surface which extend over the exterior of a framed link.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopTorsion
import Canon.Lemmas.FloerTheory.CobordismDegree.HandlebodyClass
import Canon.Lemmas.FloerTheory.CobordismDegree.MeridianClass
import Canon.Lemmas.FloerTheory.CobordismDegree.SplittingCocycle

/-!
# The first cohomology of the exterior of a framed link

Let a triple of circles on a Heegaard surface be subordinate to a framed link whose tubes are in the
upper handlebody: the exterior of the link lies in the given manifold and in the result of the
surgery, where the third family bounds discs.  Every class of first cohomology of the surface that
vanishes on the first family and on the circles of the second that are no meridians extends over
the exterior.  It is the sum of a class that vanishes on the second family and of one that vanishes
on the third.

## Main results

* `FloerTheory.CobordismDegree.exists_map_eq_of_isTwoHandleTriple`: classes.
* `FloerTheory.CobordismDegree.exists_cocycle_of_isTwoHandleTriple`: closed one-cochains.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FundamentalGroup Manifold3 Metric Set Topology
open FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerTheory.CobordismDegree

variable {M N S G : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [AddCommGroup G] {d n : ℕ}
  {H₁ H₂ T : Set M} {H' : Set N} {a b c : Fin d → Circle → S} {z : S}

/-- The circles of the family bound discs in the subset. -/
def BoundsDiscs {M : Type} [TopologicalSpace M] (ι : S → M) (H : Set M) (g : Fin d → Circle → S) :
    Prop :=
  ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H ∧
    ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = ι (g i u)

/-- **Classes of the surface extend over the exterior.** -/
theorem exists_map_eq_of_isTwoHandleTriple (h : IsHeegaardSplitting d H₁ H₂)
    (hT : Disjoint (closure T) H₁) {ι : C(S, M)} (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂)
    (hιT : ∀ p, ι p ∈ Tᶜ) {ι' : C(S, N)} (hι' : IsEmbedding ι') (e' : H' ≃ₜ handlebody d)
    (he' : ∀ x : H', (x : N) ∈ range ι' ↔ (e' x : ℂ × ℝ) ∈ frontier (handlebody d))
    (j : C(↥(H₂ \ T), ↥H')) (hj : ∀ (p : S) (hp : ι p ∈ H₂ \ T), (j ⟨ι p, hp⟩ : N) = ι' p)
    (ht : IsTwoHandleTriple a b c z n) (hA : BoundsDiscs ι H₁ a) (hB : BoundsDiscs ι H₂ b)
    (hC : BoundsDiscs ι' H' c) {s : singularCohomologyB ℤ S G 1}
    (hsa : ∀ i, singularCohomologyB.evalLoop ℤ G
      (circleLoop (AbsoluteGrading.circleMap (ht.1.2.1.1 i))) s = 0)
    (hsb : ∀ i, (∀ j, algebraicIntersection (b i) (c j) = 0) → singularCohomologyB.evalLoop ℤ G
      (circleLoop (AbsoluteGrading.circleMap (ht.1.2.2.1.1 i))) s = 0) :
    ∃ x : singularCohomologyB ℤ ↥Tᶜ G 1,
      singularCohomologyB.map ℤ G 1 ⟨fun p => ⟨ι p, hιT p⟩, by fun_prop⟩ x = s := by
  obtain ⟨hS, ha, hb, hc, -, -, hbc, -⟩ := id ht.1
  obtain ⟨σ, L, -, hdis, hone, htwo⟩ := ht.2
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  obtain ⟨va, hva⟩ := exists_dual_maps ha
  obtain ⟨vb, hvb⟩ := exists_dual_maps hb
  obtain ⟨vc, hvc⟩ := exists_dual_maps hc
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  -- the part of the class seen by the meridians
  obtain ⟨s₂, hs₂c, hs₂b⟩ := exists_class_of_meridians hb.1 hc.1 hc.2.1 hbc hdis hone
    (x := fun i => singularCohomologyB.evalLoop ℤ G
      (circleLoop (AbsoluteGrading.circleMap (hb.1 i))) s) fun i hi => hsb i fun j => by
        rcases eq_or_ne j (σ i) with rfl | hj
        · obtain ⟨-, F, hF, hF0, hinj, hr, -⟩ := htwo i hi
          exact algebraicIntersection_eq_zero_of_homotopic (hb.1 i) (hc.1 _) (hbc i (σ i)) hF hF0
            hinj hr
        · exact algebraicIntersection_eq_zero_of_disjoint (hdis i j hj)
  have hι₁ : ∀ p, ι p ∈ H₁ := fun p => (hr.subset (mem_range_self p)).1
  have hι₂ : ∀ p, ι p ∈ H₂ := fun p => (hr.subset (mem_range_self p)).2
  -- the extensions over the three handlebodies
  obtain ⟨x₁, hx₁⟩ := exists_map_eq_of_isEmbedding hι hι₁ e₁
    (fun x => by rw [hr, mem_inter_iff, and_iff_right x.2, he₁]) hS
    (fun i => AbsoluteGrading.circleMap (ha.1 i)) hA va hva hsa
  obtain ⟨x₂, hx₂⟩ := exists_map_eq_of_isEmbedding hι hι₂ e₂
    (fun x => by rw [hr, mem_inter_iff, and_iff_left x.2, he₂]) hS
    (fun i => AbsoluteGrading.circleMap (hb.1 i)) hB vb hvb (s := s - s₂)
    fun i => by rw [map_sub, hs₂b, sub_self]
  obtain ⟨x₃, hx₃⟩ := exists_map_eq_of_isEmbedding hι' (fun p => hj p ⟨hι₂ p, hιT p⟩ ▸ (j _).2) e'
    he' hS (fun i => AbsoluteGrading.circleMap (hc.1 i)) hC vc hvc hs₂c
  have hH : H₁ ⊆ Tᶜ := fun x hx hxT => disjoint_left.1 hT (subset_closure hxT) hx
  have hS' : H₁ ∩ H₂ ⊆ H₂ \ T := fun x hx => ⟨hx.2, hH hx.1⟩
  -- they agree on the surface
  let ε : S ≃ₜ ↥(H₁ ∩ H₂) := hι.toHomeomorph.trans (.setCongr hr)
  have hε : ∀ w : singularCohomologyB ℤ ↥(H₁ ∩ H₂) G 1,
      singularCohomologyB.map ℤ G 1 (ε.symm : C(↥(H₁ ∩ H₂), S))
        (singularCohomologyB.map ℤ G 1 (ε : C(S, ↥(H₁ ∩ H₂))) w) = w := fun w => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (ε : C(S, ↥(H₁ ∩ H₂))).comp (ε.symm : C(↥(H₁ ∩ H₂), S)) = .id _ from
        ContinuousMap.ext ε.apply_symm_apply, singularCohomologyB.map_id, LinearMap.id_apply]
  obtain ⟨x, hx⟩ := exists_map_eq_of_splitting h hT hH hS' (a := x₁)
    (b := singularCohomologyB.map ℤ G 1 (.inclusion sdiff_subset) x₂ +
      singularCohomologyB.map ℤ G 1 j x₃) (by
      rw [← hε (singularCohomologyB.map _ _ _ _ x₁), ← hε (singularCohomologyB.map _ _ _ _ (_ + _))]
      refine congrArg _ ?_
      rw [map_add, map_add]
      simp only [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      refine hx₁.trans ((sub_add_cancel s s₂).symm.trans (congrArg₂ _ hx₂.symm (hx₃.symm.trans ?_)))
      exact congrArg (singularCohomologyB.map ℤ G 1 · x₃)
        (ContinuousMap.ext fun p => Subtype.ext (hj p _).symm))
  refine ⟨x, ?_⟩
  rw [← hx₁, ← hx, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  rfl

/-- **Closed one-cochains of the surface extend over the exterior**, if they vanish on the first
family and on the circles of the second that are no meridians. -/
theorem exists_cocycle_of_isTwoHandleTriple (h : IsHeegaardSplitting d H₁ H₂)
    (hT : Disjoint (closure T) H₁) {ι : C(S, M)} (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂)
    (hιT : ∀ p, ι p ∈ Tᶜ) {ι' : C(S, N)} (hι' : IsEmbedding ι') (e' : H' ≃ₜ handlebody d)
    (he' : ∀ x : H', (x : N) ∈ range ι' ↔ (e' x : ℂ × ℝ) ∈ frontier (handlebody d))
    (j : C(↥(H₂ \ T), ↥H')) (hj : ∀ (p : S) (hp : ι p ∈ H₂ \ T), (j ⟨ι p, hp⟩ : N) = ι' p)
    (ht : IsTwoHandleTriple a b c z n) (hA : BoundsDiscs ι H₁ a) (hB : BoundsDiscs ι H₂ b)
    (hC : BoundsDiscs ι' H' c) {φ : singularCochain S G 1}
    (hφ : φ ∈ SingularCochain.oneCocycles S G)
    (hφa : ∀ i, φ (SingularSimplex.ofPath
      (circleLoop (AbsoluteGrading.circleMap (ht.1.2.1.1 i)))) = 0)
    (hφb : ∀ i, (∀ j, algebraicIntersection (b i) (c j) = 0) → φ (SingularSimplex.ofPath
      (circleLoop (AbsoluteGrading.circleMap (ht.1.2.2.1.1 i)))) = 0) :
    ∃ Φ ∈ SingularCochain.oneCocycles ↥Tᶜ G,
      singularCochainMap ℤ G 1 ⟨fun p => ⟨ι p, hιT p⟩, by fun_prop⟩ Φ = φ := by
  have hφ' : φ ∈ singularCocyclesB ℤ S G 1 := (singularCocycles_one_eq ℤ S G).ge hφ
  obtain ⟨x, hx⟩ := exists_map_eq_of_isTwoHandleTriple h hT hι hr hιT hι' e' he' j hj ht hA hB hC
    (s := Submodule.Quotient.mk ⟨φ, hφ'⟩) hφa hφb
  obtain ⟨Φ, hΦ, he⟩ := exists_singularCochainMap_eq
    (fun p q hpq => hι.injective (congrArg Subtype.val hpq)) hx
  exact ⟨Φ, (singularCocycles_one_eq ℤ _ G).le hΦ, he⟩

end FloerTheory.CobordismDegree
