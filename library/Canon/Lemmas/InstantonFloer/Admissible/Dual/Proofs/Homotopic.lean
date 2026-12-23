/-
Links with homotopic components cross closed surfaces with the same parity.
-/
import Canon.Lemmas.Bordism.GlueingHomology
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Proofs.Parity
import Canon.Lemmas.SingularHomology.LoopHomologyClass

/-!
# Crossing parities of homotopic links

If the components of two links in a closed oriented 3-manifold are freely homotopic, then the links
have the same homology class.  So they cross every closed surface with the same parity.

## Main results

* `InstantonFloer.Admissible.cast_ncard_eq_of_homotopic`: the parities.
* `InstantonFloer.Admissible.meetSurfacesWithSameParity_of_homotopic`: links that are homotopic to
  links off a 3-manifold.
-/

open Function Goldman FurtherTheorems Set
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {n : ℕ}
  {L L' : Knot.Link (𝓡 3) Y n} {c c' : Fin n → C(Circle, Y)}

/-- **Links with homotopic components** cross a closed surface with the same parity. -/
theorem cast_ncard_eq_of_homotopic (o : Manifold.Orientation (𝓡 3) Y)
    (hc : ∀ k t, c k (Circle.exp t) = L k t) (hc' : ∀ k t, c' k (Circle.exp t) = L' k t)
    (h : ∀ k, (c k).Homotopic (c' k)) {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
    {f : F → Y} (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f)
    (hL : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (L k))
    (hL' : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (L' k)) :
    ((f ⁻¹' L.carrier).ncard : ZMod 2) = (f ⁻¹' L'.carrier).ncard := by
  obtain ⟨b, hb⟩ := exists_isModTwoFundamentalChain (F := F) (n := 1)
  let X : BordismB.ClosedOrientedManifold 3 := { carrier := Y, orientation := o }
  obtain ⟨γ, hγ⟩ := BordismB.ClosedOrientedManifold.surjective_poincareDualMap (q := 1) (p := 2) X
    (∑ k, loopHomologyClass (.mk (componentLoop L k)))
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  have h1 := BordismB.ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq.2 hγ
  have h2 : ∑ k, loopHomologyClass (.mk (componentLoop L k)) =
      ∑ k, loopHomologyClass (.mk (componentLoop L' k)) := Finset.sum_congr rfl fun k _ =>
    loopHomologyClass_eq_of_freeClassOf_eq <|
      (mk_eq_freeClassOf _ (c k) fun t => hc k _).symm.trans
        ((Quotient.sound (h k)).trans (mk_eq_freeClassOf _ (c' k) fun t => hc' k _))
  exact (linearCombination_push_eq_ncard (Y := X) h1 hb (f := ⟨f, hf.continuous⟩) hf hL).symm.trans
    (linearCombination_push_eq_ncard (Y := X) (h2 ▸ h1) hb hf hL')

variable {HM : Type*} [TopologicalSpace HM] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H' : Type*} [TopologicalSpace H'] {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y']
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  [IsManifold J ∞ M] [IsManifold I' ∞ Y'] {j : M → Y} {j' : M → Y'} {n' : ℕ}

/-- A link that is homotopic to a link off the image of the interior of a 3-manifold has the same
parity as links off the image in other manifolds. -/
theorem meetSurfacesWithSameParity_of_homotopic (o : Manifold.Orientation (𝓡 3) Y)
    (hc : ∀ k t, c k (Circle.exp t) = L k t) (hc' : ∀ k t, c' k (Circle.exp t) = L' k t)
    (h : ∀ k, (c k).Homotopic (c' k)) (hj : ContMDiffOn J (𝓡 3) ∞ j (J.interior M))
    (hj' : ContMDiffOn J I' ∞ j' (J.interior M)) (L₀ : Knot.Link I' Y' n')
    (hL : ∀ x ∈ J.interior M, j x ∉ L'.carrier) (hL₀ : ∀ x ∈ J.interior M, j' x ∉ L₀.carrier) :
    MeetSurfacesWithSameParity J (𝓡 3) I' j L.carrier j' L₀.carrier := by
  refine ⟨hj, hj', n, n', L, L₀, rfl, rfl, fun F _ _ _ _ _ f hf hfL _ => ?_⟩
  have e : (j ∘ f) ⁻¹' L'.carrier = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hL _ (hf ⟨z, rfl⟩) hz
  have e' : (j' ∘ f) ⁻¹' L₀.carrier = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hL₀ _ (hf ⟨z, rfl⟩) hz
  have h1 := cast_ncard_eq_of_homotopic o hc hc' h (f := j ∘ f)
    (contMDiffOn_univ.1 (hj.comp f.contMDiff.contMDiffOn fun x _ => hf ⟨x, rfl⟩)) hfL
    fun k a t hat => (hL _ (hf ⟨a, rfl⟩) (mem_iUnion.2 ⟨k, t, hat.symm⟩)).elim
  rw [e, ncard_empty, Nat.cast_zero, ZMod.natCast_eq_zero_iff_even] at h1
  simpa [e'] using h1

end InstantonFloer.Admissible
