import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.GarsideBaxter.DualArtin.Lift

/-!
# The interval inside the Artin group

When the Artin group of a Coxeter matrix is the dual Artin group of an element `w`, the interval
`[1, w]` has a lift to the Artin group: a graded section of the projection onto the Coxeter group
that sends simple reflections to the generators. Its flag complex is finitely null as soon as that
of some graded image of the interval is.

* `GarsideBaxter.IsArtinLift`: lifts of the interval.
* `GarsideBaxter.exists_isArtinLift`: the lift, with a finitely null flag complex.
-/

open GarsideBaxter.Polyhedron CoxeterMatrix

namespace GarsideBaxter

variable {B : Type*} {M : CoxeterMatrix B} {w : M.Group}

variable (M w) in
/-- A lift of the interval `[1, w]` to the Artin group: a graded section of the projection that
sends simple reflections to generators. -/
structure IsArtinLift (L : M.Group → M.BraidGroup) : Prop where
  /-- The lift is graded by the exponent sum. -/
  graded : IsGradedMap M.toCoxeterSystem w L fun a => (BraidGroup.exponentSum M a).toAdd
  /-- The lift is a section of the projection. -/
  toCoxeterGroup_apply :
    ∀ u ∈ reflectionInterval M.toCoxeterSystem w, BraidGroup.toCoxeterGroup M (L u) = u
  /-- The lift sends simple reflections to generators. -/
  apply_simple : ∀ i, L (M.simple i) = M.braidGenerator i

/-- A lift remembers the products in the Coxeter group. -/
theorem IsArtinLift.mul_eq {L : M.Group → M.BraidGroup} (hL : IsArtinLift M w L) :
    ∀ a ∈ reflectionInterval M.toCoxeterSystem w, ∀ b ∈ reflectionInterval M.toCoxeterSystem w,
      ∀ c ∈ reflectionInterval M.toCoxeterSystem w, L a * L b = L c → a * b = c := by
  intro a ha b hb c hc h
  have := congrArg (BraidGroup.toCoxeterGroup M) h
  rwa [map_mul, hL.toCoxeterGroup_apply a ha, hL.toCoxeterGroup_apply b hb,
    hL.toCoxeterGroup_apply c hc] at this

/-- **The lift of the interval to the Artin group.** If sending the generators to the simple
reflections is an isomorphism onto the dual Artin group and some graded image of the interval has
a finitely null flag complex, then the interval lifts to the Artin group with a finitely null flag
complex. -/
theorem exists_isArtinLift {G : Type*} [Group G] {φ : M.Group → G} {deg : G → ℤ}
    (hS : ∀ i, M.toCoxeterSystem.simple i ∈ reflectionInterval M.toCoxeterSystem w)
    (e : M.BraidGroup ≃* DualArtinGroup M.toCoxeterSystem w)
    (he : ∀ i, e (M.braidGenerator i) = DualArtinGroup.of M.toCoxeterSystem w
      ⟨M.toCoxeterSystem.simple i, M.toCoxeterSystem.isReflection_simple i, hS i⟩)
    (hφ : IsGradedMap M.toCoxeterSystem w φ deg)
    (hprod : ∀ a ∈ reflectionInterval M.toCoxeterSystem w,
      ∀ b ∈ reflectionInterval M.toCoxeterSystem w,
        ∀ c ∈ reflectionInterval M.toCoxeterSystem w, φ a * φ b = φ c → a * b = c)
    (hnull : IsFinitelyNull (flag (φ '' reflectionInterval M.toCoxeterSystem w))) :
    ∃ L, IsArtinLift M w L ∧
      IsFinitelyNull (flag (L '' reflectionInterval M.toCoxeterSystem w)) := by
  let L : M.Group → M.BraidGroup := fun u => e.symm (dualLift M.toCoxeterSystem w u)
  have hproj : (dualProj M.toCoxeterSystem w).comp e.toMonoidHom = BraidGroup.toCoxeterGroup M :=
    BraidGroup.hom_ext fun i => by simp [he]
  have hdeg : (dualDegree M.toCoxeterSystem w).comp e.toMonoidHom = BraidGroup.exponentSum M :=
    BraidGroup.hom_ext fun i => by simp [he]
  have hP : ∀ d, BraidGroup.toCoxeterGroup M (e.symm d) = dualProj M.toCoxeterSystem w d :=
    fun d => by simp [← hproj]
  have hD : ∀ d, BraidGroup.exponentSum M (e.symm d) = dualDegree M.toCoxeterSystem w d :=
    fun d => by simp [← hdeg]
  have hlift := isGradedMap_dualLift M.toCoxeterSystem w
  refine ⟨L, ⟨⟨fun a ha b hb hab hlen => ?_, fun a ha b hb h => ?_, fun g h => ?_,
    fun a ha => ?_⟩, fun u hu => ?_, fun i => ?_⟩, ?_⟩
  · simp only [L, hlift.map_mul a ha b hb hab hlen, map_mul]
  · exact hlift.injOn ha hb (e.symm.injective h)
  · simp
  · simpa only [L, hD] using hlift.deg_map a ha
  · simpa only [L, hP] using dualProj_dualLift hu
  · rw [← CoxeterMatrix.toCoxeterSystem_simple]
    apply e.injective
    rw [e.apply_symm_apply, he]
    exact dualLift_of ⟨_, M.toCoxeterSystem.isReflection_simple i, hS i⟩
  · have hI : L '' reflectionInterval M.toCoxeterSystem w = e.symm.toMonoidHom ''
        (dualLift M.toCoxeterSystem w '' reflectionInterval M.toCoxeterSystem w) :=
      (Set.image_image _ _ _).symm
    rw [hI]
    exact isFinitelyNull_flag_image e.symm.bijective
      (isFinitelyNull_flag_dualLift hφ hprod hnull)

end GarsideBaxter
