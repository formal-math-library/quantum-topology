import Canon.Hyperbolic.LimitSet
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Rigid.LimitSet
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Published3.Hyperbolic.BoundaryAction

/-!
# The limits of an orbit

The set `LowDimensionalTopology.orbitLimits p₀ A` consists of the finite limits of the points `g p₀` for the
isometries `g` of the upper half-space in the set `A`.  In dimension three it is the finite part of
the official set at infinity `Published3.HyperboloidModel.pointsAtInfinity` of these points.  When
`A` is a group, this is the official limit set `Hyperbolic.limitSet`, whatever the point `p₀` is.

## Main results

* `Published3.Links.OrbitLimits.mem_orbitLimits_image_iff`: sets of isometries.
* `Published3.Links.OrbitLimits.mem_orbitLimits_iff`: groups of isometries.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace Published3.Links.OrbitLimits

/-- The coordinates of three-dimensional space as a pair of a complex and a real number. -/
def coordHomeomorph : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.re, p.1.im, p.2]
  invFun v := (⟨v 0, v 1⟩, v 2)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun v : EuclideanSpace ℝ (Fin 3) => (v 0, v 1)) ?_) ?_
    · fun_prop
    · fun_prop

/-- The finite limits of an orbit do not depend on the point. -/
theorem orbitLimits_subset {n : ℕ} (p₀ p₁ : HalfSpaceModel n)
    (A : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) :
    LowDimensionalTopology.orbitLimits p₀ A ⊆ LowDimensionalTopology.orbitLimits p₁ A := fun u hu => by
  obtain ⟨g, hg, h⟩ := LowDimensionalTopology.mem_orbitLimits.1 hu
  exact LowDimensionalTopology.mem_orbitLimits.2
    ⟨g, hg, tendsto_boundaryNhds_of_dist_le h fun m => ((g m).dist_eq p₀ p₁).le⟩

/-- **The limits of an orbit.** For a set `A` of isometries of hyperbolic 3-space the finite limits
of the points `g x` for `g` in `A` are the finite points of the set at infinity of these points. -/
theorem mem_orbitLimits_image_iff
    (A : Set (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
    (x : Hyperbolic.UpperHalfSpace) (w : ℂ) :
    !₂[w.re, w.im] ∈ LowDimensionalTopology.orbitLimits (upperHalfSpaceIsometryEquiv x)
        (conjUpperHalfSpace '' A) ↔
      (w : OnePoint ℂ) ∈ Published3.HyperboloidModel.pointsAtInfinity ((fun g => g x) '' A) := by
  set S : Set (ℂ × ℝ) := (fun γ => (γ x).coords) '' A
  have himage : (fun g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2 =>
      (g (upperHalfSpaceIsometryEquiv x)).1) '' (conjUpperHalfSpace '' A) =
        coordHomeomorph '' S := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun γ _ => congrArg Subtype.val (conjUpperHalfSpace_apply γ x)
  have hw : joinCoord !₂[w.re, w.im] 0 = coordHomeomorph (w, 0) := by
    ext i
    fin_cases i <;> rfl
  rw [LowDimensionalTopology.orbitLimits, Set.mem_ofPred_eq, himage, ← coordHomeomorph.image_closure, hw,
    coordHomeomorph.injective.mem_set_image,
    OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image S,
    Set.mem_preimage, mem_closure_iff_frequently, Published3.HyperboloidModel.pointsAtInfinity,
    Set.mem_ofPred_eq, idealNhds, Filter.frequently_comap]
  refine Filter.frequently_congr (.of_forall fun q => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ x, rfl, γ, hγ, rfl⟩
  · rintro ⟨_, rfl, γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩

/-- **The limit set.** For a group `Γ` of isometries of hyperbolic 3-space the finite limits of the
orbit of any point `x` are the finite points of the limit set of `Γ`. -/
theorem mem_orbitLimits_iff
    (Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
    (x : Hyperbolic.UpperHalfSpace) (w : ℂ) :
    !₂[w.re, w.im] ∈ LowDimensionalTopology.orbitLimits (upperHalfSpaceIsometryEquiv x)
        (Γ.map conjUpperHalfSpace) ↔ (w : OnePoint ℂ) ∈ limitSet Γ := by
  set b := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  rw [(orbitLimits_subset _ (upperHalfSpaceIsometryEquiv b) _).antisymm (orbitLimits_subset _ _ _),
    Subgroup.coe_map, mem_orbitLimits_image_iff]
  exact Filter.frequently_congr (.of_forall fun q => Iff.rfl)

end Published3.Links.OrbitLimits
