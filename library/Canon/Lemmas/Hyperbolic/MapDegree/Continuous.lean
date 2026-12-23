/-
The degree of a map to a hyperbolic manifold that is continuous at the vertices too.
-/
import Canon.Lemmas.Hyperbolic.MapDegree.Degree

/-!
# The degree of maps that are continuous at the vertices

Over a point to which no vertex goes, the class of a map that is continuous on the whole glued space
is the sum of the images of the tetrahedra. So a map that sends the vertices to the cusps has degree
one over every point in the sense of `HasDegreeOver` if and only if `HasDegreeOne` holds.

## Main results

* `OrderedGluing.hasClassOver_iff_localClass_eq`: the class over a point.
* `Hyperbolic.hasDegreeOne_iff_forall_hasDegreeOver`: maps of degree one.
-/

noncomputable section

open AlgebraicTopology FiniteTypeFoundations Set SingularSubdivision

namespace OrderedGluing

variable {K : OrderedGluing} {ε : Fin K.numTet → ℤ} {Y : Type} [TopologicalSpace Y]

/-- **A map that is continuous at the vertices too** and sends none of them to `y` has over `y` the
class of the images of the tetrahedra. -/
theorem hasClassOver_iff_localClass_eq [T1Space Y] (hε : K.IsOrientation ε) (f : C(K.Space, Y))
    {y : Y} (hy : ∀ x ∉ K.offVertices, f x ≠ y)
    {c : relativeHomology ℤ (univ : Set Y) {y}ᶜ (subset_univ _) 3} :
    K.HasClassOver ε f y c ↔ K.localClass ε f y = c := by
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have : CompactSpace K.Space := inferInstanceAs (CompactSpace (Quot K.GlueStep))
  have hC : IsCompact (f.comp K.inclOffVertices ⁻¹' {y}) :=
    isCompact_preimage_val (isClosed_singleton.preimage f.continuous).isCompact
      fun x hx => by_contra fun h => hy x h hx
  have hm : MapsTo K.inclOffVertices (f.comp K.inclOffVertices ⁻¹' {y})ᶜ
      (Subtype.val '' (f.comp K.inclOffVertices ⁻¹' {y}))ᶜ :=
    fun _ hx h => hx (Subtype.val_injective.mem_set_image.1 h)
  have hf : MapsTo f (Subtype.val '' (f.comp K.inclOffVertices ⁻¹' {y}))ᶜ {y}ᶜ := fun x hx e =>
    hx ⟨⟨x, by_contra fun h => hy x h e⟩, e, rfl⟩
  obtain ⟨α, hα⟩ := (bijective_map_inclOffVertices hC hm 3).2
    (relativeClass _ (K.imageChain ε (ContinuousMap.id K.Space)))
  have h : K.HasClassOver ε f y (K.localClass ε f y) := by
    refine ⟨_, α, fun _ => rfl, hC, hα, ?_⟩
    have e := map_relativeClass f hf (K.imageChain ε (ContinuousMap.id K.Space)) fun τ hτ => by
      simp [sbdry_imageChain hε] at hτ
    rw [← hα] at e
    rw [localClass_eq_relativeClass_imageChain]
    refine (congrArg (fun φ => φ.hom α) (relativeHomology.map_comp ℤ K.inclOffVertices f
      (subset_univ _) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm (mapsTo_univ _ _) hf
        3)).trans (e.trans (congrArg _ ?_))
    simp [imageChain, push_single]
  exact ⟨fun h' => h.eq h', fun e => e ▸ h⟩

end OrderedGluing

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **Maps of degree one.** A continuous map that sends the vertices to the cusps has degree one if
and only if it has the degree one over every point. -/
theorem hasDegreeOne_iff_forall_hasDegreeOver (hΓ : IsTorsionFreeKleinian Γ) {K : OrderedGluing}
    {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε) (f : C(K.Space, CuspCompactification Γ))
    (hf : ∀ x ∉ K.offVertices, ∀ p : UpperHalfSpace,
      f x ≠ CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)) :
    HasDegreeOne K ε f ↔ ∀ p, HasDegreeOver K ε f p 1 := by
  let S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
    ⟨Γ, hΓ.free, hΓ.properlyDiscontinuous, .refl _⟩
  have : T1Space (CuspCompactification Γ) := S.t1Space_cuspCompactification
  have key (s v) := OrderedGluing.hasClassOver_iff_localClass_eq hε f
    (y := projectedSimplex Γ s v) (fun x hx => hf x hx _)
    (c := (1 : ℤ) • simplexSign (fun u => (s u).coordinates) •
      relativeHomology.ofSimplex ℤ univ {projectedSimplex Γ s v}ᶜ (subset_univ _) 3
        (projectedSimplex Γ s))
  refine ⟨fun h p s v hs hv _ => (key s v).2 ?_, fun h => ⟨hΓ, hε, fun s v hs hv => ?_⟩⟩
  · rw [one_smul]
    exact h.localClass_eq s v hs hv
  · have := (key s v).1 (h _ s v hs hv rfl)
    rwa [one_smul] at this

end Hyperbolic

end
