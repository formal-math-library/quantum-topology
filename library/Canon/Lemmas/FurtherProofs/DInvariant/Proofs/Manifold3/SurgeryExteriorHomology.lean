import Canon.Lemmas.Manifold3.SurgeryGroup
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.RationalHomologySphere

/-!
# The first homology of a surgery by the slope

A surgery on a knot in any 3-manifold has as first homology that of the complement of the knot
modulo the class of the slope, so its order is the index of the multiples of this class.

## Main results

* `FurtherProofs.DInvariant.Manifold3.SurgeryData.firstHomologyOrder_eq_index`: the order.
* `FurtherProofs.DInvariant.Manifold3.IsOrientedDehnSurgery.firstHomologyOrder_eq_index`: for an
  oriented surgery.
* `FurtherProofs.DInvariant.Knot.Tube.firstHomologyOrder_eq_index`: the manifold itself, by the
  meridian. -/

open scoped Manifold ContDiff Topology

open Set unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3.SurgeryData

open _root_.Manifold3 _root_.Manifold3.SurgeryData

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L} {p q : Fin 1 → ℤ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : L.complement → M} {h : Fin 1 → ℝ × ℂ → M} {r s : Fin 1 → ℤ}

/-- **The order of the first homology of a surgery.**  It is the index, in the abelianised group
of the knot complement, of the multiples of the class of a loop along the slope. -/
theorem firstHomologyOrder_eq_index [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]
    [PathConnectedSpace L.complement] (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ) (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {y : L.complement} (c : Path y y)
    (hc : ∀ t : I, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I))) :
    firstHomologyOrder M = (AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))))).index := by
  let G := FundamentalGroup L.complement y
  let a : Abelianization G :=
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))
  let f : C(L.complement, M) := ⟨e, he.continuous⟩
  let F : Abelianization G →* Abelianization (FundamentalGroup M (e y)) :=
    Abelianization.map (FundamentalGroup.map f y)
  have hsurj : Function.Surjective F := fun b => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨g', rfl⟩ := map_surjective he hhs hbh hcov hdet hglue y g
    exact ⟨Abelianization.of g', rfl⟩
  have hker : F.ker = Subgroup.zpowers a := by
    refine le_antisymm (fun b hb => ?_) ?_
    · obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_eq he hhs hbh hcov hdet hglue c hc
        ((QuotientGroup.mk' (Subgroup.zpowers a)).comp Abelianization.of)
        ((QuotientGroup.eq_one_iff a).2 (Subgroup.mem_zpowers a))
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
      have h1 : Abelianization.lift ψ (F (Abelianization.of g)) = 1 := by
        rw [show F (Abelianization.of g) = 1 from hb, map_one]
      exact (QuotientGroup.eq_one_iff (Abelianization.of g)).1
        ((DFunLike.congr_fun hψ g).symm.trans h1)
    · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
      show Abelianization.of (FundamentalGroup.map f y _) = 1
      rw [show FundamentalGroup.map f y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))
        = 1 from map_slope_eq_one he.continuous (hhs 0).continuous hglue c hc, map_one]
  rw [firstHomologyOrder,
    Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (e y)).symm.toEquiv,
    Nat.card_congr Additive.toMul,
    ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective F hsurj).toEquiv, hker]
  rfl

end FurtherProofs.DInvariant.Manifold3.SurgeryData

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {L : Knot.Link (𝓡 3) Y 1} [PathConnectedSpace L.complement]
  {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube L}

namespace FurtherProofs.DInvariant

/-- The order of the first homology of an oriented surgery on a knot is the index of the multiples
of the class of a loop along the slope. -/
theorem Manifold3.IsOrientedDehnSurgery.firstHomologyOrder_eq_index {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]
    {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : Manifold3.IsOrientedDehnSurgery oY T p q oM) {y : L.complement} (c : Path y y)
    (hc : ∀ t : I, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I))) :
    Manifold3.firstHomologyOrder M = (AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))))).index := by
  obtain ⟨hM, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  exact SurgeryData.firstHomologyOrder_eq_index he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
        (hho i x)) hcov hdet hglue c hc

/-- The order of the first homology of a manifold is the index of the multiples of the meridian
in that of the complement of a knot. -/
theorem Knot.Tube.firstHomologyOrder_eq_index [PathConnectedSpace Y]
    (hT : T.PreservesOrientation oY) {y : L.complement} (μ : Path y y)
    (hμ : ∀ t : I, (μ t : Y) = T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I))) :
    Manifold3.firstHomologyOrder Y = (AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))))).index :=
  Manifold3.IsOrientedDehnSurgery.firstHomologyOrder_eq_index
    (Manifold3.isOrientedDehnSurgery_one_zero oY T hT) μ fun t => by simp [hμ t]

end FurtherProofs.DInvariant

end
