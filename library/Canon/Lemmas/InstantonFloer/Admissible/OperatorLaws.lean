/-
The laws of the operators of surfaces and of a point on instanton homology.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ClassIntegrals
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OperatorLaws

/-!
# Laws of the operators of surfaces and of a point

For all data of a closed three-manifold the operators of surfaces and of a point are chain maps.
On the homology they commute, and the operator of a surface depends additively on its class.

## Main results

* `InstantonFloer.Admissible.OrientationData.comp_surfaceOperator`,
  `InstantonFloer.Admissible.OrientationData.comp_pointOperator`: **chain maps**.
* `InstantonFloer.Admissible.OrientationData.commute_mu`,
  `InstantonFloer.Admissible.OrientationData.commute_muPoint`: **they commute**.
* `InstantonFloer.Admissible.OrientationData.mu_add`,
  `InstantonFloer.Admissible.OrientationData.mu_eq_of_exp`: **the class of the surface**.
-/

open scoped Manifold ContDiff
open Module FurtherProofs.InstantonKnot

noncomputable section

namespace InstantonFloer.Admissible.OrientationData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
  (d : OrientationData a) (e : Nonempty (Closed.OrientedFrame o))

include e

variable [T2Space M] [CompactSpace M]

/-- **The operator of a surface** is a chain map. -/
theorem comp_surfaceOperator (R : FibreSurface (𝓡 3) M) :
    d.differential ∘ₗ d.capOperator (fun x =>
      IsSurfaceClassValue a.metric (d.rep x).bundle o R) =
    d.capOperator (fun x => IsSurfaceClassValue a.metric (d.rep x).bundle o R) ∘ₗ
      d.differential := by
  obtain ⟨-, σ, ρ, -, h, η, d', τ, ho, hc⟩ := (d.slice e).exists_isOfficial
  exact FloerSlice.comp_eq_of_commute (ho.commute_surfaceMatrix hc h ⟨R.2.2.1, R.2.2.2.1⟩)

/-- **The operator of a point** is a chain map. -/
theorem comp_pointOperator :
    d.differential ∘ₗ d.capOperator (fun x => IsPointClassValue a.metric (d.rep x).bundle o) =
    d.capOperator (fun x => IsPointClassValue a.metric (d.rep x).bundle o) ∘ₗ d.differential :=
  FloerSlice.comp_eq_of_commute (FloerSlice.commute_pointMatrix (fun N => by
    obtain ⟨-, σ, ρ, -, h, η, d', τ, ho, hc⟩ := N.exists_isOfficial
    exact ⟨η, d', τ, _, ho, hc, h⟩) (d.slice e))

/-- **The operators of surfaces** commute. -/
theorem commute_mu (R R' : FibreSurface (𝓡 3) M) :
    Commute (d.mu R : End ℂ d.homology) (d.mu R') := by
  obtain ⟨-, σ, ρ, -, h, η, d', τ, ho, hc⟩ := (d.slice e).exists_isOfficial
  exact ho.commute_mu hc h ⟨R.2.2.1, R.2.2.2.1⟩ ⟨R'.2.2.1, R'.2.2.2.1⟩

/-- **The operator of a sum of surfaces**, whose map to the circle is the product of theirs. -/
theorem mu_add {R R' S : FibreSurface (𝓡 3) M} (h : ∀ p, S.map p = R.map p * R'.map p) :
    d.mu S = d.mu R + d.mu R' := by
  obtain ⟨-, σ, ρ, -, h', η, d', τ, ho, hc⟩ := (d.slice e).exists_isOfficial
  exact (congrArg d.muOfMap (funext h)).trans
    ((ho.isAdditive_mu hc h').mul ⟨R.2.2.1, R.2.2.2.1⟩ ⟨R'.2.2.1, R'.2.2.2.1⟩)

/-- **Surfaces whose maps to the circle are homotopic** have the same operator. -/
theorem mu_eq_of_exp {R R' : FibreSurface (𝓡 3) M} {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ p, R'.map p = R.map p * Complex.exp (f p * Complex.I)) : d.mu R' = d.mu R := by
  obtain ⟨-, σ, ρ, -, h', η, d', τ, ho, hc⟩ := (d.slice e).exists_isOfficial
  have h1 := ho.isAdditive_mu hc h'
  exact (congrArg d.muOfMap (funext h)).trans ((h1.mul ⟨R.2.2.1, R.2.2.2.1⟩ (.exp hf)).trans
    ((congrArg _ (h1.exp hf)).trans (add_zero _)))

/-- **The operators of surfaces commute with that of a point.** -/
theorem commute_muPoint (R : FibreSurface (𝓡 3) M) :
    Commute (d.mu R : End ℂ d.homology) d.muPoint :=
  FloerSlice.commute_muPoint (fun N => by
    obtain ⟨-, σ, ρ, -, h, η, d', τ, ho, hc⟩ := N.exists_isOfficial
    exact ⟨η, d', τ, _, ho, hc, h⟩) (d.slice e) ⟨R.2.2.1, R.2.2.2.1⟩

end InstantonFloer.Admissible.OrientationData
