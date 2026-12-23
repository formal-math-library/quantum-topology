/-
A surface of genus two whose operator on instanton homology is not zero.
-/
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusValue

/-!
# A surface whose operator is not zero

The traces on the instanton homology of the product of a surface of genus two with the circle are
numbers of closed four-manifolds, which are not zero.  So the operator of the surface is not zero
there, and its square neither.

## Main result

* `InstantonFloer.Admissible.exists_mu_comp_mu_ne_zero`: such a surface.
-/

open scoped Manifold ContDiff Topology
open Module Filter FurtherProofs.InstantonKnot

noncomputable section

namespace InstantonFloer.Admissible

/-- For some product of a surface of genus two with the circle the operator of the surface has a
square that is not zero, for all data. -/
private theorem exists_isTwistedProduct : ∃ A : Marked, A.IsTwistedProduct 2 ∧
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a),
      d.muOfMap A.surface ∘ₗ d.muOfMap A.surface ≠ 0 := by
  obtain ⟨o₀, ho₀, hσ, hS⟩ := exists_isOfficial
  obtain ⟨p₁, q₁, p₂, q₂, p, q, h₁, h₂, h₃, -, h32, h⟩ := exists_areTwistedTraces ho₀ hσ hS
  have hq : Tendsto (fun n => q n / p n) atTop (𝓝 1) := h.congr' <| by
    filter_upwards [h₁, h₂] with n h h'
    rw [h.eq_zero, h'.eq_zero, zero_div, zero_div, add_zero, sub_zero]
  obtain ⟨n, ⟨A, a, d, hA, U, c, -, hc, -, -, hU⟩, hn⟩ :=
    (h₃.and (hq.eventually_ne one_ne_zero)).exists
  have hF := hA.isProductOf.nonempty_orientedFrame
  refine ⟨A, hA, fun d' h0 => ?_⟩
  have hs : A.IsSimilar A := ⟨.refl _ _ _, Manifold.Orientation.preservesAt_id _, .refl _ _, by
    simpa using boundsModTwo_empty⟩
  obtain ⟨e, he, -⟩ := hs.exists_equiv hF hF d d'
  have h1 : (d.muOfMap A.surface * d.muOfMap A.surface : End ℂ d.homology) = 0 :=
    LinearMap.ext fun x => e.injective (by
      rw [End.mul_apply, he, he]
      exact (congrArg (· (e x)) h0).trans (map_zero e).symm)
  rw [h1, zero_mul, map_zero, mul_zero, eq_comm, mul_eq_zero] at hU
  refine hn (div_eq_zero_iff.2 (.inl (Complex.ofReal_eq_zero.1 (hU.resolve_left ?_))))
  rintro rfl
  norm_num at hc

/-- **The operator of a surface of genus two** in some closed three-manifold has a square that is
not zero, for all data. -/
theorem exists_mu_comp_mu_ne_zero :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M)
      (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (R : FibreSurface (𝓡 3) M),
      Surface.IsOfType R.carrier 2 0 0 ∧ MeetsOddly R w ∧
        (∃ a : FloerData o w, Nonempty (OrientationData a)) ∧
          ∀ (a : FloerData o w) (d : OrientationData a), d.mu R ∘ₗ d.mu R ≠ 0 := by
  obtain ⟨A, hA, h⟩ := exists_isTwistedProduct
  exact ⟨A.Y, _, _, inferInstance, inferInstance, inferInstance, A.orientation, A.curve,
    .ofMap A.contMDiff_surface A.norm_surface A.regular_surface, hA.1.isOfType,
    ⟨A.isTransverseCurve, A.odd_ncard⟩,
    A.exists_orientationData hA.isProductOf.nonempty_orientedFrame, fun _ => h⟩

end InstantonFloer.Admissible
