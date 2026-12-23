/-
The tuples of the first edge of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Basic

/-!
# The tuples of the first edge of a triangle

The points to which a triangle maps its first edge lie on the circles of the first family, one on
each.  Their angles depend continuously on the time, and for a homotopy of triangles on its
parameter too; at the ends of the edge they are constant.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_edgeAngles`: the angles.
-/

open Metric Set
open HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {c : Fin d → Circle → S} {Tb Tg : Set (SymmetricProductSpace S d)}
  {x y v : SymmetricProductSpace S d} {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The tuples of the first edge** of two triangles of one class are joined by tuples with the
same ends. -/
theorem exists_edgeAngles (hc : CurveFamily.IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus (range ∘ c)) Tb Tg x y v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ c)) Tb Tg x y v u')
    (h : (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ c)) Tb Tg x y v) = Quot.mk _ ⟨u', hu'⟩)
    (z : S) :
    ∃ θ : C(unitInterval × unitInterval, Fin d → Circle),
      (∀ t : unitInterval, edgePoints z u t = insert z (range fun i => c i (θ (0, t) i))) ∧
      (∀ t : unitInterval, edgePoints z u' t = insert z (range fun i => c i (θ (1, t) i))) ∧
      ∀ s, SymmetricProductSpace.mk (fun i => c i (θ (s, 0) i)) = x ∧
        SymmetricProductSpace.mk (fun i => c i (θ (s, 1) i)) = v := by
  obtain ⟨H⟩ := (triangleClass_mk_eq_mk_iff hu hu').1 h
  have hH := H.prop'
  let e : unitInterval → ℂ := fun t => Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I)
  have he : ∀ t, ‖e t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hmem : ∀ t, e t ∈ closedBall (0 : ℂ) 1 := fun t => by simp [he]
  have hcont : Continuous e := by fun_prop
  have hre : ∀ t, 0 ≤ (e t).re := fun t => by
    rw [Complex.exp_ofReal_mul_I_re]
    have := t.2
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [this.1, Real.pi_pos])
      (by nlinarith [this.2, Real.pi_pos])
  have h0 : e 0 = -Complex.I := by
    simp only [e, Icc.coe_zero, mul_zero, zero_sub, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have h1 : e 1 = Complex.I := by
    simp only [e, Icc.coe_one, mul_one, sub_half, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  let q : unitInterval × unitInterval → SymmetricProductSpace S d := fun p =>
    H (p.1, ⟨e p.2, hmem p.2⟩)
  have hq : Continuous q := by fun_prop
  have hE := isClosedEmbedding_mk_curves hc
  have hr : ∀ p, ∃ σ : Fin d → Circle, SymmetricProductSpace.mk (fun j => c j (σ j)) = q p :=
    fun p => by
      obtain ⟨r, hr, hrq⟩ := (hH p.1).2.2.2.1 ⟨e p.2, hmem p.2⟩ (he p.2) (hre p.2)
      choose s hs using hr
      exact ⟨s, by rw [funext hs]; exact hrq⟩
  choose θ hθ using hr
  have hθc : Continuous θ := hE.isInducing.continuous_iff.2 (hq.congr fun p => (hθ p).symm)
  have hpts : ∀ (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (s t : unitInterval),
      (∀ a, H (s, a) = w a) → edgePoints z w t = insert z (range fun i => c i (θ (s, t) i)) := by
    intro w s t hw
    refine congrArg (insert z) (Set.ext fun p => ?_)
    have h2 : diskExtension w (e t) = SymmetricProductSpace.mk fun i => c i (θ (s, t) i) :=
      (dif_pos (hmem t)).trans ((hw _).symm.trans (hθ (s, t)).symm)
    exact (congrArg (fun a => p ∈ SymmetricProductSpace.points a) h2).to_iff.trans
      SymmetricProductSpace.mem_points_mk
  exact ⟨⟨θ, hθc⟩, fun t => hpts u 0 t fun a => H.apply_zero a,
    fun t => hpts u' 1 t fun a => H.apply_one a,
    fun s => ⟨(hθ (s, 0)).trans ((hH s).1 _ h0), (hθ (s, 1)).trans ((hH s).2.2.1 _ h1)⟩⟩

end FloerAnalysis.TriangleSpinClass
