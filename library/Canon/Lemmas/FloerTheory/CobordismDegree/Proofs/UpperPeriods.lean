/-
The values of closed one-cochains of the exterior of a framed link on the upper circles.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.Framing
import Canon.Lemmas.FloerTheory.CobordismDegree.Proofs.UpperCircle

/-!
# Upper circles and the meridians of a framed link

Let a framed link in the upper body of a Heegaard diagram have longitudes that are homotopic, in the
upper body, to circles on the surface.  A closed one-cochain of the exterior takes on an upper
circle the sum of its values on the meridians of the link times the intersection numbers of the
upper circle with these circles.

## Main results

* `FloerTheory.CobordismDegree.IsLinkBordism.map_upper_eq_sum`: the value on the upper circle.
-/

open Set Metric HeegaardFloer AlgebraicTopology SingularCochain SingularSimplex FundamentalGroup
open Bruschlinsky FloerAnalysis FloerTheory.AbsoluteGrading FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.CobordismDegree.IsLinkBordism

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin n → Plane × Plane → W.carrier}

/-- **The value on an upper circle** of a closed one-cochain of the exterior is the sum of its
values on the meridians times the signed intersection numbers of the upper circle with the circles
to which the longitudes are homotopic. -/
theorem map_upper_eq_sum (hS : IsLinkBordism S W c h) {D : AnalyticDiagram M.orientation}
    (hU : ∀ a, range (S a).toFun ⊆ D.upperBody \ D.lowerBody) (i : Fin (D.genus + 1 - 1))
    {γ : Fin n → Circle → D.Surface}
    (hγ : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ a))
    (htr : ∀ a s t, D.upper i s = γ a t → crossingSign (D.upper i) (γ a) s t ≠ 0) {z : Fin n → ℤ}
    {F : Fin n → C(unitInterval × Circle, ↥(D.upperBody ∩ linkExterior S))}
    (h0 : ∀ a (t : ℝ), (F a (0, Circle.exp (2 * Real.pi * t)) : M.carrier) = hS.longitude a t)
    (h1 : ∀ a u, (F a (1, u) : M.carrier) = D.inclusion (γ a (u ^ z a)))
    {κ : C(Circle, ↥(linkExterior S))} (hκ : ∀ u, (κ u : M.carrier) = D.inclusion (D.upper i u))
    {K : Type} [Field K] [CharZero K] {f : singularCochain ↥(linkExterior S) K 1}
    (hf : f ∈ oneCocycles ↥(linkExterior S) K) : f (ofPath (circleLoop κ)) =
      ∑ a, z a * algebraicIntersection (D.upper i) (γ a) * f (seg (hS.meridian a) 0 1) := by
  have hdis : Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun) := fun a b hab =>
    disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => hab (hS.eq_of_toFun_eq (hp.trans hq.symm))
  obtain ⟨w, Φ, hw, hΦ, hsum⟩ := exists_upper_eq_sum D i hdis (fun a x hx => (hU a hx).1)
    fun a => disjoint_left.2 fun x hx => (hU a hx).2
  have hexp : ∀ t : ℝ, Circle.homeomorphSphere (Circle.exp (2 * Real.pi * t)) = circlePoint t :=
    fun t => Subtype.ext <| by
      rw [coe_circlePoint]
      ext i
      fin_cases i
      · exact (Circle.homeomorphSphere_apply_zero _).trans
          ((congrArg Complex.re (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_re _))
      · exact (Circle.homeomorphSphere_apply_one _).trans
          ((congrArg Complex.im (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_im _))
  have hdeg : ∀ a, Circle.degree (Φ.comp (framedCore fun x hx => (hU a hx).1)) =
      z a * algebraicIntersection (D.upper i) (γ a) := fun a => by
    let G : C(unitInterval × Circle, D.upperBody) := ⟨fun p => ⟨F a p, (F a p).2.1⟩, by fun_prop⟩
    -- the core is homotopic to the longitude in the solid torus
    have e0 : (framedCore fun x hx => (hU a hx).1).Homotopic
        (G.comp ⟨fun u => (0, u), by fun_prop⟩) := by
      let v : unitInterval → closedBall (0 : Plane) 1 := fun s => ⟨(s : ℝ) • unitVector, by
        rw [mem_closedBall_zero_iff, norm_smul, norm_unitVector, mul_one,
          Real.norm_of_nonneg s.2.1]
        exact s.2.2⟩
      refine ⟨⟨⟨fun p => ⟨(S a).toFun (Circle.homeomorphSphere p.2, v p.1), (hU a ⟨_, rfl⟩).1⟩,
        ((continuous_framedCircle (S a)).comp ((Circle.homeomorphSphere.continuous.comp
          continuous_snd).prodMk (Continuous.subtype_mk (by fun_prop) _))).subtype_mk _⟩,
        fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩
      · refine congrArg (fun w => (S a).toFun (Circle.homeomorphSphere u, w)) (Subtype.ext ?_)
        show (0 : ℝ) • unitVector = planeIso.symm (conj (discSqueeze 0))
        rw [zero_smul, discSqueeze, smul_zero, map_zero, map_zero]
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        have h2 := h0 a (s / (2 * Real.pi))
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h2
        refine Eq.trans (congrArg (S a).toFun (Prod.ext ?_ (Subtype.ext ?_))) h2.symm
        · show Circle.homeomorphSphere (Circle.exp s) = circlePoint (s / (2 * Real.pi))
          rw [← hexp, mul_div_cancel₀ _ Real.two_pi_pos.ne']
        · exact one_smul ℝ unitVector
    have e1 : (G.comp ⟨fun u => (0, u), by fun_prop⟩).Homotopic
        (G.comp ⟨fun u => (1, u), by fun_prop⟩) :=
      ⟨⟨G, fun _ => rfl, fun _ => rfl⟩⟩
    have e2 : Φ.comp (G.comp ⟨fun u => (1, u), by fun_prop⟩) =
        (w.comp (circleMap (hγ a))).comp (circlePow (z a)) :=
      ContinuousMap.ext fun u => hΦ _ _ (h1 a u)
    rw [← degree_cls, degree_eq_of_homotopic (e0.trans e1), degree_cls, e2, Circle.degree_comp,
      Circle.degree_zpow, ← degree_cls, hw _ (hγ a) (htr a), mul_comm]
  have hmer : ∀ a, f (seg (hS.meridian a) 0 1) = f (ofPath (circleLoop (framedMeridian hdis a))) :=
    fun a => congrArg f (seg_eq_ofPath _ _ _ _ fun t => Subtype.ext (congrArg (S a).toFun
      (by
        have ht : (1 - (t : ℝ)) • (0 : ℝ) + (t : ℝ) • (1 : ℝ) = t := by simp
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show circlePoint 0 = Circle.homeomorphSphere 1
          rw [← hexp, mul_zero, Circle.exp_zero]
        · show (circlePoint _ : Plane) = Circle.homeomorphSphere (Circle.exp (2 * Real.pi * t))
          rw [hexp, ht])))
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ℓ => ?_)
  have h2 := hsum ⟨fun σ => ℓ (f σ), fun σ => by
    rw [← map_sub, ← map_add, hf σ, map_zero]⟩ κ hκ
  rw [map_sub, sub_eq_zero, map_sum]
  refine h2.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [hdeg, hmer, ← Int.cast_mul, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

end FloerTheory.CobordismDegree.IsLinkBordism

end
