/-
The empty wall of the example of the exact triangle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCritical
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Continuation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleLevel

/-!
# The empty wall

The bundle of three changes has a level without flat connections.  If it is found near a part of a
wall of another bundle, then this part can be continued to a wall along the level.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_emptyWall`
-/

open scoped Manifold ContDiff Quaternion
open Function Manifold Metric Set

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace

variable {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {N : Orbifold.SliceDatum (𝓡 3)} {r : ℝ}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I}
  {T' : MetricFrame I (Remodel c₀ (ConeManifold D)) 4} {F' : QuaternionBundle T'}

/-- **The empty wall.**  Let the bundle of three changes, up to isometries of the fibres, be found
near a part of a wall `k` of another bundle, which lies there along the graph of `g`.  Over the ball
the values of `g` are between the last two changes.  Then the bundle can be changed near this graph
and off the closed part `C`, so that the graph is a wall, and its slice has no critical
connection without a perturbation. -/
theorem IsTripleStep.exists_emptyWall (hG : IsTripleStep Q B S τ G j) (hB : IsTorusBall B)
    (hS : S.IsOriented torusOrientation) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    (hT' : (R.remodel c₀).IsPositive T' (.refl _))
    {U : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF' : (G.remodel c₀).IsCovered F'.toMetricBundle (.refl _) U) (k : Wall F N r) (hr : -4 < r)
    {i : OpenPartialHomeomorph M (Remodel c₀ (ConeManifold D))}
    (hi : F.toMetricBundle.IsIdentification F'.toMetricBundle i) {g : CircleSphere → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {s : ℝ} (hs : 0 < s)
    (hgB : ∀ y ∈ B '' closedBall 0 1, τ 1 + 1 + s * (r + 4) < g y ∧ g y + s * (r + 4) < τ 0)
    {κ : OpenPartialHomeomorph N.Slice CircleSphere} (hκ : ∀ p ∈ k.map.source, p.2 ∈ κ.source →
      k.map p ∈ i.source ∧ i (k.map p) = (g (κ p.2) + s * p.1, κ p.2))
    {C : Set CircleSphere} (hC : IsClosed C) (hCκ : C ⊆ κ.target) :
    ∃ (L : Orbifold.SliceDatum (𝓡 3)) (T₁ : MetricFrame I (Remodel c₀ (ConeManifold D)) 4)
      (F₁ : QuaternionBundle T₁) (V : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (O : Set (Remodel c₀ (ConeManifold D))) (hO : IsOpen O) (v : Wall F₁ L r),
      L.term = 0 ∧ ConnectedSpace L.Slice ∧ IsEmpty L.CriticalClass ∧ T₁.IsPositive T' (.refl _) ∧
      (∀ x p q, V x (p * q) = V x p * V x q) ∧ F'.IsCovered F₁.toMetricBundle (.refl _) V ∧
      F'.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet O hO) ∧
      (∀ x ∈ O, V x = .refl ℝ ℍ[ℝ]) ∧
      (∀ x : ℝ × CircleSphere, s * (r + 4) / 2 ≤ |x.1 - g x.2| ∨ x.2 ∈ C → x ∈ O) ∧
      (∀ x : ℝ × CircleSphere, x ∈ v.core → |x.1 - g x.2| < s * (r + 4) / 2) ∧
      ∃ a > 0, ∀ x : ℝ × CircleSphere, v.place x = a * (x.1 - g x.2) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace CircleSphere :=
    inferInstanceAs (ConnectedSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  obtain ⟨L, q, hL, h⟩ := hG.exists_level hB hS h₁ h₀
  obtain ⟨c, n, hc, hcp, hcR, hn, hcG⟩ := h hg hs hgB
  have h2 := G.isIdentification_remodel c₀
  let e : OpenPartialHomeomorph (ConeManifold D) (Remodel c₀ (ConeManifold D)) := .refl _
  let f (x : ℝ × CircleSphere) : ℝ := s⁻¹ * (x.1 - g x.2)
  have hf : Continuous f := continuous_const.mul
    (continuous_fst.sub (hg.continuous.comp continuous_snd))
  have hfs (x : ℝ × CircleSphere) : |x.1 - g x.2| = s * |f x| := by
    rw [abs_mul, abs_inv, abs_of_pos hs, mul_inv_cancel_left₀ hs.ne']
  have hfc (p : ℝ × L.Slice) : f (c p) = p.1 := by
    rw [hcp]
    simp [f, hs.ne']
  have hft (x : ℝ × CircleSphere) (hx : |f x| < r + 4) :
      (f x, q.symm x.2) ∈ c.source ∧ c (f x, q.symm x.2) = x := by
    refine ⟨hc ▸ ⟨abs_lt.1 hx, mem_univ _⟩, (hcp _).trans (Prod.ext ?_ (q.apply_symm_apply _))⟩
    show g (q (q.symm x.2)) + s * (s⁻¹ * (x.1 - g x.2)) = x.1
    rw [q.apply_symm_apply, mul_inv_cancel_left₀ hs.ne', add_sub_cancel]
  have hce : ((c.trans e).trans (.refl _)).source = Ioo (-(r + 4)) (r + 4) ×ˢ univ :=
    (inter_univ _).trans ((inter_univ _).trans hc)
  obtain ⟨S₁, B₁, W, T₁, F₁, V, O, hO, v, hW, hB₁, hT₁, hV, hF₁, hOF, hVO, hO1, hO2, hv, a, ha, hva,
      -⟩ := k.exists_continuation hr hi (L := L) (c := (c.trans e).trans (.refl _)) (f := f)
    (n := fun p => ((n p).trans (.refl ℝ ℍ[ℝ])).trans (U (c p)))
    (κ := κ.trans q.symm.toOpenPartialHomeomorph) (C := q ⁻¹' C)
    hce ((hcR.trans h2.toIsIdentification.isPositive).trans hT')
    (fun x p r => (congrArg (U (c x)) (hn x p r)).trans (hU _ _ _))
    ((hcG.trans h2.isCovered).trans hF') hf (fun p _ => hfc p) (fun x hx => by
      obtain ⟨h3, h4⟩ := hft x hx
      have h5 := c.map_source h3
      rw [h4] at h5
      exact ⟨mem_univ _, mem_univ _, h5⟩) (fun p hp hp' => by
      obtain ⟨h3, h4⟩ := hκ p hp hp'.1
      have h5 : q (q.symm (κ p.2)) = κ p.2 := q.apply_symm_apply _
      exact ⟨h3, h4.trans ((hcp (p.1, q.symm (κ p.2))).trans
        (Prod.ext (congrArg (g · + s * p.1) h5) h5)).symm⟩)
    (hC.preimage q.continuous) fun y hy => ⟨mem_univ _, hCκ hy⟩
  refine ⟨_, T₁, F₁, V, O, hO, v, rfl, q.symm.surjective.connectedSpace q.symm.continuous,
    ⟨fun t => ?_⟩, hT₁, hV, hF₁, hOF, hVO, fun x hx => ?_,
    fun x hx => ?_, s⁻¹ * a, by positivity, fun x => ?_⟩
  · obtain ⟨i, k, x, h3⟩ := hL hW hB₁ t.out.2.1
    exact h3 (SliceTerm.IsCritical.curvature_eq_zero t.out.2 i k x)
  · rw [hfs] at hx
    by_cases h3 : (r + 4) / 2 ≤ |f x|
    · exact hO1 h3
    · obtain ⟨h4, h5⟩ := hft x (by linarith)
      refine hO2 ⟨_, ⟨⟨mem_univ _, ?_⟩, hce.ge (hc.le h4)⟩, h5⟩
      rw [mem_preimage, q.apply_symm_apply]
      exact hx.resolve_left fun h6 => h3 (le_of_mul_le_mul_left (by linarith) hs)
  · rw [hfs, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hv x hx) hs
  · exact (hva x).trans (by ring)

end FurtherProofs.SkeinTriangle
