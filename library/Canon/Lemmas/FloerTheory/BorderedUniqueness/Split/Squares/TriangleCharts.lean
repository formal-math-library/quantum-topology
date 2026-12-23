/-
The charts of a scaled triangle are tamed solutions.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.ScaledTriangle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.Limit
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleSmallEnergy

/-!
# The charts of scaled triangles

In the three strips a triangle for a scaled family is a solution whose structures square to `-1`,
are the complex one near the diagonal and are tamed with one constant, and whose values avoid a
neighbourhood of the basepoints.  Such solutions carry little energy on small squares.

## Main results

* `FloerTheory.BorderedUniqueness.exists_small_energy_isTamedSolution`: little energy.
* `FloerTheory.BorderedUniqueness.IsScaledTriangle.isTamedSolution`: the three charts.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- The structures at a point square to `-1`, are the complex one near the diagonal and are tamed
with the constant `C` by the product form. -/
def IsTamedStructure (C : ℝ) (J : ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop :=
  (∀ (x : SymmetricProductSpace D.Surface D.d) (a : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x),
      J x (J x a) = -a) ∧
    (∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J x a = Complex.I • a) ∧
    ∀ p : Fin D.d → D.Surface, Function.Injective p → ∀ a b : Fin D.d → ℂ,
      mkDeriv p b = J (SymmetricProductSpace.mk p) (mkDeriv p a) →
        ∑ k, (Δ.metric.inner (p k) (a k) (a k) + Δ.metric.inner (p k) (b k) (b k)) ≤
          C * ∑ k, Δ.metric.inner (p k) (Complex.I * a k) (b k)

/-- The tuples that avoid an open set form a closed set. -/
theorem isClosed_setOf_points_notMem {O : Set D.Surface} (hO : IsOpen O) :
    IsClosed {x : SymmetricProductSpace D.Surface D.d |
      ∀ p ∈ SymmetricProductSpace.points x, p ∉ O} := by
  change IsClosed {x : SymmetricProductSpace D.Surface D.d |
    ∀ p ∈ SymmetricProductSpace.points x, p ∈ Oᶜ}
  rw [← SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage,
    SymmetricProductSpace.preimage_mk_setOf_forall_mem (U := Oᶜ), Set.ofPred_forall]
  exact isClosed_iInter fun k => hO.isClosed_compl.preimage (continuous_apply k)

/-- Tamed solutions avoiding the basepoints carry little energy on small squares. -/
theorem exists_small_energy_isTamedSolution {i j : Fin N} (hij : i ≠ j) {O : Set D.Surface}
    (hO : IsOpen O) (hwO : ∀ m, D.w m ∈ O) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) {C : ℝ} (hC : 0 < C) :
    ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (U : Set (ℝ × ℝ))
      (F : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d),
      IsTamedSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        {x | ∀ p ∈ SymmetricProductSpace.points x, p ∉ O} (IsTamedStructure Δ C) U F v →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ U →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≤ ENNReal.ofReal η := fun η hη δ hδ => by
  obtain ⟨ρ, hρ, h⟩ := Δ.exists_small_energy_solution hij hO hwO he hC hδ hη
  exact ⟨ρ, hρ, fun U F v hv => h U F v hv.solution hv.isPreconnected hv.exists_edge
    (fun w hw => hv.mem w hw) fun w hw => hv.tame w hw⟩

variable {i j l : Fin N}
  {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F)

include hF in
/-- Scaling by one gives the family back. -/
theorem scaledFamily_one {z : ℂ} (hz : z ∈ puncturedTriangle) :
    Scaling.scaledPath (fun _ _ => 1) (fun _ => F z) 0 = F z := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  funext x
  have hsym := (hF.2.1 z hz).1.2
  exact Scaling.scaleToI_one
    (ContinuousLinearMap.ext fun v => hsym.1.1 0 ⟨le_rfl, zero_le_one⟩ x v)
    (Stab.isUnit_scaling hdiag hg hsym (s := 0) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ x).1

variable {C : ℝ} (htame : ∀ z ∈ puncturedTriangle, ∀ a ∈ Icc (0 : ℝ) 1,
  ∀ p : Fin D.d → D.Surface, Function.Injective p → ∀ v w : Fin D.d → ℂ,
    mkDeriv p w = Scaling.scaledPath (fun _ _ => a) (fun _ => F z) 0
      (SymmetricProductSpace.mk p) (mkDeriv p v) →
    0 ≤ ∑ k, Δ.metric.inner (p k) (Complex.I * v k) (w k) ∧
    ∑ k, (Δ.metric.inner (p k) (v k) (v k) + Δ.metric.inner (p k) (w k) (w k)) ≤
      C * ∑ k, Δ.metric.inner (p k) (Complex.I * v k) (w k))

include hF in
/-- The scaled structures square to `-1`. -/
theorem scaledFamily_apply_self {z : ℂ} (hz : z ∈ puncturedTriangle) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace D.Surface D.d)
    (v : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    Scaling.scaledPath (fun _ _ => a) (fun _ => F z) 0 x
      (Scaling.scaledPath (fun _ _ => a) (fun _ => F z) 0 x v) = -v := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  exact ContinuousLinearMap.ext_iff.1 (Scaling.scaleToI_mul_self
    (Stab.isUnit_scaling hdiag hg (hF.2.1 z hz).1.2 (s := 0) ⟨le_rfl, zero_le_one⟩ ha x).2) v

include hF htame in
/-- All scaled structures are tamed with one constant. -/
theorem isTamedStructure_scaledFamily {z : ℂ} (hz : z ∈ puncturedTriangle) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    IsTamedStructure Δ C (Scaling.scaledPath (fun _ _ => a) (fun _ => F z) 0) :=
  ⟨scaledFamily_apply_self Δ hF hz ha, fun _ hx v => scaledFamily_apply_of_mem Δ hF hz a hx v,
    fun p hp v w h => (htame z hz a ha p hp v w h).2⟩

include hF htame in
/-- The structures of the family are tamed with the same constant. -/
theorem isTamedStructure_family {z : ℂ} (hz : z ∈ puncturedTriangle) :
    IsTamedStructure Δ C (F z) :=
  scaledFamily_one Δ hF hz ▸
    isTamedStructure_scaledFamily Δ hF htame hz (a := 1) ⟨zero_le_one, le_rfl⟩

variable {c : ℂ → ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

include hF htame in
/-- **The three charts of a scaled triangle** are tamed solutions. -/
theorem IsScaledTriangle.isTamedSolution (hu : IsScaledTriangle F c u)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u) {O : Set D.Surface}
    (hav : ∀ z, ∀ p ∈ SymmetricProductSpace.points (u z), p ∉ O) :
    let J : ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q :=
      fun z => Scaling.scaledPath (fun _ _ => c z) (fun _ => F z) 0
    IsTamedSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        {q | ∀ p ∈ SymmetricProductSpace.points q, p ∉ O} (IsTamedStructure Δ C) upperDomain
        (fun p => J (discChart 1 (p.1 + p.2 * Complex.I)))
        (cornerForm 1 (diskExtension u)) ∧
      IsTamedSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        {q | ∀ p ∈ SymmetricProductSpace.points q, p ∉ O} (IsTamedStructure Δ C) lowerDomain
        (fun p => J (discChart 1 (p.1 + p.2 * Complex.I)))
        (cornerForm 1 (diskExtension u)) ∧
      IsTamedSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        {q | ∀ p ∈ SymmetricProductSpace.points q, p ∉ O} (IsTamedStructure Δ C) cornerDomain
        (fun p => J (discChart (-Complex.I) (p.1 + p.2 * Complex.I)))
        (cornerForm (-Complex.I) (diskExtension u)) := by
  intro J
  obtain ⟨-, -, -, hα, hβ, hγ⟩ := hW
  have hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ q (a : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      J z q (J z q a) = -a := fun z hz =>
    scaledFamily_apply_self Δ hF (ball_subset_puncturedTriangle hz) (hu.mem_Icc z hz)
  have hval : ∀ (z : ℂ) (hz : ‖z‖ = 1),
      diskExtension u z = u ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ := fun z hz => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
  have hmem : ∀ r : ℂ, ‖r‖ = 1 → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      cornerForm r (diskExtension u) p ∈
        {q : SymmetricProductSpace D.Surface D.d | ∀ a ∈ SymmetricProductSpace.points q, a ∉ O} :=
    fun r hr p hp => by
      simp only [cornerForm]
      rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2
        (norm_discChart_le hr (by rw [re_coord]; exact hp.1)))]
      exact hav _
  have htame' : ∀ r : ℂ, ‖r‖ = 1 → ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsTamedStructure Δ C (J (discChart r (p.1 + p.2 * Complex.I))) := fun r hr p hp => by
    have hz : discChart r ((p.1 : ℂ) + p.2 * Complex.I) ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 (norm_discChart_lt hr (by rw [re_coord]; exact hp.1))
    exact isTamedStructure_scaledFamily Δ hF htame (ball_subset_puncturedTriangle hz)
      (hu.mem_Icc _ hz)
  obtain ⟨hedge₃, hedge₁, hedge₂⟩ := exists_edge_mem_domains
  exact ⟨⟨isStripSolution_upper hJ hu.contMDiffOn hu.equation (fun z h h' => hval z h ▸ hα _ h h')
      (fun z h h' h'' => hval z h ▸ hγ _ h h' h''), isPreconnected_upperDomain_inter, hedge₃,
      fun p hp => hmem 1 norm_one p hp.2, fun p hp => htame' 1 norm_one p hp.2⟩,
    ⟨isStripSolution_lower hJ hu.contMDiffOn hu.equation (fun z h h' => hval z h ▸ hα _ h h')
      (fun z h h' h'' => hval z h ▸ hβ _ h h' h''), isPreconnected_lowerDomain_inter, hedge₁,
      fun p hp => hmem 1 norm_one p hp.2, fun p hp => htame' 1 norm_one p hp.2⟩,
    ⟨isStripSolution_corner hJ hu.contMDiffOn hu.equation
      (fun z h h' h'' => hval z h ▸ hβ _ h h' h'') (fun z h h' h'' => hval z h ▸ hγ _ h h' h''),
      isPreconnected_cornerDomain_inter, hedge₂,
      fun p hp => hmem _ (by simp) p hp.2, fun p hp => htame' _ (by simp) p hp.2⟩⟩

end FloerTheory.BorderedUniqueness

end
