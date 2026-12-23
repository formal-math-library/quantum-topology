/-
Structures near a tamed one are tamed when they differ only over a compact set.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Stock

/-!
# Small shears are tamed

A structure on a product that is sheared over a relatively compact subset stays tamed by the Kähler
form under small changes of the shear, because the tangent directions over a compact set are a
compact set.

## Main results

* `SeidelSmith.eventually_forall_pos`: quadratic functions on tangent spaces that are positive stay
  positive.
* `SeidelSmith.isOpen_setOf_isTamedStructure`: the tamed structures are open.
-/

open Set Filter Bundle HeegaardFloer HeegaardFloer.PathCoefficients EmbeddedKahler FloerAnalysis
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace SeidelSmith

/-- Let a continuous function on the tangent bundle, which depends on parameters, be homogeneous of
degree two.  If it is positive on the non-zero vectors at one point, for one parameter, it is so at
the points near this one, for near parameters. -/
theorem eventually_forall_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type*} [TopologicalSpace P]
    {f : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x → ℝ}
    (hf : Continuous fun q : P × TangentBundle 𝓘(ℝ, E) X => f q.1 q.2.1 q.2.2)
    (hsmul : ∀ a x (c : ℝ) v, f a x (c • v) = c ^ 2 * f a x v) {a₀ : P} {x₀ : X}
    (h : ∀ v, v ≠ 0 → 0 < f a₀ x₀ v) : ∀ᶠ z in 𝓝 (a₀, x₀), ∀ v, v ≠ 0 → 0 < f z.1 z.2 v := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hx : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hc (u : E) : ContinuousAt (fun b : (P × X) × E => f b.1.1 b.1.2 (e.symmL ℝ b.1.2 b.2))
      ((a₀, x₀), u) := by
    have hmem : (x₀, u) ∈ e.target := e.mem_target.2 hx
    have h1 : ContinuousAt (fun b : X × E =>
        (⟨b.1, e.symmL ℝ b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (x₀, u) := by
      refine (e.toOpenPartialHomeomorph.continuousAt_symm hmem).congr ?_
      filter_upwards [e.open_target.mem_nhds hmem] with b hb
      refine (Bundle.Trivialization.mk_symm e (e.mem_target.1 hb) b.2).symm.trans ?_
      exact congrArg (Bundle.TotalSpace.mk' E b.1)
        (e.symmL_apply (R := ℝ) (e.mem_target.1 hb) b.2).symm
    exact hf.continuousAt.comp (continuous_fst.fst.continuousAt.prodMk
      (h1.comp_of_eq (continuous_fst.snd.prodMk continuous_snd).continuousAt rfl))
  have hne : ∀ x ∈ e.baseSet, ∀ u : E, u ≠ 0 → e.symmL ℝ x u ≠ 0 := fun x hx u hu h0 => hu (by
    have := e.continuousLinearMapAt_symmL (R := ℝ) hx u
    rw [h0, map_zero] at this
    exact this.symm)
  have := FiniteDimensional.proper_real E
  have hs := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (x₀ := (a₀, x₀))
    (P := fun (z : P × X) u => 0 < f z.1 z.2 (e.symmL ℝ z.2 u)) fun u hu =>
      (hc u).eventually (lt_mem_nhds (h _ (hne x₀ hx u (norm_pos_iff.1 (by simp_all)))))
  filter_upwards [hs, continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)]
    with z hz hzb v hv
  set u := e.continuousLinearMapAt ℝ z.2 v
  have hu : e.symmL ℝ z.2 u = v := e.symmL_continuousLinearMapAt hzb v
  have hu0 : u ≠ 0 := fun h0 => hv (hu.symm.trans ((congrArg _ h0).trans (map_zero _)))
  have h1 := hz (‖u‖⁻¹ • u) (by simp [norm_smul, hu0])
  rw [map_smul, hsmul, hu] at h1
  exact pos_of_mul_pos_right h1 (sq_nonneg _)

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {κ : M × B → E} {K O Q : Set (M × B)} {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- **Small shears are tamed.**  If the product structure is tamed, the tamed structures are open
among those that are sheared over a relatively compact subset. -/
theorem isOpen_setOf_isTamedStructure (hκ : ContMDiff 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, E) ∞ κ)
    (hQ : IsCompact Q) (hOQ : O ⊆ Q) (hOK : O ⊆ K)
    (h₀ : IsTamedStructure (d := d + n) κ K (shearedPath (n := n) J)) :
    IsOpen {A : {A | IsSheared (n := n) J O A} | IsTamedStructure κ K A.1} := by
  refine isOpen_iff_eventually.2 fun A₀ hA₀ => ?_
  have hact := PathSpace.continuous_action (Q := {A | IsSheared (n := n) J O A}) fun A hA =>
    (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hA.isAlmostComplexPath).2
  have hd := continuous_derivAt hκ
  have hf : Continuous fun q : ({A | IsSheared (n := n) J O A} × Icc (0 : ℝ) 1) ×
      TangentBundle 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) =>
        inducedForm κ q.2.1 q.2.2 (q.1.1.1 q.1.2 q.2.1 q.2.2) :=
    Complex.continuous_im.comp ((hd.comp continuous_snd).inner (hd.comp hact))
  have hsmul : ∀ (a : {A | IsSheared (n := n) J O A} × Icc (0 : ℝ) 1) (x : M × B) (c : ℝ)
      (v : Fin (d + n) → ℂ), inducedForm κ x (c • v) (a.1.1 a.2 x (c • v)) =
        c ^ 2 * inducedForm κ x v (a.1.1 a.2 x v) := fun a x c v => by
    have h (β : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) →L[ℝ] ℝ)
        (L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) :
        β (c • v) (L (c • v)) = c ^ 2 * β v (L v) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    exact h (kahlerForm κ x) (GLUB.flatPath a.1.1 a.2 x)
  have hev := (isCompact_univ.prod hQ).eventually_forall_of_forall_eventually (x₀ := A₀)
    (P := fun (A : {A | IsSheared (n := n) J O A}) (c : Icc (0 : ℝ) 1 × (M × B)) =>
      ∀ v : Fin (d + n) → ℂ, v ≠ 0 → 0 < inducedForm κ c.2 v (A.1 c.1 c.2 v)) fun c _ => by
    have hcont : Continuous fun z : {A | IsSheared (n := n) J O A} × (Icc (0 : ℝ) 1 × (M × B)) =>
        ((z.1, z.2.1), z.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    exact (hcont.tendsto (A₀, c)).eventually (eventually_forall_pos (a₀ := (A₀, c.1)) (x₀ := c.2)
      (f := fun a x v => inducedForm κ x v (a.1.1 a.2 x v)) hf hsmul
        fun v hv => hA₀.pos c.1 c.1.2 c.2 v hv)
  filter_upwards [hev] with A hA
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ O, A.1 s p = shearedPath (n := n) J s p := A.2.eq_product
  refine ⟨A.2.isAlmostComplexPath, fun s hs p v hv => ?_, fun s hs p hp => ?_⟩
  · by_cases hp : p ∈ O
    · exact hA (⟨s, hs⟩, p) ⟨mem_univ _, hOQ hp⟩ v hv
    · rw [heq s hs p hp]
      exact h₀.pos s hs p v hv
  · rw [heq s hs p fun h => hp (hOK h)]
    exact h₀.eq_complexStructure s hs p hp

end SeidelSmith
