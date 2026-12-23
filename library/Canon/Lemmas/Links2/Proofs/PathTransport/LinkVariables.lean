import Canon.Lemmas.FurtherTheory.BoundaryValues.Transport
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.Links2.Proofs.Gauge.PathTransport
import Canon.Lemmas.FurtherNotions.LinkVariables

/-!
# Local systems of flat connections

For a flat `SU(n)`-connection on a triangulated manifold and a representation of `SU(n)` in a real
vector space with a basis, `Canon.IsTransportSystem` says that a local system consists of the
matrices of the parallel transports along the edges, read upwards.  The official link variables
`Published2.PathTransport.linkVariables` belong to links that are smooth paths, while the edges of a
triangulation are only continuous.  So the links are smooth paths that are homotopic to the edges
with fixed ends.  There are such links, and their link variables determine the local systems.  The
proofs transport column vectors, so their transports are the inverses of the link variables.

The official notion is wider: it takes any gauge field.  Where the field is not flat, the proofs
have no transports.

## Main results

* `Published2.Links.PathTransport.isParallelTransport_iff_inv_eq`: the transport along one link.
* `Published2.Links.PathTransport.exists_links`: smooth links along the edges.
* `Published2.Links.PathTransport.isTransportSystem_iff`: the local systems of the proofs consist of
  the matrices of the inverses of the link variables.
* `Published2.Links.PathTransport.exists_not_isParallelTransport`: a field that is not flat.
-/

noncomputable section

open Canon Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

set_option maxSynthPendingDepth 3

namespace Published2.Links.PathTransport

open Matrix (specialUnitaryGroup)

/-- The one-form `x X dy` on the plane has no gauge, on no open set. -/
theorem eq_empty_of_isLocalGauge {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ≠ 0)
    {A : MatrixOneForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) n} (hA : ∀ p v : ℝ × ℝ, A p v = (p.1 * v.2) • X)
    {U : Set (ℝ × ℝ)} {h : ℝ × ℝ → Matrix (Fin n) (Fin n) ℂ} (hh : IsLocalGauge A U h) : U = ∅ := by
  obtain ⟨hU, hu, hs, hd⟩ := hh
  refine eq_empty_iff_forall_notMem.2 fun ⟨a, b⟩ hp => hX ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hp
  rw [← ball_prod_same] at hball
  have hF : ∀ i j, ∀ p ∈ U, ∃ D : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (fun q => h q i j) D p ∧
      ∀ v, D v = (p.1 * v.2) • (h p * X) i j := fun i j p hp =>
    ⟨_, ((contMDiffOn_iff_contDiffOn.1 (hs i j)).contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp) |>.hasFDerivAt, fun v => by
        have h1 := hd p hp v i j
        rw [mfderiv_eq_fderiv, hA, mul_smul_comm] at h1
        exact h1⟩
  -- a gauge does not depend on `x`
  have hx : ∀ s ∈ Metric.ball a ε, ∀ t ∈ Metric.ball b ε, h (s, t) = h (a, t) := by
    intro s hs t ht
    ext i j
    have hg : ∀ r ∈ Metric.ball a ε, HasDerivAt (fun r => h (r, t) i j) 0 r := fun r hr => by
      obtain ⟨D, hD, hDv⟩ := hF i j (r, t) (hball ⟨hr, ht⟩)
      have h1 := hD.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
      exact h1.congr_deriv (by simp [hDv])
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
      (fun r hr => (hg r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hg r hr).deriv)
      hs (Metric.mem_ball_self hε)
  have hb := Metric.mem_ball_self (x := b) hε
  have hc : a + ε / 2 ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hy : ∀ i j, ∀ s ∈ Metric.ball a ε,
      HasDerivAt (fun t => h (s, t) i j) (s • (h (s, b) * X) i j) b := fun i j s hs => by
    obtain ⟨D, hD, hDv⟩ := hF i j (s, b) (hball ⟨hs, hb⟩)
    have h1 := hD.comp_hasDerivAt b ((hasDerivAt_const b s).prodMk (hasDerivAt_id b))
    exact h1.congr_deriv (by simp [hDv])
  have hz : h (a, b) * X = 0 := by
    ext i j
    have h1 := (hy i j _ hc).congr_of_eventuallyEq (f₁ := fun t => h (a, t) i j) <| by
      filter_upwards [Metric.isOpen_ball.mem_nhds hb] with t ht
      rw [hx _ hc t ht]
    have h2 := h1.unique (hy i j a (Metric.mem_ball_self hε))
    rw [hx _ hc b hb, add_smul, add_eq_left] at h2
    exact (smul_eq_zero.1 h2).resolve_left (half_pos hε).ne'
  exact (hu _ hp).mul_right_eq_zero.1 hz

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {A : MatrixOneForm I M n} {B : Gauge.Connection I M (specialUnitaryGroup (Fin n) ℂ)}

/-- The official link variables `U(i)` of an `SU(n)`-connection, as matrices. -/
abbrev linkMatrix (B : Gauge.Connection I M (specialUnitaryGroup (Fin n) ℂ)) {L : Type*}
    (arc : L → ℝ → M) : L → Matrix (Fin n) (Fin n) ℂ :=
  Published2.PathTransport.linkVariables I (Gauge.linearOfOneForm B.toFun)
    (LieHom.id : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ) arc

/-- **Fields that are not flat.**  There is an `SU(2)`-connection on the plane that has its link
variable along every smooth link, and no transport in the sense of the proofs, along no path. -/
theorem exists_not_isParallelTransport :
    ∃ B : Gauge.Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ Γ : ℝ → ℝ × ℝ, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Γ (Icc 0 1) →
        B.HasHolonomyAlong Γ (linkMatrix B (fun _ : Unit => Γ) ())) ∧
      ∀ {x y : ℝ × ℝ} (γ : Path x y) (P : Matrix (Fin 2) (Fin 2) ℂ),
        ¬ IsParallelTransport (Gauge.linearOfOneForm B.toFun) γ P := by
  set X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0] with hX
  let T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X)
  have hT (p v : ℝ × ℝ) : T p v = (p.1 * v.2) • X := by simp [T, smul_smul]
  have hXG : X ∈ Gauge.lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
    refine (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hX]
    · simp [hX, Matrix.trace_fin_two]
  let B : Gauge.Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (specialUnitaryGroup (Fin 2) ℂ) :=
    .ofContDiff T T.contDiff fun p v => hT p v ▸ Gauge.smul_mem_lieAlgebra hXG _
  refine ⟨B, fun Γ hΓ => ?_, fun γ P ⟨u, _, _, hu⟩ => ?_⟩
  · obtain ⟨k, -, -, hk⟩ := FurtherTheory.BoundaryValues.exists_hasHolonomyAlong B hΓ
    have h1 : B.HasHolonomyAlong Γ (k 1) := by
      simpa using hk 1 (right_mem_Icc.2 zero_le_one)
    rwa [linkMatrix, Published2.PathTransport.linkVariables_eq_of_hasHolonomyAlong
      (arc := fun _ : Unit => Γ) h1]
  · obtain ⟨U, h, hh, h0, -⟩ := hu 0
    have hX0 : X ≠ 0 := fun h => by simpa [hX] using congrFun (congrFun h 0) 1
    rw [eq_empty_of_isLocalGauge hX0
      (fun p v => (Gauge.linearOfOneForm_apply B.toFun p v).trans (hT p v)) hh] at h0
    exact h0

omit [FiniteDimensional ℝ E] in
/-- **Smooth links along the edges.**  Every edge of a triangulation is homotopic, with fixed ends,
to a smooth path. -/
theorem exists_links (T : Canon.Triangulation M) :
    ∃ arc : Fin T.numVertices × Fin T.numVertices → ℝ → M, ∀ a b,
      ∀ h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.complex.faces,
        ∃ γ : Path (T.vertexPoint a) (T.vertexPoint b), arc (a, b) = γ.extend ∧
          ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1) ∧ γ.Homotopic (T.edgePath h) := by
  have key (i : Fin T.numVertices × Fin T.numVertices) : ∃ f : ℝ → M,
      ∀ h : ({i.1, i.2} : Finset (Fin T.numVertices)) ∈ T.complex.faces,
        ∃ γ : Path (T.vertexPoint i.1) (T.vertexPoint i.2), f = γ.extend ∧
          ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1) ∧ γ.Homotopic (T.edgePath h) := by
    by_cases h : ({i.1, i.2} : Finset (Fin T.numVertices)) ∈ T.complex.faces
    · obtain ⟨f, δ, hf, -, hδ, hh⟩ :=
        Manifold.exists_contMDiff_path_homotopic (I := I) (T.edgePath h)
      exact ⟨δ.extend, fun _ => ⟨δ, rfl,
        hf.contMDiffOn.congr fun t ht => (δ.extend_apply ht).trans (hδ _), hh⟩⟩
    · exact ⟨fun _ => T.vertexPoint i.1, fun h' => (h h').elim⟩
  choose arc harc using key
  exact ⟨arc, fun a b => harc (a, b)⟩

variable [BoundarylessManifold I M]

/-- **The transport along a link.**  Let `B` be an official flat `SU(n)`-connection on a manifold
without boundary, with the matrix of one-forms `A`.  Along a path that is homotopic to a smooth link
with fixed ends the transport of the proofs is the member `P` of the group exactly when `P⁻¹` is the
link variable. -/
theorem isParallelTransport_iff_inv_eq (hA : IsFlatConnection A) (hB : ∀ x v, B x ![v] = A x v)
    {L : Type*} {arc : L → ℝ → M} {i : L} {x y : M} {γ δ : Path x y} (hi : arc i = δ.extend)
    (hδ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ.extend (Icc 0 1)) (h : δ.Homotopic γ)
    (P : specialUnitaryGroup (Fin n) ℂ) :
    IsParallelTransport A γ (P : Matrix (Fin n) (Fin n) ℂ) ↔
      ((P⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = linkMatrix B arc i := by
  obtain ⟨τ, hτ⟩ := ParallelTransport.exists_isParallelTransport hA hB
  have h1 : linkMatrix B arc i = (τ.toFun γ : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← τ.map_homotopic h]
    exact Published2.PathTransport.linkVariables_eq_of_hasHolonomyAlong (hi ▸ hτ δ hδ)
  rw [ParallelTransport.isParallelTransport_iff_eq_inv hA hB hτ, h1, Subtype.ext_iff.symm,
    Subtype.ext_iff.symm, inv_eq_iff_eq_inv]

/-- **Local systems of flat connections.**  Let `B` be an official flat `SU(n)`-connection on a
manifold without boundary, with the matrix of one-forms `A`, and let a graph be drawn on the
manifold by smooth links `arc (a, b)` that are homotopic, with fixed ends, to the edges of a
triangulation.  For every representation `ρ` of `SU(n)` and every basis, a local system is the one
of `A` exactly when its transports are the matrices of `ρ (U⁻¹)` for the link variables `U`. -/
theorem isTransportSystem_iff (hA : IsFlatConnection A) (hB : ∀ x v, B x ![v] = A x v)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ (specialUnitaryGroup (Fin n) ℂ) V) (T : Canon.Triangulation M) {r : ℕ}
    (e : Module.Basis (Fin r) ℝ V) (L : Canon.SimplicialLocalSystem T.complex ℝ r)
    {arc : Fin T.numVertices × Fin T.numVertices → ℝ → M}
    (harc : ∀ a b, ∀ h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.complex.faces,
      ∃ γ : Path (T.vertexPoint a) (T.vertexPoint b), arc (a, b) = γ.extend ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1) ∧ γ.Homotopic (T.edgePath h)) :
    IsTransportSystem A ρ T e L ↔
      ∀ a b, a < b → ({a, b} : Finset (Fin T.numVertices)) ∈ T.complex.faces →
        ∃ U : specialUnitaryGroup (Fin n) ℂ, U = linkMatrix B arc (a, b) ∧
          (L.transport a b : Matrix (Fin r) (Fin r) ℝ) = LinearMap.toMatrix e e (ρ U⁻¹) := by
  refine forall₃_congr fun a b _ => forall_congr' fun h => ?_
  obtain ⟨γ, hi, hγ, hh⟩ := harc a b h
  have key := isParallelTransport_iff_inv_eq hA hB hi hγ hh
  exact ⟨fun ⟨P, hP, hL⟩ => ⟨P⁻¹, (key P).1 hP, by rw [inv_inv, hL]⟩,
    fun ⟨U, hU, hL⟩ => ⟨U⁻¹, (key U⁻¹).2 (by rw [inv_inv, hU]), hL⟩⟩

end Published2.Links.PathTransport
