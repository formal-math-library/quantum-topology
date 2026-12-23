/-
The sum over the connected trivalent graphs in its two versions.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.LoopSum
import Canon.Lemmas.Jacobi.IntegralOverConfigurations
import Canon.Lemmas.Jacobi.Kirchhoff
import Canon.Lemmas.Jacobi.Vacuum.LogConnected
import Canon.Lemmas.StatementNotions.AxelrodSinger.GraphCounting
import Canon.StatementNotions.ConnectedAmplitude

/-!
# The sum over the connected trivalent graphs, with classes and with numbers as weights

A proof takes the normalised sum over the connected trivalent graphs `D` with `2d` vertices of a
number `J D` times the class of `D` in the algebra of trivalent graphs
(`Jacobi.Vacuum.connectedSum`).  The official amplitude of the connected graphs with `d + 1` loops
(`StatementNotions.IsConnectedAmplitude`) is a number: the normalised sum of Feynman amplitudes over
graphs with named and directed edges.  The graphs are named and the sums are normalised in
different ways.

A linear functional `w` on the algebra of trivalent graphs turns the first sum into a number. This
number is the official amplitude exactly for the weights for which `J D * w [D]` is the Feynman
amplitude of `D`, up to the factor `6` for the orders of the edges at each vertex.  With
configuration space integrals as weights the first sum is the term of degree `d` of the logarithm
of the official series of these integrals.

## Main results

* `isConnectedAmplitude_iff`: the official amplitude is the value of `w` on the sum of the proof.
* `component_log_eq_connectedSum`: the sum of the proof with configuration space integrals.
-/

open Jacobi Jacobi.Diagram Jacobi.Vacuum StatementNotions
open scoped Manifold ContDiff Nat

noncomputable section

namespace Published3.Links.ConnectedGraphSum

/-- The sum over the connected graphs may include the graphs with loops, whose classes vanish. -/
theorem connectedSum_eq_finsum (J : ∀ n, Diagram (Fin n) Empty → ℝ) (d : ℕ) :
    connectedSum J d = (namingCount d : ℝ)⁻¹ •
      ∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.Connected},
        J (2 * d) D • Space.of ℝ (2 * d) D := by
  have := finite_diagram (2 * d)
  rw [connectedSum, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  refine congrArg _ (Finset.sum_subset (fun D hD => by
    simpa using (mem_connected.1 hD).2) fun D hD hn => ?_)
  have hloop : ¬ D.IsLoopFree := fun h => hn (mem_connected.2 ⟨h, by simpa using hD⟩)
  rw [isLoopFree_iff] at hloop
  push Not at hloop
  obtain ⟨⟨v, i⟩, h⟩ := hloop
  have hp : D.pair (Sum.inl (v, i)) = Sum.inl (v, (D.slotPair (v, i)).2) := by
    rw [pair_inl]
    exact congrArg Sum.inl (Prod.ext h rfl)
  rw [← cls_fin, cls_eq_zero_of_loop D hp, smul_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

section Amplitude

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}

/-- A graph has at most one Feynman amplitude. -/
theorem isFeynmanAmplitude_unique {n : ℕ} {Γ : Fin (3 * n) × Fin 2 → Fin (2 * n)} {r r' : ℝ}
    (h : IsFeynmanAmplitude Θ g o B Γ r) (h' : IsFeynmanAmplitude Θ g o B Γ r') : r = r' := by
  obtain ⟨hB, -, ⟨L, ρ, hL, hρ⟩, hall⟩ := h
  obtain ⟨T, hT⟩ := Gauge.AxelrodSinger.exists_bilinForm_orthonormal_basis
    (LinearMap.BilinForm.isSymm_iff.2 hB.1) hB.2.1
  have hq := Function.surjInv_eq P.surjective_proj
  exact (hall L ρ hL hρ T hT _ hq).unique (h'.2.2.2 L ρ hL hρ T hT _ hq)

/-- **The official amplitude is a value of the sum of the proof.** Let `J` be weights of the
trivalent graphs and `w` a linear functional on their algebra, such that every connected graph `D`
with `2d` vertices, with any names and directions of its edges, has the Feynman amplitude
`6^(2d) J(D) w([D])`. Then the official amplitude of the connected graphs with `d + 1` loops is the
value of `w` on the sum over the connected graphs of `J(D) [D]`. -/
theorem isConnectedAmplitude_iff {d : ℕ} {J : ∀ n, Diagram (Fin n) Empty → ℝ}
    {w : Space ℝ Empty →ₗ[ℝ] ℝ}
    (h : ∀ (β : Fin (3 * d) × Fin 2 ≃ Fin (2 * d) × Fin 3) (D : Diagram (Fin (2 * d)) Empty),
      (∀ e, D.slotPair (β (e, 0)) = β (e, 1)) → D.Connected →
        IsFeynmanAmplitude Θ g o B (fun k => (β k).1)
          (6 ^ (2 * d) * (J (2 * d) D * w (Space.of ℝ (2 * d) D)))) (r : ℝ) :
    IsConnectedAmplitude Θ g o B (d + 1) r ↔ r = w (connectedSum J d) := by
  have hfin := finite_diagram (2 * d)
  -- the official sum of any amplitudes of the connected graphs
  have key : ∀ f : (Fin (3 * d) × Fin 2 → Fin (2 * d)) → ℝ,
      (∀ Γ, IsConnectedTrivalent Γ → IsFeynmanAmplitude Θ g o B Γ (f Γ)) →
      (2 ^ (3 * d) * 6 ^ (2 * d) * (2 * d)! * (3 * d)! : ℝ)⁻¹ *
        ∑ᶠ (Γ) (_ : IsConnectedTrivalent Γ), f Γ = w (connectedSum J d) := by
    intro f hf
    have hs := AxelrodSinger.finsum_slots (p := IsConnectedTrivalent) (f := f)
      (S := {D : Diagram (Fin (2 * d)) Empty | D.Connected})
      (g := fun D => 6 ^ (2 * d) * (J (2 * d) D * w (Space.of ℝ (2 * d) D))) (fun _ h => h.2)
      fun β D hD => by
        have hc : IsConnectedTrivalent (fun k => (β k).1) ↔ D.Connected :=
          (and_iff_left (AxelrodSinger.card_fibre_slots β)).trans
            (AxelrodSinger.connected_fromRel_iff hD)
        exact ⟨hc, fun h' => isFeynmanAmplitude_unique (hf _ (hc.2 h')) (h β D hD h')⟩
    rw [connectedSum_eq_finsum, map_smul, smul_eq_mul,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), map_sum]
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), ← Finset.mul_sum] at hs
    simp only [map_smul, smul_eq_mul, namingCount]
    have h6 : (6 : ℝ) ^ (2 * d) ≠ 0 := by positivity
    have hsum := mul_left_cancel₀ h6 (hs.trans (mul_left_comm _ _ _))
    rw [hsum]
    push_cast
    field_simp
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact key f hf
  · rintro rfl
    have hex : ∀ Γ : Fin (3 * d) × Fin 2 → Fin (2 * d), ∃ r, IsConnectedTrivalent Γ →
        IsFeynmanAmplitude Θ g o B Γ r := by
      intro Γ
      by_cases hΓ : IsConnectedTrivalent Γ
      · obtain ⟨β, rfl⟩ := AxelrodSinger.exists_equiv_of_card hΓ.2
        obtain ⟨D, hD⟩ := AxelrodSinger.exists_slotPair β
        rw [AxelrodSinger.forall_endSwap_iff] at hD
        exact ⟨_, fun _ => h β D hD ((AxelrodSinger.connected_fromRel_iff hD).1 hΓ.1)⟩
      · exact ⟨0, fun h' => absurd h' hΓ⟩
    choose f hf using hex
    exact ⟨f, hf, (key f hf).symm⟩

end Amplitude

/-- **With configuration space integrals as weights** the sum of the proof is the term of degree
`d` of the logarithm of the official series of configuration space integrals. -/
theorem component_log_eq_connectedSum {o : Manifold.Orientation (𝓡 3) M}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {Z : Space.Completed ℝ} (hZ : Space.IsConfigurationSeries o η Z)
    {J : ∀ n, Diagram (Fin n) Empty → ℝ}
    (hJ : ∀ n (D : Diagram (Fin n) Empty), D.IsLoopFree → D.Connected →
      D.IsConfigurationIntegral o η (J n D)) (d : ℕ) :
    GradedCompletion.component (Space.degreePart ℝ) d (GradedCompletion.log Z) =
      connectedSum J d := by
  rw [component_log hZ, connectedSum, connectedSum]
  refine congrArg _ (Finset.sum_congr rfl fun D hD => ?_)
  rw [integralValue_eq o (hJ _ D (mem_connected.1 hD).1 (mem_connected.1 hD).2)]

end Published3.Links.ConnectedGraphSum
