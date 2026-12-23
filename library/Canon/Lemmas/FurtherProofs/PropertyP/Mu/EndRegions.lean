/-
Thin regions with loops on a torus end whose transports span the quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.EndLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ThinRegions

/-!
# Thin regions with loops

Loops for different insertions are taken at different times of a torus end.  So the regions in which
the paths of the insertions run can be thin and contain enough loops.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_isRegionSystem`: thin regions with loops.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]}

/-- The segments on a torus end go round closed lines. -/
theorem TorusEnd.exists_segments_point_eq (Φ : TorusEnd e G) {t : ℝ} (h2 : 2 ≤ t) {g : G}
    (hg : Φ.step g ≠ 0) {p : Fin 4 → ℝ} (hp : p ∈ Φ.cube t) (s : ℝ) :
    ∃ h : G, (Φ.segments h2 hg).point (s, p) = h • (Φ.segments h2 hg).point (Int.fract s, p) := by
  have hstep : Φ.step g 0 = 0 := torusPoint_apply_zero _
  have h0 : ∀ s : ℝ, 1 < (p + s • (Φ.step g).ofLp) 0 := fun s => by
    simpa [hstep] using Φ.one_lt_of_mem_closure_cube h2 (subset_closure hp)
  have h1 : ∀ s : ℝ, (Φ.segments h2 hg).point (s + 1, p) = g • (Φ.segments h2 hg).point (s, p) :=
    fun s => by
      show Φ.globalCoord (p + (s + 1) • (Φ.step g).ofLp) =
        g • Φ.globalCoord (p + s • (Φ.step g).ofLp)
      rw [Φ.globalCoord_of_one_le (h0 _).le, Φ.globalCoord_of_one_le (h0 _).le,
        ← Φ.coord_add g (y := WithLp.toLp 2 (p + s • (Φ.step g).ofLp)) (one_pos.trans (h0 s)),
        add_smul, one_smul, ← add_assoc]
      rfl
  exact exists_eq_smul_fract (c := fun s => (Φ.segments h2 hg).point (s, p)) h1 s

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [Finite κ] [Finite G]

/-- **Thin regions with loops.**  In a connected open set which contains the torus ends far out the
regions contain enough loops for all connections of bounded energy which are anti-self-dual between
two times. -/
theorem IsTorusTime.exists_isRegionSystem (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) (k : κ) {W : Set M} (hW : IsOpen W)
    (hWc : IsConnected W) (hWG : ∀ (g : G), ∀ x ∈ W, g • x ∈ W) {T₀ : ℝ} (hT₀ : {x | T₀ < τ x} ⊆ W)
    {ι : Type*} [Finite ι] {L D : ι → Set M} (hL : ∀ i, IsCompact (L i)) (hLD : ∀ i, L i ⊆ D i)
    (hD : ∀ i, IsOpen (D i)) (hDW : ∀ i, D i ⊆ W) (hDG : ∀ i (g : G), ∀ x ∈ D i, g • x ∈ D i)
    (E₀ T : ℝ) : ∃ (O : ι → Set M) (T' : ℝ), IsRegionSystem G W L D O ∧ ∀ i, (∀ x ∈ O i, τ x < T') ∧
      HasLoops e q {A | IsConnection I q A ∧ Integrable (energyDensity he A) (frameVolume e) ∧
        ∫ x, energyDensity he A x ∂frameVolume e ≤ E₀ ∧
        ∀ x, τ x ∈ Icc T T' → ∀ i, selfDualCurvature he A i x = 0} (O i) := by
  obtain ⟨x₀, -⟩ := hWc.nonempty
  have hE : finrank ℝ E = 4 :=
    (finrank_eq_card_basis (he.toBasisAt (mem_univ x₀))).trans (Fintype.card_fin 4)
  obtain ⟨g, hg, h1⟩ := h.exists_hasLoops he ht hq k
  obtain ⟨m, h1⟩ := h1 E₀
  obtain ⟨t', ht', hsep⟩ := exists_pairwise_lt_abs_sub (ι × Fin m) (max (max T T₀) 0 + 6) 8
  obtain ⟨T₂, hT₂⟩ := (finite_range t').bddAbove
  set t : ι → Fin m → ℝ := fun i l => t' (i, l) with htdef
  have h5 : ∀ i l, 5 < t i l ∧ T + 5 ≤ t i l ∧ T₀ < t i l := fun i l => by
    have h3 := le_max_right (max T T₀) 0
    have h4 := le_max_left (max T T₀) 0
    have h6 := le_max_left T T₀
    have h7 := le_max_right T T₀
    have h8 := ht' (i, l)
    exact ⟨by linarith, by linarith, by linarith⟩
  have h2 : ∀ i l, 2 ≤ t i l := fun i l => by linarith [(h5 i l).1]
  have hp : ∀ i l, Pi.single 0 (t i l) ∈ (Φ k).cube (t i l) := fun i l =>
    Metric.mem_ball_self (Φ k).radius_pos
  set c : ∀ (i : ι) (l : Fin m) (j : Fin 3), ℝ → M := fun i l j s =>
    ((Φ k).segments (h2 i l) (hg j)).point (s, Pi.single 0 (t i l)) with hc
  have hcs : ∀ i l j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i l j) := fun i l j =>
    (PathFamily.contMDiff_point _).comp (contDiff_prodMk_left _).contMDiff
  have hct : ∀ i l j s, τ (c i l j s) = t i l := fun i l j s => by
    have h3 : (Φ k).step (g j) 0 = 0 := torusPoint_apply_zero _
    have h4 : (Pi.single 0 (t i l) + s • ((Φ k).step (g j)).ofLp : Fin 4 → ℝ) 0 = t i l := by
      simp [h3]
    show τ ((Φ k).globalCoord (Pi.single 0 (t i l) + s • ((Φ k).step (g j)).ofLp)) = t i l
    rw [(Φ k).globalCoord_of_one_le (by linarith [h2 i l]), h.apply_coord k]
    · exact h4
    · exact (two_pos.trans_le (h2 i l)).trans_eq h4.symm
  obtain ⟨O, hO, hcO⟩ := exists_isRegionSystem_of_curves (I := I) (by omega) ht.contMDiff_smul hW
    hWc hWG hL hLD hD hDW hDG h.smul (c := fun i (a : Fin m × Fin 3) => c i a.1 a.2)
    (fun i a => hcs i a.1 a.2) (fun i a s => hT₀ ((h5 i a.1).2.2.trans_eq (hct i a.1 a.2 s).symm))
    (fun i a s => (Φ k).exists_segments_point_eq (h2 i a.1) (hg a.2) (hp i a.1) s)
    fun i j hij a b s s' h' => by
      have h3 := hsep (i := (i, a.1)) (j := (j, b.1)) fun h => hij (congrArg Prod.fst h)
      simp only [hct, htdef] at h'
      simp only [h', sub_self, abs_zero] at h3
      linarith
  obtain ⟨T₁, hT₁⟩ := ((isCompact_iUnion hO.isCompact_closure).image
    h.contMDiff.continuous).bddAbove
  exact ⟨O, max (T₁ + 1) (T₂ + 5), hO, fun i => ⟨fun x hx => lt_max_of_lt_left
    ((hT₁ ⟨x, mem_iUnion.2 ⟨i, subset_closure hx⟩, rfl⟩).trans_lt (lt_add_one _)),
    h1 _ (t i) (h2 i) (fun l => ⟨(h5 i l).1, Icc_subset_Icc (by linarith [(h5 i l).2.1])
      (le_max_of_le_right (add_le_add_left (hT₂ (mem_range_self _)) 5))⟩)
      (fun l l' hll' => hsep (i := (i, l)) (j := (i, l')) (by simpa using hll')) _ (hp i) (O i)
        fun l j s => hcO i (l, j) s⟩⟩

end FurtherProofs.PropertyP
