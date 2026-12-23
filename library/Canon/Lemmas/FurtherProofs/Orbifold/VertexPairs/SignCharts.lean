/-
Charts with sign changes for three-orbifolds with vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Product
import Canon.Lemmas.FurtherProofs.Orbifold.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexGroups

/-!
# Charts with sign changes

Near each point of a three-orbifold with vertices there are coordinates in which the local group
changes an even number of signs.  The same is true for the product of the line with such an
orbifold.

## Main results

* `FurtherProofs.Orbifold.HasSignChart.prod`: cylinders.
* `FurtherProofs.Orbifold.MetricFrame.hasSignChart`: three-orbifolds with vertices.
-/

open scoped ContDiff Manifold Topology
open Filter Metric Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Cylinders** have charts with sign changes where their slices have such charts. -/
theorem HasSignChart.prod {n : ℕ} {x : X} (h : HasSignChart n I x) (t : ℝ) :
    HasSignChart (n + 1) (𝓘(ℝ, ℝ).prod I) ((t, x) : ℝ × X) := by
  obtain ⟨φ, A, ⟨v, hv, hvx⟩, h⟩ := h
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).trans (Fin.consEquivL ℝ fun _ => ℝ).symm).trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ).symm)
  have h1 : ContDiff ℝ ∞ fun w => (e w).1 := contDiff_fst.comp e.contDiff
  have h2 : ContDiff ℝ ∞ fun w => (e w).2 := contDiff_snd.comp e.contDiff
  let Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓘(ℝ, ℝ).prod I)
      (EuclideanSpace ℝ (Fin (n + 1))) (ℝ × Cover I X) ∞ :=
    { toFun w := ((e w).1, φ (e w).2)
      invFun u := e.symm (u.1, φ.invFun u.2)
      source := {w | (e w).2 ∈ φ.source}
      target := univ ×ˢ φ.target
      map_source' w hw := ⟨trivial, φ.map_source' hw⟩
      map_target' u hu := by
        show (e (e.symm _)).2 ∈ φ.source
        rw [e.apply_symm_apply]
        exact φ.map_target' hu.2
      left_inv' w hw := by
        rw [φ.left_inv' hw]
        exact e.symm_apply_apply w
      right_inv' u hu := by
        rw [e.apply_symm_apply, φ.right_inv' hu.2]
      open_source := φ.open_source.preimage h2.continuous
      open_target := isOpen_univ.prod φ.open_target
      contMDiffOn_toFun := h1.contMDiff.contMDiffOn.prodMk
        (φ.contMDiffOn_toFun.comp h2.contMDiff.contMDiffOn fun w hw => hw)
      contMDiffOn_invFun := e.symm.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_fst.prodMk_space
          (φ.contMDiffOn_invFun.comp contMDiffOn_snd fun u hu => hu.2)) }
  refine ⟨Φ, A.map (Fin.succEmb n), ⟨e.symm (t, v), ?_, ?_⟩, fun w hw w' hw' => ?_⟩
  · show (e (e.symm (t, v))).2 ∈ φ.source
    rwa [e.apply_symm_apply]
  · show ((e (e.symm (t, v))).1, (proj (φ (e (e.symm (t, v))).2) : X)) = (t, x)
    rw [e.apply_symm_apply, hvx]
  · refine Prod.ext_iff.trans ((and_congr_right' (h _ hw _ hw')).trans ⟨?_, ?_⟩)
    · rintro ⟨h3, s, h4, h5, h6⟩
      refine ⟨Fin.cons 1 s, fun k hk => ?_, by simp [Fin.prod_univ_succ, h5], fun k => ?_⟩
      · induction k using Fin.cases with
        | zero => rfl
        | succ k => exact h4 k fun hk' => hk (Finset.mem_map_of_mem _ hk')
      · induction k using Fin.cases with
        | zero =>
          have h7 : w 0 = w' 0 := h3
          simp [h7]
        | succ k => exact h6 k
    · rintro ⟨s, h4, h5, h6⟩
      have h0 : s 0 = 1 := h4 0 (by simp)
      refine ⟨?_, fun k => s k.succ, fun k hk => h4 _ (by simpa using hk), ?_, fun k => h6 k.succ⟩
      · show w 0 = w' 0
        simp [h6 0, h0]
      · rwa [Fin.prod_univ_succ, h0, one_mul] at h5

/-- **Charts with sign changes**: if in an orthonormal basis the moves are the even changes of some
signs, then the coordinates in this basis are such a chart. -/
theorem IsLinearChart.hasSignChart {n : ℕ} {T : MetricFrame I X n} {k : T.cover.Index}
    {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
    {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ} {s : Finset (Move I X)}
    {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : IsLinearChart T k p r R θ s L) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (A : Finset (Fin n)) (h1 : ∀ m ∈ s, ∃ ε : Fin n → ℤˣ, (∀ i ∉ A, ε i = 1) ∧ ∏ i, ε i = 1 ∧
      ∀ i, L m (b i) = ((ε i : ℤ) : ℝ) • b i)
    (h2 : ∀ ε : Fin n → ℤˣ, (∀ i ∉ A, ε i = 1) → ∏ i, ε i = 1 →
      ∃ m ∈ s, ∀ i, L m (b i) = ((ε i : ℤ) : ℝ) • b i) :
    HasSignChart n I (proj (p 0 : Cover I X)) := by
  classical
  let f (u : Cover I X) : EuclideanSpace ℝ (Fin n) :=
    if hu : u ∈ T.cover.source k then r ⟨u, hu⟩ else 0
  have hf {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) : f (p z) = z :=
    (dif_pos (p z).2).trans (h.left_inv z hz)
  let φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (EuclideanSpace ℝ (Fin n))
      (Cover I X) ∞ :=
    { toFun z := p z
      invFun := f
      source := ball 0 R
      target := (fun z => (p z : Cover I X)) '' ball 0 R
      map_source' z hz := ⟨z, hz, rfl⟩
      map_target' := by
        rintro _ ⟨z, hz, rfl⟩
        rwa [hf hz]
      left_inv' z hz := hf hz
      right_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        exact congrArg (fun z => (p z : Cover I X)) (hf hz)
      open_source := isOpen_ball
      open_target := h.isUniformized.isOpen
      contMDiffOn_toFun z hz := (h.contMDiffAt_val hz).contMDiffWithinAt
      contMDiffOn_invFun := by
        rintro _ ⟨z, hz, rfl⟩
        have h1 : ContDiffAt ℝ ∞ (fun z => f (p z)) z := contDiffAt_id.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hf hy)
        exact ((h.contMDiffAt_iff le_rfl hz).2 h1).contMDiffWithinAt }
  let B := b.repr.symm.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph (n := ∞)
  have hB {v} (hv : v ∈ (B.trans φ).source) : b.repr.symm v ∈ ball 0 R := hv.2
  have key {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} {ε : Fin n → ℤˣ}
      (hg : ∀ i, g (b i) = ((ε i : ℤ) : ℝ) • b i) (v w : EuclideanSpace ℝ (Fin n)) :
      g (b.repr.symm v) = b.repr.symm w ↔ ∀ i, w i = ((ε i : ℤ) : ℝ) * v i := by
    have h3 : g (b.repr.symm v) = b.repr.symm (WithLp.toLp 2 fun i => ((ε i : ℤ) : ℝ) * v i) := by
      rw [← b.sum_repr_symm, ← b.sum_repr_symm, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hg, smul_comm, smul_smul]
    rw [h3, b.repr.symm.injective.eq_iff, eq_comm, PiLp.ext_iff]
  have h0 : b.repr.symm (0 : EuclideanSpace ℝ (Fin n)) = 0 := map_zero _
  have h0' : b.repr.symm (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := by
    rw [h0]
    exact mem_ball_self h.pos
  refine ⟨B.trans φ, A, ⟨0, ⟨trivial, h0'⟩, congrArg (fun z => proj (p z : Cover I X)) h0⟩,
    fun v hv w hw => ?_⟩
  refine eq_comm.trans ((h.proj_eq_iff (hB hv) (hB hw)).trans ⟨?_, ?_⟩)
  · rintro ⟨m, hm, hmv⟩
    obtain ⟨ε, h3, h4, h5⟩ := h1 m hm
    exact ⟨ε, h3, h4, (key h5 v w).1 hmv⟩
  · rintro ⟨ε, h3, h4, h5⟩
    obtain ⟨m, hm, h6⟩ := h2 ε h3 h4
    exact ⟨m, hm, (key h6 v w).2 h5⟩

/-- **All points of a three-orbifold with vertices** have charts with sign changes. -/
theorem MetricFrame.hasSignChart [I.Boundaryless] [IsNearlyDouble I X] (T : MetricFrame I X 3)
    (x : X) : HasSignChart 3 I x := by
  obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, h, hp0, -⟩ := T.exists_isLinearChart hk univ_mem one_pos
  rw [← proj_lift (I := I) x, ← hp0]
  by_cases hp : IsDoubleAt I (p 0 : Cover I X)
  swap
  · obtain ⟨b, hb, hb'⟩ := h.exists_signs hp
    refine h.hasSignChart b Finset.univ (fun m hm => ?_) fun ε _ hε => hb' ε hε
    obtain ⟨ε, h1, h2⟩ := hb m hm
    exact ⟨ε, by simp, h1, h2⟩
  have hs : s.card ≤ 2 := Nat.le_of_dvd two_pos
    (h.card_dvd (mem_ball_self h.pos) (fun m _ => map_zero _) (hasOrderAt_two_iff.2 hp))
  obtain ⟨e, he, he1⟩ := h.exists_isometry_eq (a := 1) fun z hz => rfl
  by_cases h1 : ∀ m ∈ s, L m = 1
  · exact h.hasSignChart (EuclideanSpace.basisFun _ _) ∅
      (fun m hm => ⟨1, by simp, by simp, fun i => by simp [h1 m hm]⟩)
      fun ε hε _ => ⟨e, he, fun i => by simp [he1, hε i]⟩
  push Not at h1
  obtain ⟨m, hm, hm1⟩ := h1
  obtain ⟨u, hu1, hu, hu'⟩ := exists_axis (by simp) (h.det_isometry hm) hm1
  have hmm (v) : L m (L m v) = v := by
    obtain ⟨G, hG, -⟩ := h.exists_group
    have hmG : L m ∈ G := (hG _).2 ⟨m, hm, rfl⟩
    obtain ⟨m', hm', h2⟩ := (hG _).1 (G.mul_mem hmG hmG)
    have h3 := h.eq_one_or_eq hs hm hm1 hm'
    rw [h2, mul_eq_left, or_iff_left hm1] at h3
    exact DFunLike.congr_fun h3 v
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 3)) (s := {(0 : Fin 3)}) (v := fun _ => u) (by simp)
    ⟨fun _ => hu1, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hb0 : b 0 = u := hb 0 rfl
  have hb1 {i : Fin 3} (hi : i ≠ 0) : L m (b i) = -b i := by
    obtain ⟨c, hc⟩ := hu' (b i + L m (b i)) (by rw [map_add, hmm, add_comm])
    have h2 : inner ℝ u (b i) = 0 := hb0 ▸ b.orthonormal.2 hi.symm
    have h3 := congrArg (inner ℝ u) hc
    rw [inner_add_right, ← hu, (L m).inner_map_map, hu, h2, inner_smul_right,
      real_inner_self_eq_norm_sq, hu1] at h3
    rw [show c = 0 by linarith, zero_smul, add_comm] at hc
    exact eq_neg_of_add_eq_zero_left hc
  have h2 (i) : L m (b i) = (((![1, -1, -1] : Fin 3 → ℤˣ) i : ℤ) : ℝ) • b i := by
    fin_cases i
    · simp [hb0, hu]
    · simp [hb1]
    · simp [hb1]
  have h3 : ∀ ε : Fin 3 → ℤˣ, (∀ i ∉ ({1, 2} : Finset (Fin 3)), ε i = 1) → ∏ i, ε i = 1 →
    ε = 1 ∨ ε = ![1, -1, -1] := by decide
  refine h.hasSignChart b {1, 2} (fun m' hm' => ?_) fun ε hε hε' => ?_
  · rcases h.eq_one_or_eq hs hm hm1 hm' with h4 | h4
    · exact ⟨1, by simp, by simp, fun i => by simp [h4]⟩
    · exact ⟨![1, -1, -1], by decide, by decide, fun i => by rw [h4, h2]⟩
  · rcases h3 ε hε hε' with rfl | rfl
    · exact ⟨e, he, fun i => by simp [he1]⟩
    · exact ⟨m, hm, h2⟩

end FurtherProofs.Orbifold
