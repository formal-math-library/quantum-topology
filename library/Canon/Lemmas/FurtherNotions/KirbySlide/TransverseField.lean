/-
A vector field transverse to an embedded surface in an oriented three-manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Orientation.Sign
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Transverse vector fields

Let a piece of the plane be embedded in an oriented three-manifold.  Then there is a smooth vector
field on the manifold, with compact support, that is nowhere tangent to a given compact part of the
surface: local fields on the positive side of the surface are added up.

## Main results

* `FurtherNotions.KirbySlide.exists_transverseField`: the vector field.
-/

open Set Function Filter Topology Module Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

section Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Basis (Fin 3) ℝ E)

/-- The determinant of three vectors in terms of their coordinates. -/
theorem det_triple (a b v : E) : B.det ![a, b, v] =
    B.repr a 0 * B.repr b 1 * B.repr v 2 - B.repr a 0 * B.repr b 2 * B.repr v 1 -
      B.repr a 1 * B.repr b 0 * B.repr v 2 + B.repr a 1 * B.repr b 2 * B.repr v 0 +
        B.repr a 2 * B.repr b 0 * B.repr v 1 - B.repr a 2 * B.repr b 1 * B.repr v 0 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The determinant is linear in the last of three vectors. -/
theorem det_triple_add_smul (a b v w : E) (r s : ℝ) :
    B.det ![a, b, r • v + s • w] = r * B.det ![a, b, v] + s * B.det ![a, b, w] := by
  simp only [det_triple, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- The determinant vanishes if the last vector is a combination of the first two. -/
theorem det_triple_self (a b : E) (r s : ℝ) : B.det ![a, b, r • a + s • b] = 0 := by
  simp only [det_triple, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- A linear map multiplies the determinant of three vectors by its own determinant. -/
theorem det_triple_apply (L : E →L[ℝ] E) (a b v : E) :
    B.det ![L a, L b, L v] = L.det * B.det ![a, b, v] := by
  have h := B.det_comp (L : E →ₗ[ℝ] E) ![a, b, v]
  rw [ContinuousLinearMap.det, ← h]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Two independent vectors are completed to a basis of given sign. -/
theorem exists_det_triple_pos {a b : E} (h : LinearIndependent ℝ ![a, b]) {s : ℝ} (hs : s ≠ 0) :
    ∃ v, 0 < s * B.det ![a, b, v] := by
  have := Module.Finite.of_basis B
  have hE : finrank ℝ E = 3 := by rw [finrank_eq_card_basis B, Fintype.card_fin]
  obtain ⟨v, hv⟩ := exists_linearIndependent_snoc_of_lt_finrank h (by omega)
  have e : (Fin.snoc ![a, b] v : Fin 3 → E) = ![a, b, v] := by
    ext i
    fin_cases i <;> rfl
  rw [e] at hv
  have hd : B.det ![a, b, v] ≠ 0 := ((B.is_basis_iff_det).1
    ⟨hv, hv.span_eq_top_of_card_eq_finrank (by simp [hE])⟩).ne_zero
  refine ⟨(s * B.det ![a, b, v]) • v, ?_⟩
  have h2 := det_triple_add_smul B a b v v (s * B.det ![a, b, v]) 0
  rw [zero_smul, add_zero, zero_mul, add_zero] at h2
  rw [h2, mul_left_comm]
  exact mul_self_pos.2 (mul_ne_zero hs hd)

/-- An injective linear map of the complex plane carries `1` and `i` to independent vectors. -/
theorem linearIndependent_apply {L : ℂ →L[ℝ] E} (h : Injective L) :
    LinearIndependent ℝ ![L 1, L Complex.I] := by
  have h1 := Complex.basisOneI.linearIndependent.map' (f := (L : ℂ →ₗ[ℝ] E))
    (LinearMap.ker_eq_bot.2 h)
  have e : ⇑(L : ℂ →ₗ[ℝ] E) ∘ ⇑Complex.basisOneI = ![L 1, L Complex.I] := by
    rw [Complex.coe_basisOneI]
    ext i
    fin_cases i <;> rfl
  rwa [e] at h1

end Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The vector field near `x₀` with constant coordinates `w` in the chart at `x₀`. -/
def chartField (x₀ : M) (w : E) (x : M) : TangentSpace I x :=
  tangentCoordChange I x₀ x x w

/-- The vector field with constant coordinates is smooth in the domain of the chart. -/
theorem contMDiffOn_chartField (x₀ : M) (w : E) :
    ContMDiffOn I I.tangent ∞ (fun x => (⟨x, chartField x₀ w x⟩ : TangentBundle I M))
      (chartAt H x₀).source := by
  let t := trivializationAt E (TangentSpace I) x₀
  have h : t.baseSet = (chartAt H x₀).source := TangentBundle.trivializationAt_baseSet x₀
  rw [← h]
  refine t.contMDiffOn_section_baseSet_iff.2 ((contMDiffOn_const (c := w)).congr fun x hx => ?_)
  rw [h] at hx
  have hx' : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source ∩ (extChartAt I x₀).source := by
    simp only [extChartAt_source]
    exact ⟨⟨hx, mem_chart_source H x⟩, hx⟩
  exact (tangentCoordChange_comp (I := I) (v := w) hx').trans
    (tangentCoordChange_self (by rwa [extChartAt_source]))

variable {p : ℂ → M} (o : Manifold.Orientation I M)
  (u : Orientation ℝ E (Fin (finrank ℝ E))) (B : Basis (Fin 3) ℝ E)

/-- The determinant of the two derivatives of `p` at `z` and the vector `v`, with the sign of the
orientation: it is positive when `v` points to the positive side of the surface. -/
def side (p : ℂ → M) (z : ℂ) (v : E) : ℝ :=
  o.sign u (p z) * B.det ![mfderiv 𝓘(ℝ, ℂ) I p z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I p z Complex.I, v]

/-- The derivative of a map of the plane, read in the chart at another point of its image. -/
theorem tangentCoordChange_mfderiv {z z₀ : ℂ} (hp : MDifferentiableAt 𝓘(ℝ, ℂ) I p z)
    (hz : p z ∈ (chartAt H (p z₀)).source) (a : ℂ) :
    tangentCoordChange I (p z) (p z₀) (p z) (mfderiv 𝓘(ℝ, ℂ) I p z a) =
      fderiv ℝ (extChartAt I (p z₀) ∘ p) z a := by
  have h := mfderiv_comp z (mdifferentiableAt_extChartAt (I := I) hz) hp
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hz, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h a).symm

/-- The signed determinant that tells the side of a vector is linear in the vector. -/
theorem side_add_smul (z : ℂ) (v w : E) (a b : ℝ) :
    side o u B p z (a • v + b • w) = a * side o u B p z v + b * side o u B p z w := by
  refine (congrArg (o.sign u (p z) * ·) (det_triple_add_smul B _ _ v w a b)).trans ?_
  unfold side
  ring

variable [FiniteDimensional ℝ E]

/-- If a vector at a point of the surface lies on the positive side, so do the vectors with the same
coordinates at the points nearby. -/
theorem eventually_side_pos {V : Set ℂ} (hV : IsOpen V) (hp : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ p V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) {w : E} (h : 0 < side o u B p z₀ w) :
    ∀ᶠ z in 𝓝 z₀, 0 < side o u B p z (chartField (I := I) (p z₀) w (p z)) := by
  have hp₀ : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p z₀ := hp.contMDiffAt (hV.mem_nhds hz₀)
  have hsrc : ∀ᶠ z in 𝓝 z₀, p z ∈ (chartAt H (p z₀)).source :=
    hp₀.continuousAt.eventually ((chartAt H (p z₀)).open_source.mem_nhds (mem_chart_source H _))
  have hg : ContDiffAt ℝ ∞ (extChartAt I (p z₀) ∘ p) z₀ :=
    ((contMDiffAt_extChartAt (I := I) (x := p z₀)).comp z₀ hp₀).contDiffAt
  let G : ℂ → ℝ := fun z => o.sign u (p z₀) * B.det
    ![fderiv ℝ (extChartAt I (p z₀) ∘ p) z 1, fderiv ℝ (extChartAt I (p z₀) ∘ p) z Complex.I, w]
  have hG : ∀ z ∈ V, p z ∈ (chartAt H (p z₀)).source →
      G z = o.sign u (p z₀) * ((tangentCoordChange I (p z) (p z₀) (p z)).det *
        B.det ![mfderiv 𝓘(ℝ, ℂ) I p z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I p z Complex.I,
          chartField (I := I) (p z₀) w (p z)]) := fun z hz hz' => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I p z :=
      (hp.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
    have hw : tangentCoordChange I (p z) (p z₀) (p z) (chartField (I := I) (p z₀) w (p z)) = w :=
      (tangentCoordChange_comp (I := I) (v := w) (by
        simp only [extChartAt_source]
        exact ⟨⟨hz', mem_chart_source H _⟩, hz'⟩)).trans
        (tangentCoordChange_self (by rwa [extChartAt_source]))
    have h1 := det_triple_apply B (tangentCoordChange I (p z) (p z₀) (p z))
      (mfderiv 𝓘(ℝ, ℂ) I p z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I p z Complex.I)
      (chartField (I := I) (p z₀) w (p z))
    rw [← h1, hw, tangentCoordChange_mfderiv hd hz', tangentCoordChange_mfderiv hd hz']
  have hcont : ContinuousAt G z₀ := by
    have h1 : ContinuousAt (fderiv ℝ (extChartAt I (p z₀) ∘ p)) z₀ :=
      (hg.fderiv_right (m := 0) (by simp)).continuousAt
    refine continuousAt_const.mul ?_
    simp only [det_triple]
    have h2 : ∀ (a : ℂ) (i : Fin 3), ContinuousAt
        (fun z => B.repr (fderiv ℝ (extChartAt I (p z₀) ∘ p) z a) i) z₀ := fun a i => by
      have h3 : Continuous (B.coord i) := LinearMap.continuous_of_finiteDimensional _
      exact h3.continuousAt.comp (h1.clm_apply continuousAt_const)
    fun_prop
  have hz : 0 < G z₀ := by
    have h1 : ∀ a : ℂ, fderiv ℝ (extChartAt I (p z₀) ∘ p) z₀ a = mfderiv 𝓘(ℝ, ℂ) I p z₀ a :=
      fun a => (tangentCoordChange_mfderiv (hp₀.mdifferentiableAt (by simp))
        (mem_chart_source H _) a).symm.trans
          (tangentCoordChange_self (mem_extChartAt_source (I := I) (p z₀)))
    change 0 < o.sign u (p z₀) * B.det _
    rw [h1, h1]
    exact h
  filter_upwards [hsrc, hV.mem_nhds hz₀, hcont.eventually (lt_mem_nhds hz),
    hp₀.continuousAt.eventually (o.eventually_sign_mul_det_pos u (p z₀))] with z h1 h2 h3 h4
  rw [hG z h2 h1] at h3
  refine pos_of_mul_pos_left (b := (o.sign u (p z₀) *
    (tangentCoordChange I (p z) (p z₀) (p z)).det) ^ 2) ?_ (sq_nonneg _)
  refine (mul_pos h3 h4).trans_eq ?_
  unfold side
  ring

variable [T2Space M] {K : Set ℂ}

/-- Points of an embedded compact set near a given point come from points near its preimage. -/
theorem eventually_mem_of_apply_eq (hp : ContinuousOn p K) (hi : InjOn p K) (hK : IsCompact K)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) {N : Set ℂ} (hN : N ∈ 𝓝 z₀) :
    ∀ᶠ x in 𝓝 (p z₀), ∀ z ∈ K, p z = x → z ∈ N := by
  have hc : IsClosed (p '' (K \ interior N)) :=
    ((hK.diff isOpen_interior).image_of_continuousOn (hp.mono sdiff_subset)).isClosed
  have hmem : p z₀ ∉ p '' (K \ interior N) := by
    rintro ⟨z, hz, e⟩
    exact hz.2 (hi hz.1 hz₀ e ▸ mem_interior_iff_mem_nhds.2 hN)
  filter_upwards [hc.isOpen_compl.mem_nhds hmem] with x hx z hz e
  by_contra hzN
  exact hx ⟨z, ⟨hz, fun h => hzN (interior_subset h)⟩, e⟩

/-- **A vector field transverse to a surface.** -/
theorem exists_transverseField [SigmaCompactSpace M] {V : Set ℂ} (hV : IsOpen V)
    (hp : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ p V) (hd : ∀ z ∈ K, Injective (mfderiv 𝓘(ℝ, ℂ) I p z))
    (hi : InjOn p K) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ (X : Π x : M, TangentSpace I x) (C : Set M),
      ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧ IsCompact C ∧
        (∀ x ∉ C, X x = 0) ∧ ∀ z ∈ K, 0 < side o u B p z (X (p z)) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hpK : IsCompact (p '' K) := hK.image_of_continuousOn (hp.continuousOn.mono hKV)
  obtain ⟨C, hC, hpC⟩ := exists_compact_superset hpK
  let t : ∀ x : M, Set (TangentSpace I x) := fun x =>
    {v | (x ∉ C → v = 0) ∧ ∀ z ∈ K, p z = x → 0 < side o u B p z v}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw a b ha hb hab
    refine ⟨fun h => by rw [hv.1 h, hw.1 h, smul_zero, smul_zero, add_zero], fun z hz e => ?_⟩
    have h := side_add_smul o u B (p := p) z v w a b
    refine lt_of_lt_of_eq ?_ h.symm
    have h1 := hv.2 z hz e
    have h2 := hw.2 z hz e
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rwa [zero_mul, zero_add, hab, one_mul]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h2.le)
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ Y : Π x : M, TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) U ∧
        ∀ x ∈ U, Y x ∈ t x := by
    intro x₀
    by_cases hx₀ : x₀ ∈ p '' K
    · obtain ⟨z₀, hz₀, rfl⟩ := hx₀
      have hs : o.sign u (p z₀) ≠ 0 := by
        unfold Manifold.Orientation.sign
        split_ifs <;> norm_num
      obtain ⟨w, hw⟩ : ∃ w, 0 < side o u B p z₀ w :=
        exists_det_triple_pos B (linearIndependent_apply (hd z₀ hz₀)) hs
      refine ⟨{x | x ∈ C ∧ x ∈ (chartAt H (p z₀)).source ∧ ∀ z ∈ K, p z = x →
        0 < side o u B p z (chartField (I := I) (p z₀) w (p z))}, ?_, chartField (p z₀) w,
        (contMDiffOn_chartField (p z₀) w).mono fun x hx => hx.2.1, ?_⟩
      · filter_upwards [mem_interior_iff_mem_nhds.1 (hpC (mem_image_of_mem p hz₀)),
          (chartAt H (p z₀)).open_source.mem_nhds (mem_chart_source H _),
          eventually_mem_of_apply_eq (hp.continuousOn.mono hKV) hi hK hz₀
            (eventually_side_pos o u B hV hp (hKV hz₀) hw)] with x h1 h2 h3
        exact ⟨h1, h2, h3⟩
      · rintro _ ⟨h1, -, h3⟩
        refine ⟨fun h => (h h1).elim, ?_⟩
        rintro z hz rfl
        exact h3 z hz rfl
    · exact ⟨(p '' K)ᶜ, hpK.isClosed.isOpen_compl.mem_nhds hx₀, fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn,
        fun x hx => ⟨fun _ => rfl, fun z hz e => (hx ⟨z, hz, e⟩).elim⟩⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) I (F_fiber := E)
    (TangentSpace I) t ht hloc
  exact ⟨X, C, X.contMDiff, hC, fun x hx => (hX x).1 hx, fun z hz => (hX (p z)).2 z hz rfl⟩

end FurtherNotions.KirbySlide

end
