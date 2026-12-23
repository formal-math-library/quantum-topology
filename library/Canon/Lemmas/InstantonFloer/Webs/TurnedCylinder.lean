/-
A web with a vertex that makes a full turn on the way is not isotopic to its product with the
interval.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Canon.Lemmas.InstantonFloer.Webs.FullTurn

/-!
# The turned cylinder on a web

A diffeomorphism of the slab `[0, 1] × ℝ³` that fixes both ends and keeps the product of a web with
the interval keeps the seam through each vertex.  Along the seam its derivative keeps the three
half-planes that meet there, so one can go straight from it to the identity.  Along an isotopy from
the product to the web that makes a full turn on the way, the derivatives would contract the turn.

## Main results

* `InstantonWeb.FullTurn.exists_directions`: the three directions of a web at a vertex.
* `InstantonWeb.FullTurn.injective_toId_of_mapsTo`: the derivatives along a seam.
* `InstantonWeb.FullTurn.false_of_isotopy`: the turned cylinder is not isotopic to the product.
-/

noncomputable section

open Set Function Filter Topology
open scoped unitInterval ContDiff

namespace InstantonWeb.FullTurn

open FoamSphere

/-- A chart of a local model has an invertible derivative. -/
theorem exists_equiv_of_chart {φ : OpenPartialHomeomorph Space Space} {p : Space}
    (hp : p ∈ φ.source) (h0 : φ p = 0) (hs : ContDiffOn ℝ ∞ φ φ.source)
    (ht : ContDiffOn ℝ ∞ φ.symm φ.target) :
    ∃ L : Space ≃L[ℝ] Space, HasFDerivAt φ (L : Space →L[ℝ] Space) p ∧
      HasFDerivAt φ.symm (L.symm : Space →L[ℝ] Space) 0 := by
  have h0t : (0 : Space) ∈ φ.target := h0 ▸ φ.map_source hp
  have e0 : φ.symm 0 = p := h0 ▸ φ.left_inv hp
  have h1 := ((hs.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((ht.contDiffAt (φ.open_target.mem_nhds h0t)).differentiableAt (by simp)).hasFDerivAt
  have e1 : (fderiv ℝ φ.symm 0).comp (fderiv ℝ φ p) = .id ℝ Space :=
    (HasFDerivAt.comp p (h0.symm ▸ h2) h1).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq (φ.eventually_left_inverse hp))
  have e2 : (fderiv ℝ φ p).comp (fderiv ℝ φ.symm 0) = .id ℝ Space :=
    (HasFDerivAt.comp 0 (e0.symm ▸ h1) h2).unique
      ((hasFDerivAt_id 0).congr_of_eventuallyEq (φ.eventually_right_inverse h0t))
  exact ⟨.equivOfInverse _ _ (DFunLike.congr_fun e1) (DFunLike.congr_fun e2), h1, h2⟩

/-- The velocities of the curves in a web through a point of an edge lie on a line. -/
theorem exists_line_of_edge (K : Web) {p : Space} (hp : p ∈ K.carrier \ K.vertices) :
    ∃ u : Space, ∀ {γ : ℝ → Space} {w : Space} {S : Set ℝ} {r : ℝ}, UniqueDiffWithinAt ℝ S r →
      HasDerivWithinAt γ w S r → (∀ s ∈ S, γ s ∈ K.carrier) → r ∈ S → γ r = p →
        ∃ a : ℝ, w = a • u := by
  obtain ⟨φ, hpφ, h0, hs, ht, hm⟩ := K.smooth_edge p hp
  obtain ⟨L, hL, -⟩ := exists_equiv_of_chart hpφ h0 hs ht
  refine ⟨L.symm (vec 1 0 0), fun {γ w S r} hS h hγ hr e => ⟨L w 0, ?_⟩⟩
  have hd : HasDerivWithinAt (fun s => φ (γ s)) (L w) S r :=
    HasFDerivAt.comp_hasDerivWithinAt (l := φ) (l' := (L : Space →L[ℝ] Space)) r (e.symm ▸ hL) h
  have hev : ∀ᶠ s in 𝓝[S] r, φ (γ s) 1 = 0 ∧ φ (γ s) 2 = 0 := by
    have := h.continuousWithinAt.preimage_mem_nhdsWithin (φ.open_source.mem_nhds (e.symm ▸ hpφ))
    filter_upwards [this, self_mem_nhdsWithin] with s h1 h2
    exact (hm _ h1).1 (hγ s h2)
  have hz : ∀ i : Fin 3, (∀ᶠ s in 𝓝[S] r, φ (γ s) i = 0) → L w i = 0 := fun i hi => by
    have h1 : HasDerivWithinAt (fun s => φ (γ s) i) (L w i) S r :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt r hd
    exact hS.eq_deriv _ h1 ((hasDerivWithinAt_const r S (0 : ℝ)).congr_of_eventuallyEq hi
      (hi.self_of_nhdsWithin hr))
  rw [← map_smul, ContinuousLinearEquiv.eq_symm_apply]
  ext i
  fin_cases i
  · simp
  · simpa using hz 1 (hev.mono fun _ h => h.1)
  · simpa using hz 2 (hev.mono fun _ h => h.2)

/-- Three closed rays form a closed cone. -/
theorem isClosed_rays (d : Fin 3 → Space) : IsClosed (rays d) := by
  have : rays d = ⋃ i, (fun t : ℝ => t • d i) '' Ici 0 := by
    ext x
    simp [rays, eq_comm]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosedMap_smul_left (d i) _ isClosed_Ici

/-- The three directions of a web at a vertex: they are the velocities of curves that start there,
and other velocities have one of these directions. -/
theorem exists_directions (K : Web) {v : Space} (hv : v ∈ K.vertices) :
    ∃ c : Fin 3 → Space, (∀ i, c i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (c i) (c j)) ∧
      (∀ i, ∃ γ : ℝ → Space, γ 0 = v ∧ HasDerivWithinAt γ (c i) (Icc 0 1) 0 ∧
        ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ K.carrier) ∧
      ∀ {γ : ℝ → Space} {w : Space}, γ 0 = v → HasDerivWithinAt γ w (Icc 0 1) 0 →
        (∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ K.carrier) → ∃ i, ∃ a : ℝ, 0 ≤ a ∧ w = a • c i := by
  obtain ⟨d, hd, hne, -, φ, hpφ, h0, hs, ht, hm⟩ := K.planar_vertex v hv
  obtain ⟨L, hL, hL'⟩ := exists_equiv_of_chart hpφ h0 hs ht
  have h0t : (0 : Space) ∈ φ.target := h0 ▸ φ.map_source hpφ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ.open_target 0 h0t
  let ε : Fin 3 → ℝ := fun i => δ / (2 * ‖d i‖)
  have hε : ∀ i, 0 < ε i := fun i => div_pos hδ (by simpa using hd i)
  have hεt : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, r • ε i • d i ∈ φ.target := fun i r hr => hball (by
    have h1 : ‖ε i • d i‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (hε i).le]
      have := norm_ne_zero_iff.2 (hd i)
      simp only [ε]
      field_simp
    rw [mem_ball_zero_iff, norm_smul, h1, Real.norm_of_nonneg hr.1]
    nlinarith [hr.2])
  refine ⟨fun i => L.symm (ε i • d i), fun i => ?_, fun i j hij h => ?_, fun i => ?_, ?_⟩
  · simp [(hε i).ne', hd i]
  · have h1 := h.map (L : Space →ₗ[ℝ] Space)
    simp only [ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h1
    have h2 := (h1.nonneg_smul_left (inv_nonneg.2 (hε i).le)).nonneg_smul_right
      (inv_nonneg.2 (hε j).le)
    rw [inv_smul_smul₀ (hε i).ne', inv_smul_smul₀ (hε j).ne'] at h2
    exact hne i j hij h2
  · refine ⟨fun r => φ.symm (r • ε i • d i), ?_, ?_, fun r hr => ?_⟩
    · simp only [zero_smul]
      exact h0 ▸ φ.left_inv hpφ
    · have h1 : HasDerivWithinAt (fun r : ℝ => r • ε i • d i) (ε i • d i) (Icc 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ε i • d i)).hasDerivWithinAt (s := Icc 0 1)
      exact HasFDerivAt.comp_hasDerivWithinAt (l := φ.symm) (l' := (L.symm : Space →L[ℝ] Space)) 0
        (by simpa using hL') h1
    · refine (hm _ (φ.map_target (hεt i r hr))).2 ?_
      rw [φ.right_inv (hεt i r hr), smul_smul]
      exact ⟨i, _, mul_nonneg hr.1 (hε i).le, rfl⟩
  · intro γ w e h hγ
    have h1 : HasDerivWithinAt (fun s => φ (γ s)) (L w) (Icc 0 1) 0 :=
      HasFDerivAt.comp_hasDerivWithinAt (l := φ) (l' := (L : Space →L[ℝ] Space)) 0 (e.symm ▸ hL) h
    have hne : NeBot (𝓝[Ioc (0 : ℝ) 1] 0) := by
      rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
      infer_instance
    have h2 := (hasDerivWithinAt_iff_tendsto_slope' fun h => lt_irrefl _ h.1).1
      (h1.mono Ioc_subset_Icc_self)
    have h3 : L w ∈ rays d := by
      refine (isClosed_rays d).mem_of_tendsto h2 ?_
      have h4 := (h.continuousWithinAt.mono Ioc_subset_Icc_self).preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds (e.symm ▸ hpφ))
      filter_upwards [h4, self_mem_nhdsWithin] with s hs hs'
      obtain ⟨i, t, ht, hi⟩ := (hm _ hs).1 (hγ s ⟨hs'.1.le, hs'.2⟩)
      refine ⟨i, s⁻¹ * t, mul_nonneg (inv_nonneg.2 hs'.1.le) ht, ?_⟩
      rw [slope_def_module, hi, e, h0, sub_zero, sub_zero, smul_smul]
    obtain ⟨i, t, ht, hi⟩ := h3
    refine ⟨i, t / ε i, div_nonneg ht (hε i).le, ?_⟩
    rw [← map_smul, ContinuousLinearEquiv.eq_symm_apply, hi, smul_smul,
      div_mul_cancel₀ _ (hε i).ne']

/-- Two of three vectors on different rays are part of a basis of space. -/
theorem exists_basis {c : Fin 3 → Space} (hc : ∀ i, c i ≠ 0)
    (hne : ∀ i j, i ≠ j → ¬ SameRay ℝ (c i) (c j)) :
    ∃ (i j : Fin 3) (b : Module.Basis (Fin 3) ℝ Space), b 1 = c i ∧ b 2 = c j := by
  suffices h : ∃ i j, LinearIndependent ℝ ![c i, c j] by
    obtain ⟨i, j, h⟩ := h
    obtain ⟨x, hx⟩ := exists_linearIndependent_cons_of_lt_finrank h (by simp)
    exact ⟨i, j, basisOfLinearIndependentOfCardEqFinrank hx (by simp), by simp, by simp⟩
  by_contra! h
  have key : ∀ j, j ≠ 0 → ∃ a : ℝ, a < 0 ∧ a • c 0 = c j := fun j hj => by
    have := h 0 j
    rw [LinearIndependent.pair_iff' (hc 0)] at this
    push Not at this
    obtain ⟨a, ha⟩ := this
    refine ⟨a, not_le.1 fun h0 => hne 0 j hj.symm ?_, ha⟩
    rw [← ha]
    exact SameRay.sameRay_nonneg_smul_right _ h0
  obtain ⟨a, ha, e⟩ := key 1 (by decide)
  obtain ⟨a', ha', e'⟩ := key 2 (by decide)
  refine hne 1 2 (by decide) ?_
  have : c 2 = (a' / a) • c 1 := by rw [← e, ← e', smul_smul, div_mul_cancel₀ _ ha.ne]
  rw [this]
  exact SameRay.sameRay_nonneg_smul_right _ (div_nonneg_of_nonpos ha'.le ha.le)

/-- A linear map that multiplies the direction of time and two vectors of a basis of space by
positive numbers and keeps the sides of their plane. -/
theorem injective_toId_of_basis {D : ℝ × Space →L[ℝ] ℝ × Space} (b : Module.Basis (Fin 3) ℝ Space)
    {a m n : ℝ} (ha : 0 < a) (hD : D (1, 0) = (a, 0)) (hm : 0 < m) (h1 : (D (0, b 1)).2 = m • b 1)
    (hn : 0 < n) (h2 : (D (0, b 2)).2 = n • b 2) (h0 : 0 < b.repr (D (0, b 0)).2 0) {s : ℝ}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) : Injective (toId D s) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  have hDq : D q = q.1 • (a, 0) + (b.repr q.2 0 • D (0, b 0) + b.repr q.2 1 • D (0, b 1) +
      b.repr q.2 2 • D (0, b 2)) := by
    rw [← hD, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add]
    refine congrArg D (Prod.ext (by simp) ?_)
    have := b.sum_repr q.2
    rw [Fin.sum_univ_three] at this
    simpa using this.symm
  have h3 : (1 - s) • (D q).2 + s • q.2 = 0 := congrArg Prod.snd hq
  have hk : ∀ k, (1 - s) * b.repr (D q).2 k + s * b.repr q.2 k = 0 := fun k => by
    have := congrArg (fun x => b.repr x k) h3
    simpa using this
  have h4 : (D q).2 = b.repr q.2 0 • (D (0, b 0)).2 + b.repr q.2 1 • m • b 1 +
      b.repr q.2 2 • n • b 2 := by
    rw [hDq, ← h1, ← h2]
    simp
  have e0 : b.repr q.2 0 = 0 := by
    have := hk 0
    simp [h4] at this
    refine (mul_eq_zero.1 ?_).resolve_left (mean_pos h0 s0 s1).ne'
    linear_combination this
  have e1 : b.repr q.2 1 = 0 := by
    have := hk 1
    simp [h4, e0] at this
    refine (mul_eq_zero.1 ?_).resolve_left (mean_pos hm s0 s1).ne'
    linear_combination this
  have e2 : b.repr q.2 2 = 0 := by
    have := hk 2
    simp [h4, e0, e1] at this
    refine (mul_eq_zero.1 ?_).resolve_left (mean_pos hn s0 s1).ne'
    linear_combination this
  have hq2 : q.2 = 0 := b.repr.map_eq_zero_iff.1 (Finsupp.ext fun k => by
    fin_cases k <;> assumption)
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_left (mean_pos ha s0 s1).ne') hq2
  have := congrArg Prod.fst hq
  simp [toId_apply, hDq, e0, e1, e2] at this
  linear_combination this

/-- An injective linear map of space-time does not carry the direction of time and two independent
vectors of space to vectors over one line of space. -/
theorem false_of_line {D : ℝ × Space →L[ℝ] ℝ × Space} (hDi : Injective D)
    (b : Module.Basis (Fin 3) ℝ Space) {u : Space} (h0 : ∃ a : ℝ, (D (1, 0)).2 = a • u)
    (h1 : ∃ a : ℝ, (D (0, b 1)).2 = a • u) (h2 : ∃ a : ℝ, (D (0, b 2)).2 = a • u) : False := by
  obtain ⟨a0, h0⟩ := h0
  obtain ⟨a1, h1⟩ := h1
  obtain ⟨a2, h2⟩ := h2
  let L : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun p => (p.1 * (D (1, 0)).1 + p.2.1 * (D (0, b 1)).1 + p.2.2 * (D (0, b 2)).1,
        p.1 * a0 + p.2.1 * a1 + p.2.2 * a2)
      map_add' := fun p q => Prod.ext (by simp; ring) (by simp; ring)
      map_smul' := fun r p => Prod.ext (by simp; ring) (by simp; ring) }
  have hi : Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have e : D (p.1, p.2.1 • b 1 + p.2.2 • b 2) = p.1 • D (1, 0) + p.2.1 • D (0, b 1) +
        p.2.2 • D (0, b 2) := by
      rw [← map_smul D, ← map_smul D, ← map_smul D, ← map_add D, ← map_add D]
      exact congrArg D (Prod.ext (by simp) (by simp))
    have e' : D (p.1, p.2.1 • b 1 + p.2.2 • b 2) = 0 := by
      rw [e]
      refine Prod.ext (by simpa [L] using congrArg Prod.fst hp) ?_
      have : p.1 * a0 + p.2.1 * a1 + p.2.2 * a2 = 0 := congrArg Prod.snd hp
      simp only [Prod.snd_add, Prod.smul_snd, h0, h1, h2, smul_smul, ← add_smul, this, zero_smul,
        Prod.snd_zero]
    have e2 := hDi (e'.trans (map_zero D).symm)
    have e3 : p.2.1 • b 1 + p.2.2 • b 2 = 0 := congrArg Prod.snd e2
    exact Prod.ext (congrArg Prod.fst e2 : p.1 = 0) (Prod.ext
      (by simpa using congrArg (fun x => b.repr x 1) e3)
      (by simpa using congrArg (fun x => b.repr x 2) e3))
  have := LinearMap.finrank_le_finrank_of_injective hi
  simp at this

/-- A continuous function on the interval without zeros keeps its sign. -/
theorem pos_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) (h0 : 0 < f 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < f t := by
  by_contra h
  obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value ht
    (left_mem_Icc.2 zero_le_one) hf ⟨not_lt.1 h, h0.le⟩
  exact hne s hs e

/-- A diffeomorphism of the slab that fixes its lower end and keeps the product of a web with the
interval goes, along the seam through a vertex, straight to the identity. -/
theorem injective_toId_of_mapsTo (K : Web) {v : Space} (hv : v ∈ K.vertices)
    {g : ℝ × Space → ℝ × Space} {D : ℝ → ℝ × Space →L[ℝ] ℝ × Space}
    (hDc : ContinuousOn D (Icc 0 1))
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivWithinAt g (D t) (Icc 0 1 ×ˢ univ) (t, v))
    (hDi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (D t))
    (hg : ∀ q : ℝ × Space, q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ K.carrier → (g q).2 ∈ K.carrier)
    (h0 : g (0, v) = (0, v)) (hD0 : ∀ x, D 0 (0, x) = (0, x)) (hD1 : 0 < (D 0 (1, 0)).1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    Injective (toId (D t) s) := by
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hz := left_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨c, hc, hne, hstart, hend⟩ := exists_directions K hv
  choose γ hγ0 hγd hγ using hstart
  obtain ⟨i, j, b, bi, bj⟩ := exists_basis hc hne
  have hev : ∀ q, ContinuousOn (fun t => D t q) (Icc 0 1) :=
    fun q => hDc.clm_apply continuousOn_const
  -- the velocities of the seam and of the curves that start on it
  have curve : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {γ : ℝ → ℝ × Space} {w : ℝ × Space} {r : ℝ},
      HasDerivWithinAt γ w (Icc 0 1) r → (∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 ∈ Icc (0 : ℝ) 1) →
      γ r = (t, v) → HasDerivWithinAt (fun s => (g (γ s)).2) (D t w).2 (Icc 0 1) r :=
    fun t ht γ w r h hm e =>
      (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt r
        ((e ▸ hD t ht).comp_hasDerivWithinAt r h fun s hs => ⟨hm s hs, mem_univ _⟩)
  have hs : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => (g (r, v)).2) (D t (1, 0)).2 (Icc 0 1) t := fun t ht =>
    curve t ht ((hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v))
      (fun r hr => hr) rfl
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (fun r => (g (t, γ k r)).2)
      (D t (0, c k)).2 (Icc 0 1) 0 := fun t ht k =>
    curve t ht ((hasDerivWithinAt_const 0 _ t).prodMk (hγd k)) (fun r hr => ht) (by rw [hγ0])
  -- the seam is kept
  have hseam : ∀ t ∈ Icc (0 : ℝ) 1, (g (t, v)).2 = v := by
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (g (t, v)).2 ∈ K.vertices := fun t ht => by
      by_contra hn
      obtain ⟨u, hu'⟩ := exists_line_of_edge K ⟨hg (t, v) ht (K.vertices_subset hv), hn⟩
      have e1 : ∀ k, ∃ a : ℝ, (D t (0, c k)).2 = a • u := fun k =>
        hu' (hu 0 hz) (ha t ht k) (fun r hr => hg _ ht (hγ k r hr)) hz (by rw [hγ0])
      exact false_of_line (hDi t ht) b
        (hu' (hu t ht) (hs t ht) (fun r hr => hg _ hr (K.vertices_subset hv)) ht rfl)
        (bi ▸ e1 i) (bj ▸ e1 j)
    intro t ht
    have := isPreconnected_Icc.constant_of_mapsTo (S := Icc (0 : ℝ) 1) K.finite_vertices.isDiscrete
      (f := fun t => (g (t, v)).2) (fun t ht => (hs t ht).continuousWithinAt) hmem ht hz
    simpa [h0] using this
  have htime : ∀ t ∈ Icc (0 : ℝ) 1, (D t (1, 0)).2 = 0 := fun t ht =>
    (hu t ht).eq_deriv _ (hs t ht) ((hasDerivWithinAt_const t _ v).congr hseam (hseam t ht))
  have htpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (D t (1, 0)).1 := fun t ht =>
    pos_of_ne_zero (f := fun t => (D t (1, 0)).1) (continuous_fst.comp_continuousOn (hev _))
      (fun t ht e => by
        simpa using hDi t ht
          ((Prod.ext e (htime t ht) : D t (1, 0) = 0).trans (map_zero _).symm)) hD1 ht
  have keep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, (D t q).2 = 0 → q.2 = 0 := fun t ht q hq => by
    have e : D t q = D t (((D t q).1 / (D t (1, 0)).1) • (1, 0)) := by
      rw [map_smul]
      exact Prod.ext (by simp [(htpos t ht).ne']) (by simp [hq, htime t ht])
    simpa using congrArg Prod.snd (hDi t ht e)
  -- the three directions are kept
  have harc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ∃ m : ℝ, 0 < m ∧ (D t (0, c k)).2 = m • c k := by
    intro t ht k
    have hn : ∀ t ∈ Icc (0 : ℝ) 1, (D t (0, c k)).2 ≠ 0 := fun t ht h => hc k (keep t ht _ h)
    have := isPreconnected_Icc.constant_of_mapsTo (S := Icc (0 : ℝ) 1)
      (finite_range fun l => ‖c l‖⁻¹ • c l).isDiscrete
      (f := fun t => ‖(D t (0, c k)).2‖⁻¹ • (D t (0, c k)).2) ?_ (fun t ht => ?_) ht hz
    · simp only [hD0] at this
      refine ⟨‖(D t (0, c k)).2‖ * ‖c k‖⁻¹, mul_pos (norm_pos_iff.2 (hn t ht))
        (inv_pos.2 (norm_pos_iff.2 (hc k))), ?_⟩
      rw [mul_smul, ← this, smul_inv_smul₀ (norm_ne_zero_iff.2 (hn t ht))]
    · have h1 : ContinuousOn (fun t => (D t (0, c k)).2) (Icc 0 1) :=
        continuous_snd.comp_continuousOn (hev _)
      exact (h1.norm.inv₀ fun t ht => norm_ne_zero_iff.2 (hn t ht)).smul h1
    · obtain ⟨l, a, h, e⟩ := hend (by rw [hγ0, hseam t ht]) (ha t ht k)
        (fun r hr => hg (t, γ k r) ht (hγ k r hr))
      have ha0 : a ≠ 0 := fun h => hn t ht (by rw [e, h, zero_smul])
      refine ⟨l, ?_⟩
      simp only [e, norm_smul, Real.norm_of_nonneg h, mul_inv, smul_smul]
      congr 1
      field_simp
  -- the sides of the plane of two of them
  have hside : ∀ t ∈ Icc (0 : ℝ) 1, b.repr (D t (0, b 0)).2 0 ≠ 0 := fun t ht e => by
    obtain ⟨m, hm, h1⟩ := harc t ht i
    obtain ⟨n, hn, h2⟩ := harc t ht j
    rw [← bi] at h1
    rw [← bj] at h2
    set x := b.repr (D t (0, b 0)).2 with hx
    have e1 : (D t (0, b 0)).2 = x 1 • b 1 + x 2 • b 2 := by
      have := b.sum_repr (D t (0, b 0)).2
      rw [Fin.sum_univ_three, ← hx, e, zero_smul, zero_add] at this
      exact this.symm
    have e2 : (0, b 0 - (x 1 / m) • b 1 - (x 2 / n) • b 2) =
        (0, b 0) - (x 1 / m) • (0, b 1) - (x 2 / n) • ((0, b 2) : ℝ × Space) :=
      Prod.ext (by simp) (by simp)
    have e3 := keep t ht (0, b 0 - (x 1 / m) • b 1 - (x 2 / n) • b 2) (by
      rw [e2, map_sub, map_sub, map_smul, map_smul, Prod.snd_sub, Prod.snd_sub, Prod.smul_snd,
        Prod.smul_snd, h1, h2, e1, smul_smul, smul_smul, div_mul_cancel₀ _ hm.ne',
        div_mul_cancel₀ _ hn.ne']
      abel)
    simpa using congrArg (fun x => b.repr x 0) e3
  obtain ⟨m, hm, h1⟩ := harc t ht i
  obtain ⟨n, hn, h2⟩ := harc t ht j
  refine injective_toId_of_basis b (htpos t ht) (Prod.ext rfl (htime t ht)) hm (bi ▸ h1) hn
    (bj ▸ h2) (pos_of_ne_zero (f := fun t => b.repr (D t (0, b 0)).2 0) ?_ hside (by simp [hD0]) ht)
    s0 s1
  exact (LinearMap.continuous_of_finiteDimensional (b.coord 0)).comp_continuousOn
    (continuous_snd.comp_continuousOn (hev _))

/-- The shear of space-time that adds the velocity `y`. -/
def shear (y : Space) : ℝ × Space →L[ℝ] ℝ × Space :=
  .id ℝ _ + ContinuousLinearMap.smulRightL ℝ _ _ (.fst ℝ ℝ Space) (0, y)

/-- The shear at a point. -/
theorem shear_apply (y : Space) (q : ℝ × Space) : shear y q = (q.1, q.2 + q.1 • y) :=
  Prod.ext (by simp [shear]) (by simp [shear])

/-- The shears depend continuously on the velocity. -/
theorem continuous_shear : Continuous shear :=
  continuous_const.add ((ContinuousLinearMap.continuous _).comp (by fun_prop))

/-- **A full turn is no isotopy.**  No smooth family of diffeomorphisms of the slab that are the
identity at both ends leads from a full turn to a map that keeps the product of a web with the
interval, if the web has a vertex. -/
theorem false_of_family (K : Web) {v : Space} (hv : v ∈ K.vertices) {α : ℝ → ℝ}
    (hα : Continuous α) (α0 : α 0 = 0) (α1 : α 1 = 2 * Real.pi)
    {H H' : ℝ × (ℝ × Space) → ℝ × Space}
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ Icc 0 1 ×ˢ univ))
    (hH' : ContDiffOn ℝ ∞ H' (univ ×ˢ Icc 0 1 ×ˢ univ))
    (hm : ∀ s, ∀ q : ℝ × Space, q.1 ∈ Icc (0 : ℝ) 1 → (H (s, q)).1 ∈ Icc (0 : ℝ) 1 ∧
      H' (s, H (s, q)) = q ∧ (q.1 = 0 ∨ q.1 = 1 → H (s, q) = q))
    (h0 : ∀ q : ℝ × Space, q.1 ∈ Icc (0 : ℝ) 1 → H (0, q) = turn (α q.1) q)
    (h1 : ∀ q : ℝ × Space, q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ K.carrier → (H (1, q)).2 ∈ K.carrier) :
    False := by
  have hsl : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set Space)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set Space)) :=
    uniqueDiffOn_univ.prod hsl
  have part : ∀ {G : ℝ × (ℝ × Space) → ℝ × Space}, ContDiffOn ℝ ∞ G (univ ×ˢ Icc 0 1 ×ˢ univ) →
      ∀ s, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set Space), HasFDerivWithinAt (fun q => G (s, q))
        ((fderivWithin ℝ G (univ ×ˢ Icc 0 1 ×ˢ univ) (s, q)).comp (.inr ℝ ℝ (ℝ × Space)))
        (Icc 0 1 ×ˢ univ) q := fun {G} hG s q hq =>
    ((hG.differentiableOn (by simp)) (s, q) ⟨mem_univ _, hq⟩).hasFDerivWithinAt.comp q
      (hasFDerivAt_prodMk_right s q).hasFDerivWithinAt fun r hr => ⟨mem_univ _, hr⟩
  -- the derivatives along the seam
  let D : ℝ → ℝ → (ℝ × Space →L[ℝ] ℝ × Space) := fun s t =>
    (fderivWithin ℝ H (univ ×ˢ Icc 0 1 ×ˢ univ) (s, t, v)).comp (.inr ℝ ℝ (ℝ × Space))
  have hD : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivWithinAt (fun q => H (s, q)) (D s t) (Icc 0 1 ×ˢ univ) (t, v) :=
    fun s t ht => part hH s _ ⟨ht, mem_univ _⟩
  have hDc : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (univ ×ˢ Icc 0 1) :=
    ((hH.continuousOn_fderivWithin hu (by simp)).comp (by fun_prop)
      fun p hp => ⟨mem_univ _, hp.2, mem_univ _⟩).clm_comp continuousOn_const
  have hDi : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, Injective (D s t) := fun s t ht => by
    have hmaps : MapsTo (fun q => H (s, q)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set Space))
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun q hq => ⟨(hm s q hq.1).1, mem_univ _⟩
    have h := (part hH' s (H (s, t, v)) ⟨(hm s _ ht).1, mem_univ _⟩).comp (t, v) (hD s t ht) hmaps
    have e := (hsl (t, v) ⟨ht, mem_univ _⟩).eq h ((hasFDerivWithinAt_id _ _).congr
      (fun q hq => (hm s q hq.1).2.1) (hm s _ ht).2.1)
    intro p q hpq
    have ep := congrArg (fun A : ℝ × Space →L[ℝ] ℝ × Space => A p) e
    have eq := congrArg (fun A : ℝ × Space →L[ℝ] ℝ × Space => A q) e
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ep eq
    rw [← ep, hpq, eq]
  have hz := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have hui := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hline : ∀ (t : ℝ) (x : Space), HasDerivWithinAt (fun r : ℝ => (t, v + r • x)) (0, x)
      (Icc 0 1) 0 := fun t x => (hasDerivWithinAt_const 0 _ t).prodMk (by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const x).const_add v).hasDerivWithinAt)
  have hDline : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivWithinAt
      (fun r : ℝ => H (s, t, v + r • x)) (D s t (0, x)) (Icc 0 1) 0 := fun s t ht x =>
    HasFDerivWithinAt.comp_hasDerivWithinAt 0 (f := fun r : ℝ => (t, v + r • x))
      (l := fun q => H (s, q)) (t := Icc 0 1 ×ˢ univ) (by simpa using hD s t ht) (hline t x)
      fun r hr => ⟨ht, mem_univ _⟩
  have hDseam : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ => (H (s, r, v)).1) (D s t (1, 0)).1 (Icc 0 1) t :=
    fun s t ht => (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt t
      (HasFDerivWithinAt.comp_hasDerivWithinAt t (f := fun r : ℝ => (r, v))
        (l := fun q => H (s, q)) (hD s t ht)
        ((hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v))
        fun r hr => ⟨hr, mem_univ _⟩)
  -- at the two ends
  have hspace : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → ∀ x, D s t (0, x) = (0, x) :=
    fun s t ht h x => (hui 0 hz).eq_deriv _ (hDline s t ht x) ((hline t x).congr
      (fun r _ => (hm s (t, _) ht).2.2 h) ((hm s (t, _) ht).2.2 h))
  have htime : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → 0 < (D s t (1, 0)).1 := by
    intro s t ht h
    refine lt_of_le_of_ne ?_ fun e => ?_
    · have hne : NeBot (𝓝[Icc (0 : ℝ) 1 \ {t}] t) :=
        accPt_principal_iff_nhdsWithin.1 (hui t ht).accPt
      refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 (hDseam s t ht)) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hb := (hm s (r, v) hr.1).1
      have hb' := (hm s (t, v) ht).2.2 h
      rw [slope_def_field, hb']
      rcases h with rfl | rfl
      · exact div_nonneg (by linarith [hb.1]) (by linarith [hr.1.1])
      · exact div_nonneg_of_nonpos (by linarith [hb.2]) (by linarith [hr.1.2])
    · have e1 := hDi s t ht ((hspace s t ht h (D s t (1, 0)).2).trans (Prod.ext e rfl)).symm
      simpa using congrArg Prod.fst e1
  -- the full turn, up to the velocity of the vertex
  let y : ℝ → Space := fun t => (turn (-α t) (D 0 t (1, 0))).2
  have hDt : ∀ s, ContinuousOn (D s) (Icc 0 1) := fun s =>
    ContinuousOn.comp (f := fun t : ℝ => (s, t)) hDc (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩
  have hy : ContinuousOn y (Icc 0 1) := continuous_snd.comp_continuousOn
    ((continuous_turn.comp hα.neg).continuousOn.clm_apply ((hDt 0).clm_apply continuousOn_const))
  have hturn : ∀ t ∈ Icc (0 : ℝ) 1, D 0 t = turn (α t) ∘L shear (y t) := fun t ht => by
    have e1 : (D 0 t (1, 0)).1 = 1 := (hui t ht).eq_deriv _ (hDseam 0 t ht)
      ((hasDerivWithinAt_id t _).congr (fun r hr => by rw [h0 (r, v) hr, turn_fst]; rfl)
        (by rw [h0 (t, v) ht, turn_fst]; rfl))
    have e2 : ∀ x, D 0 t (0, x) = turn (α t) (0, x) := fun x =>
      (hui 0 hz).eq_deriv _ (hDline 0 t ht x)
        (((turn (α t)).hasFDerivAt.comp_hasDerivWithinAt 0 (hline t x)).congr
          (fun r _ => h0 (t, _) ht) (h0 (t, _) ht))
    have e3 : D 0 t (1, 0) = turn (α t) (1, y t) := by
      have := turn_neg_turn (-α t) (D 0 t (1, 0))
      rw [neg_neg] at this
      rw [← this]
      exact congrArg _ (Prod.ext (by rw [turn_fst, e1]) (by simp [y]))
    refine ContinuousLinearMap.ext fun q => ?_
    have hq : q = q.1 • ((1, 0) : ℝ × Space) + (0, q.2) := Prod.ext (by simp) (by simp)
    rw [hq, map_add, map_smul, e3, e2, ← map_smul, ← map_add, ContinuousLinearMap.comp_apply,
      shear_apply]
    exact congrArg _ (Prod.ext (by simp) (by simp [add_comm]))
  have hsh : ∀ (s : ℝ) (w : Space), Injective (shear (s • w)) := fun s w =>
    LeftInverse.injective (g := shear (-(s • w))) fun q => by
      rw [shear_apply, shear_apply]
      exact Prod.ext rfl (by simp)
  refine false_of_square ⟨fun p => D p.1 p.2 ∘L shear (((p.1 : ℝ) - 1) • y p.2), ?_⟩
    ⟨fun t => α t, by fun_prop⟩ (by simpa using α0) (by simpa using α1)
    (fun p => (hDi _ _ p.2.2).comp (hsh _ _)) (fun t => ?_) fun s t hst b b0 b1 => ?_
  · have h1 : Continuous fun p : I × I => ((p.1 : ℝ) - 1) • y p.2 :=
      (by fun_prop : Continuous fun p : I × I => (p.1 : ℝ) - 1).smul
        (hy.comp_continuous (f := fun p : I × I => (p.2 : ℝ)) (by fun_prop) fun p => p.2.2)
    exact (hDc.comp_continuous (f := fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop)
      fun p => ⟨mem_univ _, p.2.2⟩).clm_comp (continuous_shear.comp h1)
  · refine ContinuousLinearMap.ext fun q => ?_
    change D 0 t (shear ((0 - 1 : ℝ) • y t) q) = turn (α t) q
    rw [hturn t t.2, ContinuousLinearMap.comp_apply, shear_apply, shear_apply]
    exact congrArg _ (Prod.ext rfl (by simp))
  · rcases hst with rfl | hst
    · have e : D 1 t ∘L shear (((1 : ℝ) - 1) • y t) = D 1 t := ContinuousLinearMap.ext fun q => by
        rw [ContinuousLinearMap.comp_apply, shear_apply]
        exact congrArg _ (Prod.ext rfl (by simp))
      change Injective (toId (D 1 t ∘L shear (((1 : ℝ) - 1) • y t)) b)
      rw [e]
      exact injective_toId_of_mapsTo K hv (g := fun q => H (1, q)) (hDt 1) (hD 1) (hDi 1) h1
        ((hm 1 (0, v) hz).2.2 (Or.inl rfl)) (hspace 1 0 hz (Or.inl rfl))
        (htime 1 0 hz (Or.inl rfl)) t.2 b0 b1
    · have hst' : (t : ℝ) = 0 ∨ (t : ℝ) = 1 :=
        hst.imp (congrArg Subtype.val) (congrArg Subtype.val)
      refine injective_toId_of_space (fun x => ?_) ?_ b0 b1
      · change D s t (shear _ (0, x)) = _
        rw [shear_apply, zero_smul, add_zero, hspace s t t.2 hst']
      · change 0 < (D s t (shear _ (1, 0))).1
        have e : shear (((s : ℝ) - 1) • y t) (1, 0) = (1, 0) + (0, ((s : ℝ) - 1) • y t) := by
          rw [shear_apply]
          exact Prod.ext (by simp) (by simp)
        rw [e, map_add, hspace s t t.2 hst']
        simpa using htime s t t.2 hst'

/-- The product of a web that has a vertex with the interval is not isotopic, relative to the two
ends, to the same web making a full turn on the way. -/
theorem false_of_isotopy (K : Web) {v : Space} (hv : v ∈ K.vertices) {α : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) (α0 : α 0 = 0) (α1 : α 1 = 2 * Real.pi)
    {h k : ℝ × (ℝ × Space) → ℝ × Space}
    (hh : ContDiffOn ℝ ∞ h (univ ×ˢ Icc 0 1 ×ˢ univ))
    (hk : ContDiffOn ℝ ∞ k (univ ×ˢ Icc 0 1 ×ˢ univ))
    (hm : ∀ s, MapsTo (fun q => h (s, q)) (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) ∧
      MapsTo (fun q => k (s, q)) (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) ∧
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ univ, k (s, h (s, q)) = q ∧ h (s, k (s, q)) = q ∧
          (q.1 = 0 ∨ q.1 = 1 → h (s, q) = q))
    (h0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ univ, h (0, q) = q)
    (h1 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K.carrier,
      (turn (α (h (1, q)).1) (h (1, q))).2 ∈ K.carrier) : False := by
  refine false_of_family K hv hα.continuous α0 α1 (H := fun p => turn (α (h p).1) (h p))
    (H' := fun p => k (p.1, turn (-α p.2.1) p.2)) ((contDiff_turn hα).comp_contDiffOn hh)
    (hk.comp (contDiffOn_fst.prodMk ((contDiff_turn hα.neg).comp contDiff_snd).contDiffOn)
      fun p hp => ⟨mem_univ _, by
        rw [turn_fst]
        exact hp.2.1, mem_univ _⟩) (fun s q hq => ?_) (fun q hq => ?_)
    fun q hq hq' => h1 q ⟨hq, hq'⟩
  · obtain ⟨ha, -, hb⟩ := hm s
    have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set Space) := ⟨hq, mem_univ _⟩
    refine ⟨(turn_fst _ _).symm ▸ (ha hq').1, ?_, fun he => ?_⟩
    · simp only [turn_fst, turn_neg_turn, (hb q hq').1]
    · rw [(hb q hq').2.2 he]
      rcases he with he | he
      · rw [he, α0, turn_zero]
        rfl
      · rw [he, α1, turn_two_pi]
        rfl
  · rw [h0 q ⟨hq, mem_univ _⟩]

end InstantonWeb.FullTurn
