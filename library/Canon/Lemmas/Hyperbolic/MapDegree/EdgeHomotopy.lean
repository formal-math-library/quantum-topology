/-
Homotopies from the edge lifts to straight tetrahedra.
-/
import Canon.Lemmas.Hyperbolic.MapDegree.IdealParam

/-!
# From the edge lifts to straight tetrahedra

The map of a tetrahedron without its corners to an ideal simplex by edge weights is homotopic in the
ideal simplex to a straight tetrahedron whose vertices are close to those of the ideal simplex. For
almost every point the homotopy meets the translates of the point in a compact set, away from the
triangles, and the straight tetrahedron contains as many translates as the ideal simplex.

## Main results

* `stdSimplex.exists_cubicMap`: the weights as a continuous map of the simplex.
* `FurtherNotions.IdealDegree.ae_exists_straight_homotopy`
-/

noncomputable section

open Set Filter Topology Module Hyperbolic Hyperbolic.SiteCells MeasureTheory
open scoped OnePoint unitInterval

namespace stdSimplex

/-- **Cubic weights**, divided by their sum, form a continuous map of a simplex that keeps its
vertices and its faces. -/
theorem exists_cubicMap {n : ℕ} {a : Fin n → Fin n → ℝ} (ha : ∀ i j, 0 < a i j) :
    ∃ e : C(stdSimplex ℝ (Fin n), stdSimplex ℝ (Fin n)), (∀ k, e (vertex k) = vertex k) ∧
      (∀ x i, x i = 0 → e x i = 0) ∧
      ∀ x : stdSimplex ℝ (Fin n), (∀ k, x ≠ vertex k) → ∃ c : ℝ, 0 < c ∧
        ∀ i, ∑ j, (if i = j then 0 else x i ^ 2 * x j * a i j) = c * e x i := by
  classical
  let w : stdSimplex ℝ (Fin n) → Fin n → ℝ := fun x i =>
    ∑ j, if i = j then 0 else x i ^ 2 * x j * a i j
  have h0 : ∀ (x : stdSimplex ℝ (Fin n)) i, 0 ≤ x i := fun x i => x.2.1 i
  have hterm : ∀ (x : stdSimplex ℝ (Fin n)) i j, 0 ≤ if i = j then 0 else x i ^ 2 * x j * a i j :=
    fun x i j => by
      split_ifs
      exacts [le_rfl, mul_nonneg (mul_nonneg (sq_nonneg _) (h0 x j)) (ha i j).le]
  have hw : ∀ x i, 0 ≤ w x i := fun x i => Finset.sum_nonneg fun j _ => hterm x i j
  have hE : ∀ x : stdSimplex ℝ (Fin n), (∀ k, x ≠ vertex k) → 0 < ∑ i, w x i := fun x hx => by
    obtain ⟨c, d, hcd, hc, hd⟩ := exists_ne_zero_pair hx
    refine Finset.sum_pos' (fun i _ => hw x i) ⟨c, Finset.mem_univ c,
      Finset.sum_pos' (fun j _ => hterm x c j) ⟨d, Finset.mem_univ d, ?_⟩⟩
    rw [if_neg hcd]
    have := (h0 x c).lt_of_ne' hc
    have := (h0 x d).lt_of_ne' hd
    have := ha c d
    positivity
  let e : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n) := fun x =>
    if h : ∀ k, x ≠ vertex k then ⟨fun i => w x i / ∑ i, w x i,
      fun i => div_nonneg (hw x i) (hE x h).le, by rw [← Finset.sum_div, div_self (hE x h).ne']⟩
    else x
  have he : ∀ x, (∀ k, x ≠ vertex k) → ∀ i, e x i = w x i / ∑ i, w x i := fun x hx i => by
    simp only [e, dif_pos hx]
    rfl
  have hev : ∀ k, e (vertex k) = vertex k := fun k => dif_neg fun h => h k rfl
  have hx : ∀ i, Continuous fun x : stdSimplex ℝ (Fin n) => x i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hwc : ∀ i, Continuous fun x => w x i := fun i => continuous_finsetSum _ fun j _ => by
    split_ifs
    exacts [continuous_const, (((hx i).pow 2).mul (hx j)).mul continuous_const]
  have hcorner : ∀ k i, i ≠ k → Tendsto (fun x => e x i) (𝓝 (vertex k)) (𝓝 0) := by
    intro k i hik
    obtain ⟨m, hm, hmk⟩ : ∃ m : ℝ, 0 < m ∧ ∀ j, m ≤ a k j := by
      have : Nonempty (Fin n) := ⟨k⟩
      obtain ⟨j, hj⟩ := Finite.exists_min (a k)
      exact ⟨_, ha k j, hj⟩
    have hlim : Tendsto (fun x : stdSimplex ℝ (Fin n) => (∑ j, a i j) / m * ((1 - x k) / x k ^ 2))
        (𝓝 (vertex k)) (𝓝 0) := by
      have h1 : ContinuousAt (fun x : stdSimplex ℝ (Fin n) =>
          (∑ j, a i j) / m * ((1 - x k) / x k ^ 2)) (vertex k) := continuousAt_const.mul
        ((continuousAt_const.sub (hx k).continuousAt).div ((hx k).continuousAt.pow 2) (by simp))
      simpa [ContinuousAt] using h1
    refine squeeze_zero' (.of_forall fun x => h0 (e x) i) ?_ hlim
    filter_upwards [((isOpen_lt continuous_const (hx k)).mem_nhds (by simp) :
      {x : stdSimplex ℝ (Fin n) | 0 < x k} ∈ 𝓝 (vertex k))] with x hxk
    change 0 < x k at hxk
    by_cases hxv : ∀ k, x ≠ vertex k
    · have hlt : 0 < 1 - x k := by linarith [ne_vertex_iff.1 hxv k]
      have hsum : ∑ j ∈ Finset.univ.erase k, x j = 1 - x k := by
        rw [← sum_eq_one x, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        ring
      have h1 : w x i ≤ (1 - x k) ^ 2 * ∑ j, a i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact mul_nonneg (sq_nonneg _) (ha i j).le
        · refine mul_le_mul_of_nonneg_right ?_ (ha i j).le
          have h2 : x i ≤ 1 - x k := hsum ▸ Finset.single_le_sum (fun j _ => h0 x j)
            (Finset.mem_erase.2 ⟨hik, Finset.mem_univ i⟩)
          calc x i ^ 2 * x j ≤ x i ^ 2 * 1 := mul_le_mul_of_nonneg_left (le_one x j) (sq_nonneg _)
            _ ≤ (1 - x k) ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ (h0 x i) h2 2
      have h2 : x k ^ 2 * (1 - x k) * m ≤ ∑ i, w x i := by
        refine le_trans ?_ (Finset.single_le_sum (fun j _ => hw x j) (Finset.mem_univ k))
        show _ ≤ ∑ j, _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, zero_add, ← hsum,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj).symm]
        exact mul_le_mul_of_nonneg_left (hmk j) (mul_nonneg (sq_nonneg _) (h0 x j))
      rw [he x hxv]
      calc _ ≤ (1 - x k) ^ 2 * (∑ j, a i j) / (x k ^ 2 * (1 - x k) * m) :=
            div_le_div₀ (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => (ha i j).le)) h1
              (by positivity) h2
        _ = _ := by field_simp
    · obtain ⟨l, rfl⟩ := not_forall_not.1 hxv
      have hl : k = l := by
        by_contra h
        simp [h] at hxk
      subst hl
      simp [hev, hik]
  have hc : Continuous e := by
    refine continuous_induced_rng.2 (continuous_pi fun i =>
      continuous_iff_continuousAt.2 fun x => ?_)
    show ContinuousAt (fun x => e x i) x
    by_cases hxv : ∀ k, x ≠ vertex k
    · refine (((hwc i).continuousAt.div (continuous_finsetSum _ fun i _ => hwc i).continuousAt
        (hE x hxv).ne') : ContinuousAt (fun x => w x i / ∑ i, w x i) x).congr ?_
      filter_upwards [isOpen_ne_vertex.mem_nhds hxv] with x' hx' using (he x' hx' i).symm
    · obtain ⟨k, rfl⟩ := not_forall_not.1 hxv
      rw [ContinuousAt, hev]
      rcases eq_or_ne i k with rfl | hik
      · have h1 : Tendsto (fun x => 1 - ∑ j ∈ Finset.univ.erase i, e x j) (𝓝 (vertex i))
            (𝓝 (1 - ∑ j ∈ Finset.univ.erase i, 0)) := tendsto_const_nhds.sub
          (tendsto_finsetSum _ fun j hj => hcorner i j (Finset.ne_of_mem_erase hj))
        simpa using h1
      · simpa [hik] using hcorner k i hik
  refine ⟨⟨e, hc⟩, hev, fun x i hi => ?_, fun x hxv => ⟨_, hE x hxv, fun i => ?_⟩⟩
  · show e x i = 0
    by_cases hxv : ∀ k, x ≠ vertex k
    · rw [he x hxv, show w x i = 0 from Finset.sum_eq_zero fun j _ => by simp [hi], zero_div]
    · obtain ⟨k, rfl⟩ := not_forall_not.1 hxv
      rw [hev, hi]
  · show w x i = _ * e x i
    rw [he x hxv, mul_div_cancel₀ _ (hE x hxv).ne']

end stdSimplex

namespace FurtherNotions.IdealDegree

/-- Four vectors moved towards their sum. -/
theorem det_add_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Basis (Fin 4) ℝ E)
    (n : Fin 4 → E) (η : ℝ) :
    b.det (fun i => (1 - 4 * η) • n i + η • ∑ j, n j) = (1 - 4 * η) ^ 3 * b.det n := by
  have h : b.toMatrix (fun i => (1 - 4 * η) • n i + η • ∑ j, n j) =
      b.toMatrix n * Matrix.of fun j i : Fin 4 => (if j = i then 1 - 4 * η else 0) + η := by
    ext k i
    simp [Basis.toMatrix_apply, Matrix.mul_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [Basis.det_apply, h, Matrix.det_mul, mul_comm, Basis.det_apply]
  congr 1
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Fin.succAbove]
  ring

variable {v : Fin 4 → OnePoint ℂ}

/-- The edge weights as barycentric coordinates. -/
theorem exists_idealParam_eq_edgeLift (hv : Function.Injective v)
    (y : Fin 4 → Fin 4 → UpperHalfSpace) :
    ∃ e : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)),
      (∀ k, e (stdSimplex.vertex k) = stdSimplex.vertex k) ∧ (∀ x i, x i = 0 → e x i = 0) ∧
      ∀ x, (∀ k, x ≠ stdSimplex.vertex k) → (∀ k, e x ≠ stdSimplex.vertex k) ∧
        idealParam v (e x) = edgeLift v y x := by
  obtain ⟨e, hev, he0, he⟩ := stdSimplex.exists_cubicMap (a := fun i j =>
    (polar (infinityVector (v i)) (ofPoint (y (min i j) (max i j))))⁻¹ *
      diagonalSum (infinityVector (v i))) fun i j => mul_pos
        (inv_pos.2 (polar_infinityVector_pos _ (ofPoint_mem_future _)))
        (diagonalSum_infinityVector_pos _)
  refine ⟨e, hev, he0, fun x hx => ?_⟩
  obtain ⟨c, hc, h⟩ := he x hx
  have hX := edgeSum_mem_future hv y hx
  have hs : edgeSum v y x = c • ∑ i, e x i • unitVector (v i) := by
    rw [edgeSum, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← h, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [zero_smul]
    · rw [scaledVector, unitVector, smul_smul, smul_smul, ← mul_assoc (x i ^ 2 * x j),
        mul_inv_cancel_right₀ (diagonalSum_infinityVector_pos _).ne']
  have hX' : ∑ i, e x i • unitVector (v i) ∈ future := by
    rw [← inv_smul_smul₀ hc.ne' (∑ i, e x i • unitVector (v i)), ← hs]
    exact smul_mem_future (inv_pos.2 hc) hX
  refine ⟨fun k hk => unitVector_notMem_future (v k) ?_, ?_⟩
  · rw [← sum_vertex_smul (fun i => unitVector (v i)) k, ← hk]
    exact hX'
  · rw [edgeLift, hs, conePoint_smul hc hX', idealParam]

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- **From the edge lifts to a straight tetrahedron** `ψ` in the ideal simplex, which contains the
same translates of almost every point `p`: the homotopy `h` meets them in a compact set, away from
the triangles. -/
theorem ae_exists_straight_homotopy (hv : Function.Injective v)
    (y : Fin 4 → Fin 4 → UpperHalfSpace) :
    ∀ᵐ p : UpperHalfSpace, ∃ (h : I × stdSimplex ℝ (Fin 4) → UpperHalfSpace)
      (ψ : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)) (w : Fin 4 → Space)
      (P : Finset (stdSimplex ℝ (Fin 4))),
      (ContinuousOn h {q | ∀ i, q.2 ≠ stdSimplex.vertex i} ∧
        (∀ x, (∀ i, x ≠ stdSimplex.vertex i) → h (0, x) = edgeLift v y x) ∧
        (∀ x, h (1, x) = ψ x) ∧
        IsCompact {q | (∀ i, q.2 ≠ stdSimplex.vertex i) ∧ h q ∈ MulAction.orbit S.Γ p} ∧
        ∀ q, (∀ i, q.2 ≠ stdSimplex.vertex i) → h q ∈ MulAction.orbit S.Γ p → ∀ i, q.2 i ≠ 0) ∧
      ((∀ i, w i ∈ future ∧ diagonalSum (w i) = 1) ∧ ∀ x, ψ x = conePoint (∑ i, x i • w i)) ∧
      (∀ x, ψ x ∈ MulAction.orbit S.Γ p ↔ x ∈ P) ∧ (∀ x ∈ P, ∀ i, 0 < x i) ∧
      (P.Nonempty → spaceFrame.det w ≠ 0) ∧
      SignType.sign (spaceFrame.det w) * (P.card : ℤ) = signedCount S (infinityVector ∘ v) p := by
  classical
  obtain ⟨e, hev, he0, he⟩ := exists_idealParam_eq_edgeLift hv y
  filter_upwards [ae_exists_finset_idealParam S hv] with p ⟨Q, hQ, hQp, hQd, hQc⟩
  obtain ⟨η, hη, hη4, hηQ⟩ : ∃ η : ℝ, 0 < η ∧ 4 * η < 1 ∧ ∀ z ∈ Q, ∀ i, η < z i := by
    have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ z ∈ Q, ∀ i, η < z i := (Filter.eventually_all_finset Q).2
      fun z hz => eventually_all.2 fun i => nhdsWithin_le_nhds (gt_mem_nhds (hQ z hz i))
    have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 / 4 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
    obtain ⟨η, ⟨h1, h2⟩, h3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨η, h3, by linarith, h1⟩
  have hx0 : ∀ (x : stdSimplex ℝ (Fin 4)) i, 0 ≤ x i := fun x i => x.2.1 i
  let z : C(I × stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) :=
    { toFun := fun q => ⟨fun i => (1 - q.1.1) * e q.2 i + q.1.1 * ((1 - 4 * η) * q.2 i + η),
        fun i => add_nonneg (mul_nonneg (by linarith [q.1.2.2]) (hx0 _ i)) (mul_nonneg q.1.2.1
          (add_nonneg (mul_nonneg (by linarith) (hx0 _ i)) hη.le)), by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one]
          simp⟩
      continuous_toFun := by
        refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
        have h1 : ∀ i, Continuous fun x : stdSimplex ℝ (Fin 4) => x i := fun i =>
          (continuous_apply i).comp continuous_subtype_val
        have h2 := (h1 i).comp (e.continuous.comp (continuous_snd (X := I)))
        have h3 := (h1 i).comp (continuous_snd (X := I))
        have h4 := continuous_subtype_val.comp (continuous_fst (X := I) (Y := stdSimplex ℝ (Fin 4)))
        exact ((continuous_const.sub h4).mul h2).add (h4.mul ((continuous_const.mul h3).add
          continuous_const)) }
  have hz : ∀ q i, z q i = (1 - q.1.1) * e q.2 i + q.1.1 * ((1 - 4 * η) * q.2 i + η) :=
    fun _ _ => rfl
  have hzv : ∀ q : I × stdSimplex ℝ (Fin 4), (∀ i, q.2 ≠ stdSimplex.vertex i) ∨ q.1 = 1 →
      ∀ k, z q ≠ stdSimplex.vertex k := fun q hq => by
    rcases q.1.2.1.eq_or_lt with h | h
    · have hq' : ∀ i, q.2 ≠ stdSimplex.vertex i := hq.resolve_right fun h1 => by simp [h1] at h
      have e1 : z q = e q.2 := stdSimplex.ext (funext fun i => by simp [hz, ← h])
      exact e1 ▸ (he q.2 hq').1
    · have hpos : ∀ i, z q i ≠ 0 := fun i => by
        have h1 : 0 < q.1.1 * ((1 - 4 * η) * q.2 i + η) := mul_pos h
          (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hx0 _ i)) hη)
        exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [q.1.2.2]) (hx0 _ i)) h1).ne'
      exact stdSimplex.ne_vertex_of_ne_zero zero_ne_one (hpos 0) (hpos 1)
  have hz0 : ∀ q i, q.2 i = 0 → z q ∉ Q := fun q i hi hq => by
    have h1 := hηQ _ hq i
    rw [hz, hi, he0 _ _ hi] at h1
    nlinarith [q.1.2.2]
  have hT := fun q hq => hQp (z q) (hzv q hq)
  let w : Fin 4 → Space := fun i =>
    (1 - 4 * η) • unitVector (v i) + η • ∑ j, unitVector (v j)
  have hw : ∀ x : stdSimplex ℝ (Fin 4), ∑ i, z (1, x) i • unitVector (v i) = ∑ i, x i • w i :=
    fun x => by
      simp only [w, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one,
        one_smul]
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz, smul_smul, ← add_smul]
      congr 1
      simp
      ring
  have hinv : ∀ z' ∈ Q, ∃ x : stdSimplex ℝ (Fin 4), (∀ i, 0 < x i) ∧ z (1, x) = z' := by
    intro z' hz'
    have h1 : ∀ i, 0 < (z' i - η) / (1 - 4 * η) := fun i =>
      div_pos (sub_pos.2 (hηQ z' hz' i)) (by linarith)
    refine ⟨⟨fun i => (z' i - η) / (1 - 4 * η), fun i => (h1 i).le, ?_⟩, h1,
      stdSimplex.ext (funext fun i => ?_)⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, stdSimplex.sum_eq_one]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact div_self (by push_cast; linarith)
    · rw [hz]
      show (1 - 1) * _ + 1 * ((1 - 4 * η) * ((z' i - η) / (1 - 4 * η)) + η) = _
      rw [mul_div_cancel₀ _ (by linarith)]
      ring
  choose! g hg hgz using hinv
  have hzi : ∀ x x', z (1, x) = z (1, x') → x = x' := fun x x' h =>
    stdSimplex.ext (funext fun i => by
      have h1 := congrArg (fun z : stdSimplex ℝ (Fin 4) => z i) h
      simp only [hz] at h1
      simp at h1
      exact h1.resolve_right (by linarith))
  have hc := (continuousOn_idealParam hv).comp z.continuous.continuousOn fun q hq => hzv q hq
  refine ⟨fun q => idealParam v (z q), ⟨fun x => idealParam v (z (1, x)), hc.comp_continuous
    (Continuous.prodMk_right 1) fun x => .inr rfl⟩, w, Q.image g, ⟨hc.mono fun q hq => .inl hq,
    fun x hx => ?_, fun _ => rfl, ?_, fun q hq hq' i hi => hz0 q i hi ((hT q (.inl hq)).1 hq')⟩,
    ⟨fun i => ⟨?_, ?_⟩, fun x => congrArg conePoint (hw x)⟩, fun x => ?_, ?_, ?_, ?_⟩
  · rw [← (he x hx).2]
    exact congrArg _ (stdSimplex.ext (funext fun i => by simp [hz]))
  · convert (Q.finite_toSet.isClosed.preimage z.continuous).isCompact using 1
    ext q
    refine ⟨fun h => (hT q (.inl h.1)).1 h.2, fun h => ?_⟩
    have hq : ∀ i, q.2 ≠ stdSimplex.vertex i := fun i hi => by
      obtain ⟨j, hj⟩ := exists_ne i
      exact hz0 q j (by simp [hi, hj]) h
    exact ⟨hq, (hT q (.inl hq)).2 h⟩
  · rw [← sum_vertex_smul w i, ← hw]
    exact sum_smul_unitVector_mem_future hv (hzv _ (.inr rfl))
  · simp [w, diagonalSum_unitVector]
    ring
  · refine (hT (1, x) (.inr rfl)).trans ⟨fun h => Finset.mem_image.2 ⟨_, h, hzi _ _ (hgz _ h)⟩,
      fun h => ?_⟩
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 h
    rwa [hgz z' hz']
  · intro x hx
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hx
    exact hg z' hz'
  all_goals
    have hdet : ∃ c : ℝ, 0 < c ∧ spaceFrame.det w = c * spaceFrame.det (infinityVector ∘ v) := by
      refine ⟨(1 - 4 * η) ^ 3 * ∏ i, (diagonalSum (infinityVector (v i)))⁻¹, mul_pos
        (pow_pos (by linarith) 3) (Finset.prod_pos fun i _ => inv_pos.2
          (diagonalSum_infinityVector_pos _)), ?_⟩
      rw [mul_assoc, ← smul_eq_mul (a := ∏ i, _), ← AlternatingMap.map_smul_univ]
      exact det_add_sum spaceFrame _ η
    obtain ⟨c, hc, hdet⟩ := hdet
  · intro h
    rw [hdet]
    exact mul_ne_zero hc.ne' (hQd (Finset.image_nonempty.1 h))
  · rw [← hQc, hdet, sign_mul, sign_pos hc, one_mul, Finset.card_image_of_injOn]
    intro z₁ h₁ z₂ h₂ h
    rw [← hgz z₁ h₁, ← hgz z₂ h₂]
    exact congrArg (fun x => z (1, x)) h

end FurtherNotions.IdealDegree

end
