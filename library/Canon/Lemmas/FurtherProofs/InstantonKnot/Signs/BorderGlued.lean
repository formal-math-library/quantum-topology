/-
Borders of maps which split into pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered

/-!
# Borders of glued maps

Let the operators `L i` split into pieces in the limit, and let `S` be an invertible operator on the
pieces with finitely many further unknowns and equations.  A border for the maps that are realised
by the `L i` may tend to `S`: its vectors tend to those of `S`, and its functions tend to those of
`S` along convergent solutions, all up to positive factors.  Then in the end it is read by an
operator which has the sign of the glued operator.

## Main result

* `FurtherProofs.InstantonKnot.WeakSpaces.eventually_exists_reads`
-/

open Set Filter Topology Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {X E F E' F' : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U : Submodule ℝ X} {m n : ℕ}

/-- The diagonal map with positive entries. -/
private def diag {k : ℕ} (a : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] Fin k → ℝ :=
  .pi fun j => a j • .proj j

private theorem diag_apply {k : ℕ} (a y : Fin k → ℝ) : diag a y = fun j => a j * y j := rfl

private theorem det_diag {k : ℕ} (a : Fin k → ℝ) : (diag a).det = ∏ j, a j := by
  have h : (diag a).toLinearMap = Matrix.toLin' (Matrix.diagonal a) := LinearMap.ext fun y => by
    ext j
    simp [diag_apply, Matrix.mulVec_diagonal]
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', Matrix.det_diagonal]

private theorem isInvertible_diag {k : ℕ} {a : Fin k → ℝ} (ha : ∀ j, 0 < a j) :
    (diag a).IsInvertible :=
  ⟨_, (diag a).coe_toContinuousLinearEquivOfDetNeZero (by
    rw [det_diag]
    exact (Finset.prod_pos fun j _ => ha j).ne')⟩

/-- Changes of the further unknowns are operators of finite rank. -/
private theorem comp_sub_mem (T : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ))
    (C C' : (Fin m → ℝ) →L[ℝ] Fin m → ℝ) :
    T ∘L (ContinuousLinearMap.id ℝ E).prodMap C - T ∘L (ContinuousLinearMap.id ℝ E).prodMap C' ∈
      approximable (E × (Fin m → ℝ)) (F × (Fin n → ℝ)) := by
  have h : T ∘L (ContinuousLinearMap.id ℝ E).prodMap C - T ∘L
      (ContinuousLinearMap.id ℝ E).prodMap C' = (T ∘L .inr ℝ E (Fin m → ℝ) ∘L (C - C')) ∘L
        .snd ℝ E (Fin m → ℝ) := ContinuousLinearMap.ext fun x => by
    change T (x.1, C x.2) - T (x.1, C' x.2) = T (0, C x.2 - C' x.2)
    rw [← map_sub, Prod.mk_sub_mk, sub_self]
  rw [h]
  exact mem_approximable_comp (mem_approximable_of_finiteDimensional _ (.inl inferInstance)) _

/-- Positive factors of the further unknowns do not change relative signs. -/
private theorem relSign_comp_diag {T : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hT : T.IsInvertible)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) :
    relSign T (T ∘L (ContinuousLinearMap.id ℝ E).prodMap (diag a)) = 1 := by
  let c : ℝ → Fin m → ℝ := fun t j => 1 - t + t * a j
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 0 < c t j := fun t ht j => by
    rcases ht.2.eq_or_lt with rfl | h
    · simpa [c] using ha j
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg ht.1 (ha j).le)
  let R : ℝ → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ) := fun t =>
    T ∘L (ContinuousLinearMap.id ℝ E).prodMap (diag (c t))
  have hd : Continuous fun t => diag (c t) :=
    continuous_clm_apply.2 fun y => continuous_pi fun j =>
      ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).mul
        continuous_const
  have h0 : R 0 = T := by
    refine ContinuousLinearMap.ext fun x => congrArg T (Prod.ext rfl (funext fun j => ?_))
    change (1 - 0 + 0 * a j) * x.2 j = x.2 j
    ring
  have h1 : R 1 = T ∘L (ContinuousLinearMap.id ℝ E).prodMap (diag a) := by
    refine ContinuousLinearMap.ext fun x => congrArg T (Prod.ext rfl (funext fun j => ?_))
    change (1 - 1 + 1 * a j) * x.2 j = a j * x.2 j
    ring
  have h2 := relSign_eq_one_of_path (T := R)
    (continuous_const.clm_comp (continuous_const.prod_mapL ℝ hd)).continuousOn
    (fun t ht => hT.comp (ContinuousLinearMap.IsInvertible.prodMap ⟨.refl ℝ E, rfl⟩
      (isInvertible_diag (hc t ht)))) fun t _ => comp_sub_mem T _ _
  rwa [h0, h1] at h2

/-- The operator with finitely many further unknowns, the coefficients of the vectors `v`. -/
private def vectors (v : Fin m → F) : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ) :=
  .inl ℝ F (Fin n → ℝ) ∘L (∑ j, (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).smulRight
    (v j)) ∘L .snd ℝ E (Fin m → ℝ)

private theorem vectors_apply (v : Fin m → F) (x : E × (Fin m → ℝ)) :
    vectors (n := n) v x = (∑ j, x.2 j • v j, 0) :=
  Prod.ext (by simp [vectors, Prod.fst_sum]) (by simp [vectors, Prod.snd_sum])

private theorem vectors_zero : vectors (E := E) (F := F) (m := m) (n := n) 0 = 0 :=
  ContinuousLinearMap.ext fun x => by simp [vectors_apply]

private theorem vectors_mem (v : Fin m → F) :
    vectors (E := E) (n := n) v ∈ approximable (E × (Fin m → ℝ)) (F × (Fin n → ℝ)) :=
  mem_approximable_comp (mem_approximable_of_finiteDimensional (.inl ℝ F (Fin n → ℝ) ∘L ∑ j,
    (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (v j)) (.inl inferInstance)) _

private theorem continuous_vectors : Continuous (vectors (E := E) (F := F) (m := m) (n := n)) :=
  continuous_const.clm_comp ((continuous_finsetSum _ fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) F (.proj j)).continuous.comp
      (continuous_apply j)).clm_comp continuous_const)

namespace WeakSpaces

variable {ι : Type*} {l : Filter ι} {P : ι → Pieces E F E' F'} {W : ι → WeakSpaces U E F}
  {D : ι → X → X} {L : ι → E →L[ℝ] F} {S : E' × (Fin m → ℝ) →L[ℝ] F' × (Fin n → ℝ)}
  {ψ : ι → Fin m → X} {Q : ι → X → Fin n → ℝ} {M : ι → Matrix (Fin n) (Fin m) ℝ}
  {a : ι → Fin m → ℝ} {b : ι → Fin n → ℝ}

/-- **Borders of glued maps** are in the end read by operators with the sign of the glued operator,
if they tend to the operator on the pieces up to positive factors. -/
theorem eventually_exists_reads [CompleteSpace E] [CompleteSpace F] [CompleteSpace E']
    (hP : IsExhausting l P) (hL : IsSplitting l P L (corner S)) (hS : S.IsInvertible)
    (hD : ∀ᶠ i in l, (W i).Realises (D i) (L i)) (hQ : ∀ i, IsLinearMap ℝ fun u : U => Q i u)
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i k, 0 < b i k) (hU : ∀ i j, ψ i j ∈ U)
    (hψ : ∀ j, Tendsto (fun i => a i j • (W i).value ⟨ψ i j, hU i j⟩ -
      (P i).glueF (S (0, Pi.single j 1)).1) l (𝓝 0))
    {A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} (hA : 0 < A.det)
    (hlim : ∀ (y : Fin n → ℝ) (u : ι → U) (x : ι → E) (p : ι → Fin m → ℝ),
      (∀ᶠ i in l, (W i).incl (x i) = (W i).value (u i) ∧
        D i (u i) + ∑ j, (a i j * p i j) • ψ i j = 0) →
      Tendsto (fun i => x i - (P i).glue (S.inverse (0, y)).1) l (𝓝 0) →
      Tendsto p l (𝓝 (S.inverse (0, y)).2) →
      Tendsto (fun i k => b i k * (Q i (u i) + (M i).mulVec fun j => a i j * p i j) k) l
        (𝓝 (A y))) :
    ∀ᶠ i in l, ∃ R : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ),
      (W i).Reads (L i) (ψ i) (Q i) (M i) R ∧ relSign ((P i).glued (L i) S) R = 1 := by
  -- the glued operators, with a bound of their inverses
  obtain ⟨c, hc1, hSc, hc⟩ :=
    (hP.extend (U := Fin m → ℝ) (W := Fin n → ℝ)).exists_one_le ‖S.inverse‖
  have hcompact : HasCompactBorder S :=
    ⟨mem_approximable_of_finiteDimensional _ (.inl inferInstance),
      mem_approximable_of_finiteDimensional _ (.inr inferInstance)⟩
  have hsplit := hP.isSplitting_glued hL hcompact
  have hG : ∀ᶠ i in l, ((P i).glued (L i) S).IsInvertible ∧
      ∀ w, ‖((P i).glued (L i) S).inverse w‖ ≤ 2 * c ^ 3 * ‖w‖ := by
    filter_upwards [hc, hsplit (1 / (2 * c ^ 2)) (by positivity)] with i hi h
    obtain ⟨e, he, h1⟩ := h.exists_equiv hi hS hc1
      (fun w => ContinuousLinearMap.le_of_opNorm_le _ hSc w) (by positivity)
      (mul_one_div_cancel (by positivity)).le
    refine ⟨⟨e, he⟩, ?_⟩
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact h1
  -- the vectors of the border instead of the glued ones
  let v : ι → Fin m → F := fun i j => a i j • (W i).value ⟨ψ i j, hU i j⟩ -
    (P i).glueF (S (0, Pi.single j 1)).1
  let T : ι → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ) := fun i => (P i).glued (L i) S + vectors (v i)
  have hK : Tendsto (fun i => vectors (E := E) (n := n) (v i)) l (𝓝 0) := by
    have h2 := ((continuous_vectors (E := E) (n := n)).tendsto 0).comp (tendsto_pi_nhds.2 hψ)
    rwa [vectors_zero] at h2
  have hT : ∀ i x, T i x = (L i x.1 + ∑ j, (a i j * x.2 j) • (W i).value ⟨ψ i j, hU i j⟩,
      (S ((P i).cut x.1, x.2)).2) := fun i x => by
    have h1 : (P i).glueF (S (0, x.2)).1 = ∑ j, x.2 j • (P i).glueF (S (0, Pi.single j 1)).1 := by
      have h2 := ((P i).glueF ∘L .fst ℝ F' (Fin n → ℝ) ∘L S ∘L .inr ℝ E' (Fin m → ℝ)).toLinearMap
        |>.pi_apply_eq_sum_univ x.2
      simpa [← Pi.single_apply, Pi.single_comm] using h2
    change (P i).glued (L i) S x + vectors (v i) x = _
    rw [Pieces.glued_apply, vectors_apply, h1, Prod.mk_add_mk, add_zero, add_assoc,
      ← Finset.sum_add_distrib]
    refine Prod.ext (congrArg (L i x.1 + ·) (Finset.sum_congr rfl fun j _ => ?_)) rfl
    rw [← smul_add, add_sub_cancel, smul_smul, mul_comm]
  -- they are invertible, with a bound of the inverses
  have hTi : ∀ᶠ i in l, (T i).IsInvertible ∧ relSign ((P i).glued (L i) S) (T i) = 1 ∧
      ∀ x, ‖x‖ ≤ 4 * c ^ 3 * ‖T i x‖ := by
    filter_upwards [hG, (tendsto_order.1 (tendsto_norm_zero.comp hK)).2 (1 / (4 * c ^ 3))
      (by positivity)] with i hi hKi
    have hKi' : ‖vectors (E := E) (n := n) (v i)‖ < 1 / (4 * c ^ 3) := hKi
    have h1 : T i - (P i).glued (L i) S = vectors (v i) := add_sub_cancel_left _ _
    have h2 : ∀ x, 1 / (2 * c ^ 3) * ‖x‖ ≤ ‖(P i).glued (L i) S x‖ := fun x => by
      have h3 := hi.2 ((P i).glued (L i) S x)
      rw [hi.1.inverse_apply_self] at h3
      rw [one_div_mul_eq_div, div_le_iff₀' (by positivity)]
      exact h3
    have h3 : ‖T i - (P i).glued (L i) S‖ < 1 / (2 * c ^ 3) := by
      rw [h1]
      refine hKi'.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      nlinarith [show 0 < c ^ 3 by positivity]
    refine ⟨isInvertible_of_norm_sub_lt hi.1 h2 h3, relSign_eq_one_of_norm_lt hi.1 ?_ h2 h3,
      fun x => ?_⟩
    · rw [h1]
      exact vectors_mem _
    · have h4 := h2 x
      have h5 : (P i).glued (L i) S x = T i x - vectors (v i) x := (add_sub_cancel_right _ _).symm
      have h6 := norm_sub_le (T i x) (vectors (v i) x)
      have h7 := ContinuousLinearMap.le_of_opNorm_le _ hKi'.le x
      rw [← h5] at h6
      have h8 : 1 / (2 * c ^ 3) = 2 * (1 / (4 * c ^ 3)) := by ring
      rw [h8] at h4
      have h9 : 1 / (4 * c ^ 3) * ‖x‖ ≤ ‖T i x‖ := by linarith
      rwa [one_div_mul_eq_div, div_le_iff₀' (by positivity)] at h9
  -- solutions converge
  have hsol : ∀ (y : Fin n → ℝ) (x : ι → E × (Fin m → ℝ)), (∀ᶠ i in l, T i (x i) = (0, y)) →
      Tendsto (fun i => x i - ((P i).glue (S.inverse (0, y)).1, (S.inverse (0, y)).2)) l (𝓝 0) := by
    intro y x hx
    set z := S.inverse (0, y) with hz
    have hSz : S z = (0, y) := hS.self_apply_inverse _
    have h1 : Tendsto (fun i => (P i).glued (L i) S ((P i).glue z.1, z.2) - (0, y)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun δ hδ => ?_
      filter_upwards [hsplit (δ / (‖z‖ + 1)) (by positivity)] with i hi
      have h2 : ‖(P i).glued (L i) S ((P i).glue z.1, z.2) - ((P i).glueF (S z).1, (S z).2)‖ ≤
        δ / (‖z‖ + 1) * ‖z‖ := hi.comm_glue z
      rw [hSz, map_zero] at h2
      rw [dist_zero_right]
      refine h2.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h2 : Tendsto (fun i => vectors (E := E) (n := n) (v i) ((P i).glue z.1, z.2)) l (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun i => ‖vectors (E := E) (n := n) (v i)‖ * (c * ‖z‖)) ?_ ?_
      · filter_upwards [hc] with i hi
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hi.norm_glue z) (norm_nonneg _))
      · simpa using (tendsto_norm_zero.comp hK).mul_const (c * ‖z‖)
    refine squeeze_zero_norm' (a := fun i => 4 * c ^ 3 * ‖T i ((P i).glue z.1, z.2) - (0, y)‖) ?_ ?_
    · filter_upwards [hx, hTi] with i hi h3
      have h4 := h3.2.2 (x i - ((P i).glue z.1, z.2))
      rw [map_sub, hi] at h4
      exact h4.trans_eq (by rw [norm_sub_rev])
    · have h3 := h1.add h2
      rw [add_zero] at h3
      have h4 := (tendsto_norm_zero.comp h3).const_mul (4 * c ^ 3)
      rw [mul_zero] at h4
      exact h4.congr fun i => congrArg (fun w => 4 * c ^ 3 * ‖w‖) (sub_add_eq_add_sub _ _ _)
  -- the operators that read the borders
  have ha' : ∀ i j, 0 < (a i j)⁻¹ := fun i j => inv_pos.2 (ha i j)
  let R : ι → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ) := fun i =>
    T i ∘L (ContinuousLinearMap.id ℝ E).prodMap (diag fun j => (a i j)⁻¹)
  have hR : ∀ i x, R i x = T i (x.1, fun j => (a i j)⁻¹ * x.2 j) := fun i x => rfl
  have hRV : ∀ i, (W i).HasVectors (L i) (ψ i) (R i) := fun i => ⟨hU i, fun x p => by
    rw [hR, hT]
    refine congrArg (L i x + ·) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only
    rw [mul_inv_cancel_left₀ (ha i j).ne']⟩
  have hRi : ∀ᶠ i in l, (R i).IsInvertible ∧ relSign ((P i).glued (L i) S) (R i) = 1 := by
    filter_upwards [hTi, hG] with i hi hGi
    have h1 : (R i).IsInvertible := hi.1.comp
      (ContinuousLinearMap.IsInvertible.prodMap ⟨.refl ℝ E, rfl⟩ (isInvertible_diag (ha' i)))
    refine ⟨h1, ?_⟩
    have h2 : T i - (P i).glued (L i) S = vectors (v i) := add_sub_cancel_left _ _
    rw [← relSign_mul_relSign hGi.1 hi.1 h1 (h2 ▸ vectors_mem _) (comp_sub_mem _ _ (.id ℝ _)),
      hi.2.1, relSign_comp_diag hi.1 (ha' i), mul_one]
  -- the functions of the borders on solutions
  have hlast : ∀ᶠ i in l, ∃ B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ,
      ∀ (z : E × (Fin m → ℝ)) (u : U) (y : Fin n → ℝ), (W i).incl z.1 = (W i).value u →
        R i z = (0, y) → Q i u + (M i).mulVec z.2 = B y := by
    filter_upwards [hD, hRi] with i hi h1
    exact (hRV i).exists_lastMap hi h1.1 (hQ i) (M i)
  obtain ⟨B, hB⟩ := Filter.skolem.1 hlast
  have hBA : ∀ y, Tendsto (fun i k => b i k * B i y k) l (𝓝 (A y)) := fun y => by
    have h1 : ∀ᶠ i in l, ∃ u : U, (W i).incl ((R i).inverse (0, y)).1 = (W i).value u ∧
        D i u + ∑ j, ((R i).inverse (0, y)).2 j • ψ i j = 0 := by
      filter_upwards [hD, hRi] with i hi h2
      exact (hRV i).exists_good hi (f := 0) ((congrArg Prod.fst
        (h2.1.self_apply_inverse (0, y))).trans (map_zero _).symm)
    obtain ⟨u, hu⟩ := Filter.skolem.1 h1
    have hp : ∀ i j, a i j * ((a i j)⁻¹ * ((R i).inverse (0, y)).2 j) =
        ((R i).inverse (0, y)).2 j := fun i j => mul_inv_cancel_left₀ (ha i j).ne' _
    have h2 := hsol y (fun i => (((R i).inverse (0, y)).1, fun j =>
      (a i j)⁻¹ * ((R i).inverse (0, y)).2 j)) (hRi.mono fun i hi => hi.1.self_apply_inverse (0, y))
    refine (hlim y u _ _ (hu.mono fun i hi => ⟨hi.1, ?_⟩) (continuous_fst.tendsto _ |>.comp h2)
      (tendsto_sub_nhds_zero_iff.1 (continuous_snd.tendsto _ |>.comp h2))).congr' ?_
    · simpa only [hp] using hi.2
    · filter_upwards [hu, hB, hRi] with i h3 h4 h5
      funext k
      simp only [hp]
      rw [h4 _ (u i) y h3.1 (h5.1.self_apply_inverse _)]
  have hdet : ∀ᶠ i in l, 0 < (B i).det := by
    let N : ι → Matrix (Fin n) (Fin n) ℝ := fun i =>
      Matrix.diagonal (b i) * LinearMap.toMatrix' (B i).toLinearMap
    have h1 : Tendsto N l (𝓝 (LinearMap.toMatrix' A.toLinearMap)) := by
      refine tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun k' => ?_
      simpa [N, LinearMap.toMatrix'_apply] using tendsto_pi_nhds.1 (hBA (Pi.single k' 1)) k
    have h2 := ((Continuous.matrix_det continuous_id).tendsto _).comp h1
    have h3 : A.det = (LinearMap.toMatrix' A.toLinearMap).det := (LinearMap.det_toMatrix' _).symm
    filter_upwards [(tendsto_order.1 h2).1 0 (h3 ▸ hA)] with i hi
    have h4 : 0 < (∏ k, b i k) * (B i).det := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← Matrix.det_diagonal,
        ← Matrix.det_mul]
      exact hi
    exact pos_of_mul_pos_right h4 (Finset.prod_pos fun k _ => hb i k).le
  filter_upwards [hRi, hB, hdet] with i h1 h2 h3
  exact ⟨R i, ⟨hRV i, h1.1, B i, h3, h2⟩, h1.2⟩

end WeakSpaces

end FurtherProofs.InstantonKnot
