/-
Signs of borders which are given on pieces that move apart.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.InverseFunction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedApart
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadTransport

/-!
# Borders on pieces which move apart

Operators on a manifold with a long neck are glued from operators on two pieces.  A border on the
first piece and one on the second one, both moved to their places in the manifold, give a border of
the glued operators.  The functions of the borders may be evaluations at points.  In the end the
sign of the whole border is the product of the signs of the operators which read its two parts.

## Main definition

* `FloerAnalysis.Orientation.Realisation.IsPlacedBy`: borders on the first pieces.

## Main results

* `FloerAnalysis.Orientation.Realisation.IsPlacedBy.eventually_hasReadSign_glued`,
  `FloerAnalysis.Orientation.Realisation.IsPlacedBy.eventually_hasReadSign_append`: two borders.
-/

open Set Filter Topology SingularInstanton
open FloerAnalysis.Orientation (bordered bordered_apply)
open FloerAnalysis.Orientation.Realisation (tendsto_zero_of_forall_le)
open FurtherProofs.InstantonKnot FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι : Type*} {l : Filter ι} {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : ι → Pieces E F E' F'}

section Splitting

variable {T : ι → E →L[ℝ] F} {S : E' →L[ℝ] F'}

/-- Operators which split carry glued elements to glued ones. -/
private theorem IsSplitting.tendsto_glue (h : IsSplitting l P T S) (v : E') :
    Tendsto (fun i => T i ((P i).glue v) - (P i).glueF (S v)) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_zero_of_forall_le (b := fun _ => ‖v‖)
    (.of_forall fun _ => le_rfl) tendsto_const_nhds fun δ hδ => ⟨0, by
      filter_upwards [h δ hδ] with i hi
      simpa using hi.comm_glue v⟩)

/-- Glued elements are cut into themselves in the end. -/
theorem IsExhausting.tendsto_cut_glue (hP : IsExhausting l P) (hT : IsSplitting l P T S)
    (hS : S.IsInvertible) (v : E') : Tendsto (fun i => (P i).cut ((P i).glue v)) l (𝓝 v) := by
  obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 0
  have h1 : Tendsto (fun i => S ((P i).cut ((P i).glue v)) - (P i).cutF (T i ((P i).glue v))) l
      (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_zero_of_forall_le
      (b := fun i => ‖(P i).glue v‖) (hc.mono fun i hi => hi.norm_glue v) tendsto_const_nhds
      fun δ hδ => ⟨0, by
        filter_upwards [hT δ hδ] with i hi
        simpa using hi.comm_cut ((P i).glue v)⟩)
  have h2 : Tendsto (fun i => (P i).cutF (T i ((P i).glue v) - (P i).glueF (S v))) l (𝓝 0) :=
    squeeze_zero_norm' (hc.mono fun i hi => hi.norm_cutF _)
      (by simpa using (hT.tendsto_glue v).norm.const_mul c)
  have h3 := (h1.add h2).add (hP.tendsto_glueF (S v))
  rw [add_zero, zero_add] at h3
  have h4 := (S.inverse.continuous.tendsto _).comp h3
  rw [hS.inverse_apply_self] at h4
  refine h4.congr fun i => ?_
  simp [hS.inverse_apply_self]

variable [CompleteSpace E] [CompleteSpace F]

/-- Solutions of equations which split tend to the glued solutions. -/
theorem IsExhausting.tendsto_inverse (hP : IsExhausting l P) (hT : IsSplitting l P T S)
    (hS : S.IsInvertible) (w : F') :
    Tendsto (fun i => (T i).inverse ((P i).glueF w) - (P i).glue (S.inverse w)) l (𝓝 0) := by
  obtain ⟨c, hc1, hSc, hc⟩ := hP.exists_one_le ‖S.inverse‖
  have h1 := (hT.tendsto_glue (S.inverse w)).norm.const_mul (2 * c ^ 3)
  rw [norm_zero, mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hc, hT (1 / (2 * c ^ 2)) (by positivity)] with i hi h
  obtain ⟨e, he, hb⟩ := h.exists_equiv hi hS hc1
    (fun w => ContinuousLinearMap.le_of_opNorm_le _ hSc w) (by positivity)
    (mul_one_div_cancel (by positivity)).le
  have h2 := hb (T i ((P i).glue (S.inverse w)) - (P i).glueF (S (S.inverse w)))
  rw [map_sub, ← he, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, norm_sub_rev] at h2
  rw [← he, ContinuousLinearMap.inverse_equiv]
  rwa [hS.self_apply_inverse] at h2 ⊢

end Splitting

end FurtherProofs.InstantonKnot

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E W₁ E₁ W₂ E₂ ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {m n : ℕ}

section Limits

variable {R : Realisation U0 T0 Q0 W E} {l : Filter ι}

/-- Linear maps have a positive determinant in the end if, up to positive factors of the components,
they tend to a map with a positive determinant. -/
private theorem eventually_det_pos {A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} (hA : 0 < A.det)
    {B : ι → (Fin n → ℝ) →L[ℝ] Fin n → ℝ} {b : ι → Fin n → ℝ} (hb : ∀ i k, 0 < b i k)
    (h : ∀ y, Tendsto (fun i => b i * B i y) l (𝓝 (A y))) : ∀ᶠ i in l, 0 < (B i).det := by
  have h1 : Tendsto (fun i => Matrix.diagonal (b i) * LinearMap.toMatrix' (B i).toLinearMap) l
      (𝓝 (LinearMap.toMatrix' A.toLinearMap)) := by
    refine tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun k' => ?_
    simpa [LinearMap.toMatrix'_apply] using tendsto_pi_nhds.1 (h (Pi.single k' 1)) k
  have h2 := ((Continuous.matrix_det continuous_id).tendsto _).comp h1
  rw [id, LinearMap.det_toMatrix'] at h2
  filter_upwards [h2.eventually_const_lt hA] with i hi
  have h3 : 0 < (∏ k, b i k) * (B i).det := by
    rwa [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← Matrix.det_diagonal,
      ← Matrix.det_mul]
  exact pos_of_mul_pos_right h3 (Finset.prod_pos fun k _ => hb i k).le

/-- Positive factors of the vectors of a border. -/
private theorem HasVectors.exists_reads {L : W →L[ℝ] E} {D : U → T} {a : Fin m → ℝ}
    {ψ : Fin m → T} {Q : U → Fin n → ℝ} {S : W × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ)}
    (h : R.HasVectors L (fun j => a j • ψ j) S) (hD : R.Realises D L) (hS : S.IsInvertible)
    (ha : ∀ j, 0 < a j) (hψ : ∀ j, ψ j ∈ T0) (hQ : IsLinearMap ℝ fun u : U0 => Q u)
    (M : Matrix (Fin n) (Fin m) ℝ) : ∃ B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ,
      (∀ (u : U0) (p : Fin m → ℝ) (y : Fin n → ℝ), S (R.emb u, p) = (0, y) →
        Q u + M.mulVec (a * p) = B y) ∧
      (0 < B.det → ∃ S' : W × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ),
        R.Reads L ⟨m, n, ψ, Q, M⟩ S' ∧ sign S S' = 1) := by
  obtain ⟨S', hS', hs, h1⟩ := exists_scaled hS (a := a⁻¹) (fun j => inv_pos.2 (ha j)) (b := 1)
    fun _ => one_pos
  have h2 : R.HasVectors L ψ S' := ⟨hψ, fun x p => by
    rw [h1, h.fst_eq]
    refine congrArg (L x + ·) (Finset.sum_congr rfl fun j _ => ?_)
    have h3 : R.tgt ⟨a j • ψ j, h.mem j⟩ = a j • R.tgt ⟨ψ j, hψ j⟩ :=
      map_smul R.tgt (a j) ⟨ψ j, hψ j⟩
    rw [h3, smul_smul, Pi.mul_apply, Pi.inv_apply, mul_comm, mul_inv_cancel_left₀ (ha j).ne']⟩
  obtain ⟨B, hB⟩ := h2.exists_lastMap hD hS' hQ M
  refine ⟨B, fun u p y hu => hB u _ y ?_, fun hB' => ⟨S', ⟨h2, hS', B, hB', hB⟩, hs⟩⟩
  have h3 : a⁻¹ * (a * p) = p := funext fun j => inv_mul_cancel_left₀ (ha j).ne' _
  rw [h1, h3, one_mul]
  exact hu

variable [CompleteSpace W] [CompleteSpace E] {W' E' : Type*} [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [CompleteSpace W'] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Borders of glued maps** which tend to an operator `S` on the pieces, up to positive factors,
have the sign of the operator that is glued from `S` in the end. -/
theorem eventually_hasReadSign {P : ι → Pieces W E W' E'} (hP : IsExhausting l P)
    {L : ι → W →L[ℝ] E} {S : W' × (Fin m → ℝ) →L[ℝ] E' × (Fin n → ℝ)}
    (hL : IsSplitting l P L (corner S)) (hS : S.IsInvertible) {D : ι → U → T}
    (hD : ∀ᶠ i in l, R.Realises (D i) (L i)) {𝒟 : Set (W →L[ℝ] E)} {σ : BorderFunction W E}
    (hσ : Orients 𝒟 σ) (hL' : ∀ᶠ i in l, L i ∈ 𝒟) {a : ι → Fin m → ℝ} (ha : ∀ i j, 0 < a i j)
    {b : ι → Fin n → ℝ} (hb : ∀ i k, 0 < b i k) {ψ : ι → Fin m → T} (hψ : ∀ i j, ψ i j ∈ T0)
    (hlimψ : ∀ j, Tendsto (fun i => a i j • R.tgt ⟨ψ i j, hψ i j⟩ -
      (P i).glueF (S (0, Pi.single j 1)).1) l (𝓝 0))
    {Q : ι → U → Fin n → ℝ} (hQ : ∀ i, IsLinearMap ℝ fun u : U0 => Q i u)
    {M : Matrix (Fin n) (Fin m) ℝ} {A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} (hA : 0 < A.det)
    (hlimQ : ∀ (y : Fin n → ℝ) (u : ι → U0) (p : ι → Fin m → ℝ),
      (∀ᶠ i in l, D i (u i) + ∑ j, p i j • a i j • ψ i j = 0) →
      Tendsto (fun i => R.emb (u i) - (P i).glue (S.inverse (0, y)).1) l (𝓝 0) →
      Tendsto p l (𝓝 (S.inverse (0, y)).2) →
      Tendsto (fun i => b i * (Q i (u i) + M.mulVec (a i * p i))) l (𝓝 (A y))) :
    ∀ᶠ i in l, R.HasReadSign (L i) σ ⟨m, n, ψ i, Q i, M⟩ (σ ((P i).glued (L i) S)) := by
  obtain ⟨T, hT, hTs, hTi⟩ := hP.exists_vectors hL hS hlimψ
  have hTy (y : Fin n → ℝ) : Tendsto (fun i => (T i).inverse (0, y) -
      ((P i).glue (S.inverse (0, y)).1, (S.inverse (0, y)).2)) l (𝓝 0) :=
    (hP.extend.tendsto_inverse hTs hS (0, y)).congr fun i =>
      congrArg (fun w => (T i).inverse (w, y) - _) (map_zero (P i).glueF)
  have hTV : ∀ i, R.HasVectors (L i) (fun j => a i j • ψ i j) (T i) := fun i =>
    ⟨fun j => T0.smul_mem _ (hψ i j), fun x p => (congrArg Prod.fst (hT i x p)).trans
      (congrArg (L i x + ·) (Finset.sum_congr rfl fun j _ =>
        congrArg (p j • ·) (map_smul R.tgt _ ⟨ψ i j, hψ i j⟩).symm))⟩
  have hlast := (hD.and hTi).mono fun i hi =>
    (hTV i).exists_reads hi.1 hi.2.1 (ha i) (hψ i) (hQ i) M
  obtain ⟨B, hB⟩ := Filter.skolem.1 hlast
  have hBA : ∀ y, Tendsto (fun i => b i * B i y) l (𝓝 (A y)) := fun y => by
    have h1 : ∀ᶠ i in l, ∃ u : U0, R.emb u = ((T i).inverse (0, y)).1 ∧
        D i u + ∑ j, ((T i).inverse (0, y)).2 j • a i j • ψ i j = 0 :=
      (hD.and hTi).mono fun i hi => (hTV i).exists_good hi.1 (f := 0)
        ((congrArg Prod.fst (hi.2.1.self_apply_inverse (0, y))).trans (map_zero _).symm)
    obtain ⟨u, hu⟩ := Filter.skolem.1 h1
    refine (hlimQ y u (fun i => ((T i).inverse (0, y)).2) (hu.mono fun i hi => hi.2)
      (((continuous_fst.tendsto _).comp (hTy y)).congr' (hu.mono fun i hi =>
        congrArg (· - _) hi.1.symm)) (tendsto_sub_nhds_zero_iff.1
          ((continuous_snd.tendsto _).comp (hTy y)))).congr' ?_
    filter_upwards [hu, hB, hTi] with i h2 h3 h4
    rw [h3.1 (u i) _ y (by rw [h2.1, h4.1.self_apply_inverse])]
  filter_upwards [hTi, hB, eventually_det_pos hA hb hBA, hL'] with i h1 h2 h3 h4
  obtain ⟨S', h5, h6⟩ := h2.2 h3
  have h7 : corner (T i) ∈ 𝒟 := (hTV i).corner_eq.symm ▸ h4
  have h8 : corner ((P i).glued (L i) S) ∈ 𝒟 := by rwa [Pieces.corner_glued]
  refine ⟨S', h5, ?_⟩
  rw [hσ.eq_mul_sign h7 (h5.corner_eq.symm ▸ h4) h1.1 h5.isInvertible, h6, mul_one,
    hσ.eq_mul_sign h8 h7 h1.2.1 h1.1, h1.2.2, mul_one]

end Limits

/-- **Borders on the first pieces.**  Up to the positive factors `r i`, the vectors `ψ i` tend to
those of the operator `S` on the first piece, the functions `Q i` are controlled by the first piece,
and on sections near the solutions of `S` they tend with the matrix `M` to the last components of
`S`, up to a map of positive determinant.  The sizes `N` and `N'` stay bounded. -/
structure IsPlacedBy (R : Realisation U0 T0 Q0 W E) (N : Seminorm ℝ U0) (N' : Seminorm ℝ T0)
    (l : Filter ι) (P : ι → Pieces W E (W₁ × W₂) (E₁ × E₂))
    (S : W₁ × (Fin m → ℝ) →L[ℝ] E₁ × (Fin n → ℝ)) (r : ι → ℝ) (ψ : ι → Fin m → T)
    (Q : ι → U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) : Prop where
  pos (i : ι) : 0 < r i
  mem (i : ι) (j : Fin m) : ψ i j ∈ T0
  tendsto_vector (j : Fin m) : Tendsto (fun i => r i • R.tgt ⟨ψ i j, mem i j⟩ -
    (P i).glueF ((S (0, Pi.single j 1)).1, 0)) l (𝓝 0)
  exists_vector_le (j : Fin m) : ∃ C, ∀ᶠ i in l, r i * N' ⟨ψ i j, mem i j⟩ ≤ C
  isLinearMap (i : ι) : IsLinearMap ℝ fun u : U0 => Q i u
  exists_form_le (k : Fin n) {δ : ℝ} : 0 < δ → ∃ C, ∀ᶠ i in l, ∀ u : U0,
    |Q i u k| ≤ r i * (δ * N u + C * ‖((P i).cut (R.emb u)).1‖)
  exists_lastMap : ∃ A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ, 0 < A.det ∧ ∀ y, ∃ u : ι → U0,
    (∃ C, ∀ᶠ i in l, N (u i) ≤ C) ∧
      Tendsto (fun i => R.emb (u i) - (P i).glue ((S.inverse (0, y)).1, 0)) l (𝓝 0) ∧
      Tendsto (fun i => (r i)⁻¹ • Q i (u i) + M.mulVec (S.inverse (0, y)).2) l (𝓝 (A y))

section Placed

variable {R : Realisation U0 T0 Q0 W E} {N : Seminorm ℝ U0} {N' : Seminorm ℝ T0} {l : Filter ι}
  {P : ι → Pieces W E (W₁ × W₂) (E₁ × E₂)}

/-- Along solutions the size `N` stays bounded. -/
private theorem HasGain.exists_le {D : ι → U → T} (hN : R.HasGain N N' l D) {ψ : ι → Fin m → T}
    (hψ : ∀ i j, ψ i j ∈ T0) {a : ι → Fin m → ℝ} (ha : ∀ i j, 0 < a i j)
    (hb : ∀ j, ∃ C, ∀ᶠ i in l, a i j * N' ⟨ψ i j, hψ i j⟩ ≤ C) {u : ι → U0} {p : ι → Fin m → ℝ}
    {p₀ : Fin m → ℝ} (hp : Tendsto p l (𝓝 p₀)) {c : ℝ} (hc : ∀ᶠ i in l, ‖R.emb (u i)‖ ≤ c)
    (hu : ∀ᶠ i in l, D i (u i) + ∑ j, p i j • a i j • ψ i j = 0) :
    ∃ C, ∀ᶠ i in l, N (u i) ≤ C := by
  obtain ⟨C, hC⟩ := hN
  choose B hB using hb
  refine ⟨|C| * (c + ∑ j, (‖p₀‖ + 1) * B j), ?_⟩
  filter_upwards [hC, eventually_all.2 hB, hp.norm.eventually_le_const (lt_add_one ‖p₀‖), hc, hu]
    with i h1 h2 h3 h4 h5
  have h6 : D i (u i) = (-∑ j, p i j • a i j • ⟨ψ i j, hψ i j⟩ : T0) := by
    rw [eq_neg_of_add_eq_zero_left h5]
    simp
  have h7 : N' (-∑ j, p i j • a i j • ⟨ψ i j, hψ i j⟩) ≤ ∑ j, (‖p₀‖ + 1) * B j := by
    rw [map_neg_eq_map]
    refine (Finset.le_sum_of_subadditive N' (map_zero N').le (map_add_le_add N') _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (ha i j).le]
    exact mul_le_mul ((norm_le_pi_norm (p i) j).trans h3) (h2 j)
      (mul_nonneg (ha i j).le (apply_nonneg N' _)) (by positivity)
  refine (h1 (u i) _ h6).trans (mul_le_mul (le_abs_self C) (add_le_add h4 h7)
    (add_nonneg (norm_nonneg _) (apply_nonneg N' _)) (abs_nonneg C))

variable {S : W₁ × (Fin m → ℝ) →L[ℝ] E₁ × (Fin n → ℝ)} {r : ι → ℝ} {ψ : ι → Fin m → T}
  {Q : ι → U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}

/-- The functions of a border on the first pieces, on sections near the glued solutions. -/
private theorem IsPlacedBy.exists_tendsto (h : R.IsPlacedBy N N' l P S r ψ Q M)
    (hP : IsExhausting l P) (hcut : ∀ v, Tendsto (fun i => (P i).cut ((P i).glue v)) l (𝓝 v)) :
    ∃ A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ, 0 < A.det ∧ ∀ (y : Fin n → ℝ) (x : W₂) (u : ι → U0)
      (p : ι → Fin m → ℝ), (∃ C, ∀ᶠ i in l, N (u i) ≤ C) →
        Tendsto (fun i => R.emb (u i) - (P i).glue ((S.inverse (0, y)).1, x)) l (𝓝 0) →
        Tendsto p l (𝓝 (S.inverse (0, y)).2) →
        Tendsto (fun i => (r i)⁻¹ • Q i (u i) + M.mulVec (p i)) l (𝓝 (A y)) := by
  obtain ⟨A, hA, hA'⟩ := h.exists_lastMap
  refine ⟨A, hA, fun y x u p ⟨C, hC⟩ hu hp => ?_⟩
  obtain ⟨v, ⟨C', hC'⟩, hv, hv'⟩ := hA' y
  set z := S.inverse (0, y)
  have h1 : Tendsto (fun i => ((P i).cut (R.emb (u i - v i))).1) l (𝓝 0) := by
    obtain ⟨c, -, -, hc⟩ := hP.exists_one_le 0
    have h2 : Tendsto (fun i => (P i).cut (R.emb (u i) - (P i).glue (z.1, x) -
        (R.emb (v i) - (P i).glue (z.1, 0)))) l (𝓝 0) :=
      squeeze_zero_norm' (hc.mono fun i hi => hi.norm_cut _)
        (by simpa using (hu.sub hv).norm.const_mul c)
    have h3 := (continuous_fst.tendsto _).comp (h2.add (hcut (0, x)))
    rw [zero_add] at h3
    refine h3.congr fun i => congrArg Prod.fst ?_
    have h4 : (P i).glue (z.1, x) = (P i).glue (z.1, 0) + (P i).glue (0, x) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [← map_add, h4, map_sub R.emb]
    congr 1
    abel
  have h2 : Tendsto (fun i => (r i)⁻¹ • Q i (u i - v i : U0)) l (𝓝 0) :=
    tendsto_pi_nhds.2 fun k => by
      refine tendsto_zero_of_forall_le (b := fun i => N (u i - v i)) (B := C + C') ?_
        (tendsto_norm_zero.comp h1) fun δ hδ => ?_
      · filter_upwards [hC, hC'] with i h3 h4
        exact (map_sub_le_add N _ _).trans (add_le_add h3 h4)
      · obtain ⟨C₁, h3⟩ := h.exists_form_le k hδ
        refine ⟨C₁, h3.mono fun i hi => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (h.pos i)),
          inv_mul_le_iff₀ (h.pos i)]
        exact hi _
  have h3 : Tendsto (fun i => M.mulVec (p i)) l (𝓝 (M.mulVec z.2)) :=
    ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto _).comp hp
  have h4 := (h2.add hv').add (h3.sub_const (M.mulVec z.2))
  rw [zero_add, sub_self, add_zero] at h4
  refine h4.congr fun i => ?_
  rw [(h.isLinearMap i).map_sub, smul_sub]
  abel

/-- Two maps of positive determinant side by side. -/
private theorem exists_append {m n : ℕ} {A : (Fin m → ℝ) →L[ℝ] Fin m → ℝ}
    {B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} (hA : 0 < A.det) (hB : 0 < B.det) :
    ∃ C : (Fin (m + n) → ℝ) →L[ℝ] Fin (m + n) → ℝ, 0 < C.det ∧
      ∀ x y, C (append m n (x, y)) = append m n (A x, B y) := by
  refine ⟨(append m n : _ →L[ℝ] _) ∘L A.prodMap B ∘L ((append m n).symm : _ →L[ℝ] _), ?_,
    fun x y => congrArg (fun v => append m n (A.prodMap B v))
      ((append m n).symm_apply_apply (x, y))⟩
  have h := LinearMap.det_conj (A.toLinearMap.prodMap B.toLinearMap) (append m n).toLinearEquiv
  exact (mul_pos hA hB).trans_eq (h.trans (LinearMap.det_prodMap _ _)).symm

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- The empty border in front of another one. -/
theorem empty_append (ψ : Fin 0 → T) (Q : U → Fin 0 → ℝ) (M : Matrix (Fin 0) (Fin 0) ℝ)
    (b : Border U T) : Border.append ⟨0, 0, ψ, Q, M⟩ b = b := by
  obtain ⟨m, n, ψ₀, Q₀, M₀⟩ := b
  have key : ∀ {k l : ℕ} (hk : k = m) (hl : l = n) {ψ' : Fin k → T} {Q' : U → Fin l → ℝ}
      {M' : Matrix (Fin l) (Fin k) ℝ}, (∀ j, ψ' j = ψ₀ (j.cast hk)) →
        (∀ u i, Q' u i = Q₀ u (i.cast hl)) → (∀ i j, M' i j = M₀ (i.cast hl) (j.cast hk)) →
          (⟨k, l, ψ', Q', M'⟩ : Border U T) = ⟨m, n, ψ₀, Q₀, M₀⟩ := by
    rintro _ _ rfl rfl ψ' Q' M' h1 h2 h3
    obtain rfl : ψ' = ψ₀ := funext h1
    obtain rfl : Q' = Q₀ := funext fun u => funext (h2 u)
    obtain rfl : M' = M₀ := Matrix.ext h3
    rfl
  have hc : ∀ {k : ℕ} (i : Fin k), (Fin.natAdd 0 i).cast (zero_add k) = i := fun i =>
    Fin.ext (zero_add _)
  refine key (zero_add m) (zero_add n) (fun j => ?_) (fun u i => ?_) fun i j => ?_
  · refine j.addCases (fun j => j.elim0) fun j => ?_
    rw [Fin.append_right, hc]
  · refine i.addCases (fun i => i.elim0) fun i => ?_
    rw [Fin.append_right, hc]
  · refine i.addCases (fun i => i.elim0) fun i => j.addCases (fun j => j.elim0) fun j => ?_
    rw [Matrix.of_apply, Fin.addCases_right, Fin.addCases_right, hc, hc]

end Placed

variable [CompleteSpace W] [CompleteSpace E] [CompleteSpace W₁] [CompleteSpace W₂]
  {R : Realisation U0 T0 Q0 W E} {N : Seminorm ℝ U0} {N' : Seminorm ℝ T0} {l : Filter ι}
  {P : ι → Pieces W E (W₁ × W₂) (E₁ × E₂)} {m₁ n₁ m₂ n₂ : ℕ} {r₁ r₂ : ι → ℝ}
  {S₁ : W₁ × (Fin m₁ → ℝ) →L[ℝ] E₁ × (Fin n₁ → ℝ)} {S₂ : W₂ × (Fin m₂ → ℝ) →L[ℝ] E₂ × (Fin n₂ → ℝ)}
  {ψ₁ : ι → Fin m₁ → T} {Q₁ : ι → U → Fin n₁ → ℝ} {M₁ : Matrix (Fin n₁) (Fin m₁) ℝ}
  {ψ₂ : ι → Fin m₂ → T} {Q₂ : ι → U → Fin n₂ → ℝ} {M₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
  {D : ι → U → T} {L : ι → W →L[ℝ] E} {σ : BorderFunction W E} {σ₁ : BorderFunction W₁ E₁}
  {σ₂ : BorderFunction W₂ E₂} {𝒟 : Set (W →L[ℝ] E)} {𝒟₁ : Set (W₁ →L[ℝ] E₁)}
  {𝒟₂ : Set (W₂ →L[ℝ] E₂)} {χ : ℤ} (hP : IsExhausting l P)
  (hL : IsSplitting l P L ((corner S₁).prodMap (corner S₂)))
  (hD : ∀ᶠ i in l, R.Realises (D i) (L i)) (hN : R.HasGain N N' l D) (hσ : Orients 𝒟 σ)
  (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hL' : ∀ᶠ i in l, L i ∈ 𝒟) (hS₁ : S₁.IsInvertible)
  (hS₂ : S₂.IsInvertible) (hS₁' : corner S₁ ∈ 𝒟₁) (hS₂' : corner S₂ ∈ 𝒟₂)
  (h₂ : R.IsPlacedBy N N' l (fun i => (P i).swap) S₂ r₂ ψ₂ Q₂ M₂)
include hP hL hD hN hσ hL' hS₁ hS₂ h₂

/-- Two borders which are moved apart have the sign of the operator which is glued from those that
read them. -/
theorem IsPlacedBy.eventually_hasReadSign_glued (h₁ : R.IsPlacedBy N N' l P S₁ r₁ ψ₁ Q₁ M₁) :
    ∀ᶠ i in l, R.HasReadSign (L i) σ
      (Border.append ⟨m₁, n₁, ψ₁ i, Q₁ i, M₁⟩ ⟨m₂, n₂, ψ₂ i, Q₂ i, M₂⟩)
      (σ ((P i).glued (L i) (together S₁ S₂))) := by
  have hinv := isInvertible_together hS₁ hS₂
  have hsplit : IsSplitting l P L (corner (E := W₁ × W₂) (F := E₁ × E₂) (together S₁ S₂)) := by
    rwa [corner_together]
  have hcut : ∀ v, Tendsto (fun i => (P i).cut ((P i).glue v)) l (𝓝 v) := fun v =>
    (continuous_fst.tendsto _).comp (hP.extend.tendsto_cut_glue (hP.isSplitting_glued hsplit
      ⟨mem_approximable_of_finiteDimensional _ (.inl inferInstance),
        mem_approximable_of_finiteDimensional _ (.inr inferInstance)⟩) hinv (v, 0))
  obtain ⟨A₁, hA₁, h₁'⟩ := h₁.exists_tendsto hP hcut
  obtain ⟨A₂, hA₂, h₂'⟩ := h₂.exists_tendsto hP.swap fun v =>
    (continuous_swap.tendsto _).comp (hcut v.swap)
  obtain ⟨A, hA, hA'⟩ := exists_append hA₁ hA₂
  have hz (y₁ : Fin n₁ → ℝ) (y₂ : Fin n₂ → ℝ) :
      (together S₁ S₂).inverse (0, append n₁ n₂ (y₁, y₂)) =
        (((S₁.inverse (0, y₁)).1, (S₂.inverse (0, y₂)).1),
          append m₁ m₂ ((S₁.inverse (0, y₁)).2, (S₂.inverse (0, y₂)).2)) := by
    refine hinv.injective ((hinv.self_apply_inverse _).trans ?_)
    rw [together_apply]
    dsimp only
    rw [hS₁.self_apply_inverse, hS₂.self_apply_inverse]
    rfl
  have hψ (i : ι) (j : Fin (m₁ + m₂)) : Fin.append (ψ₁ i) (ψ₂ i) j ∈ T0 := j.addCases
    (fun j => by simpa using h₁.mem i j) fun j => by simpa using h₂.mem i j
  have ha (i : ι) (j : Fin (m₁ + m₂)) : 0 < Fin.append (fun _ => r₁ i) (fun _ => r₂ i) j :=
    j.addCases (fun j => by simpa using h₁.pos i) fun j => by simpa using h₂.pos i
  refine eventually_hasReadSign hP hsplit hinv hD hσ hL' ha
    (b := fun i => Fin.append (fun _ => (r₁ i)⁻¹) fun _ => (r₂ i)⁻¹)
    (fun i k => k.addCases (fun k => by simpa using h₁.pos i) fun k => by simpa using h₂.pos i)
    hψ (fun j => ?_) (Q := fun i u => Fin.append (Q₁ i u) (Q₂ i u)) (fun i => ?_)
    (M := Matrix.of fun i j => Fin.addCases (fun k => Fin.addCases (M₁ k) 0 j)
      (fun k => Fin.addCases 0 (M₂ k) j) i)
    hA ?_
  · refine j.addCases (fun j => ?_) fun j => ?_
    · refine (h₁.tendsto_vector j).congr fun i => ?_
      rw [single_castAdd, together_apply, show S₂ ((0 : W₁ × W₂).2, 0) = 0 from map_zero S₂]
      simp
    · refine (h₂.tendsto_vector j).congr fun i => ?_
      rw [single_natAdd, together_apply, show S₁ ((0 : W₁ × W₂).1, 0) = 0 from map_zero S₁]
      simp [Pieces.swap]
  · refine ⟨fun u v => funext fun k => ?_, fun c u => funext fun k => ?_⟩ <;>
      refine k.addCases (fun k => ?_) fun k => ?_
    · simpa using congrFun ((h₁.isLinearMap i).map_add u v) k
    · simpa using congrFun ((h₂.isLinearMap i).map_add u v) k
    · simpa using congrFun ((h₁.isLinearMap i).map_smul c u) k
    · simpa using congrFun ((h₂.isLinearMap i).map_smul c u) k
  · intro y u p hu hu' hp
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (append n₁ n₂).surjective y
    rw [hz] at hu' hp
    have hp₁ : Tendsto (fun i j => p i (Fin.castAdd m₂ j)) l (𝓝 (S₁.inverse (0, y₁)).2) :=
      tendsto_pi_nhds.2 fun j => by
        simpa [append_apply] using tendsto_pi_nhds.1 hp (Fin.castAdd m₂ j)
    have hp₂ : Tendsto (fun i j => p i (Fin.natAdd m₁ j)) l (𝓝 (S₂.inverse (0, y₂)).2) :=
      tendsto_pi_nhds.2 fun j => by
        simpa [append_apply] using tendsto_pi_nhds.1 hp (Fin.natAdd m₁ j)
    obtain ⟨c, -, -, hc⟩ := hP.exists_one_le 0
    have hb : ∃ C, ∀ᶠ i in l, N (u i) ≤ C := by
      refine hN.exists_le hψ ha (fun j => ?_) hp
        (c := 1 + c * ‖((S₁.inverse (0, y₁)).1, (S₂.inverse (0, y₂)).1)‖) ?_ hu
      · refine j.addCases (fun j => ?_) fun j => ?_
        · simpa using h₁.exists_vector_le j
        · simpa using h₂.exists_vector_le j
      · filter_upwards [hc, hu'.norm.eventually_le_const (norm_zero.trans_lt one_pos)] with i h3 h4
        exact (norm_le_norm_sub_add _ _).trans (add_le_add h4 (h3.norm_glue _))
    have k₁ := h₁' y₁ _ u _ hb hu' hp₁
    have k₂ := h₂' y₂ _ u _ hb hu' hp₂
    rw [hA', append_apply]
    refine tendsto_pi_nhds.2 fun k => k.addCases (fun k => ?_) fun k => ?_
    · rw [Fin.append_left]
      refine (tendsto_pi_nhds.1 k₁ k).congr fun i => ?_
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, mul_add, Finset.mul_sum,
        mul_left_comm _ (M₁ k _), inv_mul_cancel_left₀ (h₁.pos i).ne']
    · rw [Fin.append_right]
      refine (tendsto_pi_nhds.1 k₂ k).congr fun i => ?_
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, mul_add, Finset.mul_sum,
        mul_left_comm _ (M₂ k _), inv_mul_cancel_left₀ (h₂.pos i).ne']

include hχ hS₁' hS₂'

/-- **The sign of two borders which are moved apart** is the product of the signs. -/
theorem IsPlacedBy.eventually_hasReadSign_append (h₁ : R.IsPlacedBy N N' l P S₁ r₁ ψ₁ Q₁ M₁) :
    ∀ᶠ i in l, R.HasReadSign (L i) σ
      (Border.append ⟨m₁, n₁, ψ₁ i, Q₁ i, M₁⟩ ⟨m₂, n₂, ψ₂ i, Q₂ i, M₂⟩)
      ((-1) ^ (m₁ * (m₂ + n₂)) * (χ * (σ₁ S₁ * σ₂ S₂))) := by
  obtain ⟨ε, hε, hs⟩ := hχ S₁ S₂ hS₁' hS₂' hS₁ hS₂
  filter_upwards [IsPlacedBy.eventually_hasReadSign_glued hP hL hD hN hσ hL' hS₁ hS₂ h₂ h₁, hs,
    hL ε hε, hL'] with i h3 h4 h5 h6
  rwa [h4 _ h6 h5] at h3

end FloerAnalysis.Orientation.Realisation
