import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Coordinates
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Lifts
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.LimitAxis
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Linking
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.PositiveLimit

/-!
# The limit map of positive representations is transversal along an axis

Let the positive maps `Ψ i` tend pointwise to `ξ` along an ultrafilter and their representations
converge.  For an endpoint `a`, the other end `b` of its axis and an endpoint `x` of the arc from
`b` to `a`, the three flags `ξ a`, `ξ b`, `ξ x` are pairwise transversal.  In the limit frame of
the axis the leading and trailing minors of a linked element do not vanish, so the translates of
its ends have finite coordinates with non-zero corner minors, and they enclose every point of the
arc.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isTransverse_of_limit_axis`
* `GarsideBaxter.HigherTeichmuller.IsAxisFrame.isTransverse_limit`
-/

open Matrix FockGoncharov Projectivization GarsideBaxter.Anosov Filter Topology
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ : Γ →* PSL(2, ℝ)} {a b : ℙ ℝ (Fin 2 → ℝ)}
  {ι : Type*} {U : Ultrafilter ι} {ρs : ι → Γ →* RealPGL m}
  {Ψ : ι → ℙ ℝ (Fin 2 → ℝ) → RealFlag m} {ξ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- The leading and trailing minors in the collar inequality are bounded away from zero. -/
theorem abs_det_le_abs_leading_mul_trailing {B u w : GL (Fin m) ℝ}
    (hu : IsTotallyPositiveUnipotent u) (hw : IsTotallyPositiveUnipotent w)
    (hminus : B • minusFlag m = u • minusFlag m) (hplus : B • plusFlag m = (u * w) • minusFlag m)
    {n : ℕ} (hn : n + 2 ≤ m) :
    |(B : Matrix (Fin m) (Fin m) ℝ).det| ≤
      |((B : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE (show n + 1 ≤ m by omega))
          (Fin.castLE (by omega))).det *
        ((B : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m (n + 1)))
          (trailing (Nat.sub_le m (n + 1)))).det| := by
  have h := abs_det_mul_le_abs_leading_mul_trailing hu hw hminus hplus hn
  have hle : (⟨n, by omega⟩ : Fin m) ≤ ⟨n + 1, by omega⟩ := Fin.le_def.2 (by simp)
  refine le_of_mul_le_mul_right (le_trans ?_ h) (IsTotallyPositiveUnipotent.apply_pos hw hle)
  nlinarith [abs_nonneg (B : Matrix (Fin m) (Fin m) ℝ).det,
    IsTotallyPositiveUnipotent.apply_pos hu hle]

/-- The leading and the trailing minors of the limit do not vanish. -/
theorem leading_ne_zero_and_trailing_ne_zero (U : Ultrafilter ι) {G : ι → GL (Fin m) ℝ}
    {G₀ : GL (Fin m) ℝ} (hG : Tendsto G U (𝓝 G₀))
    (h : ∀ᶠ i in (U : Filter ι), ∃ u w : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧
      IsTotallyPositiveUnipotent w ∧ G i • minusFlag m = u • minusFlag m ∧
      G i • plusFlag m = (u * w) • minusFlag m) {k : ℕ} (hk : k ≤ m) :
    ((G₀ : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 ∧
      ((G₀ : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing hk) (trailing hk)).det ≠ 0 := by
  have hdet : (G₀ : Matrix (Fin m) (Fin m) ℝ).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 G₀.isUnit).ne_zero
  have hlead : ∀ n (hn : n + 2 ≤ m),
      ((G₀ : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE (show n + 1 ≤ m by omega))
        (Fin.castLE (by omega))).det ≠ 0 ∧
      ((G₀ : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m (n + 1)))
        (trailing (Nat.sub_le m (n + 1)))).det ≠ 0 := fun n hn => by
    refine mul_ne_zero_iff.1 fun h0 => hdet ?_
    have hle := le_of_tendsto_of_tendsto
      ((((Units.continuous_val (M := Matrix (Fin m) (Fin m) ℝ)).matrix_det.abs).tendsto G₀).comp hG)
      (((((Units.continuous_val.matrix_submatrix (Fin.castLE (show n + 1 ≤ m by omega))
          (Fin.castLE (show n + 1 ≤ m by omega))).matrix_det).mul
        ((Units.continuous_val.matrix_submatrix (trailing (Nat.sub_le m (n + 1)))
          (trailing (Nat.sub_le m (n + 1)))).matrix_det)).abs.tendsto G₀).comp hG)
      (h.mono fun i hi => by
        obtain ⟨u, w, hu, hw, hm', hp⟩ := hi
        exact abs_det_le_abs_leading_mul_trailing hu hw hm' hp hn)
    exact abs_eq_zero.1 (le_antisymm (hle.trans_eq (by simp [h0])) (abs_nonneg _))
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  rcases hk.eq_or_lt with rfl | hkm
  · refine ⟨by simpa using hdet, ?_⟩
    rw [show trailing hk = id from funext fun l => Fin.ext (by simp [val_trailing]),
      submatrix_id_id]
    exact hdet
  refine ⟨?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact (hlead n (by omega)).1
  · obtain ⟨n, hn, rfl⟩ : ∃ n, n + 2 ≤ m ∧ k = m - (n + 1) := ⟨m - k - 1, by omega, by omega⟩
    exact (hlead n hn).2

/-- A translation that fixes the two ends of an arc is, in a frame of them, diagonal. -/
theorem isDiag_of_fix {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m} {g T : GL (Fin m) ℝ}
    (hga : g • Ψ a = plusFlag m) (hgb : g • Ψ b = minusFlag m) (hTa : Ψ a = T • Ψ a)
    (hTb : Ψ b = T • Ψ b) : ((g * T * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsDiag :=
  isDiag_of_smul_eq_self ((smul_translate hga hTa).symm.trans hga)
    ((smul_translate hgb hTb).symm.trans hgb)

/-- A diagonal translation conjugates the coordinate of a point to that of its translate. -/
theorem conj_coordinate {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m} {g T u u' : GL (Fin m) ℝ}
    {x x' : ℙ ℝ (Fin 2 → ℝ)}
    (ht : ((g * T * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsDiag)
    (hu : IsTotallyPositiveUnipotent u) (hu' : IsTotallyPositiveUnipotent u')
    (hx : g • Ψ x = u • minusFlag m) (hx' : g • Ψ x' = u' • minusFlag m) (hT : Ψ x' = T • Ψ x) :
    g * T * g⁻¹ * u * (g * T * g⁻¹)⁻¹ = u' :=
  conj_eq_of_smul_eq ht hu.2.1 hu.1 hu'.2.1 hu'.1 ((smul_translate hx hT).symm.trans hx')

/-- **Transversality along an axis.**  In converging frames of the ends `a`, `b` of an axis, with
totally positive coordinates on the arc, a linked lift `N` makes the limit flags of `a`, `b` and
of every point `x` of the arc pairwise transversal. -/
theorem isTransverse_of_limit_axis
    (hequiv : ∀ i (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρs i γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ i (M • x) = A • Ψ i x)
    (hξ : ∀ x, Tendsto (fun i => Ψ i x) U (𝓝 (ξ x)))
    {g : ι → GL (Fin m) ℝ} {g₀ : GL (Fin m) ℝ} (hg : Tendsto g U (𝓝 g₀))
    (hframe : ∀ i, g i • Ψ i a = plusFlag m ∧ g i • Ψ i b = minusFlag m ∧
      IsArcCoordinates ρ₀ (Ψ i) (g i) a b)
    {γ : Γ} {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ₀ γ)
    {B : ι → GL (Fin m) ℝ} {B₀ : GL (Fin m) ℝ} (hB : ∀ i, (B i : RealPGL m) = ρs i γ)
    (hB₀ : Tendsto B U (𝓝 B₀))
    (ha : a ∈ geodesicEndpoints ρ₀) (hb : b ∈ geodesicEndpoints ρ₀)
    (hNab : IsInPositiveOrder ![b, N • b, N • a, a])
    {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ geodesicEndpoints ρ₀)
    {η : Γ} {M : SL(2, ℝ)} {A : ι → GL (Fin m) ℝ} {A₀ : GL (Fin m) ℝ}
    (hM : (M : PSL(2, ℝ)) = ρ₀ η) (hA : ∀ i, (A i : RealPGL m) = ρs i η)
    (hA₀ : Tendsto A U (𝓝 A₀)) (hMa : M • a = a) (hMb : M • b = b) {p q r : ℕ}
    (habove : IsInPositiveOrder ![b, x, M ^ p • N • b, a])
    (haK : IsInPositiveOrder ![b, N • a, M ^ q • N • b, a])
    (hbelow : IsInPositiveOrder ![b, M⁻¹ ^ r • N • a, x, a]) :
    IsTransverse (ξ a) (ξ b) ∧ IsTransverse (ξ a) (ξ x) ∧ IsTransverse (ξ x) (ξ b) := by
  have hNb := smul_mem_endpoints hN hb
  have hNa := smul_mem_endpoints hN ha
  have hga : g₀ • ξ a = plusFlag m := tendsto_nhds_unique
    ((hg.smul (hξ a)).congr' (Eventually.of_forall fun i => (hframe i).1)) tendsto_const_nhds
  have hgb : g₀ • ξ b = minusFlag m := tendsto_nhds_unique
    ((hg.smul (hξ b)).congr' (Eventually.of_forall fun i => (hframe i).2.1)) tendsto_const_nhds
  choose u hu hgu hnext using fun i => (hframe i).2.2 _ hNb (isInPositiveOrder_left hNab)
  choose w hw hgw using fun i => hnext i _ hNa hNab
  set G : ι → GL (Fin m) ℝ := fun i => g i * B i * (g i)⁻¹
  have hG : Tendsto G U (𝓝 (g₀ * B₀ * g₀⁻¹)) := (hg.mul hB₀).mul hg.inv
  have hminus : ∀ i, G i • minusFlag m = u i • minusFlag m := fun i =>
    (smul_translate (hframe i).2.1 (hequiv i γ N _ hN (hB i) b hb)).symm.trans (hgu i)
  have hplus : ∀ i, G i • plusFlag m = (u i * w i) • minusFlag m := fun i =>
    (smul_translate (hframe i).1 (hequiv i γ N _ hN (hB i) a ha)).symm.trans (hgw i)
  have hne := fun (k : ℕ) (hk : k ≤ m) => leading_ne_zero_and_trailing_ne_zero U hG
    (Eventually.of_forall fun i => ⟨u i, w i, hu i, hw i, hminus i, hplus i⟩) hk
  -- the coordinate of `N • b` converges
  obtain ⟨u₀, hu₀, hu₀1, hGu⟩ := isTransverse_plusFlag_iff.1
    (isTransverse_plusFlag_smul_minusFlag fun k hk => (hne k hk).2)
  have hulim : Tendsto u U (𝓝 u₀) := by
    refine (tendsto_flagChart (F := fun i => G i • minusFlag m) hu₀ hu₀1
      (hGu ▸ hG.smul tendsto_const_nhds)).1.congr fun i => ?_
    rw [hminus, flagChart_smul_minusFlag (hu i).2.1 (hu i).1]
  -- powers of `M` are diagonal in the frames
  have hpow : ∀ n : ℕ, ((M ^ n : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ (η ^ n) := fun n => by
    rw [map_pow, ← hM]
    rfl
  have hpow' : ∀ n : ℕ, ((M⁻¹ ^ n : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ (η⁻¹ ^ n) := fun n => by
    rw [map_pow, map_inv, ← hM]
    rfl
  have hfix : ∀ (c : ℙ ℝ (Fin 2 → ℝ)), M • c = c → ∀ n : ℕ, M ^ n • c = c ∧ M⁻¹ ^ n • c = c :=
    fun c hc n =>
      ⟨(MulAction.stabilizer SL(2, ℝ) c).pow_mem hc n,
        (MulAction.stabilizer SL(2, ℝ) c).pow_mem (Subgroup.inv_mem _ hc) n⟩
  have hlift : ∀ i (n : ℕ), ((A i ^ n : GL (Fin m) ℝ) : RealPGL m) = ρs i (η ^ n) ∧
      (((A i)⁻¹ ^ n : GL (Fin m) ℝ) : RealPGL m) = ρs i (η⁻¹ ^ n) := fun i n => by
    simp [map_pow, map_inv, ← hA i]
  -- the points below a translate of `N • b` have limit coordinates
  have habove' : ∀ y ∈ geodesicEndpoints ρ₀, ∀ n : ℕ,
      IsInPositiveOrder ![b, y, M ^ n • N • b, a] →
      ∃ (v : ι → GL (Fin m) ℝ) (V : GL (Fin m) ℝ), Tendsto v U (𝓝 V) ∧
        g₀ • ξ y = V • minusFlag m ∧ (V : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id ∧
        (∀ k, V k k = 1) ∧ ∀ i, IsTotallyPositiveUnipotent (v i) ∧
          g i • Ψ i y = v i • minusFlag m ∧
          ∀ z ∈ geodesicEndpoints ρ₀, IsInPositiveOrder ![b, y, z, a] →
            ∃ e : GL (Fin m) ℝ, IsTotallyPositiveUnipotent e ∧
              g i • Ψ i z = (v i * e) • minusFlag m := by
    intro y hy n hyn
    choose v hv hgv hvnext using fun i => (hframe i).2.2 y hy (isInPositiveOrder_left hyn)
    choose e he hge using fun i => hvnext i _ (smul_mem_endpoints (hpow n) hNb) hyn
    set T : ι → GL (Fin m) ℝ := fun i => g i * A i ^ n * (g i)⁻¹
    have hT : ∀ i, T i * u i * (T i)⁻¹ = v i * e i := fun i => by
      refine conj_coordinate (isDiag_of_fix (hframe i).1 (hframe i).2.1 ?_ ?_) (hu i)
        (IsTotallyPositiveUnipotent.mul (hv i) (he i)) (hgu i) (hge i)
        (hequiv i _ _ _ (hpow n) (hlift i n).1 _ hNb)
      · conv_lhs => rw [← (hfix a hMa n).1, hequiv i _ _ _ (hpow n) (hlift i n).1 a ha]
      · conv_lhs => rw [← (hfix b hMb n).1, hequiv i _ _ _ (hpow n) (hlift i n).1 b hb]
    have hTlim : Tendsto T U (𝓝 (g₀ * A₀ ^ n * g₀⁻¹)) := (hg.mul (hA₀.pow n)).mul hg.inv
    obtain ⟨V, hV, htri, hdiag⟩ := exists_tendsto_coordinate U (Eventually.of_forall hv)
      (Eventually.of_forall he)
      ((((Units.continuous_val (M := Matrix (Fin m) (Fin m) ℝ)).tendsto _).comp
        ((hTlim.mul hulim).mul hTlim.inv)).congr
        fun i => congrArg Units.val (hT i))
    exact ⟨v, V, hV, smul_eq_of_tendsto U hg (hξ y) hV (Eventually.of_forall hgv), htri, hdiag,
      fun i => ⟨hv i, hgv i, hvnext i⟩⟩
  obtain ⟨v, V, hV, hgV, htri, hdiag, hvdata⟩ := habove' x hx p habove
  obtain ⟨va, Va, hVa, hgVa, -, -, hvadata⟩ := habove' _ hNa q haK
  -- the coordinate of `N • a` has non-zero corner minors
  have hGVa : (g₀ * B₀ * g₀⁻¹) • plusFlag m = Va • minusFlag m := by
    refine tendsto_nhds_unique (f := fun i => va i • minusFlag m) (l := (U : Filter ι)) ?_
      (hVa.smul tendsto_const_nhds)
    refine (hG.smul (tendsto_const_nhds (x := plusFlag m))).congr fun i => ?_
    rw [hplus, ← hgw, (hvadata i).2.1]
  -- the translate below `x`
  choose e he hge using fun i => (hframe i).2.2 _ (smul_mem_endpoints (hpow' r) hNa)
    (isInPositiveOrder_left hbelow)
  choose f hf hgf using fun i => (hge i).2 x hx hbelow
  set T : ι → GL (Fin m) ℝ := fun i => g i * (A i)⁻¹ ^ r * (g i)⁻¹
  have hTlim : Tendsto T U (𝓝 (g₀ * A₀⁻¹ ^ r * g₀⁻¹)) := (hg.mul (hA₀.inv.pow r)).mul hg.inv
  have hTd : ∀ i, ((T i : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsDiag := fun i => by
    refine isDiag_of_fix (hframe i).1 (hframe i).2.1 ?_ ?_
    · conv_lhs => rw [← (hfix a hMa r).2, hequiv i _ _ _ (hpow' r) (hlift i r).2 a ha]
    · conv_lhs => rw [← (hfix b hMb r).2, hequiv i _ _ _ (hpow' r) (hlift i r).2 b hb]
  have hTe : ∀ i, T i * va i * (T i)⁻¹ = e i := fun i =>
    conj_coordinate (hTd i) (hvadata i).1 (he i) (hvadata i).2.1 (hge i).1
      (hequiv i _ _ _ (hpow' r) (hlift i r).2 _ hNa)
  have hvx : ∀ i, e i * f i = v i := fun i =>
    eq_of_smul_minusFlag_eq (IsTotallyPositiveUnipotent.mul (he i) (hf i)).2.1
      (IsTotallyPositiveUnipotent.mul (he i) (hf i)).1 (hvdata i).1.2.1
      (hvdata i).1.1 ((hgf i).symm.trans (hvdata i).2.1)
  have hT₀ : ((g₀ * A₀⁻¹ ^ r * g₀⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsDiag :=
    fun j k hjk => tendsto_nhds_unique
      (((Units.continuous_val.matrix_elem j k).tendsto _).comp hTlim)
      (tendsto_const_nhds.congr fun i => (hTd i hjk).symm)
  have hcorner : ∀ (k : ℕ) (hk : k ≤ m),
      ((V : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk)).det ≠ 0 :=
    fun k hk => cornerMinor_ne_zero_of_le U (Eventually.of_forall he) (Eventually.of_forall hf)
      (((hTlim.mul hVa).mul hTlim.inv).congr hTe) (hV.congr fun i => (hvx i).symm) hk
      (cornerMinor_conj_ne_zero hT₀ hk
        ((det_corner_ne_zero_iff hGVa hk).2 (hne k hk).1))
  have key : ∀ {F F' : RealFlag m}, IsTransverse (g₀ • F) (g₀ • F') → IsTransverse F F' :=
    fun h => by simpa using h.smul g₀⁻¹
  refine ⟨⟨g₀, hga, hgb⟩, key ?_, key ?_⟩
  · rw [hga, hgV]
    exact isTransverse_plusFlag_iff.2 ⟨V, htri, hdiag, rfl⟩
  · rw [hgb, hgV]
    exact (exists_smul_pair_iff_trailing_minor_ne_zero V).2 hcorner

/-- **The limit map separates the ends of an axis and its arc transversally.** -/
theorem IsAxisFrame.isTransverse_limit (h₀ : IsDiscreteFaithful ρ₀) {C : Set SL(2, ℝ)}
    (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (hequiv : ∀ i (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρs i γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ i (M • x) = A • Ψ i x)
    (hpos : ∀ i (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ j, x j ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ i ∘ x))
    {ρ : Γ →* RealPGL m} (hρ : ∀ γ, Tendsto (fun i => ρs i γ) U (𝓝 (ρ γ)))
    (hξ : ∀ x, Tendsto (fun i => Ψ i x) U (𝓝 (ξ x)))
    {η : Γ} {M P : SL(2, ℝ)} {lam : ℝ} (hM : (M : PSL(2, ℝ)) = ρ₀ η) (h : IsAxisFrame M P lam)
    {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ geodesicEndpoints ρ₀)
    (hxa : IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, x]) :
    IsTransverse (ξ (P • slopeInfty)) (ξ (P • slopePoint 0)) ∧
      IsTransverse (ξ (P • slopeInfty)) (ξ x) ∧ IsTransverse (ξ x) (ξ (P • slopePoint 0)) := by
  have ha := h.infty_mem hM
  have hb := h.zero_mem hM
  obtain ⟨γ, N, hN, z, hz, hbz, K, hlink⟩ := h.exists_linking h₀ hC hcov
  set a := P • slopeInfty
  set b := P • slopePoint 0
  obtain ⟨Aη, hAη⟩ := QuotientGroup.mk_surjective (ρ η)
  obtain ⟨Bγ, hBγ⟩ := QuotientGroup.mk_surjective (ρ γ)
  obtain ⟨A, hA, hA₀⟩ := exists_lifts_tendsto (hAη ▸ hρ η)
  obtain ⟨B, hB, hB₀⟩ := exists_lifts_tendsto (hBγ ▸ hρ γ)
  have hMa : M • a = a := h.smul_infty
  have hMb : M • b = b := by
    simpa using h.smul_slopePoint 0
  have hsub : ∀ {k : ℕ} {f : Fin k → Fin 6}, StrictMono f → IsInPositiveOrder
      (![a, b, N • b, N • z, N • a, M ^ K • (N • b)] ∘ f) :=
    fun hf => isInPositiveOrder_comp hlink hf
  have four : ∀ {y y' : ℙ ℝ (Fin 2 → ℝ)}, IsInPositiveOrder ![a, b, y, y'] →
      IsInPositiveOrder ![b, y, y', a] := fun {y y'} hy => by
    convert isInPositiveOrder_snoc_of_cons (x := ![b, y, y']) hy using 1
    funext i
    fin_cases i <;> rfl
  have hNb3 : IsInPositiveOrder ![a, b, N • b] := by
    convert hsub (f := ![0, 1, 2]) (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl
  have hNa3 : IsInPositiveOrder ![a, b, N • a] := by
    convert hsub (f := ![0, 1, 4]) (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl
  have hNab : IsInPositiveOrder ![b, N • b, N • a, a] := four (by
    convert hsub (f := ![0, 1, 2, 4]) (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl)
  have haK : IsInPositiveOrder ![b, N • a, M ^ K • N • b, a] := four (by
    convert hsub (f := ![0, 1, 4, 5]) (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl)
  obtain ⟨g, g₀, hg, hframe⟩ := exists_limit_axis hequiv hpos hM hN hA hB hA₀ hB₀ ha hb hMa hMb hz
    (by
      convert isInPositiveOrder_snoc_of_cons (x := ![b, z]) hbz using 1
      funext i
      fin_cases i <;> rfl)
    (four (h.isInPositiveOrder_smul hNb3))
    (K := K) (by
      convert isInPositiveOrder_snoc_of_cons
        (x := ![b, N • b, N • z, N • a, M ^ K • (N • b)]) hlink using 1
      funext i
      fin_cases i <;> rfl)
  obtain ⟨p, hp⟩ := h.exists_pow_smul hxa hNb3
  obtain ⟨r, hr⟩ := h.exists_pow_smul hNa3 hxa
  refine isTransverse_of_limit_axis hequiv hξ hg hframe hN hB hB₀ ha hb hNab hx hM hA hA₀ hMa hMb
    (four hp) haK (r := r) (four ?_)
  have hfa : M⁻¹ ^ r • a = a :=
    (MulAction.stabilizer SL(2, ℝ) a).pow_mem (Subgroup.inv_mem _ hMa) r
  have hfb : M⁻¹ ^ r • b = b :=
    (MulAction.stabilizer SL(2, ℝ) b).pow_mem (Subgroup.inv_mem _ hMb) r
  convert IsInPositiveOrder.smul hr (M⁻¹ ^ r) using 1
  funext i
  fin_cases i
  · exact hfa.symm
  · exact hfb.symm
  · rfl
  · show x = M⁻¹ ^ r • M ^ r • x
    rw [inv_pow, inv_smul_smul]

end GarsideBaxter.HigherTeichmuller
