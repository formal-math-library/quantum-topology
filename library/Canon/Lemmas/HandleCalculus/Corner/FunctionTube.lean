/-
Sector tubes from two functions.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftSector
import Canon.Lemmas.HandleCalculus.Corner.SoftShrink
import Canon.Lemmas.Manifold.RegularLevelTube.Tube

/-!
# Sector tubes from two functions

Let `p`, `q` be independent on their common zeros and let three sets be, nearby,
`{p ≤ 0, q ≤ 0}`, `{0 ≤ q, p ≤ q}` and `{0 ≤ p, q ≤ p}`.  Then they have a sector tube in which
`(p, q)` is a positive multiple, constant near the core, of the forms of the first sector.

* `HandleCalculus.pairEquiv`: the plane of the sectors in the coordinates `(p, q)`.
* `HandleCalculus.exists_sectorTube`: the tube.
* `HandleCalculus.IsSectorTube.exists_setOf_softMax_eq`: sublevels of smooth maxima of functions
  are softened pieces.
-/

open Set Function Topology Module
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The coordinates `(p, q)` of the plane: the forms of the sector `0`. -/
def pairEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => ![-(2 * w 1 / √3), -w 0 - w 1 / √3]
      invFun := fun x => !₂[x 0 / 2 - x 1, -(√3 * x 0 / 2)]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun w => by
        have h3 : (√3 : ℝ) ≠ 0 := by positivity
        ext i; fin_cases i <;> simp <;> field_simp
        all_goals ring
      right_inv := fun x => by
        have h3 : (√3 : ℝ) ≠ 0 := by positivity
        ext i; fin_cases i <;> simp <;> field_simp
        all_goals ring }

theorem pairEquiv_apply (w : EuclideanSpace ℝ (Fin 2)) :
    pairEquiv w = ![-(2 * w 1 / √3), -w 0 - w 1 / √3] := rfl

theorem upright_apply (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    upright c w 0 = Real.cos (uprightAngle c) * w 0 - Real.sin (uprightAngle c) * w 1 ∧
      upright c w 1 = Real.sin (uprightAngle c) * w 0 + Real.cos (uprightAngle c) * w 1 := by
  have e : w = planeEquiv ⟨w 0, w 1⟩ := by
    ext i; fin_cases i <;> simp [planeEquiv]
  have h : planeEquiv.symm w = ⟨w 0, w 1⟩ := by
    conv_lhs => rw [e]
    exact planeEquiv.symm_apply_apply _
  simp [upright, planeEquiv, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The forms of the three sectors in the coordinates `p`, `q`. -/
theorem sectorForm_eq (w : EuclideanSpace ℝ (Fin 2)) :
    sectorForm 0 w = (pairEquiv w 0, pairEquiv w 1) ∧
      sectorForm 1 w = (-pairEquiv w 1, pairEquiv w 0 - pairEquiv w 1) ∧
        sectorForm 2 w = (pairEquiv w 1 - pairEquiv w 0, -pairEquiv w 0) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have a0 : uprightAngle 0 = π / 6 := by simp [uprightAngle]
  have a1 : uprightAngle 1 = -(π / 2) := by simp [uprightAngle]; ring
  have a2 : uprightAngle 2 = π - π / 6 - 2 * π := by simp [uprightAngle]; ring
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sectorForm, (upright_apply _ w).1, (upright_apply _ w).2,
    pairEquiv_apply, a0, a1, a2, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi_div_six, Real.sin_pi_div_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Prod.mk.injEq] <;> constructor <;> field_simp
  all_goals ring_nf
  all_goals simp only [hs]
  all_goals ring

/-- The forms bound the norm. -/
theorem norm_le_sectorForm (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ≤ 3 * max |(sectorForm c w).1| |(sectorForm c w).2| := by
  set x := (sectorForm c w).1 with hx
  set y := (sectorForm c w).2 with hy
  set m := max |x| |y|
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs2 : (√3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have eu : upright c w 0 = √3 * (x - y) / 2 := by
    rw [hx, hy, sectorForm]; field_simp; ring
  have ev : upright c w 1 = -(x + y) / 2 := by rw [hx, hy, sectorForm]; ring
  have hv : |upright c w 1| ≤ m := by
    rw [ev, abs_le]
    have a1 := abs_le.1 (le_max_left |x| |y|)
    have a2 := abs_le.1 (le_max_right |x| |y|)
    constructor <;> linarith
  have hu : |upright c w 0| ≤ 2 * m := by
    rw [eu, abs_div, abs_mul, abs_of_pos h3, abs_two]
    have hxy : |x - y| ≤ 2 * m :=
      (abs_sub x y).trans (by linarith [le_max_left |x| |y|, le_max_right |x| |y|])
    nlinarith [abs_nonneg (x - y)]
  have h2 : ‖upright c w‖ ^ 2 = upright c w 0 ^ 2 + upright c w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq_abs]
  rw [norm_upright] at h2
  nlinarith [norm_nonneg w, abs_nonneg (upright c w 0), abs_nonneg (upright c w 1),
    sq_abs (upright c w 0), sq_abs (upright c w 1), (le_max_of_le_left (abs_nonneg x) : 0 ≤ max |x| |y|)]

variable {ε : ℝ}

/-- The smooth absolute value exceeds the absolute value by at most `3 ε`. -/
theorem softAbs_le (hε : 0 < ε) (u : ℝ) : softAbs ε u ≤ |u| + 3 * ε := by
  rcases le_or_gt ε |u| with h | h
  · rw [softAbs_eq_abs hε h]; linarith
  obtain ⟨hl, hr⟩ := abs_lt.1 h
  obtain ⟨y, -, he⟩ := exists_hasDerivAt_eq_slope (softAbs ε) (softSign ε) hl
    (contDiff_softAbs ε).continuous.continuousOn fun x _ => hasDerivAt_softAbs ε x
  rw [softAbs_neg_self, eq_div_iff (by linarith)] at he
  nlinarith [(abs_le.1 (abs_softSign_le_one ε y)).2, abs_nonneg u]

/-- The smooth maximum exceeds the maximum by at most `3 ε`. -/
theorem softMax_le (hε : 0 < ε) (x y : ℝ) : softMax ε x y ≤ max x y + 3 * ε := by
  have h := softAbs_le hε ((x - y) / 2)
  rw [softMax]
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (by linarith)] at h
    rw [max_eq_right hxy]; linarith
  · rw [abs_of_nonneg (by linarith)] at h
    rw [max_eq_left hxy]; linarith

/-- Far from the common zero smoothing does not change which maxima are not positive. -/
theorem softMax_nonpos_iff (hε : 0 < ε) {x y : ℝ} (h : 5 * ε < max |x| |y|) :
    softMax ε x y ≤ 0 ↔ x ≤ 0 ∧ y ≤ 0 := by
  have h1 := max_le_softMax hε x y
  have h2 := softMax_le hε x y
  rcases le_or_gt (2 * ε) |x - y| with hd | hd
  · rw [softMax_eq_max hε hd, max_le_iff]
  refine ⟨fun h0 => max_le_iff.1 (h1.trans h0), fun ⟨hx, hy⟩ => ?_⟩
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
  have : max x y ≤ -(3 * ε) := by
    rcases lt_max_iff.1 h with h | h <;> exact max_le (by linarith) (by linarith)
  linarith

/-- The smooth maximum is homogeneous. -/
theorem softMax_mul {k : ℝ} (hk : 0 < k) (ε x y : ℝ) :
    softMax (k * ε) (k * x) (k * y) = k * softMax ε x y := by
  have hsign : ∀ u, softSign (k * ε) (k * u) = softSign ε u := fun u => by
    rw [softSign, softSign, show (k * u + k * ε) / (2 * (k * ε)) = (u + ε) / (2 * ε) by
      rw [← mul_add, show 2 * (k * ε) = k * (2 * ε) by ring, mul_div_mul_left _ _ hk.ne'],
      show (-(k * u) + k * ε) / (2 * (k * ε)) = (-u + ε) / (2 * ε) by
      rw [← mul_neg, ← mul_add, show 2 * (k * ε) = k * (2 * ε) by ring,
        mul_div_mul_left _ _ hk.ne']]
  have habs : ∀ u, softAbs (k * ε) (k * u) = k * softAbs ε u := fun u => by
    have hd : ∀ x, HasDerivAt (fun x => softAbs (k * ε) (k * x) - k * softAbs ε x) 0 x := fun x => by
      have h1 := (hasDerivAt_softAbs (k * ε) (k * x)).comp x ((hasDerivAt_id x).const_mul k)
      exact (h1.sub ((hasDerivAt_softAbs ε x).const_mul k)).congr_deriv (by rw [hsign]; ring)
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
      u (-ε)
    simp only [mul_neg, softAbs_neg_self, sub_self] at this
    linarith
  rw [softMax, softMax, ← mul_add, ← mul_sub, mul_div_assoc, mul_div_assoc, habs]
  ring

section Functions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {T : Fin 3 → Set M}
  {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

/-- **Sublevels of smooth maxima are softened pieces.**  If `T c` is where `F` and `G` are not
positive, and on the tube they are a positive multiple, constant near the core, of the forms of
the sector, then for small `ε` the sublevel of their smooth maximum is a softened piece. -/
theorem IsSectorTube.exists_setOf_softMax_eq (h : IsSectorTube T Φ) {c : Fin 3} {F G : M → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hT : T c = {x | F x ≤ 0 ∧ G x ≤ 0})
    (hzero : ∀ x, F x = 0 → G x = 0 → x ∈ ⋂ c', T c') {ρ : ℝ} (hρ : 0 < ρ)
    (hform : ∀ y w, (F (Φ (y, w)), G (Φ (y, w))) = softFactor ρ w • sectorForm c w) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      {x | softMax ε (F x) (G x) ≤ 0} = softenedPiece Φ T c (ε / ρ) := by
  set U := Φ '' (univ ×ˢ Metric.ball 0 (1 / 2))
  have hUo : IsOpen U := h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
  have hcore : ⋂ c', T c' ⊆ U := by
    rw [h.iInter_eq]
    exact image_mono (prod_mono le_rfl (singleton_subset_iff.2 (Metric.mem_ball_self (by norm_num))))
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∉ U, m ≤ max |F x| |G x| := by
    rcases (Uᶜ : Set M).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd (he.le hx) (notMem_empty x)⟩
    obtain ⟨z, hz, hmin⟩ := hUo.isClosed_compl.isCompact.exists_isMinOn hne
      (hF.abs.max hG.abs).continuousOn
    refine ⟨_, ?_, fun x hx => hmin hx⟩
    by_contra hcon
    have h1 := le_max_left |F z| |G z|
    have h2 := le_max_right |F z| |G z|
    exact hz (hcore (hzero z (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
      (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))))
  refine ⟨min (m / 6) (ρ / 40), lt_min (by positivity) (by positivity), fun ε ⟨hε, hε'⟩ => ?_⟩
  have he1 := hε'.trans (min_le_left _ _)
  have he2 := hε'.trans (min_le_right _ _)
  have hdiv : ε / ρ * 30 < 1 := by rw [div_mul_eq_mul_div, div_lt_one hρ]; linarith
  have hout : ∀ x ∉ U, (softMax ε (F x) (G x) ≤ 0 ↔ x ∈ T c) := fun x hx => by
    rw [softMax_nonpos_iff hε (by linarith [hmK x hx]), hT]
    rfl
  ext x
  by_cases hx : x ∈ range Φ
  · obtain ⟨⟨y, w⟩, rfl⟩ := hx
    have hmem : Φ (y, w) ∈ softenedPiece Φ T c (ε / ρ) ↔
        softMax (ε / ρ) (sectorForm c w).1 (sectorForm c w).2 ≤ 0 := by
      refine ⟨?_, fun h' => Or.inr ⟨(y, w), h', rfl⟩⟩
      rintro (⟨-, hno⟩ | ⟨q, hq, e⟩)
      · exact absurd (mem_range_self _) hno
      · rwa [h.isOpenEmbedding.injective e] at hq
    rw [mem_ofPred_eq, hmem]
    rcases lt_or_ge ‖w‖ (1 / 2) with hw | hw
    · have e := hform y w
      rw [softFactor_eq ρ hw.le, Prod.ext_iff] at e
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
      conv_lhs => rw [e.1, e.2, show ε = ρ * (ε / ρ) by field_simp, softMax_mul hρ]
      exact ⟨fun h' => nonpos_of_mul_nonpos_right h' hρ, mul_nonpos_of_nonneg_of_nonpos hρ.le⟩
    · rw [hout _ fun hmem' => ?_, softMax_nonpos_iff (div_pos hε hρ), ← mem_sector_iff,
        ← mem_preimage (f := Φ) (s := T c), h.preimage_eq]
      · simp
      · have := norm_le_sectorForm c w
        linarith
      · obtain ⟨q, ⟨-, hq⟩, e⟩ := hmem'
        rw [h.isOpenEmbedding.injective e, mem_ball_zero_iff] at hq
        linarith
  · rw [mem_ofPred_eq, hout x fun hmem' => hx (image_subset_range _ _ hmem')]
    exact ⟨fun h' => Or.inl ⟨h', hx⟩,
      fun h' => h'.elim (fun h'' => h''.1) fun ⟨q, _, e⟩ => absurd ⟨q, e⟩ hx⟩

end Functions

universe u

/-- **Sector tubes from two functions.** -/
theorem exists_sectorTube {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {p q : M → ℝ}
    (hp : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ q)
    (hreg : ∀ x, p x = 0 → q x = 0 → ∀ a b : ℝ, ∃ v : TangentSpace (𝓡 4) x,
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) p x v = a ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) q x v = b)
    {T : Fin 3 → Set M} {N : Set M} (hN : IsOpen N) (hpN : ∀ x, p x = 0 → q x = 0 → x ∈ N)
    (hT₀ : ∀ x ∈ N, x ∈ T 0 ↔ p x ≤ 0 ∧ q x ≤ 0)
    (hT₁ : ∀ x ∈ N, x ∈ T 1 ↔ 0 ≤ q x ∧ p x ≤ q x)
    (hT₂ : ∀ x ∈ N, x ∈ T 2 ↔ 0 ≤ p x ∧ q x ≤ p x)
    (hcore : ∀ x, x ∈ ⋂ c, T c ↔ x ∈ N ∧ p x = 0 ∧ q x = 0) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
      (Φ : S × EuclideanSpace ℝ (Fin 2) → M) (ρ : ℝ),
      0 < ρ ∧ IsSectorTube T Φ ∧ range Φ ⊆ N ∧
      ∀ y w, (p (Φ (y, w)), q (Φ (y, w))) = softFactor ρ w • sectorForm 0 w := by
  set f : Fin 2 → M → ℝ := ![p, q] with hf
  have hfs : ∀ l, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f l) := fun l => by
    fin_cases l
    exacts [hp, hq]
  have hmem : ∀ x, x ∈ Manifold.zeroSet f ↔ p x = 0 ∧ q x = 0 := fun x =>
    ⟨fun h => ⟨h 0, h 1⟩, fun h l => by fin_cases l; exacts [h.1, h.2]⟩
  have hz : Manifold.IsRegularZeroSet (𝓡 4) 2 f :=
    ⟨hfs, fun _ _ => BoundarylessManifold.isInteriorPoint, by simp, fun x hx w => by
      obtain ⟨v, h1, h2⟩ := hreg x ((hmem x).1 hx).1 ((hmem x).1 hx).2 (w 0) (w 1)
      exact ⟨v, fun l => by fin_cases l; exacts [h1, h2]⟩⟩
  -- a cube inside `N`
  obtain ⟨δ₁, hδ₁, hδN⟩ : ∃ δ₁ > 0, ∀ x, (∀ l, |f l x| < δ₁) → x ∈ N := by
    rcases (Nᶜ : Set M).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x _ => by_contra fun hx => absurd (he.le hx) (notMem_empty x)⟩
    obtain ⟨z, hz', hmin⟩ := hN.isClosed_compl.isCompact.exists_isMinOn hne
      (hp.continuous.abs.max hq.continuous.abs).continuousOn
    refine ⟨max |p z| |q z|, ?_, fun x hx => by_contra fun hxN => ?_⟩
    · by_contra hcon
      have h1 := le_max_left |p z| |q z|
      have h2 := le_max_right |p z| |q z|
      exact hz' (hpN z (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
        (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))))
    · exact (max_lt (hx 0) (hx 1)).not_ge (hmin hxN)
  have hKc : IsCompact {x | ∀ l, |f l x| ≤ δ₁} :=
    IsClosed.isCompact (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun l => isClosed_le (hfs l).continuous.abs continuous_const)
  let _ := hz.chartedSpace
  have := hz.isManifold
  obtain ⟨δ, τ, hδ, hδ', hτs, hτ0, hτl, hτi, hτim, hτf⟩ :=
    hz.exists_tube hδ₁ hKc fun _ _ => BoundarylessManifold.isInteriorPoint
  have : CompactSpace (Manifold.zeroSet f) := isCompact_iff_compactSpace.1
    (IsClosed.isCompact (by
      simp only [Manifold.zeroSet, ofPred_forall]
      exact isClosed_iInter fun l => isClosed_eq (hfs l).continuous continuous_const))
  set ρ := δ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  set Φ : Manifold.zeroSet f × EuclideanSpace ℝ (Fin 2) → M :=
    fun z => τ (pairEquiv (softShrink ρ z.2), z.1) with hΦ
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have hsmall : ∀ w l, |pairEquiv (softShrink ρ w) l| < δ := fun w l => by
    have hn := norm_softShrink_lt hρ w
    have hc : ∀ i, |softShrink ρ w i| ≤ ‖softShrink ρ w‖ := fun i =>
      PiLp.norm_apply_le (softShrink ρ w) i
    have h0 := (hc 0).trans_lt hn
    have h1 := (hc 1).trans_lt hn
    obtain ⟨a1, a2⟩ := abs_lt.1 h0
    obtain ⟨b1, b2⟩ := abs_lt.1 h1
    have hdiv : |softShrink ρ w 1 / √3| < ρ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √3)]
      exact (div_le_self (abs_nonneg _) h3).trans_lt h1
    obtain ⟨c1, c2⟩ := abs_lt.1 hdiv
    rw [pairEquiv_apply, abs_lt]
    have e := mul_div_assoc 2 (softShrink ρ w 1) (√3)
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> constructor <;> linarith
  have hcoord : ∀ y w l, f l (Φ (y, w)) = pairEquiv (softShrink ρ w) l := fun y w l =>
    hτf (_, y) (hsmall w) l
  have hl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ := fun z => by
    have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 2)) ∞
        (fun z : Manifold.zeroSet f × EuclideanSpace ℝ (Fin 2) =>
          (pairEquiv (softShrink ρ z.2), z.1)) z :=
      IsLocalDiffeomorphAt.comp (f := Diffeomorph.prodComm (𝓡 2) (𝓡 2) (Manifold.zeroSet f)
          (EuclideanSpace ℝ (Fin 2)) ∞)
        (g := Prod.map (pairEquiv ∘ softShrink ρ) (Diffeomorph.refl (𝓡 2) (Manifold.zeroSet f) ∞))
        _ _ ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph z)
        (IsLocalDiffeomorphAt.prodMap (IsLocalDiffeomorphAt.comp _ _
          (isLocalDiffeomorph_softShrink hρ _) (pairEquiv.toDiffeomorph.isLocalDiffeomorph _))
          ((Diffeomorph.refl (𝓡 2) (Manifold.zeroSet f) ∞).isLocalDiffeomorph _))
    exact IsLocalDiffeomorphAt.comp (𝓡 4) M h1 (hτl _ (hsmall z.2))
  have hi : Injective Φ := fun z z' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hτi (x₁ := (pairEquiv (softShrink ρ z.2), z.1))
      (x₂ := (pairEquiv (softShrink ρ z'.2), z'.1)) (hsmall z.2) (hsmall z'.2) e)
    exact Prod.ext e2 (softShrink_injective hρ (pairEquiv.injective e1))
  have hrange : range Φ ⊆ N := by
    rintro _ ⟨⟨y, w⟩, rfl⟩
    exact hδN _ fun l => by rw [hcoord]; exact (hsmall w l).trans hδ'
  have hpq : ∀ y w, p (Φ (y, w)) = softFactor ρ w * pairEquiv w 0 ∧
      q (Φ (y, w)) = softFactor ρ w * pairEquiv w 1 := fun y w => by
    have e : ∀ l, pairEquiv (softShrink ρ w) l = softFactor ρ w * pairEquiv w l := fun l => by
      rw [softShrink, map_smul]; rfl
    exact ⟨(hcoord y w 0).trans (e 0), (hcoord y w 1).trans (e 1)⟩
  refine ⟨Manifold.zeroSet f, inferInstance, inferInstance, inferInstance, hz.chartedSpace,
    hz.isManifold, Φ, ρ, hρ, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
      hl.isLocalHomeomorph.continuous hi hl.isLocalHomeomorph.isOpenMap, hl, fun c => ?_, ?_⟩,
    hrange, fun y w => ?_⟩
  · ext ⟨y, w⟩
    have hn : Φ (y, w) ∈ N := hrange (mem_range_self _)
    obtain ⟨e1, e2⟩ := hpq y w
    obtain ⟨s0, s1, s2⟩ := sectorForm_eq w
    have hk := softFactor_pos hρ w
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_sector_iff]
    fin_cases c
    · show Φ (y, w) ∈ T 0 ↔ (sectorForm 0 w).1 ≤ 0 ∧ (sectorForm 0 w).2 ≤ 0
      rw [hT₀ _ hn, e1, e2, s0]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith
    · show Φ (y, w) ∈ T 1 ↔ (sectorForm 1 w).1 ≤ 0 ∧ (sectorForm 1 w).2 ≤ 0
      rw [hT₁ _ hn, e1, e2, s1]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith
    · show Φ (y, w) ∈ T 2 ↔ (sectorForm 2 w).1 ≤ 0 ∧ (sectorForm 2 w).2 ≤ 0
      rw [hT₂ _ hn, e1, e2, s2]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith
  · ext x
    rw [hcore]
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨(⟨x, (hmem x).2 ⟨h1, h2⟩⟩, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      simp [hΦ, softShrink, hτ0]
    · rintro ⟨⟨y, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩
      exact ⟨hrange (mem_range_self _), by simp [(hpq y 0).1], by simp [(hpq y 0).2]⟩
  · rw [(sectorForm_eq w).1, (hpq y w).1, (hpq y w).2]
    simp

end HandleCalculus

end
