/-
Chained problems with inserted operators are near the problems of the chain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Chain
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChainLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledNear

/-!
# Problems near a chain, with inserted operators

A problem that is near the problems of a chain, with operators put in at its punctures at a small
scale, is near all these problems and operators on the half plane, so its sign is known.

## Main results

* `KnotContact.DiscProblem.exists_cut_filled`: far out, problems with inserted pieces are those of
  the end.
* `KnotContact.DiscProblem.Chain.exists_isUnfolded`: they are near the problems of the chain.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open ScaledHalfPlane (scale scale_le)

variable {m : ℕ}

/-- The places of the problems of a chain are nested. -/
theorem abs_sub_le_of_nested {y lam : Fin (m + 1) → ℝ} {B : ℝ} (hpos : ∀ i, 0 < lam i)
    (hB : 0 ≤ B) (hlam : ∀ j : Fin m, 2 * lam j.succ ≤ lam j.castSucc)
    (hy : ∀ j : Fin m, |y j.succ - y j.castSucc| ≤ B * lam j.castSucc) :
    ∀ j i, i ≤ j → lam j ≤ lam i ∧ |y j - y i| + 2 * B * lam j ≤ 2 * B * lam i := by
  refine Fin.induction (fun i hi => ?_) fun j ih i hi => ?_
  · obtain rfl := Fin.le_zero_iff.1 hi
    simp
  · obtain rfl | hi := hi.eq_or_lt
    · simp
    · obtain ⟨h1, h2⟩ := ih i (Fin.le_castSucc_iff.2 hi)
      have h3 := hpos j.succ
      have h4 := mul_le_mul_of_nonneg_left (hlam j) hB
      exact ⟨by linarith [hlam j], by linarith [abs_sub_le (y j.succ) (y j.castSucc) (y i), hy j]⟩

/-- Coefficients that agree far out are not changed by cutting. -/
theorem cut_eq_self {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {T T' : Coefficients V W} {K : ℝ} (hK : 0 < K)
    (h : ∀ s : ℝ, K ≤ |s| → T'.1 s = T.1 s) (h' : ∀ z : ℂ, K ≤ ‖z‖ → T'.2 z = T.2 z) :
    Coefficients.cut K T T' = T := by
  have key {u : ℝ} (hu : u < K) : Real.smoothTransition (u / K - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_one hK).2 hu.le])
  refine Prod.ext (funext fun s => ?_) (funext fun z => ?_)
  · rcases lt_or_ge |s| K with h1 | h1
    · simp [Coefficients.cut, key h1]
    · simp [Coefficients.cut, h s h1]
  · rcases lt_or_ge ‖z‖ K with h1 | h1
    · simp [Coefficients.cut, key h1]
    · simp [Coefficients.cut, h' z h1]

/-- Problems with inserted pieces are those of the end far out. -/
theorem exists_cut_filled {P : DiscProblem} (h : Function.Injective P.puncture)
    (top : EndOperator) : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ)
      (Z : Fin P.arity → EndProblem) (K : ℝ), 1 ≤ K * ε → let D := P.filled top Q Z ε
      Coefficients.cut K (D.frame, D.potential) (top.frame, top.potential) =
        (D.frame, D.potential) := by
  obtain ⟨ε₀, hε₀, hap⟩ := exists_isApart h
  refine ⟨ε₀, hε₀, fun ε hε n Q Z K hK => ?_⟩
  have hK0 : 0 < K := pos_of_mul_pos_left (one_pos.trans_le hK) hε.1.le
  have hle {u : ℝ} (hu : K ≤ u) : 1 ≤ u * ε := hK.trans (mul_le_mul_of_nonneg_right hu hε.1.le)
  refine cut_eq_self hK0 (fun s hs => ?_) fun z hz => ?_
  · exact ((congrFun (cappedFrame_eq_patched _ ε) s).trans
      ((hap ε hε).patched_eq_top (by simpa using hle hs))).symm
  · exact ((congrFun (cappedPotential_eq_patched _ ε) z).trans
      ((hap ε hε).ofReal.patched_eq_top (hle hz))).symm

variable {P : Fin (m + 1) → DiscProblem} {X : Fin (m + 1) → Finset ℂ}
  {e : Fin (m + 1) → EndOperator} {E : ∀ i, Fin (P i).arity → EndOperator}
  {r : ∀ i, Fin (P i).arity → Vec} {n : Fin (m + 1) → ℕ} {Q : ∀ i, Fin (n i) → (ℂ → Vec) → ℝ}
  {σ : Fin (m + 1) → ℤˣ}

/-- **Problems near a chain, with operators put in at their punctures**, are near all the problems
of the chain and the operators. -/
theorem Chain.exists_isUnfolded (G : Chain P)
    (h : ∀ i, (P i).IsSignedBy (X i) (e i) (E i) (r i) (Q i) (σ i)) (hl : IsLinked P e E r)
    (hinj : ∀ i, Function.Injective (P i).puncture) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ t₁ > 0, ∀ t ∈ Ioo 0 t₁, ∃ η > 0, ∀ (y lam : Fin (m + 1) → ℝ)
      (ρ : Fin m → ℝ) (b : ∀ i, Fin (P i).arity → ℝ) (a : Fin G.arity → ℝ)
      (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
      (φ : ∀ i, Fin (P i).unknowns → ℂ → Vec), G.IsChained X t η y lam ρ b a F B φ →
      let R := G.problem a F B φ
      let C l := E (G.source l).1 (G.source l).2
      (∃ k', R.HasIndex k') → R.HasEnds (e 0) C → ∀ {n' : ℕ} (S : Fin n' → (ℂ → Vec) → ℝ),
        ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, let D := R.filled (e 0) S (fun l => (C l).toProblem) ε
          D.IsOver (e 0) ∧ (∀ j, D.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) ∧
            ∃ K : Fin (m + 1) → ℝ, Coefficients.cut (K 0) (D.frame, D.potential)
              ((e 0).frame, (e 0).potential) = (D.frame, D.potential) ∧
              IsUnfoldedChain P X E y lam K b (ε ^ 2) κ t₁ η₀ (D.frame, D.potential) := by
  have he8 : 0 < η₀ / 8 := by positivity
  choose κl hκl hsep Rl hRl hcap using fun i => (h i).hasEnds.exists_isNearBy_cap
    (fun l => ((h i).isCap l).isFramed.2.2.1.continuousOn) (h i).isMarkedBy he8
  choose Rt hRt htop using fun i => (h i).hasEnds.top.exists_isNearBy_top he8
  choose x₀ hx₀ using fun i => (h i).isMarkedBy.1.1
  choose B₀ hB₀ using fun i => Finite.exists_le fun l => |(P i).puncture l|
  obtain ⟨L₀, hL₀⟩ := Finite.exists_le fun i => |B₀ i| + 2 * ‖x₀ i‖ + Rt i + Rl i
  obtain ⟨⟨κ₀, hκ₀⟩, hκ₀'⟩ := Finite.exists_ge fun i => (⟨κl i, hκl i⟩ : Ioi (0 : ℝ))
  replace hκ₀ : 0 < κ₀ := hκ₀
  refine ⟨min κ₀ 1, ⟨by positivity, min_le_right _ _⟩, fun t₁ ht₁ t ht => ?_⟩
  have hκ0 : 0 < min κ₀ 1 := by positivity
  have hκ1 i : min κ₀ 1 ≤ κl i := (min_le_left _ _).trans (hκ₀' i)
  have hκ2 : min κ₀ 1 ≤ 1 := min_le_right _ _
  generalize min κ₀ 1 = κ at hκ0 hκ1 hκ2
  choose ηl hηl hcap using fun i => hcap i t ht.1
  obtain ⟨⟨ηl₀, hηl₀⟩, hηl'⟩ := Finite.exists_ge fun i => (⟨ηl i, hηl i⟩ : Ioi (0 : ℝ))
  replace hηl₀ : 0 < ηl₀ := hηl₀
  -- one bound for all problems
  obtain ⟨L, hL, hBL, hRL, hxL⟩ : ∃ L : ℝ, 8 ≤ L ∧ (∀ i l, |(P i).puncture l| + 4 ≤ L) ∧
      (∀ i j, Rt i + Rl j + 4 ≤ L) ∧ ∀ i, 2 * ‖x₀ i‖ ≤ L := by
    have h0 i : 0 ≤ Rt i ∧ 0 ≤ Rl i ∧ 0 ≤ |B₀ i| ∧ 0 ≤ ‖x₀ i‖ :=
      ⟨(hRt i).le, (hRl i).le, abs_nonneg _, norm_nonneg _⟩
    refine ⟨2 * |L₀| + 8, by linarith [abs_nonneg L₀], fun i l => ?_, fun i j => ?_, fun i => ?_⟩
    · linarith [hB₀ i l, le_abs_self (B₀ i), hL₀ i, le_abs_self L₀, h0 i]
    · linarith [hL₀ i, hL₀ j, le_abs_self L₀, h0 i, h0 j]
    · linarith [hL₀ i, le_abs_self L₀, h0 i]
  have hη0 : 0 < min (min ηl₀ (η₀ / 8)) (min κ t₁ / (8 * L)) := by positivity
  refine ⟨_, hη0, fun y lam ρ b a F B φ hG => ?_⟩
  have hη1 i : min (min ηl₀ (η₀ / 8)) (min κ t₁ / (8 * L)) ≤ ηl i :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (hηl' i)
  have hη2 : min (min ηl₀ (η₀ / 8)) (min κ t₁ / (8 * L)) ≤ η₀ / 8 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : min (min ηl₀ (η₀ / 8)) (min κ t₁ / (8 * L)) * (8 * L) ≤ min κ t₁ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  generalize min (min ηl₀ (η₀ / 8)) (min κ t₁ / (8 * L)) = η at *
  have hη4 : η * (8 * L) ≤ κ := hη3.trans (min_le_left _ _)
  have hη5 : η * (8 * L) ≤ t₁ := hη3.trans (min_le_right _ _)
  have hη6 : η ≤ κ / 64 := by nlinarith
  have hη7 : η ≤ t₁ / 64 := by nlinarith
  intro R C hR hRends n' S
  have hlam := hG.pos
  have hρ j : 0 < ρ j := pos_of_mul_pos_right ((hlam _).trans_le (hG.lam_le j)) hη0.le
  have hLρ j : 8 * L * lam j.succ ≤ ρ j := by
    have h1 := mul_le_mul_of_nonneg_left (hG.lam_le j) (show 0 ≤ 8 * L by positivity)
    have h2 := mul_le_mul_of_nonneg_right (hη4.trans hκ2) (hρ j).le
    linarith
  have hρ' j : 8 * L * ρ j ≤ κ * lam j.castSucc ∧ 8 * L * ρ j ≤ t₁ * lam j.castSucc := by
    have h1 := mul_le_mul_of_nonneg_left (hG.radius_le j) (show 0 ≤ 8 * L by positivity)
    have h2 := mul_le_mul_of_nonneg_right hη4 (hlam j.castSucc).le
    have h3 := mul_le_mul_of_nonneg_right hη5 (hlam j.castSucc).le
    constructor <;> linarith
  have hu i l : |(b i l - y i) / lam i - (P i).puncture l| ≤ η := (hG.isNearOn i).abs_sub_le l
  have hu' i l : |(b i l - y i) / lam i| ≤ L - 3 := by
    have h1 := abs_sub_abs_le_abs_sub ((b i l - y i) / lam i) ((P i).puncture l)
    linarith [hu i l, hBL i l]
  have hb i l : |b i l - y i| ≤ L * lam i := by
    have h1 := hu' i l
    rw [abs_div, abs_of_pos (hlam i), div_le_iff₀ (hlam i)] at h1
    linarith [hlam i]
  choose l₀ hl₀ using fun i : Fin m => show ∃ l : Fin (P i.castSucc).arity,
    (l : ℕ) + 1 = (P i.castSucc).arity from ⟨⟨_, Nat.sub_one_lt (hl.pos i).ne'⟩,
      Nat.sub_add_cancel (hl.pos i)⟩
  have hstep (j : Fin m) : 2 * L * lam j.succ ≤ κ * lam j.castSucc ∧
      8 * L * lam j.succ ≤ t₁ * lam j.castSucc ∧ 2 * lam j.succ ≤ lam j.castSucc := by
    have h1 := hLρ j
    have h2 := hρ' j
    have h3 := hρ j
    have h4 := hlam j.succ
    have h5 := mul_le_mul_of_nonneg_right hL (hρ j).le
    have h6 := mul_le_mul_of_nonneg_right hL h4.le
    have h7 := mul_le_mul_of_nonneg_right hκ2 (hlam j.castSucc).le
    refine ⟨by linarith, by linarith, by linarith⟩
  have hnest := abs_sub_le_of_nested (y := y) hlam (B := L) (by positivity) (fun j => (hstep j).2.2)
    fun j => by
    rw [← hG.eq_centre j (l₀ j) (hl₀ j)]
    exact hb _ _
  -- the punctures of a problem are far from each other
  have hsame i (l l' : Fin (P i).arity) (hl : l ≠ l') : 7 * κ * lam i ≤ |b i l - b i l'| := by
    have h1 := hsep i l' ((P i).puncture l) (((h i).isMarkedBy.2 _).2 ⟨l, rfl⟩) fun h2 =>
      hl (hinj i (Complex.ofReal_injective h2))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := abs_sub_le ((P i).puncture l) ((b i l - y i) / lam i) ((P i).puncture l')
    have h3 := abs_sub_le ((b i l - y i) / lam i) ((b i l' - y i) / lam i) ((P i).puncture l')
    rw [abs_sub_comm _ ((b i l - y i) / lam i)] at h2
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (hlam i)] at h3
    rw [← le_div_iff₀ (hlam i)]
    linarith [hu i l, hu i l', hκ1 i]
  have hfree (k : Fin m) (l : Fin (P k.castSucc).arity) (hl : (l : ℕ) + 1 < (P k.castSucc).arity)
      {w : ℂ} (hw : ‖w - y k.succ‖ ≤ 3 * κ * lam k.castSucc) :
      4 * κ * lam k.castSucc ≤ ‖w - b k.castSucc l‖ := by
    have h1 := hsame _ (l₀ k) l fun h1 => hl.ne (h1 ▸ hl₀ k)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (y k.succ : ℂ) w (b k.castSucc l)
    rw [hG.eq_centre k _ (hl₀ k)] at h1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h2
    linarith
  have hdeep (k : Fin m) (j) (hj : k.castSucc < j) :
      lam j ≤ lam k.succ ∧ ∀ l, |b j l - y k.succ| ≤ 2 * L * lam k.succ := by
    obtain ⟨h1, h2⟩ := hnest j k.succ (Fin.castSucc_lt_iff_succ_le.1 hj)
    refine ⟨h1, fun l => ?_⟩
    have h3 := mul_pos (show 0 < L by linarith) (hlam j)
    linarith [abs_sub_le (b j l) (y j) (y k.succ), hb j l]
  obtain ⟨⟨c₀, hc₀⟩, hc₀'⟩ := Finite.exists_ge fun i => (⟨lam i, hlam i⟩ : Ioi (0 : ℝ))
  replace hc₀ : 0 < c₀ := hc₀
  replace hc₀' i : c₀ ≤ lam i := hc₀' i
  obtain ⟨D₁, hD₁⟩ := Finite.exists_le fun i => ‖(y i + lam i * x₀ i : ℂ)‖
  obtain ⟨L₁, hL₁⟩ := Finite.exists_le Rl
  obtain ⟨k', hR⟩ := hR
  have hd0 : 0 < min κ (t₁ / 2) * c₀ := by positivity
  have hd1 i : min κ (t₁ / 2) * c₀ ≤ κ * lam i :=
    mul_le_mul (min_le_left _ _) (hc₀' i) hc₀.le hκ0.le
  have hd2 i : min κ (t₁ / 2) * c₀ ≤ t₁ / 2 * lam i :=
    mul_le_mul (min_le_right _ _) (hc₀' i) hc₀.le (by positivity)
  generalize min κ (t₁ / 2) * c₀ = d at hd0 hd1 hd2
  obtain ⟨ε₀, hε₀, hfill⟩ := exists_isNearBy_filled hR hRends (h 0).isCap_top.isFramed
    (fun l => ((h _).isCap _).isFramed) S hd0 he8 D₁ L₁
  obtain ⟨ε₁, hε₁, hcut⟩ := exists_cut_filled (P := R) hG.strictMono.injective (e 0)
  refine ⟨min (min ε₀ ε₁) (min 1 (t₁ * c₀)), by positivity, fun ε hε => ?_⟩
  obtain ⟨hε0, hε⟩ := hε
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hε
  obtain ⟨hover, himage, hfar, hcaps⟩ := hfill ε ⟨hε0, hε.1.1⟩
  let K : Fin (m + 1) → ℝ := Fin.cons (max ε⁻¹ t₁⁻¹) fun j => κ * lam j.castSucc / lam j.succ
  have hK (j : Fin m) {z : ℂ} (hz : ‖z‖ ≤ 2 * K j.succ) :
      lam j.succ * ‖z‖ ≤ 2 * (κ * lam j.castSucc) := by
    have h1 : ‖z‖ ≤ 2 * (κ * lam j.castSucc / lam j.succ) := hz
    rwa [← mul_div_assoc, le_div_iff₀' (hlam _)] at h1
  -- points away from the punctures of a problem
  have hpt i (l : Fin (P i).arity) {z : ℂ} (hz : t₁ ≤ ‖z - (P i).puncture l‖) :
      3 / 4 * t₁ * lam i ≤ ‖(y i + lam i * z : ℂ) - b i l‖ := by
    have h1 : (y i + lam i * z : ℂ) - b i l = lam i * (z - ((b i l - y i) / lam i : ℝ)) := by
      have h2 : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam i).ne'
      push_cast
      field_simp
      ring
    have h2 := norm_sub_le_norm_sub_add_norm_sub z (((b i l - y i) / lam i : ℝ) : ℂ)
      ((P i).puncture l)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam i).le, mul_comm (lam i)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu i l]) (hlam i).le
  have hout i {z : ℂ} (hzK : ‖z‖ ≤ 2 * K i) (hz : ∀ l, t₁ ≤ ‖z - (P i).puncture l‖) (i')
      (l' : Fin (P i').arity) (hil : i' = Fin.last m ∨ (l' : ℕ) + 1 < (P i').arity) :
      d ≤ ‖(y i + lam i * z : ℂ) - b i' l'‖ := by
    rcases lt_trichotomy i' i with hi | rfl | hi
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_le (Fin.le_last i)).ne
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le _).trans_lt hi).ne'
      have h1 := hfree k l' (hil.resolve_left (hi.trans_le (Fin.le_last _)).ne)
        (w := y j.succ + lam j.succ * z) ?_
      · nlinarith [hd1 k.castSucc, mul_pos hκ0 (hlam k.castSucc)]
      · have h1 := (hnest j.succ k.succ (Fin.castSucc_lt_iff_succ_le.1 hi)).2
        have h2 := (hnest j.castSucc k.castSucc (Fin.castSucc_lt_succ_iff.1 hi)).1
        have h3 := mul_le_mul_of_nonneg_left h2 hκ0.le
        have h4 := norm_add_le ((y j.succ : ℂ) - y k.succ) (lam j.succ * z)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hlam _).le, Complex.ofReal_sub, sub_add_eq_add_sub] at h4
        have h5 := mul_pos (show 0 < L by linarith) (hlam j.succ)
        linarith [hK j hzK, (hstep k).1]
    · have h1 := hpt i' l' (hz l')
      have h2 := mul_pos ht₁ (hlam i')
      linarith [hd2 i']
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_le (Fin.le_last i')).ne
      have h1 := hpt k.castSucc (l₀ k) (hz _)
      rw [hG.eq_centre k _ (hl₀ k)] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (y k.castSucc + lam k.castSucc * z)
        (b i' l' : ℂ) (y k.succ)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
      linarith [hd2 k.castSucc, (hdeep k i' hi).2 l', (hstep k).2.1]
  have hsep' : ∀ x x' : Σ i, Fin (P i).arity, x ≠ x' → (x.1 = Fin.last m ∨
      (x.2 : ℕ) + 1 < (P x.1).arity) → (x'.1 = Fin.last m ∨ (x'.2 : ℕ) + 1 < (P x'.1).arity) →
        3 * κ * lam x.1 ≤ |b x.1 x.2 - b x'.1 x'.2| := by
    rintro ⟨i, l⟩ ⟨i', l'⟩ hne h1 h2
    have h3 := mul_pos hκ0 (hlam i)
    rcases lt_trichotomy i' i with hi | rfl | hi
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_le (Fin.le_last i)).ne
      obtain ⟨h4, h5⟩ := hdeep k i hi
      have h6 := hfree k l' (h2.resolve_left (hi.trans_le (Fin.le_last _)).ne) (w := b i l) (by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        linarith [h5 l, (hstep k).1, mul_pos hκ0 (hlam k.castSucc)])
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h6
      have h7 := mul_le_mul_of_nonneg_left (h4.trans ((le_mul_of_one_le_left (hlam _).le
        one_le_two).trans (hstep k).2.2)) hκ0.le
      linarith
    · have h4 := hsame i' l l' fun h => hne (by rw [h])
      linarith
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_le (Fin.le_last i')).ne
      have h6 := hfree k l (h1.resolve_left (hi.trans_le (Fin.le_last _)).ne) (w := b i' l') (by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        linarith [(hdeep k i' hi).2 l', (hstep k).1])
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h6
      linarith
  refine ⟨hover, himage, K, hcut ε ⟨hε0, hε.1.2⟩ S _ _ ?_, pow_pos hε0 2, hlam, fun i => ?_, ?_,
    fun j => div_mul_cancel₀ _ (hlam _).ne', hG.eq_centre, fun i l => (hu i l).trans (by linarith),
    fun i => ?_, fun i l hil => ?_⟩
  · exact (inv_mul_cancel₀ hε0.ne').ge.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le)
  · have h1 := mul_le_mul_of_nonneg_left (hc₀' i) ht₁.le
    nlinarith [hε.2.1, hε.2.2]
  · refine Fin.cases ?_ fun j => ?_
    · exact (mul_inv_cancel₀ ht₁.ne').ge.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₁.le)
    · change 1 ≤ t₁ * (κ * lam j.castSucc / lam j.succ)
      rw [← mul_div_assoc, one_le_div (hlam _), ← mul_assoc]
      have h1 := mul_le_mul_of_nonneg_left (hG.radius_le j) hη0.le
      have h2 := hG.lam_le j
      have h3 : η * η ≤ t₁ * κ := mul_le_mul (by linarith) (by linarith) hη0.le ht₁.le
      have h4 := mul_le_mul_of_nonneg_right h3 (hlam j.castSucc).le
      linarith
  · have hoct {z : ℂ} (hz : ∀ l, t₁ ≤ ‖z - (P i).puncture l‖) (j) (hj : Fin.castSucc j = i) :
        ρ j ≤ ‖(y i + lam i * z : ℂ) - y j.succ‖ := by
      subst hj
      have h1 := hpt j.castSucc (l₀ j) (hz _)
      rw [hG.eq_centre j _ (hl₀ j)] at h1
      have h2 := mul_le_mul_of_nonneg_right hL (hρ j).le
      linarith [(hρ' j).2, hρ j]
    have h1 : IsNearBy (scale (X i))
        {z | z ∉ X i ∧ ‖z‖ ≤ 2 * K i ∧ ∀ l, t₁ ≤ ‖z - (P i).puncture l‖} (η₀ / 2)
        ((P i).frame, (P i).potential) (Coefficients.zoom (F, B) (y i) (lam i)) := by
      obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
      · exact (isClose_iff.1 (hG.isNearOn 0).away).mono (fun z hz =>
          ⟨⟨⟨fun j hj => absurd hj (Fin.succ_ne_zero j), hoct hz.2.2⟩,
            fun l => ht.2.le.trans (hz.2.2 l)⟩, hz.1⟩) le_rfl hη0.le
          ((one_mul η).trans_le (by linarith)) fun z _ => (one_mul _).ge
      · have h2 : IsNearBy (scale (X j.succ)) {z | ρ j ≤ lam j.succ * ‖z‖ ∧
            lam j.succ * ‖z‖ ≤ 2 * (κ * lam j.castSucc) ∧ z ∉ X j.succ} (η₀ / 2)
            ((P j.succ).frame, (P j.succ).potential)
            (Coefficients.zoom (F, B) (y j.succ) (lam j.succ)) := by
          have h3 {z : ℂ} (hz : ρ j ≤ lam j.succ * ‖z‖) : 8 * L ≤ ‖z‖ :=
            le_of_mul_le_mul_left (by linarith [hLρ j]) (hlam j.succ)
          have h4 := hcap j.castSucc _ _ _ _ ((hG.isNearOn j.castSucc).mono (hη1 _)) (l₀ j)
            (lam j.succ / lam j.castSucc) (div_pos (hlam _) (hlam _))
          have h5 := Coefficients.zoom_zoom (F, B) (y j.castSucc) (lam j.castSucc)
            ((b _ (l₀ j) - y j.castSucc) / lam j.castSucc) (lam j.succ / lam j.castSucc)
          rw [mul_div_cancel₀ _ (hlam _).ne', mul_div_cancel₀ _ (hlam _).ne', add_sub_cancel,
            hG.eq_centre j _ (hl₀ j)] at h5
          rw [(hl.eq j _ (hl₀ j)).1, hG.eq_centre j _ (hl₀ j)] at h4
          refine (((htop j.succ).symm.mono (fun z hz => ?_) le_rfl he8.le (one_mul _).le
            fun z _ => (one_mul _).ge).trans ((h5 ▸ h4).mono (fun z hz => ⟨?_, ?_, fun j' hj' => ?_,
              fun j' hj' => ?_⟩) le_rfl he8.le (one_mul _).le fun z _ => (one_mul _).ge)
              fun z _ => norm_nonneg z).mono subset_rfl one_le_two (by positivity) (by linarith)
                fun z hz => ?_
          · show Rt j.succ ≤ ‖z‖
            linarith [h3 hz.1, hRL j.succ j.succ, hRl j.succ]
          · refine (scale_le (hx₀ _) (ne_of_mem_of_not_mem (hx₀ _) hz.2.2).symm).trans ?_
            linarith [norm_sub_le z (x₀ j.succ), h3 hz.1, hxL j.succ]
          · linarith [h3 hz.1, hRL j.succ j.castSucc, hRt j.succ]
          · rw [div_mul_eq_mul_div, div_le_iff₀ (hlam _)]
            linarith [hz.2.1, mul_le_mul_of_nonneg_right (hκ1 j.castSucc) (hlam j.castSucc).le]
          · have h6 := hu' _ (l₀ j)
            rw [hG.eq_centre j _ (hl₀ j)] at h6
            have h7 : lam j.succ / lam j.castSucc * ‖z‖ ≤ 2 * κ := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (hlam _)]
              linarith [hz.2.1]
            have h8 := hLρ j'
            rw [hj'] at h8
            refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hlam _).le).trans
              ((mul_comm _ _).trans_le (h8.trans' (mul_le_mul_of_nonneg_right
                (show L ≤ 8 * L by linarith) (hlam _).le)))
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg (div_pos (hlam _) (hlam _)).le]
            linarith
          · obtain rfl := Fin.castSucc_injective _ hj'
            have h6 : (lam j'.castSucc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam _).ne'
            have h7 : (y j'.castSucc + lam j'.castSucc * (((y j'.succ - y j'.castSucc) /
                lam j'.castSucc : ℝ) + (lam j'.succ / lam j'.castSucc : ℝ) * z) - y j'.succ : ℂ) =
                  lam j'.succ * z := by
              push_cast
              field_simp
              ring
            rw [h7, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam _).le]
            exact hz.1
        refine (((isClose_iff.1 (hG.isNearOn j.succ).away).mono (fun z hz => hz) le_rfl hη0.le
          ((one_mul η).trans_le (by linarith)) fun z _ => (one_mul _).ge).union h2).mono
          (fun z hz => ?_) le_rfl (by positivity) (one_mul _).le fun z _ => (one_mul _).ge
        refine (le_total (lam j.succ * ‖z‖) (ρ j)).imp (fun h3 => ⟨⟨⟨fun j' hj' => ?_,
          hoct hz.2.2⟩, fun l => ht.2.le.trans (hz.2.2 l)⟩, hz.1⟩) fun h3 => ⟨h3, hK j hz.2.1, hz.1⟩
        obtain rfl := Fin.succ_injective _ hj'
        exact h3
    refine (h1.trans (((hfar (y i + lam i * x₀ i) (hD₁ i)).zoom (y i) (hlam i)).mono
      (fun z hz l => ?_) le_rfl he8.le (one_mul _).le fun z hz => ?_)
      fun z _ => inv_nonneg.2 (Real.sqrt_nonneg _)).mono subset_rfl le_rfl (by positivity)
      (by linarith) fun z _ => (one_mul _).ge
    · change d ≤ ‖(y i + lam i * z : ℂ) - a l‖
      rw [← hG.eq_puncture l]
      exact hout i hz.2.1 hz.2.2 _ _ (G.range_source.le ⟨l, rfl⟩)
    · rw [one_mul, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hlam i).le, inv_mul_cancel_left₀ (hlam i).ne']
      exact scale_le (hx₀ i) (ne_of_mem_of_not_mem (hx₀ i) hz.1).symm
  · obtain ⟨p, hp⟩ := G.range_source.ge (show (⟨i, l⟩ : Σ i, Fin (P i).arity) ∈ _ from hil)
    have hap : R.puncture p = b i l := by
      change a p = _
      rw [← hG.eq_puncture, hp]
    have hCp : C p = E i l := by
      change E (G.source p).1 (G.source p).2 = _
      rw [hp]
    have h1 := hcaps p (κ * lam i) (fun (p' : Fin G.arity) hp' => ?_) ?_
    · rw [hap, hCp] at h1
      refine h1.mono (fun z hz => ?_) le_rfl (by positivity) (by linarith) fun z _ => (one_mul _).ge
      have h2 : ε ^ 2 * ‖z‖ ≤ 2 * κ * lam i := hz
      rwa [mul_assoc] at h2
    · have h2 := hsep' (G.source p) (G.source p') (fun h2 => ?_) (G.range_source.le ⟨p, rfl⟩)
        (G.range_source.le ⟨p', rfl⟩)
      · rw [hG.eq_puncture, hG.eq_puncture, hp] at h2
        exact le_trans (by linarith [hd1 i]) h2
      · rcases lt_or_gt_of_ne hp' with h3 | h3
        · have h4 := G.lt_of_lt _ _ h3
          rw [h2] at h4
          exact h4.elim (lt_irrefl _) fun h4 => lt_irrefl _ h4.2
        · have h4 := G.lt_of_lt _ _ h3
          rw [h2] at h4
          exact h4.elim (lt_irrefl _) fun h4 => lt_irrefl _ h4.2
    · have h2 := hcap i _ _ _ _ ((hG.isNearOn i).mono (hη1 _)) l (ε ^ 2 / lam i)
        (div_pos (by positivity) (hlam i))
      have h3 := Coefficients.zoom_zoom (F, B) (y i) (lam i) ((b i l - y i) / lam i)
        (ε ^ 2 / lam i)
      rw [mul_div_cancel₀ _ (hlam i).ne', mul_div_cancel₀ _ (hlam i).ne', add_sub_cancel] at h3
      rw [hap, hCp]
      refine (h3 ▸ h2).mono (fun z hz => ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_⟩) le_rfl he8.le
        (one_mul _).le fun z _ => (one_mul _).ge
      · exact (hL₁ i).trans hz.1
      · rw [div_mul_eq_mul_div, div_le_iff₀ (hlam _)]
        linarith [hz.2, mul_le_mul_of_nonneg_right (hκ1 i) (hlam i).le]
      · have h4 : ε ^ 2 / lam i * ‖z‖ ≤ 2 * κ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (hlam _)]
          linarith [hz.2]
        have h5 := hLρ j
        rw [hj] at h5
        refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hlam _).le).trans
          ((mul_comm _ _).trans_le (h5.trans' (mul_le_mul_of_nonneg_right
            (show L ≤ 8 * L by linarith) (hlam _).le)))
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (div_pos (by positivity) (hlam _)).le]
        linarith [hu' i l]
      · subst hj
        have h4 := hsame _ (l₀ j) l fun h4 =>
          (hil.resolve_left (Fin.castSucc_lt_last j).ne).ne (h4 ▸ hl₀ j)
        rw [hG.eq_centre j _ (hl₀ j), abs_sub_comm] at h4
        have h5 : (y j.castSucc + lam j.castSucc * (((b j.castSucc l - y j.castSucc) /
            lam j.castSucc : ℝ) + (ε ^ 2 / lam j.castSucc : ℝ) * z) - y j.succ : ℂ) =
              (b j.castSucc l - y j.succ : ℝ) - -((ε ^ 2 : ℝ) * z) := by
          have h6 : (lam j.castSucc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam _).ne'
          push_cast
          field_simp
          ring
        rw [h5]
        refine le_trans ?_ (norm_sub_norm_le _ _)
        rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity)]
        have h6 := mul_le_mul_of_nonneg_right hL (hρ j).le
        linarith [hz.2, (hρ' j).1, hρ j, mul_pos hκ0 (hlam j.castSucc)]

end KnotContact.DiscProblem
