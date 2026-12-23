/-
Problems that are near a building of two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutLevel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GluingOrder

/-!
# Two levels of a building

Problems hang at some punctures of a problem, and operators are put in at all punctures that
remain.  Coefficients on the half plane that are near all of these at their places belong to a
framed problem, with bounds that do not see the scales, and its sign is the product of their signs.

## Main definitions

* `KnotContact.DiscProblem.Gluing.IsUnfolded`: coefficients near a building of two levels.

## Main results

* `KnotContact.DiscProblem.Gluing.exists_hasSign_assembled`: the sign.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open ScaledHalfPlane (scale)

variable {P : DiscProblem} {m : ℕ}

/-- Away from the points `q j` the coefficients `T` are within `η` of those of `P`, about the points
`q (G.place i)` of those of the lower problems, in the coordinate `(z - q (G.place i)) / lam i`, and
about the punctures `a l` of those of the operators `C l`, in the coordinate `(z - a l) / μ`. -/
structure Gluing.IsUnfolded (G : Gluing P m) (X : Finset ℂ) (Y : Fin m → Finset ℂ)
    (C : Fin G.arity → EndOperator) (q : Fin P.arity → ℝ) (lam : Fin m → ℝ) (a : Fin G.arity → ℝ)
    (μ κ t η : ℝ) (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) : Prop where
  pos : 0 < μ
  le : μ ≤ t
  lam_pos : ∀ i, 0 < lam i
  lam_le : ∀ i, lam i ≤ t
  le_lam : ∀ i, μ ≤ t * lam i
  eq_puncture : ∀ l, G.source l ∉ range G.place → q (G.source l) = a l
  abs_sub_le : ∀ j, |q j - P.puncture j| ≤ t
  abs_sub_le_lower : ∀ i l,
    |(a (G.index i l) - q (G.place i)) / lam i - (G.lower i).puncture l| ≤ t
  near : IsNearBy (scale X) {z | z ∉ X ∧ ∀ j, t ≤ ‖z - P.puncture j‖} η (P.frame, P.potential) T
  near_lower : ∀ i, IsNearBy (scale (Y i))
    {z | z ∉ Y i ∧ lam i * ‖z‖ ≤ 2 * κ ∧ ∀ l, t ≤ ‖z - (G.lower i).puncture l‖} η
    ((G.lower i).frame, (G.lower i).potential) (T.zoom (q (G.place i)) (lam i))
  near_end : ∀ l, G.source l ∉ range G.place → IsNearBy (scale {-Complex.I})
    {z | μ * ‖z‖ ≤ 2 * κ} η ((C l).frame, (C l).potential) (T.zoom (a l) μ)
  near_end_lower : ∀ i l, IsNearBy (scale {-Complex.I}) {z | μ * ‖z‖ ≤ 2 * κ * lam i} η
    ((C (G.index i l)).frame, (C (G.index i l)).potential) (T.zoom (a (G.index i l)) μ)

variable {n : ℕ} {k : ℤ} {top : EndOperator} {E : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {Q : Fin n → (ℂ → Vec) → ℝ} {σ : ℤˣ} {X : Finset ℂ}

/-- **The sign of two levels** is the product of those of their parts. -/
theorem Gluing.exists_hasSign_assembled (G : Gluing P m) (hP : P.HasIndex k)
    (htop : top.IsCap P.radial) (hE : ∀ j, (E j).IsCap (r j)) (hends : P.HasEnds top E)
    (hQ : P.IsFramedBy Q) (h : P.HasSign top E Q σ) (hX : P.IsMarkedBy X)
    {C : Fin G.arity → EndOperator} (hC : ∀ l, ∃ v, (C l).IsCap v)
    (hCE : ∀ l, G.source l ∉ range G.place → C l = E (G.source l))
    {n' : Fin m → ℕ} {Q' : ∀ i, Fin (n' i) → (ℂ → Vec) → ℝ} {τ : Fin m → ℤˣ} {Y : Fin m → Finset ℂ}
    (hlower : ∀ i, let Z := G.lower i; let e := E (G.place i); let c l := C (G.index i l)
      (∃ k', Z.HasIndex k') ∧ Z.radial = r (G.place i) ∧ Z.HasEnds e c ∧ Z.IsFramedBy (Q' i) ∧
        Even Z.unknowns ∧ Z.HasSign e c (Q' i) (τ i) ∧ Z.IsMarkedBy (Y i)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (N : ℕ) (A M η : ℝ), 0 < η ∧ ∀ κ ∈ Ioc (0 : ℝ) 1, ∃ t > 0,
      ∀ (q : Fin P.arity → ℝ) (lam : Fin m → ℝ) (a : Fin G.arity → ℝ) (μ : ℝ)
        (φ : Fin P.unknowns → ℂ → Vec) (ψ : ∀ i, Fin (G.lower i).unknowns → ℂ → Vec)
        (R : EndProblem), R.IsOver top →
        G.IsUnfolded X Y C q lam a μ κ t η (R.frame, R.potential) →
        (∀ j, φ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        (∀ i j, ψ i j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        (∀ j z, ‖φ j z - P.image j z‖ ≤ η ∧ (P.image j =ᶠ[nhds z] 0 → φ j z = 0)) →
        (∀ i j z, ‖ψ i j z - (G.lower i).image j z‖ ≤ η ∧
          ((G.lower i).image j =ᶠ[nhds z] 0 → ψ i j z = 0)) →
        ∃ (Z : Fin P.arity → EndProblem) (lam' : Fin P.arity → ℝ) (T : Fin m → Coefficients _ _),
          (∀ i, lam' (G.place i) = lam i ∧ Z (G.place i) = .assembled (ψ i) (Q' i)
            (fun l => (C (G.index i l)).toProblem)
            (fun l => (a (G.index i l) - q (G.place i)) / lam i) (fun _ => μ / lam i) (T i)) ∧
          (∀ l, G.source l ∉ range G.place → lam' (G.source l) = μ ∧ ∃ F B,
            Z (G.source l) = { (C l).toProblem with frame := F, potential := B }) ∧
          let D := EndProblem.assembled φ Q Z q lam' (R.frame, R.potential)
          D.IsComparable top P.radial ∧ D.HasSign top P.radial (σ * ∏ i, τ i) ∧
            D.IsPiece N A M δ := by
  choose v hv using hC
  choose hkl hrl hel hQl hevl hsl hYl using hlower
  choose kl hkl using hkl
  choose δl hδl hcut using fun i => exists_hasSign_cut (hkl i) ((hrl i).symm ▸ hE (G.place i))
    (fun l => hv (G.index i l)) (hel i) (hQl i) (hsl i) (hYl i)
  choose δc hδc hcap using fun j => (hE j).exists_hasSign_cut
  obtain ⟨⟨δl₀, hδl₀⟩, hδl'⟩ := Finite.exists_ge fun i => (⟨δl i, hδl i⟩ : Ioi (0 : ℝ))
  obtain ⟨⟨δc₀, hδc₀⟩, hδc'⟩ := Finite.exists_ge fun i => (⟨δc i, hδc i⟩ : Ioi (0 : ℝ))
  obtain ⟨δ₁, hδ₁, hlevel⟩ := DiscProblem.exists_hasSign_assembled hP htop hE hends hQ h hX
  refine ⟨min δ₁ (min δl₀ δc₀), lt_min hδ₁ (lt_min hδl₀ hδc₀), fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδ⟩ := hδ
  rw [lt_min_iff, lt_min_iff] at hδ
  choose Nl Al Ml ηl hηl hcut using fun i => hcut i δ ⟨hδ0, hδ.2.1.trans_le (hδl' i)⟩
  choose Nc Ac Mc ηc hηc hcap using fun i => hcap i δ ⟨hδ0, hδ.2.2.trans_le (hδc' i)⟩
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le (Sum.elim Nl Nc)
  obtain ⟨A₀, hA₀⟩ := Finite.exists_le (Sum.elim Al Ac)
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le (Sum.elim Ml Mc)
  obtain ⟨⟨ηl₀, hηl₀⟩, hηl'⟩ := Finite.exists_ge fun i => (⟨ηl i, hηl i⟩ : Ioi (0 : ℝ))
  obtain ⟨⟨ηc₀, hηc₀⟩, hηc'⟩ := Finite.exists_ge fun i => (⟨ηc i, hηc i⟩ : Ioi (0 : ℝ))
  obtain ⟨N, A, M, η₁, hη₁, hlevel⟩ := hlevel δ ⟨hδ0, hδ.1⟩ N₀ A₀ M₀
  choose Rl hRl htopnear using fun i => (hel i).top.exists_isNearBy_top (half_pos hη₁)
  choose bl hbl hfar using fun i => exists_norm_le_scale (hYl i).1.1
  obtain ⟨c₀, hc₀⟩ := Finite.exists_le fun i => 2 * √(Y i).card
  have hη : 0 < min (min ηl₀ ηc₀) (η₁ / (2 * (|c₀| + 1))) :=
    lt_min (lt_min hηl₀ hηc₀) (by positivity)
  refine ⟨N, A, M, _, hη, fun κ hκ => ?_⟩
  have hη1 : min (min ηl₀ ηc₀) (η₁ / (2 * (|c₀| + 1))) ≤ ηl₀ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : min (min ηl₀ ηc₀) (η₁ / (2 * (|c₀| + 1))) ≤ ηc₀ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : (|c₀| + 1) * min (min ηl₀ ηc₀) (η₁ / (2 * (|c₀| + 1))) ≤ η₁ / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
  generalize min (min ηl₀ ηc₀) (η₁ / (2 * (|c₀| + 1))) = η at hη hη1 hη2 hη3
  choose tl htl hcut using fun i => hcut i κ hκ
  obtain ⟨t₁, ht₁, hlevel⟩ := hlevel κ hκ
  obtain ⟨⟨tl₀, htl₀⟩, htl'⟩ := Finite.exists_ge fun i => (⟨tl i, htl i⟩ : Ioi (0 : ℝ))
  replace htl₀ : 0 < tl₀ := htl₀
  choose B hB using fun i => Finite.exists_le fun l => |(G.lower i).puncture l|
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => Rl i + bl i + |B i| + 1
  have hκ0 := hκ.1
  have ht0 : 0 < min (min tl₀ (κ * tl₀)) (min (t₁ / (|L| + 2)) κ) := by positivity
  refine ⟨_, ht0, fun q lam a μ φ ψ R hR hT hφ hψ hφ' hψ' => ?_⟩
  have ht1 : min (min tl₀ (κ * tl₀)) (min (t₁ / (|L| + 2)) κ) ≤ tl₀ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : min (min tl₀ (κ * tl₀)) (min (t₁ / (|L| + 2)) κ) ≤ κ * tl₀ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : min (min tl₀ (κ * tl₀)) (min (t₁ / (|L| + 2)) κ) * (|L| + 2) ≤ t₁ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : min (min tl₀ (κ * tl₀)) (min (t₁ / (|L| + 2)) κ) ≤ κ :=
    (min_le_right _ _).trans (min_le_right _ _)
  generalize min (min tl₀ (κ * tl₀)) (min (t₁ / (|L| + 2)) κ) = t at ht0 ht1 ht2 ht3 ht4 hT
  have hμ := hT.pos
  set T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec) := (R.frame, R.potential) with hTR
  -- the lower problems
  have htl i : t ≤ tl i := ht1.trans (htl' i)
  have hnear i : IsNearBy (scale (Y i)) {z | z ∉ Y i ∧ ‖z‖ ≤ 2 * (κ / lam i) ∧
      ∀ l, tl i ≤ ‖z - (G.lower i).puncture l‖} (ηl i) ((G.lower i).frame, (G.lower i).potential)
      (T.zoom (q (G.place i)) (lam i)) :=
    (hT.near_lower i).mono (fun z hz => ⟨hz.1, by
      have := hz.2.1
      rwa [← mul_div_assoc, le_div_iff₀' (hT.lam_pos i)] at this,
        fun l => (htl i).trans (hz.2.2 l)⟩) le_rfl hη.le
      ((one_mul η).trans_le (hη1.trans (hηl' i))) fun z _ => (one_mul _).ge
  have hends' i l : IsNearBy (scale {-Complex.I}) {z | μ / lam i * ‖z‖ ≤ 2 * κ} (ηl i)
      ((C (G.index i l)).frame, (C (G.index i l)).potential) ((T.zoom (q (G.place i)) (lam i)).zoom
        ((a (G.index i l) - q (G.place i)) / lam i) (μ / lam i)) := by
    rw [Coefficients.zoom_zoom, mul_div_cancel₀ _ (hT.lam_pos i).ne',
      mul_div_cancel₀ _ (hT.lam_pos i).ne', add_sub_cancel]
    refine (hT.near_end_lower i l).mono (fun z hz => ?_) le_rfl hη.le
      ((one_mul η).trans_le (hη1.trans (hηl' i))) fun z _ => (one_mul _).ge
    have h1 : μ / lam i * ‖z‖ ≤ 2 * κ := hz
    rwa [div_mul_eq_mul_div, div_le_iff₀ (hT.lam_pos i)] at h1
  have hl i := hcut i (fun l => (a (G.index i l) - q (G.place i)) / lam i) (μ / lam i) (κ / lam i)
    (ψ i) (T.zoom (q (G.place i)) (lam i)) (Coefficients.contDiff_zoom hR.contDiff_frame _ _)
    (Coefficients.contDiffOn_zoom hR.contDiffOn_potential _ (hT.lam_pos i).le)
    (div_pos hμ (hT.lam_pos i))
    ((div_le_iff₀ (hT.lam_pos i)).2 ((hT.le_lam i).trans
      (mul_le_mul_of_nonneg_right (htl i) (hT.lam_pos i).le)))
    (by
      rw [← mul_div_assoc, one_le_div (hT.lam_pos i), mul_comm]
      exact ((hT.lam_le i).trans ht2).trans (mul_le_mul_of_nonneg_left (htl' i) hκ0.le))
    (fun l => (hT.abs_sub_le_lower i l).trans (htl i)) (hnear i) (hends' i)
    (fun j z => ⟨(hψ' i j z).1.trans (hη1.trans (hηl' i)), (hψ' i j z).2⟩) (hψ i)
  -- the operators at the punctures where nothing hangs
  have hend j (hj : j ∉ range G.place) : IsNearBy (scale {-Complex.I}) {z | μ * ‖z‖ ≤ 2 * κ} η
      ((E j).frame, (E j).potential) (T.zoom (q j) μ) := by
    obtain ⟨l, rfl, -⟩ := G.existsUnique j hj
    rw [← hCE l hj, hT.eq_puncture l hj]
    exact hT.near_end l hj
  have hc j (hj : j ∉ range G.place) := hcap j (T.zoom (q j) μ) (κ / μ)
    ((one_le_div hμ).2 (hT.le.trans ht4)) (Coefficients.contDiff_zoom hR.contDiff_frame _ _)
    (Coefficients.contDiffOn_zoom hR.contDiffOn_potential _ hμ.le)
    ((hend j hj).mono (fun z hz => by
      have h1 : ‖z‖ ≤ 2 * (κ / μ) := hz
      rwa [← mul_div_assoc, le_div_iff₀' hμ] at h1) le_rfl hη.le
      ((one_mul η).trans_le (hη2.trans (hηc' j))) fun z _ => (one_mul _).ge)
  -- all pieces
  let D (i : Fin m) : EndProblem := .assembled (ψ i) (Q' i) (fun l => (C (G.index i l)).toProblem)
    (fun l => (a (G.index i l) - q (G.place i)) / lam i) (fun _ => μ / lam i)
    (Coefficients.cut (κ / lam i) (T.zoom (q (G.place i)) (lam i))
      ((E (G.place i)).frame, (E (G.place i)).potential))
  let W (j : Fin P.arity) : EndProblem :=
    let T' := Coefficients.cut (κ / μ) (T.zoom (q j) μ) ((E j).frame, (E j).potential)
    { (E j).toProblem with frame := T'.1, potential := T'.2 }
  let F : Fin P.arity → EndProblem × ℝ × ℤˣ :=
    Function.extend G.place (fun i => (D i, lam i, τ i)) fun j => (W j, μ, 1)
  have hF i : F (G.place i) = (D i, lam i, τ i) := G.place_strictMono.injective.extend_apply _ _ i
  have hF' {j} (hj : j ∉ range G.place) : F j = (W j, μ, 1) := Function.extend_apply' _ _ _ hj
  have hpiece j : (F j).1.IsComparable (E j) (r j) ∧ Even (F j).1.unknowns ∧
      (F j).1.HasSign (E j) (r j) (F j).2.2 ∧ (F j).1.IsPiece N₀ A₀ M₀ δ := by
    by_cases hj : j ∈ range G.place
    · obtain ⟨i, rfl⟩ := hj
      rw [hF, ← hrl i]
      refine ⟨(hl i).1, ?_, (hl i).2.1,
        (hl i).2.2.mono (hN₀ (.inl i)) (hA₀ (.inl i)) (hM₀ (.inl i))⟩
      change Even (_ + ∑ l : Fin (G.lower i).arity, 0)
      simpa using hevl i
    · rw [hF' hj]
      exact ⟨(hc j hj).1, Even.zero, (hc j hj).2.1,
        (hc j hj).2.2.mono (hN₀ (.inr j)) (hA₀ (.inr j)) (hM₀ (.inr j))⟩
  have htt : t ≤ t₁ := by nlinarith [abs_nonneg L]
  have hηη : η ≤ η₁ := by nlinarith [abs_nonneg c₀]
  have hpos j : 0 < (F j).2.1 := by
    by_cases hj : j ∈ range G.place
    · obtain ⟨i, rfl⟩ := hj
      exact (hF i).symm ▸ hT.lam_pos i
    · exact (hF' hj).symm ▸ hμ
  have hunf : P.IsUnfolded X E (fun j => (F j).1) q (fun j => (F j).2.1) κ t₁ η₁ T := by
    refine ⟨hpos, fun j => ?_, fun j => (hT.abs_sub_le j).trans htt, hT.near.mono
      (fun z hz => ⟨hz.1, fun j => htt.trans (hz.2 j)⟩) le_rfl hη.le (by rwa [one_mul])
      fun z _ => (one_mul _).ge, fun j => ?_, fun j => ?_⟩
    · by_cases hj : j ∈ range G.place
      · obtain ⟨i, rfl⟩ := hj
        exact (hF i).symm ▸ (hT.lam_le i).trans htt
      · exact (hF' hj).symm ▸ hT.le.trans htt
    · by_cases hj : j ∈ range G.place
      · obtain ⟨i, rfl⟩ := hj
        rw [hF]
        have h1 {z : ℂ} (hz : t₁ ≤ lam i * ‖z‖) : Rl i + bl i + |B i| + 1 ≤ ‖z‖ := by
          refine (hL i).trans ((le_abs_self L).trans ?_)
          have := hT.lam_pos i
          have h2 := mul_le_mul_of_nonneg_right (hT.lam_le i) (add_nonneg (abs_nonneg L) two_pos.le)
          have h3 : |L| + 2 ≤ ‖z‖ := le_of_mul_le_mul_left (by linarith) this
          linarith
        refine (((htopnear i).mono (fun z hz => ?_) le_rfl (half_pos hη₁).le (one_mul _).le
          fun z _ => (one_mul _).ge).trans ((hT.near_lower i).mono
            (fun z hz => ⟨?_, hz.2, fun l => ?_⟩) (le_add_of_nonneg_left (abs_nonneg c₀)) hη.le hη3
            fun z hz => ?_)
          fun z _ => norm_nonneg z).mono subset_rfl le_rfl (by positivity) (by
            rw [one_mul, add_halves]) fun z _ => (one_mul _).ge
        · show Rl i ≤ ‖z‖
          linarith [h1 hz.1, hbl i, abs_nonneg (B i)]
        · exact (hfar i z (by linarith [h1 hz.1, hRl i, abs_nonneg (B i)])).1
        · have h2 := norm_sub_norm_le z ((G.lower i).puncture l)
          rw [Complex.norm_real, Real.norm_eq_abs] at h2
          linarith [h1 hz.1, hRl i, hbl i, hB i l, le_abs_self (B i), hκ.2]
        · refine (hfar i z (by linarith [h1 hz.1, hRl i, abs_nonneg (B i)])).2.trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith [hc₀ i, le_abs_self c₀])
            (inv_nonneg.2 (Real.sqrt_nonneg _))
      · rw [hF' hj]
        refine (hend j hj).mono_inter (fun z hz => hz.1.2) one_le_two hη.le
          (by nlinarith [abs_nonneg c₀]) fun z hz => ?_
        have h1 : t₁ ≤ μ * ‖z‖ := hz.1.1
        have h2 := mul_le_mul_of_nonneg_right hT.le (add_nonneg (abs_nonneg L) two_pos.le)
        have h3 : |L| + 2 ≤ ‖z‖ := le_of_mul_le_mul_left (by linarith) hμ
        have h4 := norm_sub_norm_le z (-Complex.I)
        rw [norm_neg, Complex.norm_I] at h4
        rw [scale_singleton]
        linarith [abs_nonneg L]
    · by_cases hj : j ∈ range G.place
      · obtain ⟨i, rfl⟩ := hj
        exact (hF i).symm ▸ rfl
      · exact (hF' hj).symm ▸ rfl
  have himage j : ∀ k, (F j).1.image k ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
    by_cases hj : j ∈ range G.place
    · obtain ⟨i, rfl⟩ := hj
      rw [hF]
      exact EndProblem.assembled_image_mem (hψ i) (fun _ k => k.elim0)
        fun _ => div_pos hμ (hT.lam_pos i)
    · rw [hF' hj]
      exact fun k => k.elim0
  have key := hlevel (fun j => (F j).1) (fun j => (F j).2.2) q (fun j => (F j).2.1) φ T hpiece hunf
    (fun j z => ⟨(hφ' j z).1.trans hηη, (hφ' j z).2⟩) ⟨hR.1, hR.2, hR.3, hR.4⟩
    (EndProblem.assembled_image_mem hφ himage hpos)
  refine ⟨fun j => (F j).1, fun j => (F j).2.1, fun i => Coefficients.cut (κ / lam i)
    (T.zoom (q (G.place i)) (lam i)) ((E (G.place i)).frame, (E (G.place i)).potential),
    fun i => ⟨congrArg (·.2.1) (hF i), congrArg (·.1) (hF i)⟩,
    fun l hl => ⟨congrArg (·.2.1) (hF' hl), _, _,
      (congrArg (·.1) (hF' hl)).trans (by rw [hCE l hl])⟩, ?_⟩
  rwa [Fintype.prod_of_injective _ G.place_strictMono.injective τ (fun j => (F j).2.2)
    (fun j hj => congrArg (·.2.2) (hF' hj)) fun i => (congrArg (·.2.2) (hF i)).symm]

end KnotContact.DiscProblem

end
