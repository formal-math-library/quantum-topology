/-
Signs for the long chords of thin knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockRings
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilySigns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LongNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestNumbers

/-!
# Signs of the long chords

The strips and the half turns of the long chords of thin knots are counted like those over rings.
So their numbers are known up to sign, and a change of signs that depends on the letters at the ends
of the chords makes them the same for all chords, if the number of half turns is not zero.

## Main result

* `KnotContact.Thin.KnotFamily.exists_longSigns`
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact.Thin

variable {n m M q : ℕ}

/-- The angle is slowed down near the slices, by less than half the distance of two slices. -/
private theorem exists_slowed_angle (hm : 0 < m) (θ : ℝ) :
    ∃ t : ℝ, t - Real.sin (4 * m * t) / (4 * m) = θ ∧ |t - θ| ≤ 1 / (4 * m) := by
  have hm' : (0 : ℝ) < 4 * m := by positivity
  have h1 (t : ℝ) : |Real.sin (4 * m * t) / (4 * m)| ≤ 1 / (4 * m) := by
    rw [abs_div, abs_of_pos hm']
    gcongr
    exact Real.abs_sin_le_one _
  have h2 : Continuous fun t : ℝ => t - Real.sin (4 * m * t) / (4 * m) := by fun_prop
  obtain ⟨t, ht, h3⟩ := intermediate_value_Icc (a := θ - 1 / (4 * m)) (b := θ + 1 / (4 * m))
    (by linarith [one_div_pos.2 hm']) h2.continuousOn (show θ ∈ _ from
      ⟨by linarith [(abs_le.1 (h1 (θ - 1 / (4 * m)))).1],
        by linarith [(abs_le.1 (h1 (θ + 1 / (4 * m)))).2]⟩)
  exact ⟨t, h3, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- Rings with the same places have the same radii and heights. -/
private theorem eq_of_forall_ringPlace_eq {b ε : ℝ} (hm : 0 < m) (hb : |b| < m) (hε : 0 < ε)
    {f g f' g' : ℝ → ℝ}
    (hf : IsConfLoop 1 (ripple m b (b ^ 2) fun _ : Fin 1 => f) (ripple m b 0 fun _ => g))
    (hf' : IsConfLoop 1 (ripple m b (b ^ 2) fun _ : Fin 1 => f') (ripple m b 0 fun _ => g'))
    {t η : ℝ} (h : ∀ θ, |θ - t| < η + Real.pi / (2 * m) →
      ringPlace m b ε f g θ = ringPlace m b ε f' g' θ) {θ : ℝ} (hθ : |θ - t| < η) :
    f θ = f' θ ∧ g θ = g' θ := by
  obtain ⟨u, hu, hu'⟩ := exists_slowed_angle hm θ
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 := h u <| by
    have h2 := abs_add_le (u - θ) (θ - t)
    rw [sub_add_sub_cancel] at h2
    have h3 : 1 / (4 * m) < Real.pi / (2 * m) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  obtain ⟨h2, -⟩ := ClosedBraid.cyl_eq_cyl (add_pos one_pos (mul_pos hε (hf.pos 0 u)))
    (add_pos one_pos (mul_pos hε (hf'.pos 0 u))) h1
  have h3 : 1 + b / m * Real.cos (2 * m * u) ≠ 0 := by
    have h4 : |b / m * Real.cos (2 * m * u)| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos hm']
      refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) ?_
      rwa [div_lt_one hm']
    linarith [(abs_lt.1 h4).1]
  simpa [ripple, hu, hε.ne', h3] using h2

/-- The signs of the two strips of a chord after a change of signs. -/
private theorem strip_signs {a b c d : ℤˣ} (h : (c * a : ℤ) + d * b = 0) :
    ((c * a * a : ℤˣ) : ℤ) * c = 1 ∧ ((c * a * b : ℤˣ) : ℤ) * d = -1 ∧ b = -(d * (c * a)) := by
  decide +revert

/-- **A local change of the signs of the long chords** makes the numbers of their strips and half
turns the same for all of them, if these depend on the letters at the ends of the chords. -/
theorem exists_isLocalSign
    {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
    {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q))}
    {H : ZMod (2 * (M * q)) → Option (Fin (n - 1) × Bool) → Option (Fin (n - 1) × Bool) →
      Fin n → Fin n → ℤˣ}
    {y : ZMod (2 * (M * q)) → Option (Fin (n - 1) × Bool) → Option (Fin (n - 1) × Bool) →
      Fin n → Fin n → Bool → ℤˣ} {k : ℤ}
    (hsum : ∀ β : Blocks n, β.IsClosed M → ∀ s i j,
      (y s (β.letter q s) (β.letter q (opposite s)) i j false *
          H s (β.letter q s) (β.letter q (opposite s)) i j : ℤ) +
        y s (β.letter q s) (β.letter q (opposite s)) i j true *
          H (s + 1) (β.letter q (s + 1)) (β.letter q (opposite (s + 1)))
            (β.renumber q (opposite s) i) (β.renumber q s j) = 0)
    (hlong : ∀ β : Blocks n, β.IsClosed M → ∀ s i j v, wordCount [β.long q s i j v]
      (β.flatClass (.e s i j) [β.long q s i j v]) (flat β (.e s i j)) =
        y s (β.letter q s) (β.letter q (opposite s)) i j v)
    (hturn : ∀ β : Blocks n, β.IsClosed M → ∀ σ υ i, wordCount [] (turnClass σ υ)
      (half β σ (.c (restSlice (M * q) σ) i i)) = H (restSlice (M * q) σ)
        (β.letter q (restSlice (M * q) σ)) (β.letter q (opposite (restSlice (M * q) σ))) i i * k) :
    ∃ S : Blocks n → SlicedChord n (M * q) → ℤˣ, IsLocalSign S ∧
      (∀ β x, ¬ x.IsLong → S β x = 1) ∧ ∀ β : Blocks n, β.IsClosed M →
        (∀ s i j v, wordCount [β.long q s i j v] (β.flatClass (.e s i j) [β.long q s i j v])
          (changeSigns (S β) (flat β) (.e s i j)) = if v then -1 else 1) ∧
        ∀ σ υ i, wordCount [] (turnClass σ υ)
          (changeSigns (S β) (half β σ) (.c (restSlice (M * q) σ) i i)) = k := by
  let S (β : Blocks n) : SlicedChord n (M * q) → ℤˣ
    | .a _ _ | .b _ _ => 1
    | .c s i j => H s (β.letter q s) (β.letter q (opposite s)) i j
    | .e s i j => y s (β.letter q s) (β.letter q (opposite s)) i j false *
        H s (β.letter q s) (β.letter q (opposite s)) i j
  have hS (β : Blocks n) (x : SlicedChord n (M * q)) (hx : ¬ x.IsLong) : S β x = 1 := by
    cases x <;> first | rfl | exact (hx trivial).elim
  refine ⟨S, ⟨fun β β' _ _ x hx => (hS β x hx).trans (hS β' x hx).symm,
    fun β β' hβ hβ' s hs hs' i j x hx => ?_⟩, hS, fun β hβ => ⟨fun s i j v => ?_, fun σ υ i => ?_⟩⟩
  · obtain rfl | rfl | rfl := hx
    · simp only [S, hs, hs']
    · simp only [S, hs, hs']
    · have h1 := (strip_signs (hsum β' hβ' s i j)).2.2
      rw [Blocks.renumber, Blocks.renumber, ← hs, ← hs'] at h1
      exact (strip_signs (hsum β hβ s i j)).2.2.trans h1.symm
  · have h3 := strip_signs (hsum β hβ s i j)
    rw [wordCount_changeSigns, hlong β hβ s i j v, List.map_singleton, List.prod_singleton]
    cases v
    exacts [h3.1, h3.2.1]
  · rw [wordCount_changeSigns, hturn β hβ σ υ i]
    simp [S, ← mul_assoc, ← Units.val_mul]

namespace KnotFamily

/-- **Over the resting half** the strands of thin knots are round. -/
private theorem eventually_ringPlace_eq (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ {T : KnotFamily n M q} {ε : ℝ},
      T.IsThin δ b ε → ∀ {β : Blocks n}, β.IsClosed M → ∀ {i : Fin n},
      IsConfLoop 1 (ripple (M * q) b (b ^ 2) fun _ : Fin 1 => fun _ => n ^ 2 - i ^ 2)
        (ripple (M * q) b 0 fun _ => fun _ => -i) →
      ∀ (σ : ℤˣ), ∀ x ∈ Icc (-(10 * (Real.pi / (2 * (M * q : ℕ)))))
        (Real.pi + 10 * (Real.pi / (2 * (M * q : ℕ)))),
        ringPlace (M * q) b ε (fun _ => n ^ 2 - i ^ 2) (fun _ => -i)
            (wideAngle (opposite (restSlice (M * q) σ)) + σ * x) =
          place δ b ε β (opposite (restSlice (M * q) σ)) (σ * x) i := by
  filter_upwards [Blocks.exists_rest n hM hδ b 6, eventually_gt_atTop 0] with q hrest hq T ε hT β hβ
    i hf
  have hm : 0 < M * q := Nat.mul_pos hM hq
  have hw : 0 < Real.pi / (2 * (M * q : ℕ)) := by positivity
  have h0 : wideAngle (0 : ZMod (2 * (M * q))) = 2 * (Real.pi / (2 * (M * q : ℕ))) := by
    rw [wideAngle, ZMod.val_zero]
    push_cast
    ring
  have h1 (x : ℝ) (hx : x ∈ Icc (-(10 * (Real.pi / (2 * (M * q : ℕ)))))
      (Real.pi + 10 * (Real.pi / (2 * (M * q : ℕ))))) :
      ringPlace (M * q) b ε (fun _ => n ^ 2 - i ^ 2) (fun _ => -i)
          (wideAngle ((M * q : ℕ) : ZMod (2 * (M * q))) + x) =
        place δ b ε β ((M * q : ℕ) : ZMod (2 * (M * q))) x i := by
    rw [place, strandAt_natCast hm, wideAngle_natCast hm, h0]
    have h2 := hrest β _ _ hβ.length_eq rfl rfl
      (2 * (Real.pi / (2 * (M * q : ℕ))) + Real.pi + x) ⟨?_, ?_⟩ ((β.slot M)⁻¹ i)
    · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
      have h3 := congrArg Complex.re h2
      have h4 := congrArg Complex.im h2
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        ← Nat.cast_pow, Complex.natCast_re, Complex.natCast_im] at h3 h4
      generalize 2 * (Real.pi / (2 * (M * q : ℕ))) + Real.pi + x = θ at h3 h4 ⊢
      rw [ringPlace, point, point]
      generalize ripple (M * q) b (b ^ 2) (β.radius δ) _ θ = r at h3 ⊢
      generalize ripple (M * q) b 0 (β.height δ) _ θ = z at h4 ⊢
      push_cast at h3 h4
      simp only [ripple]
      push_cast
      congr 2
      · linear_combination -ε * h3
      · linear_combination -ε * h4
    · have h5 : (6 : ℕ) * Real.pi / (M * q : ℕ) = 12 * (Real.pi / (2 * (M * q : ℕ))) := by
        push_cast
        ring
      linarith [hx.1]
    · have h5 : (6 : ℕ) * Real.pi / (M * q : ℕ) = 12 * (Real.pi / (2 * (M * q : ℕ))) := by
        push_cast
        ring
      linarith [hx.2]
  have h2 : restSlice (M * q) 1 = 0 := if_pos rfl
  have h3 : opposite (0 : ZMod (2 * (M * q))) = ((M * q : ℕ) : ZMod (2 * (M * q))) := zero_add _
  intro σ x hx
  obtain rfl | rfl := Int.units_eq_one_or σ
  · rw [h2, h3, Units.val_one, Int.cast_one, one_mul]
    exact h1 x hx
  · have h4 := place_opposite_restSlice hT hβ hm 1 i (-x)
    have h5 : opposite (restSlice (M * q) (-1)) = 0 := by
      rw [restSlice, if_neg (by decide), opposite, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]
    rw [h2, h3, Units.val_one, Int.cast_one, one_mul] at h4
    rw [h5, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, ← h4, ← h1 _
      ⟨by linarith [hx.2], by linarith [hx.1]⟩, wideAngle_natCast hm, ← ringPlace_add hf _ _ 1]
    congr 1
    push_cast
    ring

/-- **The signs of the long chords of thin knots** for structures near the model. -/
theorem exists_longSigns (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2)) :
    ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q,
      T.IsThin δ b ε → T.IsGeneral →
      ∀ cap : ∀ K : SpaceKnot, ReebChord K → EndOperator, IsUniformCapping cap modelStructure →
      ∃ J flat half, T.IsApproximation (fun β => cap (T.knot β)) J flat half ∧ ∀ᶠ j in atTop,
        (∀ β : Blocks n, β.IsClosed M → ∀ s i i' v, IsUnit (wordCount [β.long q s i i' v]
          (β.flatClass (.e s i i') [β.long q s i i' v]) (flat j β (.e s i i')))) ∧
        ∃ k : ℤ, (∀ β : Blocks n, β.IsClosed M → ∀ σ i, ∃ κ : ℤˣ, ∀ υ, wordCount [] (turnClass σ υ)
            (half j β σ (.c (restSlice (M * q) σ) i i)) = κ * k) ∧
          (k ≠ 0 → ∃ S : Blocks n → SlicedChord n (M * q) → ℤˣ, IsLocalSign S ∧
            (∀ β x, ¬ x.IsLong → S β x = 1) ∧
            ∀ β : Blocks n, β.IsClosed M →
              (∀ s i i' v, wordCount [β.long q s i i' v]
                (β.flatClass (.e s i i') [β.long q s i i' v])
                  (changeSigns (S β) (flat j β) (.e s i i')) = if v then -1 else 1) ∧
              ∀ σ υ i, wordCount [] (turnClass σ υ)
                (changeSigns (S β) (half j β σ) (.c (restSlice (M * q) σ) i i)) = k) := by
  obtain ⟨C, hC1, hC⟩ := Blocks.exists_isRing (n := n) hM hδ 6
  refine ⟨1 + 2 * C, fun b hb => ?_⟩
  have hMq : Tendsto (fun q => M * q) atTop atTop := tendsto_id.const_mul_atTop' hM
  filter_upwards [hC, hMq.eventually (exists_ringCounts hC1 hb), eventually_wordCount_eq n hM hδ b,
    eventually_gt_atTop 0, eventually_ringPlace_eq n hM hδ b,
    hMq.eventually (eventually_isSliced_of_isRing hb),
    (tendsto_natCast_atTop_atTop.comp hMq).eventually_gt_atTop |b|] with q ⟨f, g, hfg⟩ hrings hnum
      hq hrest hsl hbq
  have hm : 0 < M * q := Nat.mul_pos hM hq
  have : NeZero (2 * (M * q)) := ⟨by omega⟩
  -- the rings
  let ι : Type := (ZMod (2 * (M * q)) × Option (Fin (n - 1) × Bool) × Option (Fin (n - 1) × Bool) ×
    Fin n × Fin n) ⊕ Fin n
  let F : ι → ℝ → ℝ := Sum.elim (fun x => f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    fun i _ => n ^ 2 - i ^ 2
  let G : ι → ℝ → ℝ := Sum.elim (fun x => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) fun i _ => -i
  have hFG (x : ι) : IsRing C (F x) (G x) := by
    obtain x | i := x
    · exact (hfg _ _ _ _ _).1
    · have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      refine ⟨contDiff_const, contDiff_const, fun θ => ?_, fun θ => ?_, fun _ => rfl, fun _ => rfl⟩
      · have h3 : (1 : ℝ) ≤ n ^ 2 - i ^ 2 := by nlinarith [(i : ℕ).cast_nonneg (α := ℝ)]
        exact one_le_mul_of_one_le_of_one_le hC1 h3
      · simp [F, zero_le_one.trans hC1]
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  filter_upwards [(eventually_all_finite hfin).2 fun β _ => eventually_imp_distrib_left.2
    fun hβ : β.IsClosed M => eventually_all.2 fun x : ι => hnum hβ (hsl (hFG x)), hrings hFG,
    self_mem_nhdsWithin] with ε h1 ⟨κ, hκ, K, p, e, N, hgen, hN, hcounts⟩ (hε : 0 < ε) T hT hgenT
      cap hcap
  -- structures for all knots
  have hfin' : Finite {β : Blocks n // β.IsClosed M} :=
    (hfin.subset fun β hβ => hβ.length_eq).to_subtype
  obtain ⟨J, hJ, hreg⟩ := exists_isRegularStructure
    (K := Sum.elim K fun β : {β : Blocks n // β.IsClosed M} => T.knot β)
    (p := Sum.elim p fun β => T.base β)
    (Sum.forall.2 ⟨fun k => (hgen k).1, fun β => (hgenT β β.2).1⟩)
    (Sum.forall.2 ⟨fun k => (hgen k).2.1, fun β => (hgenT β β.2).2.1⟩)
    (Sum.forall.2 ⟨fun k => (hgen k).2.2, fun β =>
      ⟨fun s => ((hgenT β β.2).2.2 s).trans (by norm_num),
        (hT.norm_base_le β β.2).trans_lt (by norm_num)⟩⟩)
  have hcapT := hcap.isCapping isCylindrical_modelStructure (T := T) fun β hβ => (hgenT β hβ).1
  have hcapK (j k) : IsStandardRegular (K k) (J j) ∧ ∀ c : ReebChord (K k),
      ∃ C : FramedCapping (J j) c, C.toEndOperator = cap _ c := by
    refine ⟨(hreg j (.inl k)).1, fun c => ?_⟩
    obtain ⟨C, hC⟩ := hcap.exists_eq (nonempty_framedCapping isCylindrical_modelStructure
      (hgen k).1 c)
    exact hC ▸ (hreg j (.inl k)).2 C
  choose flat half hd using fun j => IsCapping.exists_isDifferential (J := J j)
    ⟨fun β hβ c => by
      obtain ⟨C, hC⟩ := hcapT.exists_eq β hβ c
      exact hC ▸ (hreg j (.inr ⟨β, hβ⟩)).2 C, hcapT.carry⟩ hT (fun β hβ => (hgenT β hβ).1)
    fun β hβ => (hreg j (.inr ⟨β, hβ⟩)).1
  refine ⟨J, flat, half, ⟨hJ, hd⟩, ?_⟩
  filter_upwards [eventually_all.2 fun β : {β : Blocks n // β.IsClosed M} => eventually_all.2
    fun x => h1 β β.2.length_eq β.2 x T hT (hgenT β β.2).1
      (fun s => ((hgenT β β.2).2.2 s).le.trans (by norm_num)) (hN x) hcap ⟨hJ, hd⟩
        fun j => hcapK j _, hcounts hcap hJ hcapK] with j hnum ⟨k, H, y, hH, hk⟩
  -- the ring along the ends of a long chord
  let R (β : Blocks n) (s : ZMod (2 * (M * q))) (i i' : Fin n) : ι :=
    .inl (s, β.letter q s, β.letter q (opposite s), i, i')
  let P (x : ι) : ℝ → Space := ringPlace (M * q) b ε (F x) (G x)
  have hw : 0 < Real.pi / (2 * (M * q : ℕ)) := by positivity
  have hR {β : Blocks n} (hβ : β.IsClosed M) (s i i') (x : ℝ)
      (hx : |x| ≤ 12 * (Real.pi / (2 * (M * q : ℕ)))) :
      P (R β s i i') (wideAngle s + x) = place δ b ε β s x i' ∧
        P (R β s i i') (wideAngle (opposite s) + x) = place δ b ε β (opposite s) x i :=
    (hfg s _ _ i i').2 b ε β hβ.length_eq rfl rfl x (hx.trans (le_of_eq (by push_cast; ring)))
  have hlong {β : Blocks n} (hβ : β.IsClosed M) (s i i') := (hnum ⟨β, hβ⟩ _ (hH (R β s i i'))).1
    s i i' fun x hx => hR hβ s i i' x (hx.trans (by
      have h2 : 2 * Real.pi / (M * q : ℕ) = 4 * (Real.pi / (2 * (M * q : ℕ))) := by ring
      linarith))
  have hrest' {β : Blocks n} (hβ : β.IsClosed M) (i : Fin n) :=
    hrest hT hβ (hsl (hFG (.inr i))).toIsConfLoop
  have hturn {β : Blocks n} (hβ : β.IsClosed M) (σ i) := (hnum ⟨β, hβ⟩ _ (hH (.inr i))).2 σ i
    fun x hx => hrest' hβ i σ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨fun β hβ s i i' v => hlong hβ s i i' v ▸ (y _ s v).isUnit, k,
    fun β hβ σ i => ⟨H (.inr i) _, fun υ => hturn hβ σ i υ⟩, fun hk0 => ?_⟩
  obtain ⟨hsum, hloc⟩ := hk hk0
  -- the sign at a slice sees only the strands near its ends
  have hP (x θ) (k : ℤ) : P x (θ + k * (2 * Real.pi)) = P x θ :=
    ringPlace_add (hsl (hFG x)).toIsConfLoop ε θ k
  replace hloc (x x' : ι) (s) (h : ∀ a, |a| ≤ 10 * (Real.pi / (2 * (M * q : ℕ))) →
      P x (wideAngle s + a) = P x' (wideAngle s + a) ∧
        P x (wideAngle (opposite s) + a) = P x' (wideAngle (opposite s) + a)) :
      H x s = H x' s := by
    have h2 : 4 * Real.pi / (M * q : ℕ) + Real.pi / (2 * (M * q : ℕ)) =
      9 * (Real.pi / (2 * (M * q : ℕ))) := by ring
    have h3 : narrowAngle s = wideAngle s - Real.pi / (2 * (M * q : ℕ)) := by
      rw [narrowAngle, wideAngle]
      ring
    obtain ⟨k₀, hk₀⟩ := exists_wideAngle_opposite hm s (-1)
    refine hloc x x' s fun θ hθ => hθ.elim (fun hθ => ?_) fun hθ => ?_
    · refine eq_of_forall_ringPlace_eq hm hbq hε (hsl (hFG x)).toIsConfLoop
        (hsl (hFG x')).toIsConfLoop (fun θ hθ => ?_) hθ
      rw [h2, h3, abs_lt] at hθ
      have h4 := (h (θ - wideAngle s) (abs_le.2 ⟨by linarith, by linarith⟩)).1
      rwa [add_sub_cancel] at h4
    · refine eq_of_forall_ringPlace_eq hm hbq hε (hsl (hFG x)).toIsConfLoop
        (hsl (hFG x')).toIsConfLoop (fun θ hθ => ?_) hθ
      rw [h2, h3, abs_lt] at hθ
      have h4 := (h (θ - (wideAngle s + Real.pi)) (abs_le.2 ⟨by linarith, by linarith⟩)).2
      have h5 : wideAngle (opposite s) + (θ - (wideAngle s + Real.pi)) =
          θ + k₀ * (2 * Real.pi) := by
        push_cast at hk₀
        linarith
      rwa [h5, hP, hP] at h4
  have hnext {β : Blocks n} (hβ : β.IsClosed M) (s i i') :
      H (R β (s + 1) (β.renumber q (opposite s) i) (β.renumber q s i')) (s + 1) =
        H (R β s i i') (s + 1) := by
    have h2 : opposite (s + 1) = opposite s + 1 := add_right_comm s 1 _
    have h3 : Real.pi / (M * q : ℕ) = 2 * (Real.pi / (2 * (M * q : ℕ))) := by ring
    have key (t : ZMod (2 * (M * q))) (x : ι) (j : Fin n) (a : ℝ)
        (h : P x (wideAngle t + (a + Real.pi / (M * q : ℕ))) =
          place δ b ε β t (a + Real.pi / (M * q : ℕ)) j) :
        P x (wideAngle (t + 1) + a) = place δ b ε β (t + 1) a (β.renumber q t j) := by
      obtain ⟨k₁, hk₁⟩ := exists_wideAngle_add_one hm t
      rw [← place_next hT hβ t hm, add_sub_cancel_right] at h
      have h4 : wideAngle (t + 1) + a =
          wideAngle t + (a + Real.pi / (M * q : ℕ)) + k₁ * (2 * Real.pi) := by
        rw [hk₁]
        ring
      rw [h4, hP, h]
    refine hloc _ _ _ fun a ha => ?_
    have h4 := hR hβ s i i' (a + Real.pi / (M * q : ℕ)) (abs_le.2
      ⟨by linarith [(abs_le.1 ha).1], by linarith [(abs_le.1 ha).2]⟩)
    have h5 := hR hβ (s + 1) (β.renumber q (opposite s) i) (β.renumber q s i') a (by linarith)
    rw [h5.1, h5.2, h2, key s _ _ a h4.1, key (opposite s) _ _ a h4.2]
    exact ⟨rfl, rfl⟩
  refine exists_isLocalSign (H := fun s o o' i i' => H (.inl (s, o, o', i, i')) s)
    (y := fun s o o' i i' => y (.inl (s, o, o', i, i')) s) (fun β hβ s i i' => ?_)
    (fun β hβ => hlong hβ) fun β hβ σ υ i => (hturn hβ σ i υ).trans ?_
  · have h2 := hsum (R β s i i') s
    rwa [← hnext hβ s i i'] at h2
  · have h2 : H (.inr i) (restSlice (M * q) σ) =
        H (R β (restSlice (M * q) σ) i i) (restSlice (M * q) σ) := by
      refine (hloc _ _ _ fun a ha => ?_).symm
      have hσ (a : ℝ) : ((σ : ℤ) : ℝ) * (σ * a) = a := by
        obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
      have hσa : |((σ : ℤ) : ℝ) * a| = |a| := by
        obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
      have h2 := hR hβ (restSlice (M * q) σ) i i a (by linarith)
      rw [← hσa, abs_le] at ha
      have h3 := hrest' hβ i σ (Real.pi + σ * a)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h4 := hrest' hβ i σ (σ * a) ⟨by linarith, by linarith [Real.pi_pos]⟩
      obtain ⟨k₀, hk₀⟩ := exists_wideAngle_opposite hm (restSlice (M * q) σ) σ
      rw [hσ] at h4
      rw [mul_add, hσ, place_opposite_restSlice hT hβ hm, ← add_assoc, hk₀, add_right_comm] at h3
      exact ⟨h2.1.trans (h3.symm.trans (hP (.inr i) _ k₀)), h2.2.trans h4.symm⟩
    rw [h2]

end KnotFamily

end KnotContact.Thin

end
