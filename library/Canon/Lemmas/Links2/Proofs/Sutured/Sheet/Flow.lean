import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence

/-!
# A flow across a sheet

Near a sheet of a sutured piece there is a flow that raises the imaginary part of the sheet map at
unit speed, runs along the edge near the edge, and along the levels of the suture function near the
sutures.

## Main results

* `Published2.Links.Sutured.exists_sheetFlow`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff
open Canon Canon.Sutured

namespace Published2.Links.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Where the value of the sheet map is near one, the differentials of the imaginary part, of the
height and of the suture function are independent as far as these are small. -/
theorem exists_pos_independent (hφ : P.IsSheet φ) :
    ∃ η > 0, ∀ y ∈ P.side, |(φ y).im| ≤ η → 0 ≤ (φ y).re →
      0 < (φ y).re ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y) ∧
        (|P.height y| ≤ η → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun z => (P.height z, (φ z).im)) y) ∧
          (|P.sign y| ≤ η → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun z => (P.height z, P.sign z, (φ z).im)) y))) := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hu := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have key : ∀ x ∈ P.side, ∀ᶠ q in 𝓝 ((0 : ℝ), x), |(φ q.2).im| ≤ q.1 → 0 ≤ (φ q.2).re →
      0 < (φ q.2).re ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) q.2) ∧
        (|P.height q.2| ≤ q.1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun z => (P.height z, (φ z).im)) q.2) ∧
          (|P.sign q.2| ≤ q.1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun z => (P.height z, P.sign z, (φ z).im)) q.2))) := by
    intro x hx
    have hlim : ∀ {f : N → ℝ}, Continuous f → f x ≠ 0 → ∀ᶠ q in 𝓝 ((0 : ℝ), x),
        q.1 < |f q.2| := fun {f} hf h =>
      (continuous_fst.tendsto _).eventually_lt ((hf.abs.comp continuous_snd).tendsto _)
        (abs_pos.2 h)
    have hev : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        {g : N → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g x) →
          ∀ᶠ q in 𝓝 ((0 : ℝ), x), Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g q.2) := fun hg h =>
      (continuous_snd.tendsto _).eventually (eventually_surjective_mfderiv hg h)
    by_cases h1 : φ x = 1
    swap
    · have h0 : (φ x).im ≠ 0 ∨ (φ x).re < 0 := by
        by_contra! h
        exact h1 (hφ.eq_one_of_im_eq_zero hx h.1 h.2)
      rcases h0 with h0 | h0
      · filter_upwards [hlim hu.continuous h0] with q hq h
        exact absurd h hq.not_ge
      · filter_upwards [((hre.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually_lt_const h0]
          with q hq _ h
        exact absurd h hq.not_ge
    have hpos : ∀ᶠ q in 𝓝 ((0 : ℝ), x), 0 < (φ q.2).re :=
      ((hre.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually_const_lt (by simp [h1])
    have hA := hev hu (surjective_mfderiv_of_ne_zero (hφ.regular x hx h1))
    by_cases h0 : P.height x = 0
    swap
    · filter_upwards [hpos, hA, hlim hh.continuous h0] with q hq hqA hqh _ _
      exact ⟨hq, hqA, fun h => absurd h hqh.not_ge⟩
    have hB := hev (hh.prodMk_space hu) (hφ.transverse x h0 h1)
    by_cases hs : P.sign x = 0
    · filter_upwards [hpos, hA, hB, hev (hh.prodMk_space (hσ.prodMk_space hu))
        (hφ.transverse_sutures x h0 hs h1)] with q hq hqA hqB hqC _ _
      exact ⟨hq, hqA, fun _ => ⟨hqB, fun _ => hqC⟩⟩
    · filter_upwards [hpos, hA, hB, hlim hσ.continuous hs] with q hq hqA hqB hqs _ _
      exact ⟨hq, hqA, fun _ => ⟨hqB, fun h => absurd h hqs.not_ge⟩⟩
  obtain ⟨η, hη, hηP⟩ := exists_pos_forall_abs_le
    (P.isCompactSide.isCompact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun τ y => |(φ y).im| ≤ τ → 0 ≤ (φ y).re → 0 < (φ y).re ∧
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y) ∧
          (|P.height y| ≤ τ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
            (fun z => (P.height z, (φ z).im)) y) ∧
            (|P.sign y| ≤ τ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
              (fun z => (P.height z, P.sign z, (φ z).im)) y)))) key)
  exact ⟨η, hη, hηP η (abs_of_pos hη).le⟩

/-- **A flow across the sheet**: it raises the imaginary part at unit speed, keeps the edge, and on
the edge it keeps the suture function where that is small. -/
theorem exists_sheetFlow [T2Space N] [SigmaCompactSpace N] (hφ : P.IsSheet φ) :
    ∃ (G : ℝ → N → N) (Y : N → EuclideanSpace ℝ (Fin 3)) (a η : ℝ), IsFlowOf G Y ∧ 0 < a ∧ 0 < η ∧
      ∀ z ∈ P.side, |(φ z).im| ≤ a → 0 ≤ (φ z).re → ∀ τ, |τ| ≤ a →
        (φ (G τ z)).im = (φ z).im + τ ∧ 0 < (φ (G τ z)).re ∧
          (P.height (G τ z) = P.height z ∨ 0 < P.height z ∧ 0 < P.height (G τ z)) ∧
          (P.height z = 0 → P.sign (G τ z) = P.sign z ∨ η < P.sign z ∧ η < P.sign (G τ z) ∨
            P.sign z < -η ∧ P.sign (G τ z) < -η) := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hu := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  obtain ⟨η, hη, hind⟩ := exists_pos_independent hφ
  set C : Set N := P.side ∩ {x | |(φ x).im| ≤ η ∧ 0 ≤ (φ x).re}
  have hC : IsCompact C := P.isCompactSide.isCompact.inter_right
    ((isClosed_le hu.continuous.abs continuous_const).inter (isClosed_le continuous_const hre))
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y v = (1 : ℝ) ∧
      (|P.height y| < η → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ) ∧
        (|P.sign y| < η → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y v = (0 : ℝ)))}
  have hQ : ∀ y, Convex ℝ (Q y) := by
    intro y v hv w hw s t _ _ hst
    have key : ∀ {f : N → ℝ} {e : ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y w = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (s • v + t • w) = e := fun {f e} h1 h2 => by
      rw [map_add, map_smul, map_smul, h1, h2]
      exact (add_smul s t e).symm.trans (by rw [hst, one_smul])
    exact ⟨key hv.1 hw.1, fun h => ⟨key (hv.2 h).1 (hw.2 h).1,
      fun h' => key ((hv.2 h).2 h') ((hw.2 h).2 h')⟩⟩
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f y := fun hf y =>
    (hf y).mdifferentiableAt (by simp)
  have hpair : ∀ {f : N → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : N → V}
      {y : N}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g y →
      ∀ {v : TangentSpace (𝓡 3) y} {p : ℝ × V},
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun z => (f z, g z)) y v = p →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = p.1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, V) g y v = p.2 :=
    fun {f V _ _ g y} hf hg {v p} h => by
      have : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × V) (fun z => (f z, g z)) y
          ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y).prod (mfderiv (𝓡 3) 𝓘(ℝ, V) g y)) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact hf.hasMFDerivAt.prodMk hg.hasMFDerivAt
      rw [this.mfderiv] at h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨G, Y, V, hG, hV, hCV, hY⟩ := exists_flow_mem_of_local hC Q hQ fun x hx => by
    obtain ⟨-, h1, h2⟩ := hind x hx.1 hx.2.1 hx.2.2
    by_cases hxh : |P.height x| ≤ η
    swap
    · obtain ⟨U, Z, hU, hxU, -, hZ, hZv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        hu.contMDiffOn (mem_univ x) h1 (1 : ℝ)
      exact ⟨U ∩ {y | η < |P.height y|}, Z,
        hU.inter (isOpen_lt continuous_const hh.continuous.abs), ⟨hxU, not_le.1 hxh⟩,
        hZ.mono inter_subset_left, fun y hy => ⟨hZv y hy.1, fun h => absurd hy.2 h.not_gt⟩⟩
    by_cases hxs : |P.sign x| ≤ η
    · obtain ⟨U, Z, hU, hxU, -, hZ, hZv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space (hσ.prodMk_space hu)).contMDiffOn (mem_univ x) ((h2 hxh).2 hxs)
        ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      refine ⟨U, Z, hU, hxU, hZ, fun y hy => ?_⟩
      have h := hpair (hd hh y) (hd (hσ.prodMk_space hu) y) (hZv y hy)
      have h' := hpair (hd hσ y) (hd hu y) h.2
      exact ⟨h'.2, fun _ => ⟨h.1, fun _ => h'.1⟩⟩
    · obtain ⟨U, Z, hU, hxU, -, hZ, hZv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space hu).contMDiffOn (mem_univ x) (h2 hxh).1 ((0 : ℝ), (1 : ℝ))
      refine ⟨U ∩ {y | η < |P.sign y|}, Z,
        hU.inter (isOpen_lt continuous_const hσ.continuous.abs), ⟨hxU, not_le.1 hxs⟩,
        hZ.mono inter_subset_left, fun y hy => ?_⟩
      have h := hpair (hd hh y) (hd hu y) (hZv y hy.1)
      exact ⟨h.2, fun _ => ⟨h.1, fun h' => absurd hy.2 h'.not_gt⟩⟩
  obtain ⟨r, hr, hrP⟩ := exists_pos_forall_abs_le
    ((eventually_forall_mem_flow hG hC (hV.inter (isOpen_lt continuous_const hre))
      fun x hx => ⟨hCV hx, (hind x hx.1 hx.2.1 hx.2.2).1⟩).and <|
    (eventually_forall_abs_sub_lt hG hC hh.continuous (show 0 < η / 4 by positivity)).and
      (eventually_forall_abs_sub_lt hG hC hσ.continuous (show 0 < η / 4 by positivity)))
  refine ⟨G, Y, min r η, η / 4, hG, lt_min hr hη, by positivity, fun z hz hzu hzr τ hτ => ?_⟩
  have hzC : z ∈ C := ⟨hz, hzu.trans (min_le_right _ _), hzr⟩
  have hq : ∀ q ∈ uIcc 0 τ, G q z ∈ V ∧ 0 < (φ (G q z)).re ∧
      |P.height (G q z) - P.height z| < η / 4 ∧ |P.sign (G q z) - P.sign z| < η / 4 :=
    fun q hq => by
      obtain ⟨h1, h2, h3⟩ := hrP q
        ((abs_le_abs_of_mem_uIcc_zero hq).trans (hτ.trans (min_le_left _ _)))
      exact ⟨(h1 z hzC).1, (h1 z hzC).2, h2 z hzC, h3 z hzC⟩
  obtain ⟨-, hqr, hqh, hqs⟩ := hq τ right_mem_uIcc
  have hheight : P.height z ≤ η / 2 → P.height (G τ z) = P.height z := fun h => by
    rw [hG.apply_eq_add_mul hh (c := 0) fun q hq' => ?_, zero_mul, add_zero]
    obtain ⟨h1, -, h2, -⟩ := hq q hq'
    refine ((hY _ h1).2 ?_).1
    have h0 : 0 ≤ P.height z := hz
    rw [abs_lt] at h2 ⊢
    constructor <;> linarith
  refine ⟨?_, hqr, ?_, fun h0 => ?_⟩
  · rw [hG.apply_eq_add_mul (f := fun z => (φ z).im) hu (c := 1) fun q hq' => ?_, one_mul]
    exact (hY _ (hq q hq').1).1
  · rcases le_or_gt (P.height z) (η / 2) with h | h
    · exact Or.inl (hheight h)
    · rw [abs_lt] at hqh
      exact Or.inr ⟨by linarith, by linarith⟩
  · rcases le_or_gt |P.sign z| (η / 2) with h | h
    · left
      rw [hG.apply_eq_add_mul hσ (c := 0) fun q hq' => ?_, zero_mul, add_zero]
      obtain ⟨h1, -, h2, h3⟩ := hq q hq'
      refine ((hY _ h1).2 ?_).2 ?_
      · rw [h0, sub_zero] at h2
        linarith
      · rw [abs_le] at h
        rw [abs_lt] at h3 ⊢
        constructor <;> linarith
    · right
      rw [abs_lt] at hqs
      rcases lt_abs.1 h with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩

end Published2.Links.Sutured

end
