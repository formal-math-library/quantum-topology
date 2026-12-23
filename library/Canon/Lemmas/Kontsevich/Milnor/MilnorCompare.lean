/-
The Milnor sides of two string links with the same end points, compared.
-/
import Canon.Lemmas.GroupTheory.MagnusCompare
import Canon.Lemmas.Kontsevich.MilnorFiniteType.MorseHom
import Canon.Lemmas.Kontsevich.Milnor.MilnorCompareAlgebra
import Canon.Lemmas.Kontsevich.Milnor.MilnorSide

/-!
# The Milnor sides of two string links

Let `T` and `T'` be Morse string links with the same end points, with solutions `Θ` and `Θ'` of
the Wirtinger–KZ systems of pictures of them.  The connections of the two systems agree on the top
faces, and on the bottom faces they differ by the series at the bottom ends.  This file shows that
these series agree up to the degree `k + 1` exactly when the Magnus expansions of words which
represent the zero-framed longitudes agree up to the degree `k`.  Unlike
`Kontsevich.Milnor.StringPicture.IsHolonomy.component_bottomValue`, it assumes nothing on the
words.

## Main results

* `Kontsevich.Milnor.StringPicture.IsHolonomy.hol_wallLoop_top_eq`: the holonomies of the
  loops around the walls in the top faces agree.
* `Kontsevich.Milnor.StringPicture.IsHolonomy.bottomValue_sub_mem_degreeGE_iff`: the comparison.
-/

open Set unitInterval GradedCompletion FreeAlgebra

noncomputable section

namespace Kontsevich

namespace Milnor

open TangleB

variable {m : ℕ} {M M' : StringPicture m} {T T' : TangleB m 0} {p : Fin m → ℝ}
  {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} {Θ' : Fin M'.c → ℝ → List (Fin m) → ℂ}
  {κ κ' : Type*}
  {c : Topology.LocalPrimitives κ ↥T.complement (GradedCompletion (gradedPart ℂ (Fin m)))ˣ}
  {c' : Topology.LocalPrimitives κ' ↥T'.complement (GradedCompletion (gradedPart ℂ (Fin m)))ˣ}

/-- A difference of two series has no terms of degree less than `n` exactly when their
coefficients on the words shorter than `n` agree. -/
theorem sub_mem_degreeGE_iff_seriesCoeff {n : ℕ}
    {u v : GradedCompletion (gradedPart ℂ (Fin m))} :
    u - v ∈ degreeGE (gradedPart ℂ (Fin m)) n ↔
      ∀ w : List (Fin m), w.length < n → seriesCoeff u w = seriesCoeff v w := by
  simp only [mem_degreeGE, map_sub, sub_eq_zero]
  exact ⟨fun h w hw => component_eq_component_iff_seriesCoeff.1 (h _ hw) w rfl,
    fun h d hd => component_eq_component_iff_seriesCoeff.2 fun w hw => h w (hw ▸ hd)⟩

namespace StringPicture

namespace IsHolonomy

/-- Segments with the same horizontal end points in the bottom faces of two string links have
holonomies which agree to the order `n`, if the series at the bottom ends do. -/
theorem holAgree_bottom_bottom (hc : M.IsHolonomy T p Θ c) (hc' : M'.IsHolonomy T' p Θ' c')
    (hT : T.IsStringLink p) (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {n : ℕ}
    (hr : ∀ l w, w.length ≤ n → M.bottomValue Θ l w = M'.bottomValue Θ' l w)
    {x y x' y' : ℝ × ℝ × ℝ}
    (h : ∀ t : I, segPoint x y t ∈ T.complement) (h' : ∀ t : I, segPoint x' y' t ∈ T'.complement)
    (hx : x.2.2 = 0) (hy : y.2.2 = 0) (hx' : x'.2.2 = 0) (hy' : y'.2.2 = 0)
    (e₁ : x.1 = x'.1) (e₂ : x.2.1 = x'.2.1) (e₃ : y.1 = y'.1) (e₄ : y.2.1 = y'.2.1) :
    HolAgree c p (M.bottomValue Θ) (M'.bottomValue Θ') n (segPath x y h) (seriesCoeff
      (c'.hol (segPath x' y' h') : GradedCompletion (gradedPart ℂ (Fin m)))) := by
  obtain ⟨G, hG, hG1⟩ := hc.bottom x y h hx hy
  obtain ⟨G', hG', hG1'⟩ := hc'.bottom x' y' h' hx' hy'
  rw [← faceRate_congr p (M'.bottomValue Θ') e₁ e₂ e₃ e₄] at hG'
  have e : seriesCoeff
      (c'.hol (segPath x' y' h') : GradedCompletion (gradedPart ℂ (Fin m))) = G' 1 :=
    funext fun w => (hG1' w).symm
  rw [e]
  exact holAgree_segPath h (fun l s hs => hT.planePhase_ne_zero_of_mem_complement_face l
    (h ⟨s, hs⟩) (Or.inl (segPoint_height hx hy s))) hG hG1 hG' hb0 hr

/-- The holonomies of the loops around the walls in the top faces of two string links with the
same end points agree. -/
theorem hol_wallLoop_top_eq (hc : M.IsHolonomy T p Θ c) (hc' : M'.IsHolonomy T' p Θ' c')
    (hT : T.IsStringLink p) (hT' : T'.IsStringLink p)
    (hz : T.height ∈ Icc (0 : ℝ) T.height) (hz' : T'.height ∈ Icc (0 : ℝ) T'.height) :
    (c.hol (T.wallLoop T.height hz) : GradedCompletion (gradedPart ℂ (Fin m))) =
      c'.hol (T'.wallLoop T'.height hz') := by
  refine seriesCoeff_injective ?_
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := T.exists_wallLoop_eq T.height hz
  obtain ⟨h₁', h₂', h₃', h₄', h₅', e'⟩ := T'.exists_wallLoop_eq T'.height hz'
  have hW : T'.width = T.width := by rw [hT.1, hT'.1]
  have hw : T'.width / 2 = T.width / 2 := by rw [hW]
  rw [e, e']
  refine ((seriesCoeff_hol_trans₅ _ _ _ _ _).trans ?_).trans
    (seriesCoeff_hol_trans₅ _ _ _ _ _).symm
  exact congrArg₂ wordMul (hc.seriesCoeff_hol_top_eq hc' hT hw rfl h₁ h₁')
    (congrArg₂ wordMul (hc.seriesCoeff_hol_top_eq hc' hT rfl rfl h₂ h₂')
      (congrArg₂ wordMul (hc.seriesCoeff_hol_top_eq hc' hT rfl hW h₃ h₃')
        (congrArg₂ wordMul (hc.seriesCoeff_hol_top_eq hc' hT hW hW h₄ h₄')
          (hc.seriesCoeff_hol_top_eq hc' hT hW hw h₅ h₅'))))

/-- The meridian loops of the bottom faces of two string links with the same end points have
holonomies which agree to the order `n`, if the series at the bottom ends do. -/
theorem holAgree_meridianLoopBottom_meridianLoopBottom (hc : M.IsHolonomy T p Θ c)
    (hc' : M'.IsHolonomy T' p Θ' c') (hT : T.IsStringLink p) (hT' : T'.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {n : ℕ}
    (hr : ∀ l w, w.length ≤ n → M.bottomValue Θ l w = M'.bottomValue Θ' l w) (j : Fin m) :
    HolAgree c p (M.bottomValue Θ) (M'.bottomValue Θ') n (hT.meridianLoopBottom j) (seriesCoeff
      (c'.hol (hT'.meridianLoopBottom j) : GradedCompletion (gradedPart ℂ (Fin m)))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := hT.exists_meridianLoopBottom_eq j
  obtain ⟨h₁', h₂', h₃', h₄', h₅', e'⟩ := hT'.exists_meridianLoopBottom_eq j
  have hw : T.width / 2 = T'.width / 2 := by rw [hT.1, hT'.1]
  have key :=
    (hc.holAgree_bottom_bottom hc' hT hb0 hr h₁ h₁' rfl rfl rfl rfl hw rfl rfl rfl).trans
    hc.seriesCoeff_hol_nil
    ((hc.holAgree_bottom_bottom hc' hT hb0 hr h₂ h₂' rfl rfl rfl rfl rfl rfl rfl rfl).trans
      hc.seriesCoeff_hol_nil
      ((hc.holAgree_bottom_bottom hc' hT hb0 hr h₃ h₃' rfl rfl rfl rfl rfl rfl rfl rfl).trans
        hc.seriesCoeff_hol_nil
        ((hc.holAgree_bottom_bottom hc' hT hb0 hr h₄ h₄' rfl rfl rfl rfl rfl rfl rfl rfl).trans
          hc.seriesCoeff_hol_nil
          (hc.holAgree_bottom_bottom hc' hT hb0 hr h₅ h₅' rfl rfl rfl rfl rfl rfl hw rfl))))
  rw [← seriesCoeff_hol_trans₅] at key
  rw [e, e']
  exact key

/-- The loops around the walls in the bottom faces of two string links with the same end points
have holonomies which agree to the order `n`, if the series at the bottom ends do. -/
theorem holAgree_wallLoop_bottom_bottom (hc : M.IsHolonomy T p Θ c)
    (hc' : M'.IsHolonomy T' p Θ' c') (hT : T.IsStringLink p) (hT' : T'.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {n : ℕ}
    (hr : ∀ l w, w.length ≤ n → M.bottomValue Θ l w = M'.bottomValue Θ' l w)
    (hz : (0 : ℝ) ∈ Icc (0 : ℝ) T.height) (hz' : (0 : ℝ) ∈ Icc (0 : ℝ) T'.height) :
    HolAgree c p (M.bottomValue Θ) (M'.bottomValue Θ') n (T.wallLoop 0 hz) (seriesCoeff
      (c'.hol (T'.wallLoop 0 hz') : GradedCompletion (gradedPart ℂ (Fin m)))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := T.exists_wallLoop_eq 0 hz
  obtain ⟨h₁', h₂', h₃', h₄', h₅', e'⟩ := T'.exists_wallLoop_eq 0 hz'
  have hw : T.width / 2 = T'.width / 2 := by rw [hT.1, hT'.1]
  have hW : T.width = T'.width := by rw [hT.1, hT'.1]
  have key :=
    (hc.holAgree_bottom_bottom hc' hT hb0 hr h₁ h₁' rfl rfl rfl rfl hw rfl rfl rfl).trans
    hc.seriesCoeff_hol_nil
    ((hc.holAgree_bottom_bottom hc' hT hb0 hr h₂ h₂' rfl rfl rfl rfl rfl rfl rfl rfl).trans
      hc.seriesCoeff_hol_nil
      ((hc.holAgree_bottom_bottom hc' hT hb0 hr h₃ h₃' rfl rfl rfl rfl rfl rfl hW rfl).trans
        hc.seriesCoeff_hol_nil
        ((hc.holAgree_bottom_bottom hc' hT hb0 hr h₄ h₄' rfl rfl rfl rfl hW rfl hW rfl).trans
          hc.seriesCoeff_hol_nil
          (hc.holAgree_bottom_bottom hc' hT hb0 hr h₅ h₅' rfl rfl rfl rfl hW rfl hw rfl))))
  rw [← seriesCoeff_hol_trans₅] at key
  rw [e, e']
  exact key

/-- **The comparison of two string links.**  Let `T` and `T'` be Morse string links with the same
end points, with holonomy systems of solutions of the Wirtinger–KZ systems, and let the words
`w j` and `w' j` represent their zero-framed longitudes modulo the `(k + 1)`-st term of the lower
central series.  Then the series at the bottom ends of the two solutions agree up to the degree
`k + 1` exactly when the Magnus expansions of `w j` and `w' j` agree up to the degree `k`. -/
theorem bottomValue_sub_mem_degreeGE_iff (hc : M.IsHolonomy T p Θ c)
    (hc' : M'.IsHolonomy T' p Θ' c') {k : ℕ} (hT : T.IsStringLink p) (hT' : T'.IsStringLink p)
    (hMT : M.Presents T) (hMT' : M'.Presents T')
    (hML : M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ)))
    (hML' : M'.IsMorseLike T'.height (fun i => ((p i : ℝ) : ℂ)))
    (hΘ : M.IsWirtingerKZ Θ) (hΘ' : M'.IsWirtingerKZ Θ')
    (w w' : Fin m → FreeGroup (Fin m)) (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hw' : ∀ j, hT'.IsZeroFramedLongitudeWord k j (w' j)) :
    (∀ j, ofSeriesCoeff (M.bottomValue Θ j) - ofSeriesCoeff (M'.bottomValue Θ' j) ∈
        degreeGE (gradedPart ℂ (Fin m)) (k + 2)) ↔
      ∀ j, (FreeGroup.magnus ℂ (Fin m) (w j) : GradedCompletion (gradedPart ℂ (Fin m))) -
        FreeGroup.magnus ℂ (Fin m) (w' j) ∈ degreeGE (gradedPart ℂ (Fin m)) (k + 1) := by
  have hz₀ : (0 : ℝ) ∈ Icc (0 : ℝ) T.height := ⟨le_refl _, T.height_pos.le⟩
  have hz₁ : T.height ∈ Icc (0 : ℝ) T.height := ⟨T.height_pos.le, le_refl _⟩
  have hz₀' : (0 : ℝ) ∈ Icc (0 : ℝ) T'.height := ⟨le_refl _, T'.height_pos.le⟩
  have hz₁' : T'.height ∈ Icc (0 : ℝ) T'.height := ⟨T'.height_pos.le, le_refl _⟩
  have hb0 := hΘ.bottomValue_nil hML
  have hb1 := hΘ.bottomValue_singleton hML
  -- parallels whose longitudes are the words
  choose dd γ hγ hlong using fun j => (hw j).2
  choose dd' γ' hγ' hlong' using fun j => (hw' j).2
  set φ := meridianHolHom c hT with hφ
  have h0 : ∀ x, component (gradedPart ℂ (Fin m)) 0
      (φ (FreeGroup.of x) : GradedCompletion (gradedPart ℂ (Fin m))) = 1 := fun x => by
    rw [hφ, meridianHolHom_of]
    exact hc.component_zero_hol _
  have h1 : ∀ x, component (gradedPart ℂ (Fin m)) 1
      (φ (FreeGroup.of x) : GradedCompletion (gradedPart ℂ (Fin m))) = ι ℂ x := fun x => by
    rw [hφ, meridianHolHom_of]
    exact component_one_eq_ι_iff.2 (hc.seriesCoeff_hol_meridianLoop hT x)
  have hφ' : meridianHolHom c' hT' = φ := by
    refine FreeGroup.ext_hom _ _ fun x => Units.ext ?_
    rw [hφ, meridianHolHom_of, meridianHolHom_of]
    exact congrArg Units.val (hc.hol_meridianLoop_eq hc' hT hT' x).symm
  -- the longitudes, up to the degree `k`
  set H : Fin m → GradedCompletion (gradedPart ℂ (Fin m)) := fun j =>
    (c.hol (hT.longitudeLoop (hγ j)) : GradedCompletion (gradedPart ℂ (Fin m))) with hH
  set H' : Fin m → GradedCompletion (gradedPart ℂ (Fin m)) := fun j =>
    (c'.hol (hT'.longitudeLoop (hγ' j)) : GradedCompletion (gradedPart ℂ (Fin m))) with hH'
  have hHφ : ∀ j n, n ≤ k → component (gradedPart ℂ (Fin m)) n (H j - H' j) =
      component (gradedPart ℂ (Fin m)) n
        ((φ (w j) : GradedCompletion (gradedPart ℂ (Fin m))) - φ (w' j)) := fun j n hn => by
    rw [hH, hH', map_sub, map_sub, hc.component_hol_longitudeLoop_eq hT (hγ j) (hlong j) hn,
      hc'.component_hol_longitudeLoop_eq hT' (hγ' j) (hlong' j) hn, hφ', ← hφ]
  have hHmem : ∀ j n, n ≤ k + 1 → (H j - H' j ∈ degreeGE (gradedPart ℂ (Fin m)) n ↔
      (φ (w j) : GradedCompletion (gradedPart ℂ (Fin m))) - φ (w' j) ∈
        degreeGE (gradedPart ℂ (Fin m)) n) := fun j n hn => by
    simp only [GradedCompletion.mem_degreeGE]
    exact ⟨fun h d hd => (hHφ j d (by omega)) ▸ h d hd,
      fun h d hd => (hHφ j d (by omega)).symm ▸ h d hd⟩
  -- the first term of a difference of two longitudes is that of the Magnus expansions, and it
  -- has no coefficient on the powers of the variable of the string
  have hcent : ∀ j n, 1 ≤ n → n ≤ k → H j - H' j ∈ degreeGE (gradedPart ℂ (Fin m)) n →
      ι ℂ j * component (gradedPart ℂ (Fin m)) n (H j - H' j) =
        component (gradedPart ℂ (Fin m)) n (H j - H' j) * ι ℂ j →
      component (gradedPart ℂ (Fin m)) n (H j - H' j) = 0 := by
    intro j n hn hnk hmem hcomm
    have hmag := (FreeGroup.agree_iff_magnus_agree h0 h1).1 ((hHmem j n (by omega)).1 hmem)
    refine eq_zero_of_ι_mul_eq_of_repr_pow (component_mem n _) hcomm ?_
    rw [hHφ j n hnk, (FreeGroup.component_sub_eq_magnus h0 h1 hmag).2, map_sub, map_sub,
      Finsupp.sub_apply,
      ← wordCoeffL_apply_of_length (w := FreeMonoid.ofList (List.replicate n j))
        List.length_replicate,
      ← wordCoeffL_apply_of_length (w := FreeMonoid.ofList (List.replicate n j))
        List.length_replicate,
      FreeGroup.wordCoeff_magnus_pow_eq_zero (hw j).1 hn,
      FreeGroup.wordCoeff_magnus_pow_eq_zero (hw' j).1 hn, sub_zero]
  -- the loops around the end points in the bottom faces
  have hr : ∀ n, (∀ l, ofSeriesCoeff (M.bottomValue Θ l) - ofSeriesCoeff (M'.bottomValue Θ' l) ∈
      degreeGE (gradedPart ℂ (Fin m)) (n + 1)) →
      ∀ l u, u.length ≤ n → M.bottomValue Θ l u = M'.bottomValue Θ' l u := by
    intro n hα l u hu
    simpa only [seriesCoeff_ofSeriesCoeff] using
      sub_mem_degreeGE_iff_seriesCoeff.1 (hα l) u (Nat.lt_succ_of_le hu)
  have hEB : ∀ n, 1 ≤ n → (∀ l, ofSeriesCoeff (M.bottomValue Θ l) -
      ofSeriesCoeff (M'.bottomValue Θ' l) ∈ degreeGE (gradedPart ℂ (Fin m)) (n + 1)) → ∀ j,
      (c.hol (hT.meridianLoopBottom j) : GradedCompletion (gradedPart ℂ (Fin m))) -
          c'.hol (hT'.meridianLoopBottom j) ∈ degreeGE (gradedPart ℂ (Fin m)) (n + 1) ∧
        component (gradedPart ℂ (Fin m)) (n + 1)
            ((c.hol (hT.meridianLoopBottom j) : GradedCompletion (gradedPart ℂ (Fin m))) -
              c'.hol (hT'.meridianLoopBottom j)) =
          component (gradedPart ℂ (Fin m)) (n + 1)
            (ofSeriesCoeff (M.bottomValue Θ j) - ofSeriesCoeff (M'.bottomValue Θ' j)) := by
    intro n hn hα j
    have key := hc.holAgree_meridianLoopBottom_meridianLoopBottom hc' hT hT' hb0 (hr n hα) j
    refine ⟨sub_mem_degreeGE_iff_seriesCoeff.2 fun u hu =>
      key.agree.low u (Nat.le_of_lt_succ hu), ?_⟩
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add]
    refine component_eq_component_iff_seriesCoeff.2 fun u hu => ?_
    have e := key.agree.top u hu
    rw [Finset.sum_eq_single j (fun l _ hl => by
      rw [faceTurns_meridianLoopBottom, if_neg fun h => hl h.symm, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h), faceTurns_meridianLoopBottom, if_pos rfl,
      mul_one] at e
    simp only [seriesCoeff_add, seriesCoeff_ofSeriesCoeff]
    linear_combination e
  have hEBbig : ∀ n, 1 ≤ n → (∀ l, ofSeriesCoeff (M.bottomValue Θ l) -
      ofSeriesCoeff (M'.bottomValue Θ' l) ∈ degreeGE (gradedPart ℂ (Fin m)) (n + 1)) →
      (c.hol (T.wallLoop 0 hz₀) : GradedCompletion (gradedPart ℂ (Fin m))) -
          c'.hol (T'.wallLoop 0 hz₀') ∈ degreeGE (gradedPart ℂ (Fin m)) (n + 1) ∧
        component (gradedPart ℂ (Fin m)) (n + 1)
            ((c.hol (T.wallLoop 0 hz₀) : GradedCompletion (gradedPart ℂ (Fin m))) -
              c'.hol (T'.wallLoop 0 hz₀')) =
          ∑ l, component (gradedPart ℂ (Fin m)) (n + 1)
            (ofSeriesCoeff (M.bottomValue Θ l) - ofSeriesCoeff (M'.bottomValue Θ' l)) := by
    intro n hn hα
    have key := hc.holAgree_wallLoop_bottom_bottom hc' hT hT' hb0 (hr n hα) hz₀ hz₀'
    refine ⟨sub_mem_degreeGE_iff_seriesCoeff.2 fun u hu =>
      key.agree.low u (Nat.le_of_lt_succ hu), ?_⟩
    rw [← map_sum, Finset.sum_sub_distrib, map_sub, map_sub, sub_eq_sub_iff_add_eq_add,
      ← map_add, ← map_add]
    refine component_eq_component_iff_seriesCoeff.2 fun u hu => ?_
    have e := key.agree.top u hu
    simp only [faceTurns_wallLoop hT, mul_one, Finset.sum_sub_distrib] at e
    simp only [seriesCoeff_add, seriesCoeff_sum, seriesCoeff_ofSeriesCoeff]
    linear_combination e
  -- the series at the bottom ends start with the variables and add up to their sum
  have hαsum : ∀ n, ∑ l, component (gradedPart ℂ (Fin m)) n
      (ofSeriesCoeff (M.bottomValue Θ l) - ofSeriesCoeff (M'.bottomValue Θ' l)) = 0 := by
    intro n
    rw [← map_sum, Finset.sum_sub_distrib, map_sub, sub_eq_zero]
    refine component_eq_component_iff_seriesCoeff.2 fun u _ => ?_
    simp only [seriesCoeff_sum, seriesCoeff_ofSeriesCoeff]
    rw [hΘ.sum_bottomValue hML, hΘ'.sum_bottomValue hML']
  have hα : ∀ l, ofSeriesCoeff (M.bottomValue Θ l) - ofSeriesCoeff (M'.bottomValue Θ' l) ∈
      degreeGE (gradedPart ℂ (Fin m)) 2 := fun l => sub_mem_degreeGE_iff_seriesCoeff.2 fun u hu => by
    simp only [seriesCoeff_ofSeriesCoeff]
    match u, hu with
    | [], _ => rw [hb0, hΘ'.bottomValue_nil hML']
    | [x], _ => rw [hb1, hΘ'.bottomValue_singleton hML']
  -- the relations
  have hrel := fun j => hc.hol_meridianLoop_mul_eq hT (hγ j)
  have hrel' := fun j => hc'.hol_meridianLoop_mul_eq hT' (hγ' j)
  have hrelbig := hc.hol_wallLoop_mul_eq hz₀ hz₁
  have hrelbig' := hc'.hol_wallLoop_mul_eq hz₀' hz₁'
  simp only [← hc.hol_meridianLoop_eq hc' hT hT'] at hrel'
  rw [← hc.hol_wallLoop_top_eq hc' hT hT' hz₁ hz₁'] at hrelbig'
  refine (sub_mem_degreeGE_iff_of_mul_eq_mul
    (α := fun l => ofSeriesCoeff (M.bottomValue Θ l))
    (α' := fun l => ofSeriesCoeff (M'.bottomValue Θ' l))
    (E := fun j => (c.hol (hT.meridianLoop j) : GradedCompletion (gradedPart ℂ (Fin m))))
    (B := fun j => (c.hol (hT.meridianLoopBottom j) : GradedCompletion (gradedPart ℂ (Fin m))))
    (B' := fun j => (c'.hol (hT'.meridianLoopBottom j) : GradedCompletion (gradedPart ℂ (Fin m))))
    (h := H) (h' := H') hαsum hα
    (fun j => hc.component_zero_hol _)
    (fun j => component_one_eq_ι_iff.2 (hc.seriesCoeff_hol_meridianLoop hT j))
    (fun j => hc.component_zero_hol _)
    (fun j => component_one_eq_ι_iff.2 (hc.seriesCoeff_hol_meridianLoopBottom hT hb0 hb1 j))
    (hc.component_zero_hol _)
    (component_one_eq_sum_ι_iff.2 (hc.seriesCoeff_hol_wallLoop_top hT hz₁))
    (hc.component_zero_hol _)
    (component_one_eq_sum_ι_iff.2 (hc.seriesCoeff_hol_wallLoop_bottom hT hb0 hb1 hz₀))
    hEB hEBbig (hc.component_zero_hol _) (hc'.component_zero_hol _)
    (hc.lift_one_component_frontEdge hT hMT hML hΘ)
    (hc'.lift_one_component_frontEdge hT' hMT' hML' hΘ')
    (fun j => hc.component_zero_hol _) (fun j => hc'.component_zero_hol _)
    hcent hrel hrel' hrelbig hrelbig').trans (forall_congr' fun j => ?_)
  rw [hHmem j (k + 1) le_rfl, FreeGroup.agree_iff_magnus_agree h0 h1]

end IsHolonomy

end StringPicture

end Milnor

end Kontsevich

end
