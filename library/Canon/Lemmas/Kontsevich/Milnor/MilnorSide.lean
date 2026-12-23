/-
The Milnor side of the theorem of Habegger and Masbaum: the series at the bottom ends of the
strings of a Morse string link.
-/
import Canon.Lemmas.GroupTheory.MagnusGeneral
import Canon.Lemmas.Kontsevich.Milnor.FaceHolonomy
import Canon.Lemmas.Kontsevich.Milnor.FrontAbelian
import Canon.Lemmas.Kontsevich.Milnor.MilnorAlgebra
import Canon.Lemmas.Tangle.Tube.MeridianLasso
import Canon.Lemmas.Tangle.Tube.ParallelLemma

/-!
# The Milnor side

Let `T` be a Morse string link with a string picture `M`, and let `Θ` solve the Wirtinger–KZ
system of `M`: along every edge a noncommutative power series in the variables `A_1, …, A_m`,
which starts as the variable `A_j` at the top end of the `j`-th string.  This file computes the
series `Θ_j` at the bottom end of the `j`-th string (`StringPicture.bottomValue`) up to the
degree `k + 1`, when the zero-framed longitudes of `T` are given modulo the `(k + 1)`-st term
of the lower central series by words `w j` in the meridians that lie in the `k`-th term of the
lower central series of the free group:

`Θ_j = A_j + [A_j, c_j] + (terms of degree at least k + 2)`,

where `c_j` is the noncommutative polynomial of the class of `w j` in the free Lie algebra.

The proof is a holonomy computation.  The series `Θ` give a flat connection on the complement of
`T` (`StringPicture.IsHolonomy`).  In the top face of the box its holonomy around the `l`-th
end point is `exp A_l` up to conjugation; in the bottom face, `exp Θ_l`.  The loop around the
top end of the `j`-th string is conjugate to the loop around its bottom end through the
longitude of the string followed by the front edge; the loop around all the top ends, to the
loop around all the bottom ends through the front edge.  The holonomy of the longitude is that
of the word `w j` in the meridians up to the degree `k`, by the Magnus expansion.  The algebra
that extracts `Θ_j` from these relations is `Kontsevich.Milnor.component_eq_of_mul_eq_mul`.

## Main results

* `Kontsevich.Milnor.StringPicture.IsHolonomy.component_hol_longitudeLoop_eq`: the holonomy of
  the longitude of a string is that of a word which represents it, up to the degree `k`.
* `Kontsevich.Milnor.StringPicture.IsHolonomy.component_hol_longitudeLoop`: the holonomy of the
  longitude of a string up to the degree `k`.
* `Kontsevich.Milnor.StringPicture.IsHolonomy.component_bottomValue`: the terms of degree
  `2, …, k + 1` of the series at the bottom end of a string.
-/

open Set unitInterval GradedCompletion FreeAlgebra

noncomputable section

namespace Kontsevich

namespace Milnor

open TangleB

variable {m : ℕ} {M : StringPicture m} {T : TangleB m 0} {p : Fin m → ℝ}
  {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}

/-- A variable has no coefficient on a word whose length is not `1`. -/
theorem wordGen_of_length_ne_one (i : Fin m) {w : List (Fin m)} (hw : w.length ≠ 1) :
    wordGen i w = 0 :=
  if_neg fun h => hw (by rw [h]; rfl)

/-- The homomorphism from the free group to the units of the completed free algebra that reads a
word in the meridians as its holonomy along a system of local primitives. -/
def meridianHolHom {κ : Type*}
    (c : Topology.LocalPrimitives κ ↥T.complement (GradedCompletion (gradedPart ℂ (Fin m)))ˣ)
    (hT : T.IsStringLink p) : FreeGroup (Fin m) →* (GradedCompletion (gradedPart ℂ (Fin m)))ˣ :=
  (c.holHom T.basePoint).comp hT.meridianHom

/-- The holonomy of the word of one generator is the holonomy of the meridian loop. -/
theorem meridianHolHom_of {κ : Type*}
    (c : Topology.LocalPrimitives κ ↥T.complement (GradedCompletion (gradedPart ℂ (Fin m)))ˣ)
    (hT : T.IsStringLink p) (x : Fin m) :
    meridianHolHom c hT (FreeGroup.of x) = c.hol (hT.meridianLoop x) := by
  rw [meridianHolHom, MonoidHom.comp_apply, IsStringLink.meridianHom, FreeGroup.lift_apply_of,
    Topology.LocalPrimitives.holHom_apply]

namespace StringPicture

/-! ### The series at the bottom ends -/

section Bottom

variable {h : ℝ} {q : Fin m → ℂ}

/-- The series at the bottom end of the string of a last edge is the value of the family at the
lower end of this edge. -/
theorem IsMorseLike.bottomValue_strand (hM : M.IsMorseLike h q) {e : Fin M.c}
    (he : ¬ M.IsTip e) (w : List (Fin m)) :
    M.bottomValue Θ (M.strand e) w = Θ e (M.lo e) w := by
  classical
  rw [bottomValue, Finset.sum_eq_single e, if_pos ⟨he, rfl⟩]
  · intro f _ hf
    rw [if_neg]
    rintro ⟨hft, hfs⟩
    exact hM.strand_ne_of_not_isTip hft he hf hfs
  · intro hmem
    exact absurd (Finset.mem_univ e) hmem

/-- For a solution of the Wirtinger–KZ system of the picture of a Morse string link, the series
at the bottom ends of the strings add up to the sum of the variables. -/
theorem IsWirtingerKZ.sum_bottomValue (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h q)
    (w : List (Fin m)) : ∑ l, M.bottomValue Θ l w = ∑ i, wordGen i w := by
  classical
  rw [← hΘ.sum_not_isTip hM w]
  simp only [bottomValue]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : M.IsTip e <;> simp [he]

/-- The series at the bottom end of a string has no constant term. -/
theorem IsWirtingerKZ.bottomValue_nil (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h q)
    (l : Fin m) : M.bottomValue Θ l [] = 0 := by
  classical
  rw [bottomValue]
  refine Finset.sum_eq_zero fun e _ => ?_
  split_ifs
  · exact hΘ.nil e _ (left_mem_Icc.mpr (hM.lo_lt_hi e).le)
  · rfl

/-- The linear term of the series at the bottom end of a string is the variable of the
string. -/
theorem IsWirtingerKZ.bottomValue_singleton (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h q)
    (l x : Fin m) : M.bottomValue Θ l [x] = if x = l then 1 else 0 := by
  obtain ⟨e, he, rfl⟩ := hM.exists_not_isTip l
  rw [hM.bottomValue_strand he, hΘ.apply_singleton hM e (left_mem_Icc.mpr (hM.lo_lt_hi e).le)]

end Bottom

/-! ### The holonomy of a longitude -/

namespace IsHolonomy

variable {ι' : Type*}
  {c : Topology.LocalPrimitives ι' ↥T.complement (GradedCompletion (gradedPart ℂ (Fin m)))ˣ}

/-- A word in the meridians that represents the class of a longitude loop modulo the `(k + 1)`-st
term of the lower central series of the group of the link has the holonomy of the loop up to the
degree `k`. -/
theorem component_hol_longitudeLoop_eq (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    {k : ℕ} {j : Fin m} {w : FreeGroup (Fin m)}
    {d : ℝ} {γ : C(I, ℝ × ℝ × ℝ)} (hγ : T.IsParallel p j d γ)
    (hlong : (hT.meridianHom w)⁻¹ * MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (hT.longitudeLoop hγ))) ∈
        (⊤ : Subgroup (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ).lowerCentralSeries k)
    {n : ℕ} (hn : n ≤ k) :
    component (gradedPart ℂ (Fin m)) n
        (c.hol (hT.longitudeLoop hγ) : GradedCompletion (gradedPart ℂ (Fin m))) =
      component (gradedPart ℂ (Fin m)) n
        (meridianHolHom c hT w : GradedCompletion (gradedPart ℂ (Fin m))) := by
  set ρ := c.holHom T.basePoint with hρ
  set φ : FreeGroup (Fin m) →* (GradedCompletion (gradedPart ℂ (Fin m)))ˣ :=
    meridianHolHom c hT with hφ
  have hρ0 : ∀ g, component (gradedPart ℂ (Fin m)) 0
      (ρ g : GradedCompletion (gradedPart ℂ (Fin m))) = 1 := by
    intro g
    change component (gradedPart ℂ (Fin m)) 0
      ((c.holQuotient (FundamentalGroup.toPath g.unop) :
        (GradedCompletion (gradedPart ℂ (Fin m)))ˣ) : GradedCompletion (gradedPart ℂ (Fin m))) = 1
    induction FundamentalGroup.toPath g.unop using Path.Homotopic.Quotient.ind with
    | mk γ' => exact hc.component_zero_hol γ'
  have hu := sub_one_mem_degreeGE_of_mem_lowerCentralSeries hρ0 k hlong
  rw [map_mul, map_inv, hρ, Topology.LocalPrimitives.holHom_apply, ← hρ] at hu
  have hφw : ρ (hT.meridianHom w) = φ w := rfl
  rw [hφw] at hu
  -- the holonomy of the longitude is the series of `w` times `1 + (terms of degree > k)`
  have hsplit : (c.hol (hT.longitudeLoop hγ) : GradedCompletion (gradedPart ℂ (Fin m))) =
      (φ w : GradedCompletion (gradedPart ℂ (Fin m))) +
        (φ w : GradedCompletion (gradedPart ℂ (Fin m))) *
          ((((φ w)⁻¹ * c.hol (hT.longitudeLoop hγ) :
            (GradedCompletion (gradedPart ℂ (Fin m)))ˣ) :
              GradedCompletion (gradedPart ℂ (Fin m))) - 1) := by
    rw [mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel_left]
    abel
  have hall : ∀ z : GradedCompletion (gradedPart ℂ (Fin m)),
      z ∈ degreeGE (gradedPart ℂ (Fin m)) 0 := fun z => by simp
  have hmem := mul_mem_degreeGE (hall (φ w : GradedCompletion (gradedPart ℂ (Fin m)))) hu
  rw [zero_add] at hmem
  rw [hsplit, map_add, mem_degreeGE.mp hmem n (Nat.lt_succ_of_le hn), add_zero]

/-- **The holonomy of a longitude.**  Let the holonomies of the meridian loops of a string link
along a holonomy system have the variables as linear terms, and let `w`, a word in the meridians
in the `k`-th term of the lower central series of the free group, represent the class of the
longitude loop of a parallel of a string modulo the `(k + 1)`-st term of the lower central
series of the group of the link.  Then the holonomy of the longitude loop has constant term `1`,
no term in the degrees `1, …, k - 1`, and its term of degree `k` is the noncommutative
polynomial of the class of `w` in the free Lie algebra. -/
theorem component_hol_longitudeLoop (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hE1 : ∀ x, component (gradedPart ℂ (Fin m)) 1
      (c.hol (hT.meridianLoop x) : GradedCompletion (gradedPart ℂ (Fin m))) = ι ℂ x)
    {k : ℕ} (hk : 1 ≤ k) {j : Fin m} {w : FreeGroup (Fin m)}
    (hw : w ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1))
    {d : ℝ} {γ : C(I, ℝ × ℝ × ℝ)} (hγ : T.IsParallel p j d γ)
    (hlong : (hT.meridianHom w)⁻¹ * MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (hT.longitudeLoop hγ))) ∈
        (⊤ : Subgroup (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ).lowerCentralSeries k) :
    component (gradedPart ℂ (Fin m)) 0
        (c.hol (hT.longitudeLoop hγ) : GradedCompletion (gradedPart ℂ (Fin m))) = 1 ∧
      (∀ d, 0 < d → d < k → component (gradedPart ℂ (Fin m)) d
        (c.hol (hT.longitudeLoop hγ) : GradedCompletion (gradedPart ℂ (Fin m))) = 0) ∧
      component (gradedPart ℂ (Fin m)) k
        (c.hol (hT.longitudeLoop hγ) : GradedCompletion (gradedPart ℂ (Fin m))) =
          FreeLieAlgebra.toFreeAlgebra ℂ (Fin m) (FreeGroup.lieClass ℂ k w) := by
  obtain ⟨-, hwlow, hwk⟩ := FreeGroup.component_eq_of_mem_lowerCentralSeries
    (φ := meridianHolHom c hT) (q := (1 : ℂ))
    (fun x => by rw [meridianHolHom_of]; exact hc.component_zero_hol _)
    (fun x => by rw [meridianHolHom_of, hE1, one_smul]) hk hw
  refine ⟨hc.component_zero_hol _, fun d hd hdk => ?_, ?_⟩
  · rw [hc.component_hol_longitudeLoop_eq hT hγ hlong hdk.le, hwlow d hd hdk]
  · rw [hc.component_hol_longitudeLoop_eq hT hγ hlong le_rfl, hwk, one_pow, one_smul]

/-- The holonomy of the front edge becomes `1` when the variables are made to commute: the
coefficients of each of its terms of positive degree add up to zero. -/
theorem lift_one_component_frontEdge (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hMT : M.Presents T) (hML : M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ)))
    (hΘ : M.IsWirtingerKZ Θ) (d : ℕ) (hd : 1 ≤ d) :
    lift ℂ (fun _ : Fin m => (1 : ℂ)) (component (gradedPart ℂ (Fin m)) d
      (c.hol T.frontEdge : GradedCompletion (gradedPart ℂ (Fin m)))) = 0 := by
  obtain ⟨G, S, hS, hG, hGw⟩ := hc.front
  rw [lift_one_component, ← IsWordTransport.wordSum_front_eq_zero hT hMT hML hΘ hS hG hd]
  exact congrArg (wordSum d) (funext fun u => (hGw u).symm)

/-- The loop around the top end of a string is conjugate to the loop around its bottom end
through the longitude and the front edge: the relation between the holonomies. -/
theorem hol_meridianLoop_mul_eq (_hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    {j : Fin m} {d : ℝ} {γ : C(I, ℝ × ℝ × ℝ)} (hγ : T.IsParallel p j d γ) :
    (c.hol (hT.meridianLoop j) : GradedCompletion (gradedPart ℂ (Fin m))) *
      ((c.hol (hT.longitudeLoop hγ) : GradedCompletion (gradedPart ℂ (Fin m))) *
        (c.hol T.frontEdge : GradedCompletion (gradedPart ℂ (Fin m)))) =
      (c.hol (hT.longitudeLoop hγ) : GradedCompletion (gradedPart ℂ (Fin m))) *
        (c.hol T.frontEdge : GradedCompletion (gradedPart ℂ (Fin m))) *
          (c.hol (hT.meridianLoopBottom j) : GradedCompletion (gradedPart ℂ (Fin m))) := by
  have hg := gap_pos hT.point_injective hT.point_mem j
  have hhom := c.hol_eq_of_homotopic
    (hT.meridianLoop_trans_longitudeLoop_homotopic hγ (half_pos hg) (half_lt_self hg)
      (hT.lasso_top_homotopic hγ (half_pos hg) (half_lt_self hg)))
  rw [c.hol_trans, c.hol_trans, c.hol_trans, c.hol_trans] at hhom
  simpa only [Units.val_mul] using congrArg Units.val hhom

/-- The loop around the walls in the top face is conjugate to the one in the bottom face through
the front edge: the relation between the holonomies. -/
theorem hol_wallLoop_mul_eq (_hc : M.IsHolonomy T p Θ c) (hz₀ : (0 : ℝ) ∈ Icc (0 : ℝ) T.height)
    (hz₁ : T.height ∈ Icc (0 : ℝ) T.height) :
    (c.hol (T.wallLoop T.height hz₁) : GradedCompletion (gradedPart ℂ (Fin m))) *
        (c.hol T.frontEdge : GradedCompletion (gradedPart ℂ (Fin m))) =
      (c.hol T.frontEdge : GradedCompletion (gradedPart ℂ (Fin m))) *
        (c.hol (T.wallLoop 0 hz₀) : GradedCompletion (gradedPart ℂ (Fin m))) := by
  have hhom : c.hol (x := T.basePoint) (y := T.basePoint) (T.wallLoop T.height hz₁) =
      c.hol (T.frontEdge.trans ((T.wallLoop 0 hz₀).trans T.frontEdge.symm)) :=
    c.hol_eq_of_homotopic T.wallLoop_height_homotopic
  rw [c.hol_trans, c.hol_trans, c.hol_symm] at hhom
  have h2 : c.hol (T.wallLoop T.height hz₁) * c.hol T.frontEdge =
      c.hol T.frontEdge * c.hol (T.wallLoop 0 hz₀) := by
    refine (congrArg (· * c.hol T.frontEdge) hhom).trans ?_
    group
  simpa only [Units.val_mul] using congrArg Units.val h2

/-- **The series at the bottom ends, from a holonomy system.**  Let `Θ` solve the Wirtinger–KZ
system of a string picture of the Morse string link `T`, with a holonomy system `c`, and let
`w j`, words in the `k`-th term of the lower central series of the free group, represent the
zero-framed longitudes of `T` modulo the `(k + 1)`-st term of the lower central series.  Then
the series at the bottom end of the `j`-th string has no term in the degrees `2, …, k`, and its
term of degree `k + 1` is the commutator of the variable `A_j` with the noncommutative
polynomial of the class of `w j` in the free Lie algebra. -/
theorem component_bottomValue (hc : M.IsHolonomy T p Θ c) {k : ℕ} (hk : 1 ≤ k)
    (hT : T.IsStringLink p) (hMT : M.Presents T)
    (hML : M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ))) (hΘ : M.IsWirtingerKZ Θ)
    (w : Fin m → FreeGroup (Fin m)) (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1))
    (j : Fin m) :
    (∀ d, 2 ≤ d → d ≤ k → component (gradedPart ℂ (Fin m)) d
        (ofSeriesCoeff (M.bottomValue Θ j)) = 0) ∧
      component (gradedPart ℂ (Fin m)) (k + 1) (ofSeriesCoeff (M.bottomValue Θ j)) =
        ι ℂ j * FreeLieAlgebra.toFreeAlgebra ℂ (Fin m) (FreeGroup.lieClass ℂ k (w j)) -
          FreeLieAlgebra.toFreeAlgebra ℂ (Fin m) (FreeGroup.lieClass ℂ k (w j)) * ι ℂ j := by
  have hz₀ : (0 : ℝ) ∈ Icc (0 : ℝ) T.height := ⟨le_refl _, T.height_pos.le⟩
  have hz₁ : T.height ∈ Icc (0 : ℝ) T.height := ⟨T.height_pos.le, le_refl _⟩
  have hb0 := hΘ.bottomValue_nil hML
  have hb1 := hΘ.bottomValue_singleton hML
  -- parallels whose longitudes are the words `w j`
  have hw' : ∀ j, ∃ (d : ℝ) (γ : C(I, ℝ × ℝ × ℝ)) (hγ : T.IsParallel p j d γ),
      (hT.meridianHom (w j))⁻¹ * MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hT.longitudeLoop hγ))) ∈
          (⊤ : Subgroup (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ).lowerCentralSeries k :=
    fun j => (hw j).2
  choose dd γ hγ hlong using hw'
  have hE1 : ∀ x, component (gradedPart ℂ (Fin m)) 1
      (c.hol (hT.meridianLoop x) : GradedCompletion (gradedPart ℂ (Fin m))) = ι ℂ x :=
    fun x => component_one_eq_ι_iff.2 (hc.seriesCoeff_hol_meridianLoop hT x)
  have hlon := fun j => hc.component_hol_longitudeLoop hT hE1 hk (hwk j) (hγ j) (hlong j)
  -- the bottom values add up to the sum of the variables
  have hαsum : ∀ d, 2 ≤ d → ∑ l, component (gradedPart ℂ (Fin m)) d
      (ofSeriesCoeff (M.bottomValue Θ l)) = 0 := by
    intro d hd
    rw [← map_sum]
    refine component_eq_zero_iff_seriesCoeff.2 fun u hu => ?_
    rw [seriesCoeff_sum]
    simp only [seriesCoeff_ofSeriesCoeff]
    rw [hΘ.sum_bottomValue hML]
    exact Finset.sum_eq_zero fun i _ => wordGen_of_length_ne_one i (by omega)
  -- if the bottom values have no term in the degrees `2, …, n`, they are the variables up to
  -- the degree `n`
  have hr : ∀ n, (∀ l d, 2 ≤ d → d ≤ n → component (gradedPart ℂ (Fin m)) d
      (ofSeriesCoeff (M.bottomValue Θ l)) = 0) →
      ∀ l u, u.length ≤ n → M.bottomValue Θ l u = wordGen l u := by
    intro n hα l u hu
    match u, hu with
    | [], _ => rw [hb0]; simp [wordGen]
    | [x], _ => rw [hb1]; simp [wordGen]
    | x :: y :: v, hu =>
      have h0 := component_eq_zero_iff_seriesCoeff.1
        (hα l (x :: y :: v).length (by simp) hu) (x :: y :: v) rfl
      rw [seriesCoeff_ofSeriesCoeff] at h0
      rw [h0, wordGen_of_length_ne_one l (by simp)]
  -- the loops around the end points in the two faces
  have hEB : ∀ n, 1 ≤ n → (∀ l d, 2 ≤ d → d ≤ n → component (gradedPart ℂ (Fin m)) d
      (ofSeriesCoeff (M.bottomValue Θ l)) = 0) →
      ∀ j, component (gradedPart ℂ (Fin m)) (n + 1)
        (c.hol (hT.meridianLoopBottom j) : GradedCompletion (gradedPart ℂ (Fin m))) =
        component (gradedPart ℂ (Fin m)) (n + 1)
          (c.hol (hT.meridianLoop j) : GradedCompletion (gradedPart ℂ (Fin m))) +
        component (gradedPart ℂ (Fin m)) (n + 1) (ofSeriesCoeff (M.bottomValue Θ j)) := by
    intro n hn hα j
    rw [← map_add]
    refine component_eq_component_iff_seriesCoeff.2 fun u hu => ?_
    rw [seriesCoeff_add, seriesCoeff_ofSeriesCoeff,
      hc.seriesCoeff_hol_meridianLoopBottom_eq hT hb0 (hr n hα) j hu,
      wordGen_of_length_ne_one j (by omega), sub_zero]
  have hEBbig : ∀ n, 1 ≤ n → (∀ l d, 2 ≤ d → d ≤ n → component (gradedPart ℂ (Fin m)) d
      (ofSeriesCoeff (M.bottomValue Θ l)) = 0) →
      component (gradedPart ℂ (Fin m)) (n + 1)
        (c.hol (T.wallLoop 0 hz₀) : GradedCompletion (gradedPart ℂ (Fin m))) =
        component (gradedPart ℂ (Fin m)) (n + 1)
          (c.hol (T.wallLoop T.height hz₁) : GradedCompletion (gradedPart ℂ (Fin m))) +
        ∑ l, component (gradedPart ℂ (Fin m)) (n + 1) (ofSeriesCoeff (M.bottomValue Θ l)) := by
    intro n hn hα
    rw [← map_sum, ← map_add]
    refine component_eq_component_iff_seriesCoeff.2 fun u hu => ?_
    rw [seriesCoeff_add, seriesCoeff_sum,
      hc.seriesCoeff_hol_wallLoop_bottom_eq hT hb0 (hr n hα) hz₀ hz₁ hu]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [seriesCoeff_ofSeriesCoeff, wordGen_of_length_ne_one l (by omega), sub_zero]
  have hF := hc.lift_one_component_frontEdge hT hMT hML hΘ
  have hrel := fun j => hc.hol_meridianLoop_mul_eq hT (hγ j)
  have hrelbig := hc.hol_wallLoop_mul_eq hz₀ hz₁
  exact component_eq_of_mul_eq_mul hk
    (α := fun l => ofSeriesCoeff (M.bottomValue Θ l))
    (E := fun j => (c.hol (hT.meridianLoop j) : GradedCompletion (gradedPart ℂ (Fin m))))
    (B := fun j => (c.hol (hT.meridianLoopBottom j) : GradedCompletion (gradedPart ℂ (Fin m))))
    (h := fun j => (c.hol (hT.longitudeLoop (hγ j)) : GradedCompletion (gradedPart ℂ (Fin m))))
    (c := fun j => FreeLieAlgebra.toFreeAlgebra ℂ (Fin m) (FreeGroup.lieClass ℂ k (w j)))
    hαsum (fun j => hc.component_zero_hol _) hE1 (fun j => hc.component_zero_hol _)
    (fun j => component_one_eq_ι_iff.2 (hc.seriesCoeff_hol_meridianLoopBottom hT hb0 hb1 j)) hEB
    (hc.component_zero_hol _)
    (component_one_eq_sum_ι_iff.2 (hc.seriesCoeff_hol_wallLoop_top hT hz₁))
    (hc.component_zero_hol _)
    (component_one_eq_sum_ι_iff.2 (hc.seriesCoeff_hol_wallLoop_bottom hT hb0 hb1 hz₀)) hEBbig
    (hc.component_zero_hol _) hF (fun j => (hlon j).1) (fun j => (hlon j).2.1)
    (fun j => (hlon j).2.2) hrel hrelbig j

end IsHolonomy

end StringPicture

end Milnor

end Kontsevich

end
