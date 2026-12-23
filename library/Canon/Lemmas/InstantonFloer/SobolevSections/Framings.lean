/-
Framings on the weighted Sobolev spaces over the cylinder and their relative signs.
-/
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.SobolevSections.Spaces
import Canon.Lemmas.InstantonFloer.TransportCompose
import Mathlib.Order.Filter.Germ.Basic

/-!
# Relative signs of framings on the weighted Sobolev spaces

A framing has the relative sign one to itself and minus one to the framing with an equation
reversed.  Over a closable operator the relative signs of framings are a cocycle for each small
weight, so they are one as germs of functions of the weight.

## Main definitions

* `SingularInstanton.SobolevData.IsClosable`: the operators whose closure is a linear operator.
* `SingularInstanton.SobolevData.signGerm`: the relative sign as a function of the small weight.

## Main results

* `SingularInstanton.SobolevData.IsFraming.hasRelSign_self`,
  `SingularInstanton.SobolevData.IsFraming.hasRelSign_negRow`: the two orientations.
* `SingularInstanton.SobolevData.signGerm_mul`: the cocycle law.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace SingularInstanton.SobolevData

variable {S : SobolevData} {D : PairPath → PairPath} {b b' b'' : Border PairPath PairPath} {ε : ℝ}

/-- The forms that integrate against a smooth section with compact support are closed under change
of sign. -/
theorem neg_mem_testForms {r : PairPath → ℝ} (hr : r ∈ S.testForms) :
    (fun u => -r u) ∈ S.testForms := by
  obtain ⟨η, ⟨h1, h2, h3, K, hK, hKS, h0⟩, rfl⟩ := hr
  refine ⟨-η, ⟨h1.neg, fun a => (h2 a).neg, fun t x => ?_, K, hK, hKS, fun t x hx => ?_⟩,
    funext fun u => ?_⟩
  · simp [(h3 t x).1, (h3 t x).2]
  · simp [(h0 t x hx).1, (h0 t x hx).2]
  · simp only [integralAgainst]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [valueAt, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, inner_neg_left,
      Finset.sum_neg_distrib]
    ring

theorem neg_mem_forms {q : SectionClass → ℝ} (hq : q ∈ S.forms) : (fun u => -q u) ∈ S.forms := by
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨_, neg_mem_testForms hr, rfl⟩

/-- A framing with an equation reversed is a framing. -/
theorem IsFraming.negRow (hb : S.IsFraming D b) (i : Fin b.n) : S.IsFraming D (b.negRow i) := by
  have h : ∀ j : Fin b.n, (fun u => Function.update (b.Q u) i (-b.Q u i) j) ∈ S.testForms := by
    intro j
    by_cases hj : j = i
    · subst hj
      simpa using neg_mem_testForms (hb.1.2 j)
    · simpa [Function.update_of_ne hj] using hb.1.2 j
  exact ⟨⟨hb.1.1, h⟩, hb.2.mono fun ε h => h.negRow (fun _ => neg_mem_forms) i⟩

section Zero

variable (hN : S.IsQuadratic S.norm) (hV : S.IsQuadratic S.valueNorm)
include hN hV

/-- The zero section has the image zero under an operator with the value zero there. -/
theorem isImage_zero_of_map_zero (hD : D 0 = 0) (ε : ℝ) : S.IsImage D ε 0 0 := by
  refine ⟨hN.zero_mem ε, hV.zero_mem ε, fun _ => 0, fun _ => ⟨contDiffOn_const,
    fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl⟩, ∅, isCompact_empty,
    fun _ h => h.elim, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩, ?_, ?_⟩
  · simp [hN.normSq_zero]
  · simp [hD, hV.normSq_zero]

theorem extend_zero (hD : D 0 = 0) (ε : ℝ) : S.extend D ε 0 = 0 := by
  by_cases h : ∃! w, S.IsImage D ε 0 w
  · rw [extend, dif_pos h]
    exact h.unique h.choose_spec.1 (isImage_zero_of_map_zero hN hV hD ε)
  · rw [extend, dif_neg h]

/-- A framing has the relative sign one to itself. -/
theorem IsFraming.hasRelSign_self (hD : D 0 = 0) (hb : S.IsFraming D b) : S.HasRelSign D b b 1 :=
  hb.2.mono fun ε h => relSign_self h ⟨0, isImage_zero_of_map_zero hN hV hD ε⟩ (hV.zero_mem ε)
    (extend_zero hN hV hD ε)

/-- A framing with an equation reversed has the relative sign minus one to the framing. -/
theorem IsFraming.hasRelSign_negRow (hD : D 0 = 0) (hb : S.IsFraming D b) (i : Fin b.n) :
    S.HasRelSign D (b.negRow i) b (-1) :=
  hb.2.mono fun ε h => relSign_negRow h (fun _ => neg_mem_forms)
    ⟨0, isImage_zero_of_map_zero hN hV hD ε⟩ (hV.zero_mem ε) (extend_zero hN hV hD ε) i

end Zero

/-- The sign of transport along a family of operators changes with an equation of the framings at
its start. -/
theorem IsTransportSign.negRow_left {D : ℝ → ℝ → PairPath → PairPath}
    {b b' : ℝ → Border PairPath PairPath} {s : ℤ} (h : S.IsTransportSign D b b' s)
    (i : ∀ T, Fin (b T).n) : S.IsTransportSign D (fun T => (b T).negRow (i T)) b' (-s) := by
  refine h.mono fun ε ⟨T₀, hT⟩ => ⟨T₀, fun T hT' => ?_⟩
  obtain ⟨F, hF⟩ := ((hT T hT').1 0 ⟨le_rfl, zero_le_one⟩).2
  refine (hT T hT').negRow_left (fun _ => neg_mem_forms) ?_ ?_ (i T)
  · rw [← hF]
    exact F.zero_mem
  · rw [← hF]
    exact fun _ ha _ hb => F.sub_mem ha hb

/-- Transport has one sign. -/
theorem IsTransportSign.unique {D : ℝ → ℝ → PairPath → PairPath}
    {b b' : ℝ → Border PairPath PairPath} {s s' : ℤ} (h : S.IsTransportSign D b b' s)
    (h' : S.IsTransportSign D b b' s') : s = s' := by
  obtain ⟨ε, ⟨T₀, h⟩, T₁, h'⟩ := (h.and h').exists
  exact (h _ (le_max_left T₀ T₁)).eq_sign (h' _ (le_max_right T₀ T₁))

/-- Two borders have one relative sign. -/
theorem HasRelSign.unique {s s' : ℤ} (h : S.HasRelSign D b b' s) (h' : S.HasRelSign D b b' s') :
    s = s' := by
  obtain ⟨ε, h, h'⟩ := (h.and h').exists
  exact h.symm.trans h'

variable (S) in
/-- The operator `D` is linear on the smooth sections with compact support and its closure is an
operator for every weight. -/
structure IsClosable (D : PairPath → PairPath) : Prop extends S.IsTestOperator D where
  eq_zero_of_isImage : ∀ ε w, S.IsImage D ε 0 w → w = 0

variable (S D b b') in
/-- The relative sign of two borders over the operator `D` as a function of the small weight. -/
def signGerm : (𝓝[>] (0 : ℝ)).Germ ℤ :=
  ((fun ε => relSign (S.extend D ε) (S.domain D ε) (S.values ε) S.forms (classBorder b)
    (classBorder b') : ℝ → ℤ) : (𝓝[>] (0 : ℝ)).Germ ℤ)

theorem signGerm_eq_iff {s : ℤ} : S.signGerm D b b' = (s : (𝓝[>] (0 : ℝ)).Germ ℤ) ↔
    S.HasRelSign D b b' s := Germ.coe_eq

variable (S) in
/-- The relative signs of framings of the operator `D` do not depend on the small weight. -/
def HasSteadySigns (D : PairPath → PairPath) : Prop :=
  ∀ {b b' : Border PairPath PairPath}, S.IsFraming D b → S.IsFraming D b' →
    ∃ s, S.HasRelSign D b b' s

section Closable

variable (hN : S.IsQuadratic S.norm) (hV : S.IsQuadratic S.valueNorm) (hD : S.IsClosable D)
include hN hV hD

omit hN hV in
theorem IsClosable.map_zero : D 0 = 0 := by
  have h0 : (0 : PairPath) ∈ S.testSections :=
    ⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl⟩, ∅,
      isCompact_empty, fun _ h => h.elim, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  have e := hD.map_add_smul 0 h0 0 h0 1
  rw [one_smul, one_smul, add_zero] at e
  exact left_eq_add.1 e

/-- Relative signs of framings of a closable operator are a cocycle. -/
theorem signGerm_mul (h : S.IsFraming D b) (h' : S.IsFraming D b') (h'' : S.IsFraming D b'') :
    S.signGerm D b b' * S.signGerm D b' b'' = S.signGerm D b b'' := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [h.2, h'.2, h''.2] with ε k k' k''
  have hl := isLinearMap_extend hN hV hD.toIsTestOperator (ε := ε) (hD.eq_zero_of_isImage ε)
  have hi : ∀ {c c' : Border SectionClass SectionClass},
      c.IsFraming (S.extend D ε) (S.domain D ε) (S.values ε) S.forms →
      c'.IsFraming (S.extend D ε) (S.domain D ε) (S.values ε) S.forms →
        c.n + c'.m = c'.n + c.m := fun h h' =>
    Border.IsFraming.index_eq (U0 := domainSubmodule hN hV hD.toIsTestOperator ε)
      (T0 := hV.squareSubmodule ε) hl h h'
  exact relSign_mul (U0 := domainSubmodule hN hV hD.toIsTestOperator ε)
    (T0 := hV.squareSubmodule ε) hl k k' k'' (hi k k') (hi k' k'')

theorem signGerm_self (h : S.IsFraming D b) : S.signGerm D b b = 1 :=
  Germ.coe_eq.2 (h.hasRelSign_self hN hV hD.map_zero)

/-- The relative sign of two framings of a closable operator is a unit. -/
theorem isUnit_signGerm (h : S.IsFraming D b) (h' : S.IsFraming D b') :
    IsUnit (S.signGerm D b b') :=
  IsUnit.of_mul_eq_one _ ((signGerm_mul hN hV hD h h' h).trans (signGerm_self hN hV hD h))

theorem isUnit_of_hasRelSign (h : S.IsFraming D b) (h' : S.IsFraming D b') {s : ℤ}
    (hs : S.HasRelSign D b b' s) : IsUnit s := by
  have hu := isUnit_signGerm hN hV hD h h'
  rw [signGerm_eq_iff.2 hs] at hu
  rcases hs.eq_zero_or with rfl | rfl | rfl
  · rw [Int.cast_zero] at hu
    exact (not_isUnit_zero hu).elim
  · exact isUnit_one
  · exact isUnit_one.neg

end Closable

end SingularInstanton.SobolevData
