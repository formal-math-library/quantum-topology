/-
The Euler characteristic of a compact curve is half the number of its ends.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveEnds
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerParts
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The Euler characteristic of a compact curve with ends

An arc of a compact curve with ends has two ends and Euler characteristic one, and a circle has no
end and Euler characteristic zero.  So twice the Euler characteristic of the curve is the number of
its ends.  Charts with values in the line and in the half-line show that a space is such a curve.

## Main results

* `Supplements.MarkedRegion.isCurveWithEnds_of_charts`: a space with such charts is a curve.
* `Supplements.MarkedRegion.two_mul_eulerCharacteristic_of_isCurveWithEnds`.
-/

open Set Topology AlgebraicTopology Jordan ComparisonTheorems.WehrliEmbedded
open scoped NNReal

noncomputable section

namespace Supplements.MarkedRegion

section Charts

variable {X : Type*} [TopologicalSpace X] {x : X} {O : Set X}

/-- A point in the domain of a chart with values in the line lies in a small open arc. -/
theorem exists_openArc (e : OpenPartialHomeomorph X ℝ) (hx : x ∈ e.source) (hO : IsOpen O)
    (hxO : x ∈ O) : ∃ g : ℝ → X, IsOpenEmbedding g ∧ x ∈ range g ∧ range g ⊆ O := by
  set f := e.restrOpen O hO
  have hxf : x ∈ f.source := ⟨hx, hxO⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 f.open_target _ (f.map_source hxf)
  set b := OpenPartialHomeomorph.univBall (f x) ε
  have hbt : ∀ t, b t ∈ f.target := fun t => hb (by
    rw [← OpenPartialHomeomorph.univBall_target _ hε]
    exact b.map_source (by simp [b]))
  refine ⟨b.trans f.symm, OpenPartialHomeomorph.isOpenEmbedding _ ?_, ⟨0, ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact eq_univ_of_forall fun t => ⟨by simp [b], hbt t⟩
  · show f.symm (b 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, f.left_inv hxf]
  · rintro _ ⟨t, rfl⟩
    exact (f.map_target (hbt t)).2

/-- The half-line as a short half-open interval. -/
def shorten {ε : ℝ≥0} (hε : 0 < ε) : OpenPartialHomeomorph ℝ≥0 ℝ≥0 where
  toFun t := ε * (t / (1 + t))
  invFun y := y / (ε - y)
  source := univ
  target := Iio ε
  map_source' t _ := by
    refine (mul_lt_iff_lt_one_right hε).2 ?_
    rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_left t one_pos
  map_target' _ _ := trivial
  left_inv' t _ := by
    have h : ε - ε * (t / (1 + t)) = ε / (1 + t) := by
      refine tsub_eq_of_eq_add ?_
      field_simp
    rw [h]
    field_simp
  right_inv' y hy := by
    have hy' : 0 < ε - y := tsub_pos_of_lt hy
    have h : 1 + y / (ε - y) = ε / (ε - y) := by
      rw [eq_div_iff hy'.ne', add_mul, one_mul, div_mul_cancel₀ _ hy'.ne',
        tsub_add_cancel_of_le (le_of_lt hy)]
    rw [h]
    field_simp
  open_source := isOpen_univ
  open_target := isOpen_Iio
  continuousOn_toFun := by
    refine (continuous_const.mul (continuous_id.div (by fun_prop) fun t => ?_)).continuousOn
    positivity
  continuousOn_invFun := continuousOn_id.div (by fun_prop) fun y hy => (tsub_pos_of_lt hy).ne'

/-- A point that a chart with values in the half-line takes to its end is the end of a half-open
arc. -/
theorem exists_halfOpenArc (e : OpenPartialHomeomorph X ℝ≥0) (hx : x ∈ e.source) (hx0 : e x = 0) :
    ∃ h : ℝ≥0 → X, IsOpenEmbedding h ∧ h 0 = x ∧ ∀ t, h t ∈ e.source ∧ (e (h t) = 0 → t = 0) := by
  obtain ⟨ε, hε, hb⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ Iio ε ⊆ e.target := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
    refine ⟨⟨ε, hε.le⟩, hε, fun y hy => hb ?_⟩
    rw [hx0, Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    exact hy
  set b := shorten hε
  have hbt : ∀ t, b t ∈ e.target := fun t => hb (b.map_source (mem_univ t))
  have hb0 : b 0 = 0 := by
    show ε * (0 / (1 + 0)) = 0
    simp
  refine ⟨b.trans e.symm, OpenPartialHomeomorph.isOpenEmbedding _ ?_, ?_, fun t =>
    ⟨e.map_target (hbt t), fun h => b.injOn (mem_univ t) (mem_univ 0) ?_⟩⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact eq_univ_of_forall fun t => ⟨trivial, hbt t⟩
  · show e.symm (b 0) = x
    rw [hb0, ← hx0, e.left_inv hx]
  · have h1 : e (e.symm (b t)) = 0 := h
    rw [e.right_inv (hbt t)] at h1
    rw [h1, hb0]

/-- **Charts of a curve with ends**: each point off the closed set `B` lies in the domain of a chart
with values in the line, and each point of `B` in the domain of a chart with values in the half-line
that takes exactly the points of `B` to zero. -/
theorem isCurveWithEnds_of_charts {B : Set X} (hB : IsClosed B)
    (h : ∀ x ∉ B, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source)
    (h' : ∀ x ∈ B, ∃ e : OpenPartialHomeomorph X ℝ≥0, x ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ B ↔ e y = 0) : IsCurveWithEnds B := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨e, he⟩ := h x hx
    obtain ⟨g, hg, hxg, hgB⟩ := exists_openArc e he hB.isOpen_compl hx
    exact ⟨g, hg, hxg, disjoint_left.2 fun y hy => hgB hy⟩
  · obtain ⟨e, he, heB⟩ := h' x hx
    obtain ⟨g, hg, hgx, h0⟩ := exists_halfOpenArc e he ((heB x he).1 hx)
    exact ⟨g, hg, hgx, fun t ht => (h0 t).2 ((heB _ (h0 t).1).1 ht)⟩

end Charts

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- An arc has Euler characteristic one. -/
theorem eulerCharacteristic_arc {A : Set X} {a b : X} (hA : IsArc A a b) :
    IsHomologyFinite A 3 ∧ eulerCharacteristic A = 1 := by
  obtain ⟨γ, hγ, hγi, rfl, -, -⟩ := hA
  have he : IsEmbedding fun t : Icc (0 : ℝ) 1 => γ t :=
    (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hγ) fun s t h =>
      Subtype.ext (hγi s.2 t.2 h)).isEmbedding
  let e : Icc (0 : ℝ) 1 ≃ₜ ↥(γ '' Icc 0 1) := he.toHomeomorph.trans
    (Homeomorph.setCongr (by ext z; simp))
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := e.symm.contractibleSpace
  exact ⟨isHomologyFinite_of_contractibleSpace.mono (by norm_num),
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _⟩

/-- A circle has Euler characteristic zero. -/
theorem eulerCharacteristic_jordanCurve {A : Set X} (hA : IsJordanCurve A) :
    IsHomologyFinite A 3 ∧ eulerCharacteristic A = 0 := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hA
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := Unit))
  let e : Circle × Unit ≃ₜ range γ :=
    (Homeomorph.prodPUnit Circle).trans (hγ.isClosedEmbedding hγi).isEmbedding.toHomeomorph
  exact ⟨h1.of_homotopyEquiv e.symm.toHomotopyEquiv,
    (eulerCharacteristic_eq_of_homeomorph e.symm).trans h2⟩

/-- **Twice the Euler characteristic of a compact curve with ends is the number of its ends**, and
its homology is of finite type. -/
theorem two_mul_eulerCharacteristic_of_isCurveWithEnds [SecondCountableTopology X] [CompactSpace X]
    {B : Set X} (hB : IsCurveWithEnds B) :
    (∃ N, IsHomologyFinite X N) ∧ 2 * eulerCharacteristic X = B.ncard := by
  classical
  have hfin : (range (connectedComponent : X → Set X)).Finite := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : X → Set X)
      hB.isOpen_connectedComponent fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
    refine (s.finite_toSet.image connectedComponent).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨y, hy, connectedComponent_eq hxy⟩
  have := hfin.fintype
  have hd : Pairwise (Function.onFun Disjoint
      (Subtype.val : range (connectedComponent : X → Set X) → Set X)) := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    exact connectedComponent_disjoint fun e => h (Subtype.ext e)
  have ho : ∀ K : range (connectedComponent : X → Set X), IsOpen (K : Set X) := by
    rintro ⟨_, x, rfl⟩
    exact hB.isOpen_connectedComponent x
  have hcov : ⋃ K : range (connectedComponent : X → Set X), (K : Set X) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨_, x, rfl⟩, mem_connectedComponent⟩
  have hK : ∀ K : range (connectedComponent : X → Set X), IsHomologyFinite ↥(K : Set X) 3 ∧
      ((K : Set X) ∩ B).Finite ∧
      2 * eulerCharacteristic ↥(K : Set X) = ((K : Set X) ∩ B).ncard := by
    rintro ⟨_, x, rfl⟩
    rcases hB.isArc_or_isJordanCurve x with ⟨a, b, hab, hends⟩ | ⟨hJ, hdis⟩
    · obtain ⟨h1, h2⟩ := eulerCharacteristic_arc hab
      refine ⟨h1, ?_, ?_⟩
      · rw [hends]
        exact toFinite _
      · rw [h2, hends, ncard_pair hab.ne]
        rfl
    · obtain ⟨h1, h2⟩ := eulerCharacteristic_jordanCurve hJ
      refine ⟨h1, ?_, ?_⟩
      · rw [hdis.inter_eq]
        exact finite_empty
      · rw [h2, hdis.inter_eq, ncard_empty]
        rfl
  obtain ⟨N, -, hN, -⟩ := exists_isHomologyFinite_of_parts _ ho hd Finset.univ fun K _ => (hK K).1
  refine ⟨⟨N, hN.of_homeomorph ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ X))⟩, ?_⟩
  · rw [← hcov]
    simp
  · rw [eulerCharacteristic_eq_sum_of_parts _ ho hd hcov fun K => (hK K).1, Finset.mul_sum,
      Finset.sum_congr rfl fun K _ => (hK K).2.2, ← Nat.cast_sum, ← finsum_eq_sum_of_fintype,
      ← ncard_iUnion_of_finite (fun K => (hK K).2.1) fun K L h =>
        (hd h).mono inter_subset_left inter_subset_left, ← iUnion_inter, hcov, univ_inter]

end Supplements.MarkedRegion
