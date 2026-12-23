/-
The sum of a complex line and a trivial line over a manifold with an atlas in the sense of bifolds.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Canon.Lemmas.GaugeAnalysis.SphereMarking.Phase
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ComplexLine

/-!
# The sum of a complex line and a trivial line

A complex line in the trivial bundle with fibre `ℂ × ℂ` is given by a section without zeros in each
chart.  Over one point the sections of two charts differ by a complex number, whose phase turns the
frames of the sum of the line and a trivial real line, and the rates at which the sections turn are
a connection.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.LineFrames`: sections of a line in the charts.
* `FurtherProofs.InstantonKnot.Official.LineFrames.bundle`: the bundle.
* `FurtherProofs.InstantonKnot.Official.LineFrames.form`: the connection.

## Main results

* `FurtherProofs.InstantonKnot.Official.LineFrames.isConnection_form`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.Marking GaugeAnalysis.SphereMarking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Sections without zeros of a complex line in the trivial bundle with fibre `ℂ × ℂ`, one in each
chart. -/
structure LineFrames (A : BifoldAtlas n I M (∅ : Set M)) where
  /-- The section in a chart. -/
  toFun : A.Index → Coord n → ℂ × ℂ
  /-- It is smooth. -/
  contDiffOn (i : A.Index) : ContDiffOn ℝ ∞ (toFun i) (A.domain i)
  /-- It has no zeros. -/
  ne_zero (i : A.Index) : ∀ x ∈ A.domain i, toFun i x ≠ 0
  /-- Over one point the values in two charts lie in one line. -/
  proportional (i j : A.Index) : ∀ x ∈ A.domain i, ∀ y ∈ A.domain j, A.chart i x = A.chart j y →
    (toFun i x).1 * (toFun j y).2 = (toFun j y).1 * (toFun i x).2

namespace LineFrames

variable {A : BifoldAtlas n I M (∅ : Set M)} (s : LineFrames A) {i j l : A.Index} {x y z : Coord n}

theorem size_pos (hx : x ∈ A.domain i) : 0 < lengthSq (s.toFun i x) :=
  lengthSq_pos (s.ne_zero i x hx)

/-- The product of the sections of two charts, which turns the one into the other. -/
def product (i j : A.Index) (x y : Coord n) : ℂ :=
  spinorInner (s.toFun j y) (s.toFun i x)

/-- The section of one chart is a multiple of that of the other. -/
theorem smul_eq (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (h : A.chart i x = A.chart j y) :
    s.product i j x y • s.toFun j y = (lengthSq (s.toFun j y) : ℂ) • s.toFun i x := by
  have hp := s.proportional i j x hx y hy h
  rw [coe_lengthSq, product, spinorInner]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination -conj (s.toFun j y).2 * hp
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination conj (s.toFun j y).1 * hp

theorem product_ne_zero (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (h : A.chart i x = A.chart j y) : s.product i j x y ≠ 0 := fun h0 => by
  have h1 := s.smul_eq hx hy h
  rw [h0, zero_smul, eq_comm, smul_eq_zero, Complex.ofReal_eq_zero] at h1
  exact h1.elim (s.size_pos hy).ne' (s.ne_zero i x hx)

/-- The products form a cocycle up to a size. -/
theorem product_mul (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (h : A.chart i x = A.chart j y) :
    s.product j l y z * s.product i j x y = (lengthSq (s.toFun j y) : ℂ) * s.product i l x z := by
  have h1 := s.smul_eq hx hy h
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg Prod.snd h1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  rw [show s.product j l y z = conj (s.toFun l z).1 * (s.toFun j y).1 +
      conj (s.toFun l z).2 * (s.toFun j y).2 from rfl,
    show s.product i l x z = conj (s.toFun l z).1 * (s.toFun i x).1 +
      conj (s.toFun l z).2 * (s.toFun i x).2 from rfl]
  linear_combination conj (s.toFun l z).1 * e1 + conj (s.toFun l z).2 * e2

/-- The phase by which the frames change. -/
def change (i j : A.Index) (x y : Coord n) : Circle := phase (s.product i j x y)

theorem change_self (hx : x ∈ A.domain i) : s.change i i x x = 1 := by
  rw [change, product, spinorInner_self]
  exact phase_ofReal (s.size_pos hx)

theorem change_mul (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (hz : z ∈ A.domain l)
    (h : A.chart i x = A.chart j y) (h' : A.chart j y = A.chart l z) :
    s.change j l y z * s.change i j x y = s.change i l x z := by
  rw [change, change, change, ← phase_mul (s.product_ne_zero hy hz h') (s.product_ne_zero hx hy h),
    s.product_mul hx hy h, phase_mul (by exact_mod_cast (s.size_pos hy).ne')
      (s.product_ne_zero hx hz (h.trans h')), phase_ofReal (s.size_pos hy), one_mul]

theorem contDiffOn_fst (i : A.Index) : ContDiffOn ℝ ∞ (fun x => (s.toFun i x).1) (A.domain i) :=
  contDiff_fst.comp_contDiffOn (s.contDiffOn i)

theorem contDiffOn_snd (i : A.Index) : ContDiffOn ℝ ∞ (fun x => (s.toFun i x).2) (A.domain i) :=
  contDiff_snd.comp_contDiffOn (s.contDiffOn i)

/-- The product is smooth along a change of charts. -/
theorem contDiffOn_product {U : Set (Coord n)} {ψ : Coord n → Coord n} (h : A.IsLift i j U ψ) :
    ContDiffOn ℝ ∞ (fun r => s.product i j r (ψ r)) U := by
  have h1 := (s.contDiffOn_fst j).comp h.2.2.2.1 h.2.2.1
  have h2 := (s.contDiffOn_snd j).comp h.2.2.2.1 h.2.2.1
  exact ((Complex.conjCLE.contDiff.comp_contDiffOn h1).mul ((s.contDiffOn_fst i).mono h.2.1)).add
    ((Complex.conjCLE.contDiff.comp_contDiffOn h2).mul ((s.contDiffOn_snd i).mono h.2.1))

theorem contDiffOn_turn_change {U : Set (Coord n)} {ψ : Coord n → Coord n} (h : A.IsLift i j U ψ) :
    ContDiffOn ℝ ∞ (fun r => turn (s.change i j r (ψ r))) U :=
  contDiffOn_turn_phase (s.contDiffOn_product h) fun r hr =>
    s.product_ne_zero (h.2.1 hr) (h.2.2.1 hr) (h.2.2.2.2 r hr).symm

/-- The sum of the line and a trivial real line. -/
def bundle : BifoldBundle A where
  transition i j x y := turn (s.change i j x y)
  isRotation _ _ _ _ _ _ _ := isRotation_turn _
  transition_self i x hx := by rw [s.change_self hx.1, turn_one]
  transition_comp i j l x y z hx hy hz h h' := by
    rw [← turn_mul, s.change_mul hx.1 hy.1 hz.1 h h']
  exists_extension i j U ψ h := ⟨_, s.contDiffOn_turn_change h, fun _ _ _ => rfl⟩
  nontrivial_action i x hx g hg h1 hgx := absurd (isFree_of_mem_domain hx g hg hgx) h1

/-! ### The connection -/

/-- The rate at which a section turns along a vector. -/
def rate (i : A.Index) (x : Coord n) : Coord n →ₗ[ℝ] ℝ where
  toFun v := (spinorInner (s.toFun i x) (fderiv ℝ (s.toFun i) x v)).im / lengthSq (s.toFun i x)
  map_add' v w := by
    rw [map_add, ← add_div, ← Complex.add_im]
    congr 2
    simp only [spinorInner, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c v := by
    rw [map_smul, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, ← Complex.im_ofReal_mul]
    congr 2
    simp only [spinorInner, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    ring

/-- The connection of the rates. -/
def form : FrameOneForm A := fun i x μ =>
  (A.domain i).indicator (fun x => s.rate i x (EuclideanSpace.single μ 1) • generator) x

theorem form_of_mem (hx : x ∈ A.domain i) (μ : Fin n) :
    s.form i x μ = s.rate i x (EuclideanSpace.single μ 1) • generator :=
  indicator_of_mem hx _

theorem contDiffOn_rate (i : A.Index) (v : Coord n) :
    ContDiffOn ℝ ∞ (fun x => s.rate i x v) (A.domain i) := by
  have h1 := s.contDiffOn_fst i
  have h2 := s.contDiffOn_snd i
  have h3 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (s.toFun i) x v) (A.domain i) :=
    ((s.contDiffOn i).fderiv_of_isOpen (m := ∞) (A.isOpen_domain i) (by simp)).clm_apply
      contDiffOn_const
  have hc := Complex.conjCLE.contDiff (n := ∞)
  refine ContDiffOn.div (Complex.imCLM.contDiff.comp_contDiffOn
    (((hc.comp_contDiffOn h1).mul (contDiff_fst.comp_contDiffOn h3)).add
      ((hc.comp_contDiffOn h2).mul (contDiff_snd.comp_contDiffOn h3)))) ?_
    fun x hx => (s.size_pos hx).ne'
  have hn : ∀ {f : Coord n → ℂ}, ContDiffOn ℝ ∞ f (A.domain i) →
      ContDiffOn ℝ ∞ (fun x => Complex.normSq (f x)) (A.domain i) := fun hf =>
    (Complex.reCLM.contDiff.comp_contDiffOn ((hc.comp_contDiffOn hf).mul hf)).congr fun x _ => by
      rw [← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self]
      rfl
  exact (hn h1).add (hn h2)

/-- **The rates are a connection.** -/
theorem isConnection_form : s.bundle.IsConnection s.form := by
  refine ⟨fun i μ => ((s.contDiffOn_rate i _).smul contDiffOn_const).congr fun x hx =>
      s.form_of_mem hx μ, fun i x hx => funext fun μ => indicator_of_notMem hx _,
    fun i x μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · by_cases hx : x ∈ A.domain i
    · rw [s.form_of_mem hx, star_smul, star_generator, smul_neg, star_trivial]
    · rw [show s.form i x μ = 0 from indicator_of_notMem hx _]
      exact (star_zero End3).trans neg_zero.symm
  set e : Coord n := EuclideanSpace.single μ 1
  have hx := hl.2.1 hr
  have hy := hl.2.2.1 hr
  have hov := (hl.2.2.2.2 r hr).symm
  have hψ : DifferentiableAt ℝ ψ r :=
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
  have hd : ∀ {i : A.Index} {x : Coord n}, x ∈ A.domain i → DifferentiableAt ℝ (s.toFun i) x :=
    fun hx => ((s.contDiffOn _).contDiffAt ((A.isOpen_domain _).mem_nhds hx)).differentiableAt
      (by simp)
  have hs : ∑ ν, jacobian ψ r ν μ • s.form j (ψ r) ν =
      s.rate j (ψ r) (fderiv ℝ ψ r e) • generator := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (fderiv ℝ ψ r e), map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun ν _ => ?_)
      (Finset.sum_smul (R := ℝ) (M := End3)).symm
    rw [s.form_of_mem hy, map_smul, smul_eq_mul, ← smul_smul]
    simp [jacobian, e]
  have hline : HasDerivAt (fun t : ℝ => r + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add r
  have hr0 : r + (0 : ℝ) • e = r := by simp
  have ha := (hd hx).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hr0.symm
  have hb := (hd hy).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hr0.symm) (by simp)
  have hu := hasDerivAt_spinorInner ha hb
  have key := hasDerivAt_turn_phase hu (by
    simp only [Function.comp_apply, hr0]
    exact s.product_ne_zero hx hy hov)
  have hdiff : DifferentiableAt ℝ (fun t => turn (s.change i j t (ψ t))) r :=
    ((s.contDiffOn_turn_change hl).contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
  have hp := (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hr0.symm).unique key
  simp only [Function.comp_apply, hr0] at hp
  rw [im_conj_mul_spinorInner _ _ (s.proportional i j r hx (ψ r) hy hov) (s.ne_zero i r hx)
    (s.ne_zero j _ hy)] at hp
  have hp' : pderiv μ (fun t => s.bundle.transition i j t (ψ t)) r =
      (s.rate i r e - s.rate j (ψ r) (fderiv ℝ ψ r e)) •
        (turn (s.change i j r (ψ r)) * generator) := by
    rw [← generator_turn]
    exact hp
  rw [hp', hs, s.form_of_mem hx]
  show _ • generator * turn (s.change i j r (ψ r)) =
    turn (s.change i j r (ψ r)) * (_ • generator) - _
  have h1 : ∀ (c : ℝ) (a b : End3), (c • a) * b = c • (a * b) := fun _ _ _ => rfl
  have h2 : ∀ (c : ℝ) (a b : End3), a * (c • b) = c • (a * b) := fun c a b =>
    ContinuousLinearMap.comp_smul a c b
  rw [h1, h2, generator_turn, show EuclideanSpace.single μ (1 : ℝ) = e from rfl]
  module

end LineFrames

end FurtherProofs.InstantonKnot.Official

end
