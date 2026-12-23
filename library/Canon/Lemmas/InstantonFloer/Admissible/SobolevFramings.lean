/-
Framings of operators on the weighted Sobolev spaces over the cylinder and their relative signs.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections
import Canon.Lemmas.FloerApplications.Signs.KernelDeterminant
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms
import Canon.Lemmas.InstantonFloer.TransportUnique
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Framings of operators on the weighted Sobolev spaces

For an operator that is linear on the weighted Sobolev spaces of all small weights, the relative
signs of framings are symmetric and multiply.  A framing stays one when an equation is reversed,
which reverses its signs, and when further unknowns and equations are joined by an identity matrix,
which does not change them.  So every framing has another one of relative sign `-1`.

## Main results

* `InstantonFloer.Admissible.HasRelSign.mul`: relative signs multiply.
* `InstantonFloer.Admissible.HasRelSign.negRow`: reversing an equation reverses the sign.
* `InstantonFloer.Admissible.IsFraming.exists_hasRelSign_neg`: a framing of the other sign.
* `InstantonFloer.Admissible.hasRelSign_of_det_pos`: framings without added unknowns which are
  positive on one basis of the kernel have the relative sign one.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open SingularInstanton (Border IsLinearOn relSign TransportSign)
open FloerAnalysis.Orientation (stabilise isFraming_stabilise relSign_stabilise)

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {D : (ℝ → FramePair A) → ℝ → FramePair A}
  {b c e : Border (ℝ → FramePair A) (ℝ → FramePair A)}

/-- The section zero is smooth with compact support. -/
theorem zero_mem_testSections (P : BifoldBundle A) : 0 ∈ testSections P :=
  ⟨fun _ => (GaugeAnalysis.pairForms P).zero_mem, fun _ =>
    contDiffOn_const (c := (0 : End3 × (Fin 3 → End3))), 0, fun _ _ => rfl⟩

/-- Test forms do not see null sets. -/
theorem apply_eq_of_mem_testForms {q : (ℝ → FramePair A) → ℝ} (hq : q ∈ testForms A)
    {u v : ℝ → FramePair A} (h : u - v ∈ nullPaths A) : q u = q v := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, η, -, -, -, rfl⟩ := hq
    refine integral_congr_ae ?_
    filter_upwards [h i] with p hp
    have h' : valueAt u i p = valueAt v i p := sub_eq_zero.1 hp
    rw [h']
  | zero => rfl
  | add q r _ _ hq hr => exact congrArg₂ (· + ·) hq hr
  | smul c q _ hq => exact congrArg (c • ·) hq

/-- The forms on classes contain the zero form. -/
theorem zero_mem_classForms : (fun _ : SectionClass A => (0 : ℝ)) ∈ classForms A :=
  ⟨0, zero_mem _, rfl⟩

/-- The forms on classes are closed under change of sign. -/
theorem neg_mem_classForms {q : SectionClass A → ℝ} (hq : q ∈ classForms A) :
    (fun u => -q u) ∈ classForms A := by
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨-r, neg_mem hr, rfl⟩

/-- The border of classes of a border with a reversed equation. -/
theorem classBorder_negRow (b : Border (ℝ → FramePair A) (ℝ → FramePair A)) (i : Fin b.n) :
    classBorder (b.negRow i) = (classBorder b).negRow i :=
  rfl

/-- The border of classes of a border followed by another. -/
theorem classBorder_append (b c : Border (ℝ → FramePair A) (ℝ → FramePair A)) :
    classBorder (b.append c) = (classBorder b).append (classBorder c) := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := c
  have h : (fun j => (Submodule.Quotient.mk (Fin.append ψ ψ' j) : SectionClass A)) =
      Fin.append (fun j => Submodule.Quotient.mk (ψ j)) fun j => Submodule.Quotient.mk (ψ' j) :=
    funext (Fin.addCases (fun j => by simp) fun j => by simp)
  exact congrArg (fun φ => (⟨m + m', n + n', φ, _, _⟩ : Border (SectionClass A) (SectionClass A))) h

/-- The border of classes of a stabilised border. -/
theorem classBorder_stabilise (b : Border (ℝ → FramePair A) (ℝ → FramePair A)) (k : ℕ) :
    classBorder (stabilise b k) = stabilise (classBorder b) k :=
  classBorder_append b _

/-- The forms of a border take the same values on a section and on its class. -/
theorem IsTestBorder.classBorder_mk (hb : IsTestBorder P b) (u : ℝ → FramePair A) :
    (classBorder b).Q (Submodule.Quotient.mk u) = b.Q u :=
  funext fun i => apply_eq_of_mem_testForms (hb.2 i)
    ((Submodule.Quotient.eq _).1 (Quotient.out_eq _))

/-- A complex framing is a framing by an even number of unknowns and equations. -/
theorem IsComplexFraming.isFraming {J : (ℝ → FramePair A) → ℝ → FramePair A}
    (hb : IsComplexFraming P D J b) : IsFraming P D b ∧ Even b.m ∧ Even b.n := by
  refine ⟨⟨hb.1, hb.2.mono fun ε h => ?_⟩, ?_⟩
  · obtain ⟨_, _, _, _, _, -, -, h⟩ := h
    exact h
  · obtain ⟨ε, k, l, _, _, _, h, -⟩ := hb.2.exists
    exact ⟨⟨k, (congrArg (·.m) h).trans (mul_two k)⟩, l, (congrArg (·.n) h).trans (mul_two l)⟩

/-- Reversing an equation of a framing gives a framing. -/
theorem IsFraming.negRow (hb : IsFraming P D b) (i : Fin b.n) : IsFraming P D (b.negRow i) := by
  refine ⟨⟨hb.1.1, fun j => ?_⟩, hb.2.mono fun ε h => h.negRow (fun q => neg_mem_classForms) i⟩
  rcases eq_or_ne (show Fin b.n from j) i with h | h
  · rw [show (fun u => (b.negRow i).Q u j) = -fun u => b.Q u i from funext fun u =>
      (congrArg (Function.update (b.Q u) i (-b.Q u i)) h).trans (Function.update_self _ _ _)]
    exact neg_mem (hb.1.2 i)
  · rw [show (fun u => (b.negRow i).Q u j) = fun u => b.Q u j from funext fun u =>
      Function.update_of_ne h _ _]
    exact hb.1.2 j

/-- Reversing an equation of the first framing reverses the sign of the transport. -/
theorem IsTransportSign.negRow_left {D : ℝ → ℝ → (ℝ → FramePair A) → ℝ → FramePair A}
    {b c : ℝ → Border (ℝ → FramePair A) (ℝ → FramePair A)} {s : ℤ} (h : IsTransportSign P D b c s)
    (i : ∀ T, Fin (b T).n) : IsTransportSign P D (fun T => (b T).negRow (i T)) c (-s) := by
  refine h.mono fun ε h => h.mono fun T h => ?_
  obtain ⟨⟨U0, hU, hl⟩, T0, hT⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  rw [← hU, ← hT] at h ⊢
  exact h.negRow_left (fun q => neg_mem_classForms) T0.zero_mem (fun _ hv _ => T0.sub_mem hv) (i T)

/-- Reversing an equation of the second framing reverses the sign of the transport. -/
theorem IsTransportSign.negRow_right {D : ℝ → ℝ → (ℝ → FramePair A) → ℝ → FramePair A}
    {b c : ℝ → Border (ℝ → FramePair A) (ℝ → FramePair A)} {s : ℤ} (h : IsTransportSign P D b c s)
    (i : ∀ T, Fin (c T).n) : IsTransportSign P D b (fun T => (c T).negRow (i T)) (-s) := by
  refine h.mono fun ε h => h.mono fun T h => ?_
  obtain ⟨⟨U0, hU, hl⟩, T0, hT⟩ := h.1 1 ⟨zero_le_one, le_rfl⟩
  rw [← hU, ← hT] at h ⊢
  exact h.negRow_right hl (fun q => neg_mem_classForms) (i T)

variable (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
  IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0))

include hD

/-- The relative sign of a framing and itself is one. -/
theorem IsFraming.hasRelSign_self (hb : IsFraming P D b) : HasRelSign P D b b 1 := by
  filter_upwards [hD, hb.2] with ε ⟨⟨U0, hU, hl⟩, T0, hT⟩ h
  rw [← hU, ← hT] at h ⊢
  exact SingularInstanton.relSign_self h U0.zero_mem T0.zero_mem hl.map_zero

/-- Relative signs are symmetric. -/
theorem HasRelSign.symm {s : ℤ} (h : HasRelSign P D b c s) : HasRelSign P D c b s := by
  filter_upwards [hD, h] with ε ⟨⟨U0, hU, hl⟩, T0, hT⟩ h
  rw [← hU, ← hT] at h ⊢
  rwa [SingularInstanton.relSign_comm hl]

/-- Relative signs multiply. -/
theorem HasRelSign.mul (hb : IsFraming P D b) (hc : IsFraming P D c) (he : IsFraming P D e)
    {s s' : ℤ} (h : HasRelSign P D b c s) (h' : HasRelSign P D c e s') :
    HasRelSign P D b e (s * s') := by
  filter_upwards [hD, h, h', hb.2, hc.2, he.2] with ε ⟨⟨U0, hU, hl⟩, T0, hT⟩ h h' hb hc he
  rw [← hU, ← hT] at h h' hb hc he ⊢
  rw [← h, ← h', SingularInstanton.relSign_mul hl hb hc he (hb.index_eq hl hc)
    (hc.index_eq hl he)]

/-- Reversing an equation of a framing reverses relative signs. -/
theorem HasRelSign.negRow {s : ℤ} (h : HasRelSign P D b c s) (i : Fin b.n) :
    HasRelSign P D (b.negRow i) c (-s) := by
  filter_upwards [hD, h] with ε ⟨⟨U0, hU, hl⟩, T0, hT⟩ h
  rw [← hU, ← hT] at h ⊢
  exact (SingularInstanton.relSign_negRow_left (f := classBorder b)
    (fun q => neg_mem_classForms) T0.zero_mem (fun w hw w' hw' => T0.sub_mem hw hw') i).trans
      (congrArg Neg.neg h)

/-- A framing with further unknowns and equations, joined by an identity matrix, is a framing. -/
theorem IsFraming.stabilise (hb : IsFraming P D b) (k : ℕ) : IsFraming P D (stabilise b k) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, n, ψ, Q, N⟩ := b
    exact ⟨Fin.addCases (fun j => (congrArg (· ∈ testSections P) (Fin.append_left ψ 0 j)).mpr
      (hb.1.1 j)) fun j => (congrArg (· ∈ testSections P) (Fin.append_right ψ 0 j)).mpr
        (zero_mem_testSections P), Fin.addCases (fun i => by
          simpa [FloerAnalysis.Orientation.stabilise, Border.append, Border.Q] using hb.1.2 i)
        fun i => by
          simpa [FloerAnalysis.Orientation.stabilise, Border.append, Border.Q] using
            (show (fun _ => (0 : ℝ)) ∈ testForms A from (testForms A).zero_mem)⟩
  · filter_upwards [hD, hb.2] with ε ⟨⟨U0, hU, hl⟩, T0, hT⟩ h
    rw [← hU, ← hT] at h ⊢
    rw [classBorder_stabilise]
    exact isFraming_stabilise zero_mem_classForms h k

/-- Further unknowns and equations joined by an identity matrix do not change relative signs. -/
theorem IsFraming.hasRelSign_stabilise (hb : IsFraming P D b) (k : ℕ) :
    HasRelSign P D (FloerAnalysis.Orientation.stabilise b k) b 1 := by
  filter_upwards [hD, hb.2] with ε ⟨⟨U0, hU, hl⟩, T0, hT⟩ h
  rw [← hU, ← hT] at h ⊢
  rw [classBorder_stabilise, relSign_stabilise hl zero_mem_classForms h]

/-- Every framing has another one of relative sign minus one. -/
theorem IsFraming.exists_hasRelSign_neg (hb : IsFraming P D b) :
    ∃ c, IsFraming P D c ∧ HasRelSign P D c b (-1) := by
  have hn := (FloerAnalysis.Orientation.stabilise_level b 1).2
  let i : Fin (FloerAnalysis.Orientation.stabilise b 1).n := ⟨b.n, by omega⟩
  exact ⟨_, (hb.stabilise hD 1).negRow i, (hb.hasRelSign_stabilise hD 1).negRow hD i⟩

/-- Two framings without added unknowns which are positive on a basis of the kernel have the
relative sign one. -/
theorem hasRelSign_of_det_pos {k : ℕ} {v : Fin k → ℝ → FramePair A}
    (hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, (Submodule.Quotient.mk (v j) : SectionClass A) ∈
      sobolevSpace P ε 1 ∧ extend P ε D (Submodule.Quotient.mk (v j)) = 0)
    (hb : IsFraming P D b) (hc : IsFraming P D c) (hbm : b.m = 0) (hcm : c.m = 0) (hbn : b.n = k)
    (hcn : c.n = k) (hb' : 0 < (Matrix.of fun i j => b.Q (v j) (Fin.cast hbn.symm i)).det)
    (hc' : 0 < (Matrix.of fun i j => c.Q (v j) (Fin.cast hcn.symm i)).det) :
    HasRelSign P D b c 1 := by
  filter_upwards [hD, hb.2, hc.2, hv] with ε hD h h' hv
  have h1 := hb.1.classBorder_mk
  have h2 := hc.1.classBorder_mk
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := c
  obtain rfl : m = 0 := hbm
  obtain rfl : m' = 0 := hcm
  obtain rfl : n = k := hbn
  obtain rfl : n' = n := hcn
  obtain ⟨⟨E, hE, hE'⟩, F, hF⟩ := hD
  rw [← hE] at h h' hv ⊢
  rw [← hF] at h h' ⊢
  have h3 := FarFloer.Signs.relSign_mul_sign_det hE' h h' (fun j => (hv j).1) (fun j => (hv j).2)
  have h4 : (FarFloer.Signs.valueMatrix (fun u : SectionClass A => Q u.out)
      fun j => Submodule.Quotient.mk (v j)) = Matrix.of fun i j => Q (v j) i :=
    Matrix.ext fun i j => congrFun (h1 (v j)) i
  have h5 : (FarFloer.Signs.valueMatrix (fun u : SectionClass A => Q' u.out)
      fun j => Submodule.Quotient.mk (v j)) = Matrix.of fun i j => Q' (v j) i :=
    Matrix.ext fun i j => congrFun (h2 (v j)) i
  have h6 : SignType.sign (Matrix.of fun i j => Q (v j) i).det = 1 := sign_pos hb'
  have h7 : SignType.sign (Matrix.of fun i j => Q' (v j) i).det = 1 := sign_pos hc'
  erw [h4, h5, h6, h7] at h3
  exact (mul_one _).symm.trans h3

end InstantonFloer.Admissible
