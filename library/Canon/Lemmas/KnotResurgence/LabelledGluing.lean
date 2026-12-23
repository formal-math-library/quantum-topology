/-
Two small oriented gluings of ideal tetrahedra with developing maps that can be written down.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.Hyperbolic.DiscreteRealImage
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Lemmas.TuraevViro.IdealExamples
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Canon.Lemmas.Covering.CircleWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Labelled gluings and loops of the circle

* `TuraevViro.IdealExamples.swapped`: two tetrahedra glued along all four faces by the
  transposition of the first two vertices.
* `TuraevViro.IdealExamples.labelled`: two tetrahedra whose vertices carry the labels
  `0, 1, 2, 3`, glued so that labels shift by an integer across each face; `labelHom` is the
  representation that translates by minus the winding of the labels.
* `TuraevViro.IdealExamples.doubledLoop`: the loop around an end of an edge of the doubled
  tetrahedron, with `doubledRealization`.
* `Hyperbolic.moebiusAtInfinity_eq_self_of_three`: fixing `∞`, `0` and `1` is fixing everything.
* `Path.circleMap`: the map of the circle of a loop; homotopic loops give homotopic maps.
-/

noncomputable section

open scoped MatrixGroups unitInterval OnePoint

namespace Path

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A loop as a map of the circle, run as `exp (2 π i s) ↦ γ s`. -/
def circleMap (γ : Path x x) : C(Circle, X) :=
  ⟨fun z => AddCircle.liftIco (1 : ℝ) 0 γ.extend
      ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm z),
    (AddCircle.liftIco_zero_continuous (by simp [γ.extend_zero, γ.extend_one])
      γ.continuous_extend.continuousOn).comp
      (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.continuous⟩

/-- The map of the circle at `exp (2 π i s)`. -/
theorem circleMap_exp (γ : Path x x) (s : I) :
    γ.circleMap (Circle.exp (2 * Real.pi * s)) = γ s := by
  have e : AddCircle.homeomorphCircle (one_ne_zero (α := ℝ)) ((s : ℝ) : AddCircle (1 : ℝ)) =
      Circle.exp (2 * Real.pi * s) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  show AddCircle.liftIco (1 : ℝ) 0 γ.extend _ = _
  rw [← e, Homeomorph.symm_apply_apply]
  rcases s.2.2.lt_or_eq with h | h
  · rw [AddCircle.liftIco_coe_apply (by simpa using ⟨s.2.1, h⟩), γ.extend_apply s.2]
  · rw [show s = 1 from Subtype.ext h, Set.Icc.coe_one, AddCircle.coe_period,
      ← QuotientAddGroup.mk_zero, AddCircle.liftIco_coe_apply (by simp), γ.extend_zero, γ.target]

/-- Every point of the circle is `exp (2 π i s)` for an `s` in the interval. -/
theorem exists_exp_eq (z : Circle) : ∃ s : I, Circle.exp (2 * Real.pi * s) = z := by
  obtain ⟨a, rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective z
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Set.Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = a :=
    ⟨(AddCircle.equivIco 1 0 a : ℝ), by simpa using (AddCircle.equivIco 1 0 a).2,
      AddCircle.coe_equivIco⟩
  exact ⟨⟨t, ht.1, ht.2.le⟩, by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]⟩

/-- Homotopic loops give homotopic maps of the circle. -/
theorem circleMap_homotopic {γ γ' : Path x x} (h : γ.Homotopic γ') :
    γ.circleMap.Homotopic γ'.circleMap := by
  obtain ⟨K⟩ := h
  let q : I × I → I × Circle := fun p => (p.1, Circle.exp (2 * Real.pi * p.2))
  have hq : Continuous q := by fun_prop
  have hsurj : Function.Surjective q := fun ⟨u, z⟩ =>
    (exists_exp_eq z).imp' (fun s => (u, s)) fun s hs => Prod.ext rfl hs
  let F : I × Circle → X := fun p => (K.eval p.1).circleMap p.2
  have hF : F ∘ q = fun p => K p := funext fun p => (K.eval p.1).circleMap_exp p.2
  have hFc : Continuous F :=
    ((hq.isClosedMap.isQuotientMap hq hsurj).continuous_iff).2 (hF ▸ K.continuous)
  refine ⟨⟨⟨F, hFc⟩, fun z => ?_, fun z => ?_⟩⟩
  · show (K.eval 0).circleMap z = γ.circleMap z
    rw [K.eval_zero]
  · show (K.eval 1).circleMap z = γ'.circleMap z
    rw [K.eval_one]

end Path

namespace Hyperbolic

/-- A Möbius transformation that fixes `∞`, `0` and `1` fixes every point at infinity. -/
theorem moebiusAtInfinity_eq_self_of_three {N : SL(2, ℂ)} (hinf : moebiusAtInfinity N ∞ = ∞)
    (h0 : moebiusAtInfinity N ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : moebiusAtInfinity N ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)) (p : OnePoint ℂ) :
    moebiusAtInfinity N p = p := by
  classical
  have hc : N 1 0 = 0 := by
    simpa [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL] using
      OnePoint.smul_infty_eq_self_iff.1 hinf
  have hd := Matrix.SpecialLinearGroup.det_coe N
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  have hd' : N 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
  simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_some_eq_ite, hc,
    hd'] at h0 h1
  have ha : N 0 0 = N 1 1 := by
    rw [h0, add_zero, div_eq_one_iff_eq hd'] at h1
    exact h1
  induction p using OnePoint.rec with
  | infty => exact hinf
  | coe z =>
    simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_some_eq_ite, hc, hd',
      h0, ha]

/-- The translation by `w` at infinity. -/
theorem moebiusAtInfinity_translationMatrix (w : ℂ) (z : ℂ) :
    moebiusAtInfinity (translationMatrix w) (z : OnePoint ℂ) = ((z + w : ℂ) : OnePoint ℂ) := by
  classical
  simp [moebiusAtInfinity, translationMatrix, Matrix.SpecialLinearGroup.toGL,
    OnePoint.smul_some_eq_ite]

/-- An invertible matrix acts at infinity as one of determinant one. -/
theorem exists_moebiusAtInfinity_eq_gl (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    ∃ (g : SL(2, ℂ)) (k : ℂ), k ≠ 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) = !![k * a, k * b; k * c, k * d] := by
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (a * d - b * c)⁻¹ two_pos
  refine ⟨⟨!![k * a, k * b; k * c, k * d], ?_⟩, k, fun h0 => ?_, rfl⟩
  · rw [Matrix.det_fin_two_of, show k * a * (k * d) - k * b * (k * c) =
      k ^ 2 * (a * d - b * c) by ring, hk, inv_mul_cancel₀ h]
  · rw [h0, zero_pow two_ne_zero] at hk
    exact inv_ne_zero h hk.symm

end Hyperbolic

namespace TuraevViro.IdealExamples

open GluedTetrahedra Hyperbolic

/-- The sides of the doubled tetrahedron with the first two vertices of the copy exchanged. -/
@[reducible] def swappedSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := (p.2, if p.2 then Equiv.swap 0 1 p.1 else p.1)
  invFun q := (if q.1 then Equiv.swap 0 1 q.2 else q.2, q.1)
  left_inv := by decide
  right_inv := by decide

/-- Two tetrahedra glued along all four faces by the transposition of the vertices `0` and `1`: an
oriented gluing. -/
abbrev swapped :
    GluedTetrahedra (GluedSpace swappedSide (fun _ => Equiv.swap 0 1) fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := swappedSide
  perm _ := Equiv.swap 0 1
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The sides of the faces of `labelled`. -/
@[reducible] def labelledSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p :=
    if p.2 then ![(false, 3), (true, 0), (true, 2), (true, 3)] p.1
    else ![(false, 0), (false, 1), (false, 2), (true, 1)] p.1
  invFun q :=
    if q.1 then ![(1, true), (3, false), (2, true), (3, true)] q.2
    else ![(0, false), (1, false), (2, false), (0, true)] q.2
  left_inv := by decide
  right_inv := by decide

/-- The gluing maps of `labelled`. -/
@[reducible] def labelledPerm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![3, 0, 1, 2], ![1, 0, 2, 3], ![1, 0, 2, 3], ![1, 3, 0, 2]] f
  invFun := ![![1, 2, 3, 0], ![1, 0, 2, 3], ![1, 0, 2, 3], ![2, 0, 3, 1]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The vertices of the two tetrahedra carry the labels `0, 1, 2, 3` and `1, 0, 2, 3`; the two
middle faces join equal labels, the outer face of each tetrahedron is glued to its innermost one
by decreasing every label by one. -/
abbrev labelled :
    GluedTetrahedra (GluedSpace labelledSide labelledPerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := labelledSide
  perm := labelledPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The label of a vertex. -/
def label (t : Bool) : Fin 4 → ℝ :=
  if t then ![1, 0, 2, 3] else ![0, 1, 2, 3]

/-- The shift of the labels across a face. -/
def shift : Fin 4 → ℝ :=
  ![-1, 0, 0, -1]

/-- Labels shift by `shift` across each face. -/
theorem label_perm (f : Fin 4) {b : Fin 4} (hb : b ≠ (labelledSide (f, false)).2) :
    label (labelledSide (f, true)).1 (labelledPerm f b) =
      label (labelledSide (f, false)).1 b + shift f := by
  fin_cases f <;> fin_cases b <;> simp [label, shift] at hb ⊢ <;> norm_num

/-- The label at a point of the labelled space, less that of the centres, modulo `1`. -/
def labelMap : C(GluedSpace labelledSide labelledPerm fun _ _ => True, UnitAddCircle) where
  toFun := Quot.lift (fun p => ((∑ b, (p.2 : Fin 4 → ℝ) b * label p.1 b - 3 / 2 : ℝ) :
    UnitAddCircle)) fun p q h => by
    obtain ⟨f, hp, h0, hq, hqp⟩ := h
    have hs : ∑ b, (p.2 : Fin 4 → ℝ) b = 1 := p.2.2.1.2
    have key : ∑ c, (q.2 : Fin 4 → ℝ) c * label q.1 c =
        ∑ b, (p.2 : Fin 4 → ℝ) b * label p.1 b + shift f := by
      rw [hqp, hq, hp, ← Equiv.sum_comp (labelledPerm f)]
      calc _ = ∑ b, (p.2 : Fin 4 → ℝ) b *
            (label (labelledSide (f, false)).1 b + shift f) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            show (p.2 : Fin 4 → ℝ) ((labelledPerm f).symm (labelledPerm f b)) * _ = _
            rw [Equiv.symm_apply_apply]
            rcases eq_or_ne b (labelledSide (f, false)).2 with rfl | hb
            · rw [h0, zero_mul, zero_mul]
            · rw [label_perm f hb]
        _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
    rw [key]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, shift f = m :=
      ⟨![-1, 0, 0, -1] f, by fin_cases f <;> simp [shift]⟩
    rw [hm, QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨-m, by simp⟩
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sigma fun t => ?_)
    refine (AddCircle.continuous_mk' 1).comp ((continuous_finsetSum _ fun b _ => ?_).sub
      continuous_const)
    exact ((continuous_apply b).comp continuous_subtype_val).mul (continuous_const (y := label t b))

/-- The translations, as a homomorphism to `PSL(2, ℂ)`, in the negative direction. -/
def translateBack : Multiplicative ℤ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ where
  toFun a := (translationMatrix (-(Multiplicative.toAdd a : ℤ) : ℂ) :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  map_one' := by simp [translationMatrix_zero_eq]
  map_mul' a b := by
    rw [← QuotientGroup.mk_mul, ← translationMatrix_add_eq_mul]
    simp [add_comm]

/-- The translation by minus the winding of the labels. -/
def labelHom (x₀ : GluedSpace labelledSide labelledPerm fun _ _ => True) (h : labelMap x₀ = 0) :
    FundamentalGroup (GluedSpace labelledSide labelledPerm fun _ _ => True) x₀ →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  translateBack.comp (UnitAddCircle.windingAlong labelMap h)

/-- A loop along which the labels rise by `b` translates by `-b`. -/
theorem labelHom_of_lift {x₀ : GluedSpace labelledSide labelledPerm fun _ _ => True}
    (h : labelMap x₀ = 0) (L : Path x₀ x₀) {b : ℝ} {m : ℤ} (hm : b = m) (P : Path (0 : ℝ) b)
    (hP : ∀ s, ((P s : ℝ) : UnitAddCircle) = labelMap (L s)) :
    labelHom x₀ h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
      (translationMatrix (-b : ℂ) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  show translateBack (UnitAddCircle.windingAlong labelMap h _) = _
  rw [UnitAddCircle.windingAlong_of_lift labelMap h L hm P hP, hm]
  rfl

/-- The inversion `w ↦ 1 / w` at infinity. -/
theorem exists_reciprocal :
    ∃ J : SL(2, ℂ), moebiusAtInfinity J ∞ = ((0 : ℂ) : OnePoint ℂ) ∧
      moebiusAtInfinity J ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
      ∀ w : ℂ, w ≠ 0 → moebiusAtInfinity J (w : OnePoint ℂ) = ((w⁻¹ : ℂ) : OnePoint ℂ) := by
  classical
  obtain ⟨J, k, hk, hJ⟩ := exists_moebiusAtInfinity_eq_gl 0 1 1 0 (by norm_num)
  refine ⟨J, ?_, ?_, fun w hw => ?_⟩
  · simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_infty_eq_ite, hJ, hk]
  · simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_some_eq_ite, hJ]
  · simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_some_eq_ite, hJ, hk, hw]
    field_simp

/-- Transformations that send the ideal vertices `∞, 0, 1, z` of the two tetrahedra of `labelled`,
of shapes `4/3` and `3/4`, to their labels. -/
theorem exists_labelling :
    ∃ g : Bool → SL(2, ℂ), ∀ t b, moebiusAtInfinity (g t)
      ((![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        (((if t then 3 / 4 else 4 / 3 : ℂ)) : OnePoint ℂ)] : Fin 4 → OnePoint ℂ) b) =
      ((label t b : ℂ) : OnePoint ℂ) := by
  classical
  obtain ⟨g₀, k, hk, h₀⟩ := exists_moebiusAtInfinity_eq_gl 0 2 (-1) 2 (by norm_num)
  obtain ⟨g₁, l, hl, h₁⟩ := exists_moebiusAtInfinity_eq_gl 2 0 2 (-1) (by norm_num)
  refine ⟨fun t => if t then g₁ else g₀, fun t b => ?_⟩
  cases t <;> fin_cases b <;>
    simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_infty_eq_ite,
      OnePoint.smul_some_eq_ite, h₀, h₁, hk, hl, label] <;> field_simp <;> norm_num [hk, hl]

/-- The corner `(2/3, 1/9, 1/9, 1/9)` of the truncation triangle at the vertex `a`. -/
def cornerPoint (a : Fin 4) : Fin 4 → ℝ :=
  fun b => if b = a then 2 / 3 else 1 / 9

/-- It lies in every truncated tetrahedron. -/
theorem cornerPoint_mem (a : Fin 4) (J : Fin 4 → Prop) :
    cornerPoint a ∈ truncatedTetrahedron J := by
  refine ⟨⟨fun b => ?_, ?_⟩, fun b _ => ?_⟩
  · simp only [cornerPoint]
    split_ifs <;> norm_num
  · fin_cases a <;> simp [cornerPoint, Fin.sum_univ_four] <;> norm_num
  · simp only [cornerPoint]
    split_ifs <;> norm_num

/-- A point of the doubled tetrahedron off the sides is glued to no other. -/
theorem eq_of_mk_eq_doubled {p q : Σ _ : Bool, truncatedTetrahedron fun _ => True}
    (hp : ∀ c, (p.2 : Fin 4 → ℝ) c ≠ 0)
    (h : Quot.mk (GlueStep (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ _ => True) p =
      Quot.mk _ q) : p = q :=
  (QuotInvariant.mk_eq_mk_iff_of_isolated (fun _ ⟨_, _, h0, _, _⟩ => hp _ h0) fun r ⟨f, _, h0, _, hq⟩ =>
    hp f (by rw [hq]; exact h0)).1 h

/-- The vertices of the doubled tetrahedron glued to each other have the same number. -/
theorem cusp_doubled {x y : Bool × Fin 4}
    (h : Quot.mk doubled.VertexStep x = Quot.mk doubled.VertexStep y) : x.2 = y.2 :=
  congrArg (Quot.lift (fun x : Bool × Fin 4 => x.2) fun x y h => by
    obtain ⟨f, -, -, rfl⟩ := h
    rfl) h

/-- The loop around the end at `0` of the edge `{0, 1}` of the doubled tetrahedron. -/
@[reducible] def doubledLoop : doubled.CuspLoop where
  n := 1
  step := ![(false, 1), (true, Equiv.swap 2 3)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The segment of a step of `doubledLoop`. -/
def doubledSegment (i : Fin 2) :
    C(I, GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ _ => True) where
  toFun s := Quot.mk _ ⟨(doubledLoop.step i).1, ⟨CuspLoop.segmentPoint (doubledLoop.step i).2 s,
    CuspLoop.segmentPoint_mem _ _ _⟩⟩
  continuous_toFun := by
    refine continuous_quot_mk.comp (continuous_sigmaMk.comp
      (Continuous.subtype_mk (continuous_pi fun c => ?_) _))
    simp only [CuspLoop.segmentPoint, Function.comp_apply]
    generalize ((doubledLoop.step i).2.symm c) = j
    fin_cases j <;> simp <;> fun_prop

theorem doubledSegment_one (i : Fin 2) : doubledSegment i 1 = doubledSegment (i + 1) 0 := by
  fin_cases i
  · refine Quot.sound ⟨3, rfl, ?_, rfl, ?_⟩
    · simp [CuspLoop.segmentPoint, Equiv.Perm.one_def, Equiv.refl_symm]
    · funext c
      fin_cases c <;> simp [CuspLoop.segmentPoint, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.swap_apply_def]
  · refine (Quot.sound ⟨2, rfl, ?_, rfl, ?_⟩).symm
    · simp [CuspLoop.segmentPoint, Equiv.Perm.one_def, Equiv.refl_symm]
    · funext c
      fin_cases c <;> simp [CuspLoop.segmentPoint, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.swap_apply_def]

/-- The realisation of `doubledLoop`. -/
def doubledRealization : Path (doubledSegment 0 0) (doubledSegment 0 0) :=
  Path.trans ⟨doubledSegment 0, rfl, rfl⟩
    ⟨doubledSegment 1, (doubledSegment_one 0).symm, doubledSegment_one 1⟩

theorem isRealization_doubledRealization : doubledLoop.IsRealization doubledRealization := by
  intro i s
  have hmem : ((i : ℕ) + (s : ℝ)) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    fin_cases i <;> constructor <;> simp <;> linarith [s.2.1, s.2.2]
  show doubledRealization.extend (((i : ℕ) + (s : ℝ)) / ((1 : ℕ) + 1)) = doubledSegment i s
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Path.extend_apply _ hmem]
  simp only [doubledRealization, Path.trans_apply]
  fin_cases i
  · rw [dif_pos (by simp; linarith [s.2.2])]
    exact congrArg (doubledSegment 0) (Subtype.ext (by simp; ring))
  · split_ifs with h
    · simp at h
      have hs : s = 0 := Subtype.ext (le_antisymm (show (s : ℝ) ≤ 0 by linarith) s.2.1)
      subst hs
      exact (congrArg (doubledSegment 0) (Subtype.ext (by simp))).trans (doubledSegment_one 0)
    · exact congrArg (doubledSegment 1) (Subtype.ext (by simp; ring))

end TuraevViro.IdealExamples

end
