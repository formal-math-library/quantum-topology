/-
Instanton homology of the product of an odd torus and the circle, with its symmetries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelForm
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Copy
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.ParallelForm
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Coherent
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Hessian
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnitForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Symmetry

/-!
# Instanton homology of the product of an odd torus and the circle

The flat three-torus needs no perturbation.  The automorphisms of the bundle which are gauge
transformations over both halves of the circle keep the signs.  There is one generator up to these
automorphisms, and it has degree zero, since there is a parallel one-form.

## Main definitions

* `FurtherProofs.Orbifold.TorusRing.floer`: the three-torus with data of its instanton homology.
* `FurtherProofs.Orbifold.TorusRing.symmetry`: the automorphisms.

## Main results

* `FurtherProofs.Orbifold.TorusRing.degree_symmetry`: the degree is zero.
* `FurtherProofs.Orbifold.TorusRing.differential_symmetry`: the differential is zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Complex linear limits have degree zero.** -/
theorem SliceDatum.NormalSigns.degree_inl_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}
    (D : N.NormalSigns) (hN : N.term.IsRegular) {B : {B // N.term.IsCritical B}}
    {C : ComplexTerm D.unitForm} (hC : C.1 = N.term.limitTerm B.2.1) : D.degree (.inl B) = 0 := by
  obtain ⟨p, q, S, hS, i⟩ := (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0 (.inl B)
    (.inl B) (.inr C : Label D.unitForm)).second.exists_isInvertible
  have h1 := D.areNormalSigns.hasParity (.inl B) (.inr C) hS i
  have h2 : InstantonKnot.HasParity (N.lines 1 C.1 C.1) 0 :=
    InstantonKnot.hasParity_of_isAlmostComplex (J' := D.unitForm.lpStructure)
      D.unitForm.jetStructure_comp_self (ContinuousLinearMap.ext D.unitForm.valueTerm_valueTerm)
        fun K hK => isAlmostComplex_of_mem_lines (β := C) (β' := C) (one_mul 1) hK
  rw [D.degree_inr, add_zero] at h1
  refine h1.symm.trans (h2 ?_ i)
  nth_rw 1 [hC]
  exact hS

namespace TorusRing

/-- Without singular points nothing is singular. -/
private theorem isSlight {N : SliceDatum (𝓡 3)}
    (h : (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover (𝓡 3) N.Slice)) = univ) :
    IsSlight (𝓡 3) (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover (𝓡 3) N.Slice))ᶜ := by
  rw [h, compl_univ]
  exact ⟨isClosed_empty, by simp; norm_num⟩

attribute [local instance] plainSpace

/-- There is no perturbation. -/
private theorem term_slice : slice.term = 0 := by
  have h1 : slice.term.toFun = 0 := funext fun A => isPlain_plainSlice.ofTerm_toFun _ A
  have h2 : slice.term.deriv = 0 := funext₂ fun A a => isPlain_plainSlice.ofTerm_deriv _ A a
  have h3 : slice.term.function = 0 := rfl
  have h4 : slice.term.majorant.toFun = 0 := by
    funext f x
    refine (Function.injective_id.extend_apply _ _ x).trans ?_
    rw [indicator_univ]
    rfl
  have h5 : slice.term.majorant.bound = 0 := rfl
  have h6 : slice.term.bound = 0 + 0 := rfl
  have h (S T : SliceTerm slice.bundle) (h1 : S.toFun = T.toFun) (h2 : S.deriv = T.deriv)
      (h3 : S.function = T.function) (h4 : S.majorant.toFun = T.majorant.toFun)
      (h5 : S.majorant.bound = T.majorant.bound) (h6 : S.bound = T.bound) : S = T := by
    obtain ⟨⟨_, _, ⟨_, _⟩, _⟩, _⟩ := S
    obtain ⟨⟨_, _, ⟨_, _⟩, _⟩, _⟩ := T
    subst h1 h2 h3 h4 h5 h6
    rfl
  exact h _ _ h1 h2 h3 h4 h5 h6

/-- The negative of the first direction is a parallel one-form. -/
private theorem exists_unitForm : ∃ v : slice.UnitForm,
    (v.toFun = fun _ => -PiLp.single 2 0 1) ∧ v.IsSmooth ∧
      (MetricBundle.trivial slice.frame ℝ).forms.gradient v.toFun = 0 := by
  have h0 := ((InstantonKnot.MetricBundle.trivial (InstantonKnot.cubeTorus 3)
    ℝ).isIdentification_refl).toIsIdentification.isIsometry
  obtain ⟨w, hw, h1, h2, h3⟩ := h0.exists_parallelForm rfl (isParallel_cubeTorus 3) 0
  have h4 : w = fun _ => PiLp.single 2 0 1 := by
    funext x
    have h4 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
        ∑ i, w x i • EuclideanSpace.single i 1 := by
      have h5 : mfderiv (𝓡 3) (𝓡 3) (id : FlatTorus 3 → FlatTorus 3) x
          (EuclideanSpace.single 0 1) = ∑ i, w x i • EuclideanSpace.single i 1 := h3 x (mem_univ x)
      rwa [mfderiv_id] at h5
    ext i
    have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h4
    fin_cases i <;> simpa [Fin.sum_univ_three] using h5.symm
  have h5 := ((isPlain_plainSlice (N := datum)).trivial ℝ).forms
  have h6 := hw.const_smul (-1)
  have h7 (x : FlatTorus 3) : ‖(-1 : ℝ) • w x‖ = 1 := by rw [neg_one_smul, norm_neg, h2]
  have h8 : (InstantonKnot.MetricBundle.trivial (InstantonKnot.cubeTorus 3) ℝ).forms.gradient
      (fun x => (-1 : ℝ) • w x) = 0 := by
    funext x
    rw [InstantonKnot.MetricBundle.gradient_const_smul (hw.isDiffAt x), h1]
    exact smul_zero _
  obtain ⟨v, hv⟩ := SliceDatum.exists_unitForm_of_isSmooth (N := slice) (h5.isSmooth_iff.2 h6) h7
  refine ⟨v, hv.trans (funext fun x => (neg_one_smul ℝ _).trans (congrArg Neg.neg (congrFun h4 x))),
    ?_, ?_⟩
  · rw [SliceDatum.UnitForm.IsSmooth, hv]
    exact h5.isSmooth_iff.2 h6
  · rw [hv, h5.gradient_eq (h5.isSmooth_iff.2 h6)]
    exact h8

/-- The one-form whose negative is the first direction. -/
def unitForm : slice.UnitForm := exists_unitForm.choose

theorem unitForm_apply (x : slice.Slice) : unitForm.toFun x = -PiLp.single 2 0 1 :=
  congrFun exists_unitForm.choose_spec.1 x

private theorem exists_floerSlice : ∃ (M : FloerSlice) (S : M.Symmetry),
    (⟨M.datum, S.group, S.signs.unitForm⟩ : Σ N : SliceDatum (𝓡 3),
      Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) × N.UnitForm) = ⟨slice, group, unitForm⟩ := by
  have h1 := isSlight (N := slice) isPlain_plainSlice.regular_eq
  have h2 : (0 : InstantonKnot.SliceTerm datum.bundle).IsSmoothTerm :=
    InstantonKnot.SliceTerm.isSmoothTerm_ofField .zero
  refine isSymmetryGroup_group.exists_floerSlice
    (isInvolutive_plainSpace (𝓡 3) datum.Slice).isLocallyDouble h1
    (isPlain_plainSlice.isSmoothTerm_ofTerm h2)
    (isPlain_plainSlice.isRegular_ofTerm isRegular_datum) (fun x => ?_) ?_ (fun s => ?_)
    exists_unitForm.choose_spec.2.1
  · rw [(SliceDatum.isPlain_cylinder datum).withLimits_eq isPlain_cylinderBundle x]
    exact isPlain_sliceFamily.isRegularTo isPlain_cylinderBundle (isRegularTo_datum _ 2)
  · obtain ⟨𝓣, h1, h2, h3⟩ := SliceDatum.exists_keeps_detectsAt h1
      (Γ := Empty) (u := fun g => g.elim) (c := fun g => g.elim) (fun g => g.elim) fun g => g.elim
    exact ⟨𝓣, h1, fun S hS => (h2 S hS).1, fun a ha h0 => h3 a ha h0 fun g => g.elim⟩
  · exact SliceDatum.exists_isClock h1 (isPlain_plainSlice.isRegular_ofTerm isRegular_datum) s

/-- **The three-torus with data of its instanton homology.** -/
def floer : FloerSlice := exists_floerSlice.choose.copy slice
  (congrArg Sigma.fst exists_floerSlice.choose_spec.choose_spec).symm

private theorem exists_copy {M : FloerSlice} {S : M.Symmetry} {N : SliceDatum (𝓡 3)}
    {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {u : N.UnitForm}
    (h : (⟨M.datum, S.group, S.signs.unitForm⟩ : Σ N : SliceDatum (𝓡 3),
      Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) × N.UnitForm) = ⟨N, G, u⟩) (h' : N = M.datum) :
    ∃ S : (M.copy N h').Symmetry, S.group = G ∧ S.signs.unitForm = u := by
  subst h'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  exact ⟨S, h1, h2⟩

private theorem exists_symmetry :
    ∃ S : floer.Symmetry, S.group = group ∧ S.signs.unitForm = unitForm :=
  exists_copy exists_floerSlice.choose_spec.choose_spec _

/-- The automorphisms which are gauge transformations over both halves of the circle. -/
def symmetry : floer.Symmetry := exists_symmetry.choose

theorem group_symmetry : symmetry.group = group := exists_symmetry.choose_spec.1

theorem unitForm_symmetry (x : floer.Space) :
    symmetry.signs.unitForm.toFun x = -PiLp.single 2 0 1 :=
  (congrArg (fun u : slice.UnitForm => u.toFun x) exists_symmetry.choose_spec.2).trans
    (unitForm_apply x)

/-- **There is one generator** up to the automorphisms. -/
instance : Unique symmetry.Orbit :=
  Nonempty.some (show Nonempty (Unique (slice.Orbit symmetry.group)) from
    group_symmetry ▸ nonempty_unique_orbit)

private theorem gradient_unitForm :
    (MetricBundle.trivial slice.frame ℝ).forms.gradient unitForm.toFun = 0 :=
  exists_unitForm.choose_spec.2.2

/-- **The linearised equations** at the generators are complex linear. -/
theorem exists_complexTerm (B : {B // floer.datum.term.IsCritical B}) :
    ∃ C : SliceDatum.ComplexTerm symmetry.signs.unitForm,
      C.1 = floer.datum.term.limitTerm B.2.1 := by
  have hv : symmetry.signs.unitForm = unitForm := exists_symmetry.choose_spec.2
  exact ⟨⟨floer.datum.term.limitTerm B.2.1, SliceDatum.isInvertible_limitLine floer.isRegular B,
    SliceDatum.limitLine_comp_jetStructure term_slice B (hv ▸ exists_unitForm.choose_spec.2.1)
      (hv ▸ gradient_unitForm)⟩, rfl⟩

/-- **The degree is zero.** -/
theorem degree_symmetry : symmetry.degree = 0 := by
  funext s
  obtain ⟨B, hB⟩ := Quotient.exists_rep s.out
  obtain ⟨C, hC⟩ := exists_complexTerm B
  exact (congrArg floer.degree hB.symm).trans ((symmetry.degree_inl B).symm.trans
    (symmetry.signs.degree_inl_eq_zero floer.isRegular hC))

/-- **The differential is zero.** -/
theorem differential_symmetry : symmetry.differential = 0 := by
  have h : floer.differential = 0 := FloerSlice.differential_eq_zero (v := unitForm) term_slice
    exists_unitForm.choose_spec.2.1 gradient_unitForm
  ext s t
  simp [FloerSlice.Symmetry.differential, h]

end TorusRing

end FurtherProofs.Orbifold
