/-
Local frames of the circle bundle over the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Charts
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RankOne
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Total
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Conjugate
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local frames of the circle bundle

Over the irreducible locus of the moduli space the circle bundle of a `RelatorLine` has local
sections, the classes of smooth families of unit vectors.  They identify the bundle with the product
of the base with the circle, and the changes of these identifications are smooth.

## Main definitions and results

* `FurtherTheory.Faithful.RelatorLine.IrrVector`: unit vectors over irreducible representations.
* `FurtherTheory.Faithful.RelatorLine.TotalIrr`: the circle bundle over the irreducible locus.
* `FurtherTheory.Faithful.RelatorLine.LocalFrame`: a smooth family of unit vectors over the base.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- A bijection to a product with a compact space is continuous when its first component and its
inverse are. -/
theorem continuousAt_of_equiv_prod {Q M C : Type*} [TopologicalSpace Q] [TopologicalSpace M]
    [TopologicalSpace C] [CompactSpace C] [T2Space Q] (e : Q ≃ M × C) {q : Q}
    (h₁ : ContinuousAt (fun p => (e p).1) q) (h₂ : ∀ c, ContinuousAt e.symm ((e q).1, c)) :
    ContinuousAt e q := by
  rw [continuousAt_iff_ultrafilter]
  intro F hF
  obtain ⟨c, -, hc⟩ := isCompact_univ (X := C) |>.ultrafilter_le_nhds (F.map fun p => (e p).2)
    (by simp)
  have h₃ : Filter.Tendsto e F (𝓝 ((e q).1, c)) := by
    rw [nhds_prod_eq]
    exact (h₁.tendsto.mono_left hF).prodMk hc
  have h₄ : Filter.Tendsto id (F : Filter Q) (𝓝 (e.symm ((e q).1, c))) := by
    have h := (h₂ c).tendsto.comp h₃
    simpa [Function.comp_def] using! h
  have h₅ : e.symm ((e q).1, c) = q := tendsto_nhds_unique h₄ hF
  rwa [← h₅, e.apply_symm_apply] at h₃ ⊢

/-- A map to the circle is smooth when it is as a map to the complex numbers. -/
theorem contMDiffAt_circle {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → Circle} {p : M} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun q => (f q : ℂ)) p) :
    ContMDiffAt I (𝓡 1) ∞ f p := by
  have h₁ : f = fun q => f p * Circle.exp (Complex.log (((f p)⁻¹ * f q : Circle) : ℂ)).im := by
    funext q
    rw [Complex.log_im, Circle.exp_arg, mul_inv_cancel_left]
  have h₂ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun q => (((f p)⁻¹ * f q : Circle) : ℂ)) p := by
    simp only [Circle.coe_mul]
    exact (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp p hf
  have h₃ : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).im) (((f p)⁻¹ * f p : Circle) : ℂ) := by
    rw [inv_mul_cancel, Circle.coe_one]
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ)
  have h₄ : ContMDiffAt I 𝓘(ℝ) ∞ (fun q => (Complex.log (((f p)⁻¹ * f q : Circle) : ℂ)).im) p :=
    ContMDiffAt.comp (g := fun z : ℂ => (Complex.log z).im) p h₃.contMDiffAt h₂
  rw [h₁]
  exact ContMDiffAt.mul (I := 𝓡 1) (n := ∞) contMDiffAt_const
    (contMDiff_circleExp.contMDiffAt.comp p h₄)

section Unitize

variable {ι : Type*} [Fintype ι]

theorem sum_norm_sq_pos {w : ι → ℂ} (hw : w ≠ 0) : 0 < ∑ i, ‖w i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by
    have := norm_pos_iff.2 hi
    positivity⟩

/-- The vector of length one in the direction of a vector. -/
def unitize (w : ι → ℂ) : ι → ℂ := (Real.sqrt (∑ i, ‖w i‖ ^ 2))⁻¹ • w

theorem star_dotProduct_unitize {w : ι → ℂ} (hw : w ≠ 0) : star (unitize w) ⬝ᵥ unitize w = 1 := by
  have h := sum_norm_sq_pos hw
  rw [unitize, star_smul, smul_dotProduct, dotProduct_smul, star_dotProduct_self, smul_smul,
    star_trivial, ← mul_inv, Real.mul_self_sqrt h.le, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ h.ne', Complex.ofReal_one]

theorem contDiffAt_unitize {w : ι → ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ unitize w := by
  have h : ContDiff ℝ ∞ fun w : ι → ℂ => ∑ i, ‖w i‖ ^ 2 :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℝ
  exact ((h.contDiffAt.sqrt (sum_norm_sq_pos hw).ne').inv
    (Real.sqrt_ne_zero'.2 (sum_norm_sq_pos hw))).smul contDiffAt_id

end Unitize

variable {g n : ℕ} {d : ZMod n}

namespace RelatorLine

variable {L : RelatorLine g n d}

variable (L) in
/-- The unit vectors of the lines over the irreducible representations. -/
abbrev IrrVector : Type := {p : L.UnitVector // IsIrreducible p.1.1.1}

variable (L) in
/-- The circle bundle over the irreducible locus. -/
abbrev TotalIrr : Type := {q : L.Total // toModuli q ∈ irreducibleModuli g n d}

/-- The representation over which a vector lies. -/
def IrrVector.rep (p : L.IrrVector) : IrreducibleRep g n d := ⟨p.1.1.1, p.2⟩

variable (L) in
/-- The space of the matrix entries of representations and of vectors. -/
abbrev Coord : Type := (Fin g × Fin 2 → Fin n → Fin n → ℂ) × (L.ι → ℂ)

/-- The matrix entries of the representation over which a vector lies, and the vector. -/
def IrrVector.coord (p : L.IrrVector) : L.Coord := (entries p.1.1.1, p.1.1.2)

theorem IrrVector.star_dotProduct_coord (p : L.IrrVector) :
    star p.coord.2 ⬝ᵥ p.coord.2 = 1 :=
  p.1.2.1

/-- The class of a vector. -/
def IrrVector.toTotalIrr (p : L.IrrVector) : L.TotalIrr := ⟨p.1.toTotal, p.1.1.1, p.2, rfl⟩

/-- The rotation of a vector. -/
def IrrVector.rotate (c : Circle) (p : L.IrrVector) : L.IrrVector := ⟨c • p.1, p.2⟩

/-- The projection to the irreducible locus. -/
def TotalIrr.base (q : L.TotalIrr) : irreducibleModuli g n d := ⟨toModuli q.1, q.2⟩

/-- The rotation of a point of the bundle. -/
def TotalIrr.rotate (c : Circle) (q : L.TotalIrr) : L.TotalIrr :=
  ⟨c • q.1, (toModuli_eq_iff _ _).2 ⟨c, rfl⟩ ▸ q.2⟩

theorem IrrVector.toTotalIrr_rotate (c : Circle) (p : L.IrrVector) :
    (p.rotate c).toTotalIrr = p.toTotalIrr.rotate c :=
  rfl

theorem IrrVector.surjective_toTotalIrr :
    Function.Surjective (IrrVector.toTotalIrr : L.IrrVector → L.TotalIrr) := by
  rintro ⟨q, hq⟩
  obtain ⟨p, rfl⟩ := UnitVector.isOpenQuotientMap_toTotal.surjective q
  exact ⟨⟨p, isIrreducible_of_mk_mem hq⟩, rfl⟩

theorem IrrVector.base_toTotalIrr (p : L.IrrVector) : p.toTotalIrr.base = p.rep.toModuli := rfl

/-- The topology of the vectors is that of their coordinates. -/
theorem IrrVector.isInducing_coord :
    Topology.IsInducing (IrrVector.coord : L.IrrVector → L.Coord) := by
  have h : Topology.IsInducing fun p : L.IrrVector => (p.rep, p.1.1.2) :=
    Topology.IsInducing.of_comp (g := Prod.map Subtype.val id)
      ((Continuous.subtype_mk (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)) _).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
      (continuous_subtype_val.prodMap continuous_id)
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
  exact ((isInducing_values.comp isInducing_tuple).prodMap .id).comp h

theorem IrrVector.continuous_toTotalIrr :
    Continuous (IrrVector.toTotalIrr : L.IrrVector → L.TotalIrr) :=
  Continuous.subtype_mk (UnitVector.isOpenQuotientMap_toTotal.continuous.comp
    continuous_subtype_val) _

variable (L) in
/-- A choice of unit vectors over the irreducible locus that is smooth over an open set. -/
structure LocalFrame [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n)))
    (irreducibleModuli g n d)] where
  /-- The open set. -/
  domain : Set (irreducibleModuli g n d)
  isOpen_domain : IsOpen domain
  /-- The vector over a point. -/
  vector : irreducibleModuli g n d → L.IrrVector
  toModuli_vector : ∀ m, (vector m).rep.toModuli = m
  contMDiffAt_vector : ∀ m ∈ domain, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, L.Coord) ∞
    (fun m => (vector m).coord) m

theorem continuous_base : Continuous (TotalIrr.base : L.TotalIrr → irreducibleModuli g n d) :=
  Continuous.subtype_mk (L.continuous_toModuli.comp continuous_subtype_val) _

namespace LocalFrame

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  (F : L.LocalFrame)

/-- The point of the bundle over a point of the base that is rotated from the frame by an element
of the circle. -/
def point (x : irreducibleModuli g n d × Circle) : L.TotalIrr :=
  ((F.vector x.1).rotate x.2).toTotalIrr

theorem base_point (x : irreducibleModuli g n d × Circle) : (F.point x).base = x.1 :=
  F.toModuli_vector x.1

theorem bijective_point : Function.Bijective F.point := by
  refine ⟨fun x y h => ?_, fun q => ?_⟩
  · have h₁ : x.1 = y.1 := by rw [← F.base_point x, h, F.base_point]
    refine Prod.ext h₁ ?_
    have h₂ : x.2 • (F.vector x.1).1.toTotal = y.2 • (F.vector x.1).1.toTotal := by
      conv_rhs => rw [h₁]
      exact congrArg Subtype.val h
    have h₃ := eq_one_of_smul_eq (y.2⁻¹ * x.2) (F.vector x.1).1.toTotal
      (by rw [mul_smul, h₂, inv_smul_smul])
    exact (inv_mul_eq_one.1 h₃).symm
  · obtain ⟨c, hc⟩ := (toModuli_eq_iff (F.vector q.base).1.toTotal q.1).1
      (congrArg Subtype.val (F.toModuli_vector q.base))
    exact ⟨(q.base, c), Subtype.ext hc⟩

/-- The base point of a point of the bundle is the first component of its position. -/
theorem symm_point_fst (q : L.TotalIrr) :
    ((Equiv.ofBijective F.point F.bijective_point).symm q).1 = q.base := by
  rw [← F.base_point, ← Equiv.ofBijective_apply F.point (hf := F.bijective_point),
    Equiv.apply_symm_apply]

theorem continuousAt_point {x : irreducibleModuli g n d × Circle} (hx : x.1 ∈ F.domain) :
    ContinuousAt F.point x := by
  refine IrrVector.continuous_toTotalIrr.continuousAt.comp
    (IrrVector.isInducing_coord.continuousAt_iff.2 ?_)
  have h : ContinuousAt (fun x : irreducibleModuli g n d × Circle => (F.vector x.1).coord) x :=
    (F.contMDiffAt_vector x.1 hx).continuousAt.comp (f := Prod.fst) continuousAt_fst
  exact h.fst.prodMk ((continuous_subtype_val.comp continuous_snd).continuousAt.smul h.snd)

/-- The identification of the bundle over the domain of a frame with a product. -/
def trivialisation : OpenPartialHomeomorph L.TotalIrr (irreducibleModuli g n d × Circle) where
  toPartialEquiv := (Equiv.ofBijective F.point F.bijective_point).symm.toPartialEquivOfImageEq
    (TotalIrr.base ⁻¹' F.domain) (F.domain ×ˢ Set.univ) (by
      rw [Equiv.image_symm_eq_preimage]
      ext x
      simp [base_point])
  open_source := F.isOpen_domain.preimage continuous_base
  open_target := F.isOpen_domain.prod isOpen_univ
  continuousOn_toFun := fun q hq => by
    refine (continuousAt_of_equiv_prod (Equiv.ofBijective F.point F.bijective_point).symm ?_
      fun c => F.continuousAt_point ?_).continuousWithinAt
    · simp only [symm_point_fst]
      exact continuous_base.continuousAt
    · rw [symm_point_fst]
      exact hq
  continuousOn_invFun := fun x hx => (F.continuousAt_point hx.1).continuousWithinAt

theorem trivialisation_symm_apply (x : irreducibleModuli g n d × Circle) :
    F.trivialisation.symm x = F.point x :=
  rfl

theorem trivialisation_point (x : irreducibleModuli g n d × Circle) :
    F.trivialisation (F.point x) = x :=
  (Equiv.ofBijective F.point F.bijective_point).symm_apply_apply x

theorem trivialisation_source : F.trivialisation.source = TotalIrr.base ⁻¹' F.domain :=
  rfl

theorem trivialisation_target : F.trivialisation.target = F.domain ×ˢ Set.univ :=
  rfl

theorem point_trivialisation (q : L.TotalIrr) : F.point (F.trivialisation q) = q :=
  (Equiv.ofBijective F.point F.bijective_point).apply_symm_apply q

theorem trivialisation_fst (q : L.TotalIrr) : (F.trivialisation q).1 = q.base :=
  F.symm_point_fst q

end LocalFrame

section Smooth

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]

/-- A smooth family of vectors lies over a smooth family of representations. -/
theorem IrrVector.isSmoothFamilyAt_rep {f : P → L.IrrVector} {p : P}
    (hf : ContMDiffAt I 𝓘(ℝ, L.Coord) ∞ (fun q => (f q).coord) p) :
    IsSmoothFamilyAt I (fun q => (f q).rep) p := fun x i j => by
  have h : ContDiff ℝ ∞ fun y : L.Coord => y.1 x i j := by fun_prop
  have h' := h.contMDiff.contMDiffAt.comp p hf
  refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact (congrFun (congrFun (values_tuple (f q).rep x) i) j).symm

/-- Families of vectors with the same classes, over smooth families of representations, are
conjugate by a smooth family. -/
theorem IrrVector.exists_conjugator (hg : 0 < g) {f f' : P → L.IrrVector} {p : P}
    (hf : IsSmoothFamilyAt I (fun q => (f q).rep) p)
    (hf' : IsSmoothFamilyAt I (fun q => (f' q).rep) p)
    (h : ∀ᶠ q in 𝓝 p, (f q).toTotalIrr = (f' q).toTotalIrr) :
    ∃ k : P → specialUnitaryGroup (Fin n) ℂ,
      (∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun q => (k q).1 i j) p) ∧
        ∀ᶠ q in 𝓝 p, k q • (f q).1 = (f' q).1 := by
  obtain ⟨k, hk, hkf⟩ := Faithful.exists_conjugator hg hf hf' (h.mono fun q hq =>
    congrArg TotalIrr.base hq)
  refine ⟨k, hk, ?_⟩
  filter_upwards [h, hkf] with q hq hq'
  obtain ⟨k', hk'⟩ := UnitVector.toTotal_eq_iff.1 (congrArg Subtype.val hq).symm
  have h₁ : ((k'⁻¹ * k q) • (f q).1).1.1 = (f q).1.1.1 := by
    have h₂ : (k q • (f q).1).1.1 = (f' q).1.1.1 :=
      congrArg Subtype.val (irreducibleRep_ext (ρ := conjugate (k q) (f q).rep) (ρ' := (f' q).rep)
        fun x => by rw [holonomy_conjugate, hq'])
    rw [mul_smul, smul_fst, h₂, ← smul_fst, ← hk', inv_smul_smul]
  rw [← hk', ← inv_smul_eq_iff, ← mul_smul]
  exact smul_eq_of_fst_eq h₁

/-- The rotation between two smooth families of vectors is smooth. -/
theorem IrrVector.contMDiffAt_rotation (hg : 0 < g) {f f' : P → L.IrrVector} {c : P → Circle}
    {p : P} (hf : ContMDiffAt I 𝓘(ℝ, L.Coord) ∞ (fun q => (f q).coord) p)
    (hf' : ContMDiffAt I 𝓘(ℝ, L.Coord) ∞ (fun q => (f' q).coord) p)
    (h : ∀ᶠ q in 𝓝 p, ((f q).rotate (c q)).toTotalIrr = (f' q).toTotalIrr) :
    ContMDiffAt I (𝓡 1) ∞ c p := by
  obtain ⟨k, hk, hkf⟩ := IrrVector.exists_conjugator hg (f := fun q => (f q).rotate (c q))
    (f' := f') (isSmoothFamilyAt_rep (f := f) hf) (isSmoothFamilyAt_rep hf') h
  have h₁ : ContDiff ℝ ∞ fun x : (L.ι → L.ι → ℂ) × (L.ι → ℂ) × (L.ι → ℂ) =>
      star (Matrix.of x.1 *ᵥ x.2.1) ⬝ᵥ x.2.2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.of_apply]
    refine ContDiff.sum fun i _ => ContDiff.mul ?_ (by fun_prop)
    exact Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ => by fun_prop)
  have h₂ : ContMDiffAt I 𝓘(ℝ, Fin n → Fin n → ℂ) ∞ (fun q i j => (k q).1 i j) p :=
    contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 fun j => hk i j
  have h₃ : ContMDiffAt I 𝓘(ℝ, L.ι → L.ι → ℂ) ∞ (fun q i j => L.act (k q).1 i j) p :=
    contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 fun j =>
      (L.contDiff_act i j).contMDiff.contMDiffAt.comp p h₂
  refine contMDiffAt_circle ?_
  have h₄ := h₁.contMDiff.contMDiffAt.comp p (h₃.prodMk_space
    ((contDiff_snd.contMDiff.contMDiffAt.comp p hf).prodMk_space
      (contDiff_snd.contMDiff.contMDiffAt.comp p hf')))
  refine h₄.congr_of_eventuallyEq ?_
  filter_upwards [hkf] with q hq
  have h₅ : L.act (k q).1 *ᵥ ((c q : ℂ) • (f q).coord.2) = (f' q).coord.2 :=
    congrArg (fun v => v.1.2) hq
  change (c q : ℂ) = star (L.act (k q).1 *ᵥ (f q).coord.2) ⬝ᵥ (f' q).coord.2
  rw [← h₅, mulVec_smul, dotProduct_smul, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, L.star_act_mul, vecMul_one, (f q).star_dotProduct_coord,
    smul_eq_mul, mul_one]

end Smooth

variable (L) in
/-- Over every point there is a vector. -/
theorem exists_irrVector (ρ : IrreducibleRep g n d) : ∃ p : L.IrrVector, p.rep = ρ := by
  obtain ⟨p, hp⟩ := L.exists_unitVector ρ.1
  exact ⟨⟨p, hp ▸ ρ.2⟩, Subtype.ext hp⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

variable (L) in
/-- Near every point of the irreducible locus there is a local frame. -/
theorem exists_localFrame (hA : IsModuliAtlas g n d) (hg : 0 < g) (m₀ : irreducibleModuli g n d) :
    ∃ F : L.LocalFrame, m₀ ∈ F.domain := by
  obtain ⟨ρ₀, rfl⟩ := isOpenQuotientMap_toModuli.surjective m₀
  obtain ⟨U, σ, hU, hU₀, hσ₀, hσ⟩ := hA.exists_section hg ρ₀
  obtain ⟨p₀, hp₀⟩ := L.exists_irrVector ρ₀
  set w : irreducibleModuli g n d → L.ι → ℂ := fun m => L.proj (entries (σ m).1) *ᵥ p₀.coord.2
  have he : ∀ m ∈ U, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin g × Fin 2 → Fin n → Fin n → ℂ) ∞
      (fun m => entries (σ m).1) m := fun m hm =>
    contMDiffAt_pi_space.2 fun x => contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 fun j =>
      ((hσ m hm).2 x i j).congr_of_eventuallyEq (Filter.Eventually.of_forall fun m =>
        congrFun (congrFun (values_tuple (σ m) x) i) j)
  have hw : ∀ m ∈ U, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, L.ι → ℂ) ∞ w m := fun m hm =>
    contMDiffAt_pi_space.2 fun i => ContMDiffAt.sum fun j _ =>
      (contDiff_id.mul contDiff_const).contMDiff.contMDiffAt.comp m
        ((L.contDiffAt_proj (σ m).1 i j).contMDiffAt.comp m (he m hm))
  set D : Set (irreducibleModuli g n d) := {m | m ∈ U ∧ w m ≠ 0}
  have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun m hm => by
    filter_upwards [hU.mem_nhds hm.1, (hw m hm.1).continuousAt.eventually_ne hm.2] with m' h h'
    exact ⟨h, h'⟩
  have hvec : ∀ m : irreducibleModuli g n d, ∃ p : L.IrrVector, p.rep.toModuli = m ∧
      (m ∈ D → p.coord = (entries (σ m).1, unitize (w m))) := by
    intro m
    by_cases hm : m ∈ D
    · refine ⟨⟨⟨((σ m).1, unitize (w m)), star_dotProduct_unitize hm.2, ?_⟩, (σ m).2⟩,
        (hσ m hm.1).1, fun _ => rfl⟩
      rw [unitize, mulVec_smul, mulVec_mulVec, L.proj_mul_proj]
    · obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
      obtain ⟨p, rfl⟩ := L.exists_irrVector ρ
      exact ⟨p, rfl, fun h => absurd h hm⟩
  choose v hv hvD using hvec
  refine ⟨⟨D, hD, v, hv, fun m hm => ?_⟩, hU₀, ?_⟩
  · refine ((he m hm.1).prodMk_space ((contDiffAt_unitize hm.2).contMDiffAt.comp m
      (hw m hm.1))).congr_of_eventuallyEq ?_
    filter_upwards [hD.mem_nhds hm] with m' hm' using hvD m' hm'
  · have h₁ : w ρ₀.toModuli = p₀.coord.2 := by
      change L.proj (entries (σ ρ₀.toModuli).1) *ᵥ p₀.coord.2 = _
      rw [hσ₀, ← hp₀]
      exact p₀.1.2.2
    intro h₂
    have h₃ := p₀.star_dotProduct_coord
    rw [← h₁, h₂, dotProduct_zero] at h₃
    exact zero_ne_one h₃

end RelatorLine

end FurtherTheory.Faithful
