import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.Lemmas.ExtendedBloch.Chi
import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue
import Canon.RingTheory.KTheory.FlattenedBloch
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Shapes, log-parameters and classes of flattened tetrahedra

The proofs on the extended Bloch group carry their own shape of a decorated tetrahedron, their own
log-parameters of a flattening `(z; p, q)` and their own class of a pair of logarithms. This file
compares them with the official notions.

## Main results

* `Published3.Links.FlattenedTetrahedron.shape_eq_shapeParameter`: the shape of a decorated
  tetrahedron is the shape parameter of its four points at infinity.
* `Published3.Links.FlattenedTetrahedron.flatFst_eq_logParam`, `flatSnd_eq_logParam`: the
  log-parameters agree.
* `Published3.Links.FlattenedTetrahedron.classAt_eq_symbol`: the class of two logarithms is the
  generator of the extended pre-Bloch group of even flattenings.
* `Published3.Links.FlattenedTetrahedron.existsUnique_map_classAt`: exactly one homomorphism to the
  group on flattenings of every parity takes each such class to the class of its flattening.
-/

noncomputable section

open Complex FlattenedBloch
open scoped Real

namespace Published3.Links.FlattenedTetrahedron

/-- The point of `ℂ ∪ {∞}` that the proofs attach to a nonzero vector is the point that Mathlib
attaches to its line. -/
theorem pointOf_eq_equivProjectivization (v : ℂ × ℂ) (hv : ![v.1, v.2] ≠ 0) :
    DecoratedSimplex.pointOf v =
      (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ ![v.1, v.2] hv) := by
  rw [OnePoint.equivProjectivization_symm_apply_mk]
  by_cases h : v.2 = 0
  · simp [DecoratedSimplex.pointOf, h]
  · simp [DecoratedSimplex.pointOf, h, div_eq_inv_mul]

/-- The cross-ratio of four distinct points is their shape parameter with the last two points
exchanged. -/
theorem crossRatio_eq_shapeParameter {a b c d : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    PreBloch.crossRatio a b c d = UpperHalfSpace.shapeParameter a b d c := by
  have h : ∀ x y z : ℂ, (x - y) / (x - z) = (y - x) / (z - x) := fun x y z => by
    rw [← neg_sub, ← neg_sub z, neg_div_neg_eq]
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;> induction d using OnePoint.rec <;>
    simp_all [PreBloch.crossRatio, PreBloch.det, PreBloch.coord, UpperHalfSpace.shapeParameter,
      mul_comm]
  all_goals exact h _ _ _

/-- **Shape.** The shape of a decorated tetrahedron, computed from the vectors at its vertices, is
the shape parameter of the four points of `ℂ ∪ {∞}` on the lines of these vectors, with the last
two points exchanged. -/
theorem shape_eq_shapeParameter (σ : DecoratedSimplex.Simplex 4) (x : Fin 4 → OnePoint ℂ)
    (hx : ∀ i, DecoratedSimplex.pointOf (σ.vertex i).rep = x i) :
    σ.shape = UpperHalfSpace.shapeParameter (x 0) (x 1) (x 3) (x 2) := by
  have hinj : Function.Injective x := by
    rw [← funext hx]
    exact σ.injective_pointOf
  rw [σ.shape_eq_crossRatio, hx, hx, hx, hx]
  exact crossRatio_eq_shapeParameter (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))

/-- **First log-parameter.** The first log-parameter of the proofs is the official one of the
flattening `(z; p, q)`. -/
theorem flatFst_eq_logParam (F : Flattening) : RogersSheets.flatFst F.z.1 F.p = F.logParam 0 :=
  rfl

/-- **Second log-parameter.** The second log-parameter of the proofs is the official one of the
flattening `(z; p, q)`. -/
theorem flatSnd_eq_logParam (F : Flattening) : RogersSheets.flatSnd F.z.1 F.q = F.logParam 1 :=
  rfl

/-- **Class of two logarithms.** On the cover, the class that the proofs attach to two logarithms
is the generator of the extended pre-Bloch group of even flattenings. -/
theorem classAt_eq_symbol (w : ExtendedBloch.Cover) :
    ExtendedBloch.classAt w.1.1 w.1.2 = ExtendedBloch.PreBlochGroup.symbol w :=
  (ExtendedBloch.mk_single_eq_classAt w).symm

/-- Off the cover the class of two numbers is zero. -/
theorem classAt_eq_zero {e f : ℂ} (h : exp e + exp f ≠ 1) : ExtendedBloch.classAt e f = 0 :=
  dif_neg h

/-- For even `p` the first log-parameter is a logarithm of the shape. -/
theorem exp_logParam_zero {F : Flattening} (hp : Even F.p) : exp (F.logParam 0) = F.z.1 := by
  obtain ⟨a, ha⟩ := hp
  have h : F.logParam 0 = log F.z.1 + a * (2 * π * I) := by
    simp [Flattening.logParam, ha]
    ring
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log F.z.2.1]

/-- For even `q` minus the second log-parameter is a logarithm of `1 - z`. -/
theorem exp_neg_logParam_one {F : Flattening} (hq : Even F.q) :
    exp (-F.logParam 1) = 1 - F.z.1 := by
  obtain ⟨b, hb⟩ := hq
  have h : -F.logParam 1 = log (1 - F.z.1) + (-b : ℤ) * (2 * π * I) := by
    simp [Flattening.logParam, hb]
    ring
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log (sub_ne_zero.2 F.z.2.2.symm)]

/-- A point of the cover is the pair of log-parameters, the second one negated, of a flattening with
even integers. -/
theorem exists_flattening (w : ExtendedBloch.Cover) : ∃ F : Flattening, F.z.1 = w.proj ∧
    Even F.p ∧ Even F.q ∧ F.logParam 0 = w.1.1 ∧ F.logParam 1 = -w.1.2 := by
  have h1 : exp w.1.2 = 1 - w.proj := eq_sub_of_add_eq' w.2
  have hne : w.proj ≠ 1 := fun h => exp_ne_zero w.1.2 (by rw [h1, h, sub_self])
  obtain ⟨a, ha⟩ := exp_eq_exp_iff_exists_int.1
    (show exp w.1.1 = exp (log w.proj) from (exp_log (exp_ne_zero _)).symm)
  obtain ⟨b, hb⟩ := exp_eq_exp_iff_exists_int.1
    (show exp w.1.2 = exp (log (1 - w.proj)) by rw [exp_log (sub_ne_zero.2 hne.symm), h1])
  refine ⟨⟨⟨w.proj, exp_ne_zero _, hne⟩, 2 * a, -(2 * b)⟩, rfl, even_two_mul a,
    (even_two_mul b).neg, ?_, ?_⟩
  · simp [Flattening.logParam]
    linear_combination -ha
  · simp [Flattening.logParam]
    linear_combination hb

/-- The shape and the first two log-parameters determine a flattening. -/
theorem flattening_ext {F G : Flattening} (hz : F.z.1 = G.z.1) (h0 : F.logParam 0 = G.logParam 0)
    (h1 : F.logParam 1 = G.logParam 1) : F = G := by
  obtain ⟨z, p, q⟩ := F
  obtain ⟨z', p', q'⟩ := G
  obtain rfl : z = z' := Subtype.ext hz
  obtain rfl := DecoratedSimplex.Simplex.flatFst_injective z.1 h0
  obtain rfl := DecoratedSimplex.Simplex.flatSnd_injective z.1 h1
  rfl

/-- **Class of two logarithms, flattenings of every parity.** There is exactly one homomorphism from
the extended pre-Bloch group of even flattenings to the one on flattenings of every parity that
takes the class of the two logarithms of a flattening `(z; p, q)` with even integers to its
official class. -/
theorem existsUnique_map_classAt :
    ∃! φ : ExtendedBloch.PreBlochGroup →+ FlattenedBloch.PreBlochGroup,
      ∀ F : Flattening, Even F.p → Even F.q →
        φ (ExtendedBloch.classAt (F.logParam 0) (-F.logParam 1)) = PreBlochGroup.symbol F := by
  choose F hz hp hq h0 h1 using exists_flattening
  have hF : ∀ w : ExtendedBloch.Cover, ExtendedBloch.classAt ((F w).logParam 0)
      (-(F w).logParam 1) = ExtendedBloch.PreBlochGroup.symbol w := fun w => by
    rw [h0, h1, neg_neg, classAt_eq_symbol]
  let φ : ExtendedBloch.PreBlochGroup →+ FlattenedBloch.PreBlochGroup :=
    QuotientAddGroup.lift _ (Finsupp.liftAddHom fun w : ExtendedBloch.Cover =>
      zmultiplesHom FlattenedBloch.PreBlochGroup (PreBlochGroup.symbol (F w))) <|
      (AddSubgroup.closure_le _).2 <| by
        rintro _ ⟨w, ⟨⟨x, y, hx, hx', hy, hy', hxy, h⟩, h₂, h₃, h₄, k₃, k₄⟩, rfl⟩
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul,
          Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
        simp only [PreBlochGroup.symbol, ← map_zsmul, ← map_sum]
        refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_left
          (AddSubgroup.subset_closure ⟨fun i => F (w i), ⟨⟨x, y, hx, hx', hy, hy', hxy,
            fun i => (hz _).trans (h i)⟩, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩)) <;>
          simp only [h0, h1, h₂, h₃, h₄, k₃, k₄] <;> ring
  have hφ : ∀ w, φ (ExtendedBloch.PreBlochGroup.symbol w) = PreBlochGroup.symbol (F w) := by
    intro w
    change Finsupp.liftAddHom (fun w : ExtendedBloch.Cover =>
      zmultiplesHom FlattenedBloch.PreBlochGroup (PreBlochGroup.symbol (F w)))
        (Finsupp.single w 1) = _
    rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
  refine ⟨φ, fun G hGp hGq => ?_, fun ψ hψ => ?_⟩
  · let w : ExtendedBloch.Cover :=
      ⟨(G.logParam 0, -G.logParam 1), by
        rw [exp_logParam_zero hGp, exp_neg_logParam_one hGq, add_sub_cancel]⟩
    rw [classAt_eq_symbol w, hφ, flattening_ext ((hz w).trans (exp_logParam_zero hGp)) (h0 w)
      ((h1 w).trans (neg_neg _))]
  · refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext fun w n => ?_)
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_zsmul]
    congr 1
    exact ((congrArg ψ (hF w)).symm.trans (hψ _ (hp w) (hq w))).trans (hφ w).symm

end Published3.Links.FlattenedTetrahedron

end
