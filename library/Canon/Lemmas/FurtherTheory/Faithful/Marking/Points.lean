/-
Points of Teichmüller space as marked Fuchsian representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.RelatorArea

/-!
# Points of Teichmüller space

A homomorphism with the same image in `PSL(2, ℝ)` as a point of Teichmüller space, up to
conjugation, is a point, so conjugate homomorphisms and those that differ by signs are markings of
one hyperbolic surface.

## Main definition

* `FurtherTheory.Faithful.Marking.mirror`: the conjugation by a reflection.

## Main results

* `FurtherTheory.Faithful.Marking.isTeichmullerPoint_of_projective_conj`
* `FurtherTheory.Faithful.Marking.sameMarkedStructure_conj`
* `FurtherTheory.Faithful.Marking.sameMarkedStructure_of_sign`
-/

open FlatConnection QuantumRep.SUn UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Marking

variable {g : ℕ}

/-- Two matrices with one image in `PSL(2, ℝ)` act on the upper half-plane in one way. -/
theorem smul_eq_of_mk_eq {a b : SL(2, ℝ)}
    (e : QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) a = QuotientGroup.mk' _ b) (z : ℍ) :
    a • z = b • z := by
  obtain ⟨c, hc, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).1 e
  obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
  rw [mul_smul]
  congr 1
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by rintro rfl; simp at hr)
  ext1
  rw [coe_specialLinearGroup_apply]
  simp [← hrc, h0]

/-- A homomorphism that is trivial on the central generator and takes central values only on its
powers does not take the value `-1`. -/
theorem apply_ne_neg_one {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hk : (Subgroup.center SL(2, ℝ)).comap h =
      Subgroup.zpowers (SurfaceGroupExtension.centre g)) (x : SurfaceGroupExtension g) :
    h x ≠ -1 := by
  intro e
  have hx : x ∈ (Subgroup.center SL(2, ℝ)).comap h := by
    rw [Subgroup.mem_comap, e, Matrix.SpecialLinearGroup.mem_center_iff]
    exact ⟨-1, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  rw [hk] at hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [map_zpow, hc, one_zpow] at e
  have := congrArg (fun a : SL(2, ℝ) => a.1 0 0) e
  norm_num at this

/-- The relation holds for a lift as soon as it holds for another lift of the same homomorphism
to `PSL(2, ℝ)`, up to conjugation. -/
theorem apply_centre_eq_one {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) {a : SL(2, ℝ)}
    (e : ∀ x : Fin g × Fin 2, ∃ z ∈ Subgroup.center SL(2, ℝ),
      markedGenerator h' x = a * markedGenerator h x * a⁻¹ * z) :
    h' (SurfaceGroupExtension.centre g) = 1 := by
  have hcomm : ∀ (x y z w : SL(2, ℝ)), z ∈ Subgroup.center SL(2, ℝ) →
      w ∈ Subgroup.center SL(2, ℝ) →
      a * x * a⁻¹ * z * (a * y * a⁻¹ * w) * (a * x * a⁻¹ * z)⁻¹ * (a * y * a⁻¹ * w)⁻¹ =
        a * (x * y * x⁻¹ * y⁻¹) * a⁻¹ := by
    intro x y z w hz hw
    have hz' : ∀ u, u * z = z * u := Subgroup.mem_center_iff.1 hz
    have hw' : ∀ u, u * w = w * u := Subgroup.mem_center_iff.1 hw
    calc _ = a * x * a⁻¹ * (z * (a * y * a⁻¹ * w)) * z⁻¹ * (a * x⁻¹ * a⁻¹) * w⁻¹ *
          (a * y⁻¹ * a⁻¹) := by group
      _ = a * x * a⁻¹ * (a * y * a⁻¹) * (w * (a * x⁻¹ * a⁻¹)) * w⁻¹ * (a * y⁻¹ * a⁻¹) := by
        rw [← hz']; group
      _ = _ := by rw [← hw']; group
  have hL : ∀ L : List (Fin g), ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        fun y => cond y.2 (markedGenerator h' y.1) (markedGenerator h' y.1)⁻¹).prod =
      a * ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        fun y => cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹).prod * a⁻¹ := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨z, hz, e0⟩ := e (i, 0)
      obtain ⟨w, hw, e1⟩ := e (i, 1)
      simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_true, cond_false, e0, e1]
      rw [show ∀ p q r t u : SL(2, ℝ), p * (q * (r * t)) * u = p * q * r * t * u from
        fun p q r t u => by group, hcomm _ _ z w hz hw]
      group
  have h1 := prod_relator h'
  rw [surfaceWord, hL, ← surfaceWord, prod_relator, hc, mul_one, mul_inv_cancel] at h1
  exact h1.symm

/-- A subgroup whose elements near `1` are trivial is discrete. -/
theorem discreteTopology_of_nhds {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Subgroup G) {U : Set G} (hU : IsOpen U) (h1 : 1 ∈ U) (h : ∀ x ∈ S, x ∈ U → x = 1) :
    DiscreteTopology S := by
  refine discreteTopology_iff_isOpen_singleton_one.2 ?_
  have : ({1} : Set S) = Subtype.val ⁻¹' U := by
    ext x
    exact ⟨fun hx => by rw [Set.mem_singleton_iff.1 hx]; exact h1,
      fun hx => Subtype.ext (h x x.2 hx)⟩
  rw [this]
  exact hU.preimage continuous_subtype_val

/-- The choice of the lift and of the representative of a conjugacy class is harmless.
A homomorphism whose image in `PSL(2, ℝ)` is conjugate to that of a point is a point. -/
theorem isTeichmullerPoint_of_projective_conj {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
    (e : ∀ x, projectiveHom h' x = a * projectiveHom h x * a⁻¹) : IsTeichmullerPoint h' := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have e' : ∀ x, QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) (h' x) =
      QuotientGroup.mk' _ (A * h x * A⁻¹) := fun x => by
    rw [map_mul, map_mul, map_inv]; exact e x
  have ez : ∀ x, ∃ z ∈ Subgroup.center SL(2, ℝ), h' x = A * h x * A⁻¹ * z := fun x => by
    obtain ⟨z, hz, hz'⟩ := (QuotientGroup.mk'_eq_mk' _).1 (e' x)
    refine ⟨z⁻¹, inv_mem hz, ?_⟩
    rw [← hz', mul_inv_cancel_right]
  have hc' : h' (SurfaceGroupExtension.centre g) = 1 :=
    apply_centre_eq_one hh.1 fun x => ez _
  have hker : (Subgroup.center SL(2, ℝ)).comap h' =
      Subgroup.zpowers (SurfaceGroupExtension.centre g) := by
    rw [← hh.2.1]
    ext x
    obtain ⟨z, hz, hx⟩ := ez x
    rw [Subgroup.mem_comap, Subgroup.mem_comap, hx, Subgroup.mul_mem_cancel_right _ hz]
    constructor
    · intro h1
      have := (inferInstance : (Subgroup.center SL(2, ℝ)).Normal).conj_mem _ h1 A⁻¹
      simpa [mul_assoc] using this
    · exact fun h1 => (inferInstance : (Subgroup.center SL(2, ℝ)).Normal).conj_mem _ h1 A
  refine ⟨hc', hker, ?_, ?_⟩
  · have : DiscreteTopology h.range := hh.2.2.1
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set h.range))
    have h1U : (1 : SL(2, ℝ)) ∈ U := by
      have h1 : (1 : h.range) ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]; exact Set.mem_singleton _
      exact h1
    have hneg : Continuous fun b : SL(2, ℝ) => -b :=
      continuous_induced_rng.2 continuous_subtype_val.neg
    have hcl : IsClosed (h.range : Set SL(2, ℝ)) := Subgroup.isClosed_of_discrete
    refine discreteTopology_of_nhds _
      (U := (fun b => A⁻¹ * b * A) ⁻¹' (U ∩ (fun b => -b) ⁻¹' (h.range : Set SL(2, ℝ))ᶜ))
      ((hU.inter (hcl.isOpen_compl.preimage hneg)).preimage
        ((continuous_const.mul continuous_id).mul continuous_const)) ?_ ?_
    · refine ⟨by simpa using h1U, ?_⟩
      simp only [Set.mem_preimage, mul_one, inv_mul_cancel, Set.mem_compl_iff]
      rintro ⟨y, hy⟩
      exact apply_ne_neg_one hh.1 hh.2.1 y hy
    · rintro _ ⟨y, rfl⟩ ⟨hyU, hyN⟩
      obtain ⟨z, hz, hy⟩ := ez y
      have hzc := Subgroup.mem_center_iff.1 hz
      have hconj : A⁻¹ * h' y * A = h y * z := by
        rw [hy, mul_assoc (A⁻¹), mul_assoc (A * h y * A⁻¹), ← hzc A]
        group
      obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
      rcases mul_self_eq_one_iff.1 (show r * r = 1 by simpa [pow_two] using hr) with rfl | rfl
      · have hz1 : z = 1 := Subtype.ext (by rw [← hrz]; simp)
        rw [hz1, mul_one] at hconj hy
        simp only [hconj] at hyU
        have h1 : (⟨h y, y, rfl⟩ : h.range) ∈ Subtype.val ⁻¹' U := hyU
        rw [hUeq] at h1
        have : h y = 1 := congrArg Subtype.val (Set.mem_singleton_iff.1 h1)
        rw [hy, this, mul_one, mul_inv_cancel]
      · have hz1 : z = -1 := by
          ext i j; rw [← hrz]; fin_cases i <;> fin_cases j <;> simp
        rw [hz1, mul_neg, mul_one] at hconj
        exact absurd ⟨y, by simp only [hconj, neg_neg]⟩ hyN
  · have ea : ∀ y (p : ℍ), h' y • A • p = A • h y • p := fun y p => by
      rw [smul_eq_of_mk_eq (e' y), mul_smul, mul_smul, inv_smul_smul]
    rw [relatorArea_eq_of_point hc' (A • UpperHalfPlane.I), relatorArea_conj hh.1 A ea]
    exact hh.2.2.2

/-- The relation of giving one point is symmetric. -/
theorem sameMarkedStructure_symm {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (H : SameMarkedStructure h h') : SameMarkedStructure h' h := by
  obtain ⟨h1, h2, a, ha⟩ := H
  exact ⟨h2, h1, a⁻¹, fun x => by rw [ha x]; group⟩

/-- The relation of giving one point is transitive. -/
theorem sameMarkedStructure_trans {h h' h'' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (H : SameMarkedStructure h h') (H' : SameMarkedStructure h' h'') :
    SameMarkedStructure h h'' := by
  obtain ⟨h1, -, a, ha⟩ := H
  obtain ⟨-, h3, b, hb⟩ := H'
  exact ⟨h1, h3, b * a, fun x => by rw [hb x, ha x]; group⟩

/-- Conjugate markings give one point of Teichmüller space. -/
theorem sameMarkedStructure_conj {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (a : SL(2, ℝ)) :
    SameMarkedStructure h ((MulAut.conj a).toMonoidHom.comp h) := by
  have e : ∀ x, projectiveHom ((MulAut.conj a).toMonoidHom.comp h) x =
      QuotientGroup.mk' _ a * projectiveHom h x * (QuotientGroup.mk' _ a)⁻¹ := fun x => by
    simp only [projectiveHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_mul, map_inv]
  exact ⟨hh, isTeichmullerPoint_of_projective_conj hh _ e, _, e⟩

/-- Lifts that differ by signs give one point of Teichmüller space. -/
theorem sameMarkedStructure_of_sign {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (e : ∀ x, h' x = h x ∨ h' x = -h x) :
    SameMarkedStructure h h' := by
  have key : ∀ x, projectiveHom h' x = 1 * projectiveHom h x * 1⁻¹ := fun x => by
    rw [one_mul, inv_one, mul_one]
    refine (QuotientGroup.mk'_eq_mk' _).2 ?_
    rcases e x with e | e
    · exact ⟨1, one_mem _, by rw [e, mul_one]⟩
    · exact ⟨-1, Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨-1, by simp, by
        ext i j
        fin_cases i <;> fin_cases j <;> simp⟩, by rw [e, mul_neg, mul_one, neg_neg]⟩
  exact ⟨hh, isTeichmullerPoint_of_projective_conj hh 1 key, 1, key⟩

/-- The reflection `z ↦ -z̄` acting on `SL(2, ℝ)` by conjugation. -/
def mirror : SL(2, ℝ) →* SL(2, ℝ) where
  toFun a := ⟨!![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1], by
    rw [Matrix.det_fin_two_of]
    have h : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 = 1 :=
      (Matrix.det_fin_two a.1).symm.trans a.2
    linarith⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    refine Subtype.ext ?_
    change !![(a * b).1 0 0, -(a * b).1 0 1; -(a * b).1 1 0, (a * b).1 1 1] =
      !![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1] * !![b.1 0 0, -b.1 0 1; -b.1 1 0, b.1 1 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The matrix of a mirrored element. -/
theorem coe_mirror (a : SL(2, ℝ)) : (mirror a).1 = !![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1] :=
  rfl

/-- The mirrored action. -/
theorem mirror_smul (a : SL(2, ℝ)) (p : ℍ) :
    mirror a • UpperHalfPlane.J • p = UpperHalfPlane.J • a • p := by
  ext1
  rw [coe_specialLinearGroup_apply, coe_J_smul, coe_J_smul, coe_specialLinearGroup_apply]
  simp [coe_mirror]
  rw [← neg_div]
  congr 1
  ring

end FurtherTheory.Faithful.Marking

end
