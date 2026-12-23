/-
The complement of the zero section of the quotient bundle on the projective line.
-/
import Canon.Lemmas.Khovanov.Equivariant.Bundles

/-!
# Orthogonal lines in the plane and the quotient bundle of the projective line

The vector orthogonal to `v = (v₀, v₁)` is `(-conj v₁, conj v₀)`.  It gives an involution of the
projective line exchanging each line with its orthogonal line, equivariant for `U(2)`, and an
equivariant open embedding of the punctured plane into the quotient bundle `ℂ²/L`, onto the
complement of the zero section: `v` goes to its class modulo the line orthogonal to it.

## Main definitions

* `KhovanovB.perp`, `KhovanovB.flip`, `KhovanovB.complementSection`.

## Main results

* `KhovanovB.perp_smul`, `KhovanovB.smul_smul_perp`: how `U(2)` acts on orthogonal vectors.
* `KhovanovB.isCompl_submodule_flip`: orthogonal lines are complementary.
* `KhovanovB.isOpenEmbedding_complementSection`, `KhovanovB.range_complementSection`.
-/

open Topology Bundle
open scoped LinearAlgebra.Projectivization ComplexConjugate

namespace KhovanovB

attribute [local instance] GVectorBundle.lineQuotientTopology GVectorBundle.lineQuotientAction

/-- The vector orthogonal to a vector of the plane. -/
noncomputable def perpVec (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![-conj (v 1), conj (v 0)]

/-- The orthogonal vector of a multiple. -/
theorem perpVec_smul (a : ℂ) (v : Fin 2 → ℂ) : perpVec (a • v) = conj a • perpVec v := by
  ext i
  fin_cases i <;> simp [perpVec]

/-- The orthogonal vector of the orthogonal vector is the negative of the vector. -/
theorem perpVec_perpVec (v : Fin 2 → ℂ) : perpVec (perpVec v) = -v := by
  ext i
  fin_cases i <;> simp [perpVec]

/-- The orthogonal vector of a vector other than zero is not zero. -/
theorem perpVec_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) : perpVec v ≠ 0 := by
  intro h
  refine hv (funext fun i => ?_)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [perpVec] at h0 h1
  fin_cases i
  · exact h1
  · exact h0

/-- The orthogonal vector, as a map of the punctured plane. -/
noncomputable def perp : C(puncturedPlane, puncturedPlane) :=
  ⟨fun v => ⟨perpVec v.1, perpVec_ne_zero v.2⟩,
    ((show Continuous fun v : Fin 2 → ℂ => ![-conj (v 1), conj (v 0)] by fun_prop).comp
      continuous_subtype_val).subtype_mk _⟩

/-- The entries of the conjugate of a unitary matrix of size two. -/
theorem conj_unitary_two (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    conj (g.1 0 0) = conj g.1.det * g.1 1 1 ∧ conj (g.1 1 1) = conj g.1.det * g.1 0 0 ∧
      conj (g.1 0 1) = -(conj g.1.det * g.1 1 0) ∧
      conj (g.1 1 0) = -(conj g.1.det * g.1 0 1) := by
  have hu : g.1 * star g.1 = 1 := Matrix.mem_unitaryGroup_iff.1 g.2
  have ha : g.1.adjugate = g.1.det • star g.1 := by
    calc g.1.adjugate = g.1.adjugate * (g.1 * star g.1) := by rw [hu, mul_one]
      _ = g.1.det • star g.1 := by
        rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have hd : conj g.1.det * g.1.det = 1 := by
    have := congrArg Matrix.det hu
    rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose] at this
    rw [mul_comm]
    exact this
  have e := fun i j => congrFun (congrFun ha i) j
  have e00 : g.1 1 1 = g.1.det * conj (g.1 0 0) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] using e 0 0
  have e11 : g.1 0 0 = g.1.det * conj (g.1 1 1) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] using e 1 1
  have e01 : -g.1 0 1 = g.1.det * conj (g.1 1 0) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] using e 0 1
  have e10 : -g.1 1 0 = g.1.det * conj (g.1 0 1) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] using e 1 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-conj g.1.det) * e00 - conj (g.1 0 0) * hd
  · linear_combination (-conj g.1.det) * e11 - conj (g.1 1 1) * hd
  · linear_combination (-conj g.1.det) * e10 - conj (g.1 0 1) * hd
  · linear_combination (-conj g.1.det) * e01 - conj (g.1 1 0) * hd

/-- The orthogonal vector of the image under a unitary matrix `g` is the image of the orthogonal
vector times the conjugate of `det g`. -/
theorem perpVec_smul_unitary (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    perpVec (g • v) = conj g.1.det • (g • perpVec v) := by
  obtain ⟨h00, h11, h01, h10⟩ := conj_unitary_two g
  have hs : ∀ w : Fin 2 → ℂ, g • w = g.1.mulVec w := fun _ => rfl
  rw [hs, hs]
  ext i
  fin_cases i
  · simp [perpVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11]
    ring
  · simp [perpVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
    ring

/-- The orthogonal vector of `g • v` is a multiple of the image of that of `v`. -/
theorem perp_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : puncturedPlane) :
    (perp (g • v) : Fin 2 → ℂ) = conj g.1.det • (g • (perp v : Fin 2 → ℂ)) :=
  perpVec_smul_unitary g v.1

/-- A unitary matrix multiplies the coordinate along the orthogonal vector by its determinant. -/
theorem smul_smul_perp (g : Matrix.unitaryGroup (Fin 2) ℂ) (z : ℂ) (v : puncturedPlane) :
    g • (z • (perp v : Fin 2 → ℂ)) = (g.1.det * z) • (perp (g • v) : Fin 2 → ℂ) := by
  have hd : g.1.det * conj g.1.det = 1 :=
    Complex.mul_conj g.1.det ▸ (by
      have := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.1 g.2)
      rwa [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        ← starRingEnd_apply, Complex.mul_conj] at this)
  rw [perp_smul, smul_smul, mul_comm g.1.det z, mul_assoc, hd, mul_one, smul_comm]

/-- The line of the orthogonal vector is equivariant. -/
theorem lineOf_perp_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : puncturedPlane) :
    lineOf (perp (g • v)) = g • lineOf (perp v) := by
  rw [← lineOf_smul]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ (perp (g • v)).2 (g • perp v).2).2
    ⟨conj g.1.det, (perp_smul g v).symm⟩

/-- The line orthogonal to a line. -/
noncomputable def flipFun (x : ℙ ℂ (Fin 2 → ℂ)) : ℙ ℂ (Fin 2 → ℂ) :=
  lineOf (perp ⟨x.rep, x.rep_nonzero⟩)

/-- The orthogonal line of the line of a vector is that of the orthogonal vector. -/
theorem flipFun_lineOf (v : puncturedPlane) : flipFun (lineOf v) = lineOf (perp v) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ (perp _).2 (perp v).2).2 ⟨conj (a : ℂ), ?_⟩
  show conj (a : ℂ) • perpVec v.1 = perpVec (lineOf v).rep
  rw [← perpVec_smul]
  exact congrArg perpVec ha

/-- The involution of the projective line that exchanges orthogonal lines. -/
noncomputable def flip : C(ℙ ℂ (Fin 2 → ℂ), ℙ ℂ (Fin 2 → ℂ)) :=
  ⟨flipFun, GVectorBundle.isOpenQuotientMap_projectivization_mk.isQuotientMap.continuous_iff.2
    ((lineOf.continuous.comp perp.continuous).congr fun v => (flipFun_lineOf v).symm)⟩

/-- The orthogonal line of the line of a vector. -/
theorem flip_lineOf (v : puncturedPlane) : flip (lineOf v) = lineOf (perp v) :=
  flipFun_lineOf v

/-- Exchanging orthogonal lines is an involution. -/
theorem flip_flip (x : ℙ ℂ (Fin 2 → ℂ)) : flip (flip x) = x := by
  obtain ⟨v, rfl⟩ := GVectorBundle.isOpenQuotientMap_projectivization_mk.surjective x
  show flip (flip (lineOf ⟨v.1, v.2⟩)) = lineOf ⟨v.1, v.2⟩
  rw [flip_lineOf, flip_lineOf]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ (perp _).2 v.2).2
    ⟨-1, by rw [neg_one_smul]; exact (perpVec_perpVec v.1).symm⟩

/-- Exchanging orthogonal lines is equivariant. -/
theorem flip_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (x : ℙ ℂ (Fin 2 → ℂ)) :
    flip (g • x) = g • flip x := by
  obtain ⟨v, rfl⟩ := GVectorBundle.isOpenQuotientMap_projectivization_mk.surjective x
  show flip (g • lineOf ⟨v.1, v.2⟩) = g • flip (lineOf ⟨v.1, v.2⟩)
  rw [← lineOf_smul, flip_lineOf, flip_lineOf, lineOf_perp_smul]

/-- The squared length of a vector, as a complex number, is zero only at zero. -/
theorem conj_mul_self_add_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    conj (v 0) * v 0 + conj (v 1) * v 1 ≠ 0 := by
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add]
  intro h
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)).1 (Complex.ofReal_eq_zero.1 h)
  refine hv (funext fun i => ?_)
  fin_cases i
  · exact Complex.normSq_eq_zero.1 h0
  · exact Complex.normSq_eq_zero.1 h1

/-- The coordinate of `u` along the vector orthogonal to `r`. -/
noncomputable def perpCoord (r u : Fin 2 → ℂ) : ℂ :=
  (r 0 * u 1 - r 1 * u 0) / (conj (r 0) * r 0 + conj (r 1) * r 1)

/-- The component of `u` orthogonal to `r` does not depend on the scale of `r`. -/
theorem perpCoord_smul_perpVec_smul {a : ℂ} (ha : a ≠ 0) {r : Fin 2 → ℂ} (hr : r ≠ 0)
    (u : Fin 2 → ℂ) : perpCoord (a • r) u • perpVec (a • r) = perpCoord r u • perpVec r := by
  have h := conj_mul_self_add_ne_zero hr
  have hc : conj a ≠ 0 := (map_ne_zero _).2 ha
  rw [perpVec_smul, smul_smul]
  congr 1
  simp only [perpCoord, Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp

/-- A vector minus its component orthogonal to `r` lies on the line of `r`. -/
theorem exists_sub_perpCoord_smul {r : Fin 2 → ℂ} (hr : r ≠ 0) (u : Fin 2 → ℂ) :
    ∃ a : ℂ, a • r = u - perpCoord r u • perpVec r := by
  have h := conj_mul_self_add_ne_zero hr
  refine ⟨(conj (r 0) * u 0 + conj (r 1) * u 1) / (conj (r 0) * r 0 + conj (r 1) * r 1), ?_⟩
  ext i
  fin_cases i <;> simp [perpCoord, perpVec] <;> field_simp <;> ring

/-- Adding a multiple of `r` does not change the coordinate orthogonal to `r`. -/
theorem perpCoord_add_smul (r u : Fin 2 → ℂ) (a : ℂ) :
    perpCoord r (u + a • r) = perpCoord r u := by
  simp only [perpCoord, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The component of a vector orthogonal to a line. -/
noncomputable def orthComponent (p : ℙ ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) : Fin 2 → ℂ :=
  perpCoord p.1.rep p.2 • perpVec p.1.rep

/-- The component orthogonal to the line of a vector. -/
theorem orthComponent_lineOf (v : puncturedPlane) (u : Fin 2 → ℂ) :
    orthComponent (lineOf v, u) = perpCoord v.1 u • perpVec v.1 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
  show perpCoord (lineOf v).rep u • perpVec (lineOf v).rep = _
  rw [show (lineOf v).rep = (a : ℂ) • v.1 from ha.symm]
  exact perpCoord_smul_perpVec_smul a.ne_zero v.2 u

/-- The component orthogonal to a line only depends on the class modulo the line. -/
theorem orthComponent_congr {x : ℙ ℂ (Fin 2 → ℂ)} {u u' : Fin 2 → ℂ} (h : u' - u ∈ x.submodule) :
    orthComponent (x, u') = orthComponent (x, u) := by
  rw [x.submodule_eq, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  rw [eq_add_of_sub_eq' ha.symm]
  show perpCoord _ _ • _ = perpCoord _ _ • _
  rw [perpCoord_add_smul]

/-- A vector and its component orthogonal to a line have the same class modulo the line. -/
theorem sub_orthComponent_mem (x : ℙ ℂ (Fin 2 → ℂ)) (u : Fin 2 → ℂ) :
    u - orthComponent (x, u) ∈ x.submodule := by
  rw [x.submodule_eq, Submodule.mem_span_singleton]
  exact exists_sub_perpCoord_smul x.rep_nonzero u

/-- The component orthogonal to a line depends continuously on the line and the vector. -/
theorem continuous_orthComponent : Continuous orthComponent := by
  rw [((GVectorBundle.isOpenQuotientMap_projectivization_mk (m := 1)).prodMap
    (IsOpenQuotientMap.id (X := Fin 2 → ℂ))).isQuotientMap.continuous_iff]
  have hv : Continuous fun p : puncturedPlane × (Fin 2 → ℂ) => (p.1 : Fin 2 → ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have h : Continuous fun p : puncturedPlane × (Fin 2 → ℂ) =>
      perpCoord p.1.1 p.2 • perpVec p.1.1 := by
    have hw : Continuous fun p : puncturedPlane × (Fin 2 → ℂ) => (perp p.1 : Fin 2 → ℂ) :=
      continuous_subtype_val.comp (perp.continuous.comp continuous_fst)
    have hc : Continuous fun p : puncturedPlane × (Fin 2 → ℂ) => perpCoord p.1.1 p.2 := by
      have h1 : ∀ i, Continuous fun p : puncturedPlane × (Fin 2 → ℂ) => p.1.1 i := fun i =>
        (continuous_apply i).comp hv
      have h2 : ∀ i, Continuous fun p : puncturedPlane × (Fin 2 → ℂ) => p.2 i := fun i =>
        (continuous_apply i).comp continuous_snd
      refine Continuous.div (((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))) ?_
        fun p => conj_mul_self_add_ne_zero p.1.2
      exact ((Complex.continuous_conj.comp (h1 0)).mul (h1 0)).add
        ((Complex.continuous_conj.comp (h1 1)).mul (h1 1))
    exact hc.smul hw
  exact h.congr fun p => (orthComponent_lineOf p.1 p.2).symm

/-- Orthogonal lines are complementary. -/
theorem isCompl_submodule_flip (x : ℙ ℂ (Fin 2 → ℂ)) :
    IsCompl x.submodule (flip x).submodule := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := GVectorBundle.isOpenQuotientMap_projectivization_mk.surjective x
  show IsCompl (lineOf ⟨v, hv⟩).submodule (flip (lineOf ⟨v, hv⟩)).submodule
  rw [flip_lineOf]
  show IsCompl (Projectivization.mk ℂ v hv).submodule
    (Projectivization.mk ℂ (perpVec v) (perpVec_ne_zero hv)).submodule
  rw [Projectivization.submodule_mk, Projectivization.submodule_mk]
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hw'
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp [perpVec] at h0 h1
    have : a * (conj (v 0) * v 0 + conj (v 1) * v 1) = 0 := by
      linear_combination (-conj (v 0)) * h0 - conj (v 1) * h1
    rw [(mul_eq_zero.1 this).resolve_right (conj_mul_self_add_ne_zero hv), zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro u _
    obtain ⟨a, ha⟩ := exists_sub_perpCoord_smul hv u
    rw [show u = a • v + perpCoord v u • perpVec v by rw [ha, sub_add_cancel]]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- The class of a vector modulo the line orthogonal to it, as a point of the quotient bundle. -/
noncomputable def complementSection :
    C(puncturedPlane, TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber) :=
  ⟨fun v => GVectorBundle.quotientPoint (lineOf (perp v), v.1),
    GVectorBundle.isOpenQuotientMap_quotientPoint.continuous.comp
      ((lineOf.continuous.comp perp.continuous).prodMk continuous_subtype_val)⟩

/-- The map into the quotient bundle is equivariant. -/
theorem complementSection_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : puncturedPlane) :
    complementSection (g • v) = g • complementSection v := by
  show GVectorBundle.quotientPoint (lineOf (perp (g • v)), g • v.1) =
    GVectorBundle.quotientPoint (g • lineOf (perp v), g • v.1)
  rw [lineOf_perp_smul]

/-- The vector orthogonal to the line of a point of the quotient bundle in its class. -/
noncomputable def orthLift (z : TotalSpace ℂ (GVectorBundle.LineQuotient 1)) : Fin 2 → ℂ :=
  orthComponent (z.proj, (GVectorBundle.surjective_quotientPoint z).choose.2)

/-- The orthogonal vector in the class of a vector. -/
theorem orthLift_quotientPoint (p : ℙ ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    orthLift (GVectorBundle.quotientPoint p) = orthComponent p := by
  obtain ⟨x, u⟩ := p
  have h := (GVectorBundle.surjective_quotientPoint
    (GVectorBundle.quotientPoint (m := 1) (x, u))).choose_spec
  rw [orthLift]
  generalize (GVectorBundle.surjective_quotientPoint
    (GVectorBundle.quotientPoint (m := 1) (x, u))).choose = q at h ⊢
  obtain ⟨x', u'⟩ := q
  obtain rfl : x' = x := congrArg TotalSpace.proj h
  exact orthComponent_congr
    ((Submodule.Quotient.eq _).1 (eq_of_heq (TotalSpace.mk.inj h).2))

/-- The orthogonal vector in a class depends continuously on the class. -/
theorem continuous_orthLift : Continuous orthLift :=
  GVectorBundle.isOpenQuotientMap_quotientPoint.isQuotientMap.continuous_iff.2
    (continuous_orthComponent.congr fun p => (orthLift_quotientPoint p).symm)

/-- The orthogonal vector in the class given by a vector is that vector. -/
theorem orthLift_complementSection (v : puncturedPlane) : orthLift (complementSection v) = v.1 := by
  show orthLift (GVectorBundle.quotientPoint (lineOf (perp v), v.1)) = v.1
  rw [orthLift_quotientPoint, orthComponent_lineOf]
  have h := conj_mul_self_add_ne_zero v.2
  show perpCoord (perpVec v.1) v.1 • perpVec (perpVec v.1) = v.1
  rw [perpVec_perpVec, show perpCoord (perpVec v.1) v.1 = -1 from ?_, neg_one_smul, neg_neg]
  simp only [perpCoord, perpVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_neg, Complex.conj_conj, neg_mul]
  rw [div_eq_iff (by
    intro h'
    exact h (by linear_combination h'))]
  ring

/-- A class modulo a line vanishes exactly when its orthogonal vector does. -/
theorem orthLift_eq_zero_iff (z : TotalSpace ℂ (GVectorBundle.LineQuotient 1)) :
    orthLift z = 0 ↔ z.snd = 0 := by
  obtain ⟨⟨x, u⟩, rfl⟩ := GVectorBundle.surjective_quotientPoint z
  rw [orthLift_quotientPoint]
  show orthComponent (x, u) = 0 ↔ (Submodule.Quotient.mk u : GVectorBundle.LineQuotient 1 x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    simpa [h] using sub_orthComponent_mem x u
  · intro h
    rw [orthComponent_congr (x := x) (u := 0) (u' := u) (by simpa using h)]
    simp [orthComponent, perpCoord]

/-- The image is the complement of the zero section. -/
theorem range_complementSection :
    Set.range complementSection = {z | z.snd ≠ 0} := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩ h
    have := (orthLift_eq_zero_iff _).2 h
    rw [orthLift_complementSection] at this
    exact v.2 this
  · obtain ⟨⟨x, u⟩, rfl⟩ := GVectorBundle.surjective_quotientPoint z
    intro hz
    have hv : orthComponent (x, u) ≠ 0 := by
      rw [← orthLift_quotientPoint]
      exact fun h => hz ((orthLift_eq_zero_iff _).1 h)
    refine ⟨⟨orthComponent (x, u), hv⟩, ?_⟩
    have hc : perpCoord x.rep u ≠ 0 := fun h => hv (by simp [orthComponent, h])
    have hline : lineOf (perp ⟨orthComponent (x, u), hv⟩) = x := by
      conv_rhs => rw [← x.mk_rep]
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ (perp _).2 x.rep_nonzero).2
        ⟨-conj (perpCoord x.rep u), ?_⟩
      show _ = perpVec (perpCoord x.rep u • perpVec x.rep)
      rw [perpVec_smul, perpVec_perpVec, smul_neg, neg_smul]
    show GVectorBundle.quotientPoint (lineOf (perp ⟨_, hv⟩), orthComponent (x, u)) = _
    rw [hline]
    refine congrArg (TotalSpace.mk x) ((Submodule.Quotient.eq _).2 ?_)
    rw [← neg_sub]
    exact neg_mem (sub_orthComponent_mem x u)

/-- The map into the quotient bundle is an open embedding. -/
theorem isOpenEmbedding_complementSection : IsOpenEmbedding complementSection := by
  refine ⟨IsEmbedding.of_comp complementSection.continuous continuous_orthLift ?_, ?_⟩
  · convert (IsEmbedding.subtypeVal : IsEmbedding fun v : puncturedPlane => (v : Fin 2 → ℂ))
      using 1
    exact funext orthLift_complementSection
  · rw [range_complementSection]
    rw [show {z : TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber | z.snd ≠ 0} =
      orthLift ⁻¹' {0}ᶜ from Set.ext fun z => (orthLift_eq_zero_iff z).not.symm]
    exact isOpen_compl_singleton.preimage continuous_orthLift

end KhovanovB
