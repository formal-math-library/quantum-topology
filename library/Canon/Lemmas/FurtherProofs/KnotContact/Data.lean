/-
Discs on cones in the cotangent bundle of three-space, and cobordisms between generic data.
-/
import Canon.KnotContact.LinkDisc
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Discs and cobordisms

The discs of the Legendrian algebra, of the enhanced one and of the maps between the algebras of
isotopic knots are maps of one kind: holomorphic for an almost complex structure `J` off the zero
section, with boundary on a cone `L`, and asymptotic at every end to a given cylinder over a
chord.

An isotopy of the knot is a diffeomorphism `φ` of space, and its cotangent lift carries the cone of
the first knot to that of the second.  So a cobordism lives on the cone of the lower knot alone: only
the almost complex structure changes, from that of the lower data where the covectors are small to
the pull-back of that of the upper data where they are large.

## Main definitions

* `KnotContact.IsDisc L J x u top ends`: the discs.
* `KnotContact.cotangentLift φ`, `KnotContact.pullBack Φ J`: the action of diffeomorphisms.
* `KnotContact.Cobordism K₀ p₀ J₀ K₁ p₁ J₁`, `KnotContact.Cobordism.Disc`: cobordisms and their
  discs.
* `KnotContact.Cobordism.refl`: a cylindrical structure as a cobordism.

## Main results

* `KnotContact.ConeDisc.isDisc`, `KnotContact.LinkDisc.isDisc`.
-/

open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

/-- A disc: on the closed half plane without the points `x i`, in increasing order, a map `u` off the
zero section, holomorphic for `J`, with boundary on `L`, at infinity asymptotic to the cylinder
`top` and at each point `x i` to the cylinder `ends i`. -/
structure IsDisc (L : Set Phase) (J : Phase → Phase →L[ℝ] Phase) {k : ℕ} (x : Fin k → ℝ)
    (u : ℂ → Phase) (top : ℂ → Phase) (ends : Fin k → ℂ → Phase) : Prop where
  strictMono : StrictMono x
  contDiffOn : ContDiffOn ℝ ∞ u (puncturedHalf x)
  fibre_ne_zero : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0
  holomorphic : ∀ z ∈ puncturedHalf x,
    fderivWithin ℝ u upperHalf z 1 + J (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0
  boundary : ∀ s : ℝ, (∀ i, s ≠ x i) → u s ∈ L
  asymptotic_top : IsAsymptoticToCylinder u 0 1 top
  asymptotic : ∀ i, IsAsymptoticToCylinder u (x i) (-1) (ends i)

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- A disc on the link of a conormal torus and a fibre sphere is a disc. -/
theorem LinkDisc.isDisc (D : LinkDisc K p J) :
    IsDisc (conormalCone K ∪ fibreCone p) J D.puncture D.toFun (D.top.cylinder false)
      fun i => (D.chord i).cylinder (D.isPositive i) where
  strictMono := D.puncture_strictMono
  contDiffOn := D.contDiffOn
  fibre_ne_zero := D.fibre_ne_zero
  holomorphic := D.holomorphic
  boundary := D.boundary
  asymptotic_top := D.asymptotic_top
  asymptotic := D.asymptotic

/-- For a chord of the conormal torus the two asymptotic conditions are one. -/
theorem isAsymptoticToCylinder_chordCylinder_iff {u : ℂ → Phase} {x σ : ℝ} {c : ReebChord K} :
    IsAsymptoticToCylinder u x σ (chordCylinder c) ↔ IsAsymptoticTo u x σ c := by
  have h1 : ‖c.start.2‖ = 1 := by
    obtain ⟨s, -, h, -⟩ := c.start_mem
    exact h
  refine exists_congr fun a => and_congr_right fun _ => ?_
  refine iff_of_eq (congrArg _ (funext fun w => Prod.ext rfl ?_))
  simp only [chordCylinder, norm_smul, Real.norm_eq_abs, Real.abs_exp, h1, mul_one, smul_sub]
  rw [smul_comm a, smul_smul _ _ (a • _), inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

/-- A disc on the conormal torus is a disc. -/
theorem ConeDisc.isDisc (D : ConeDisc K J) :
    IsDisc (conormalCone K) J D.puncture D.toFun (chordCylinder D.positive)
      fun i => chordCylinder (D.negative i) where
  strictMono := D.puncture_strictMono
  contDiffOn := D.contDiffOn
  fibre_ne_zero := D.fibre_ne_zero
  holomorphic := D.holomorphic
  boundary := D.boundary
  asymptotic_top := isAsymptoticToCylinder_chordCylinder_iff.2 D.asymptotic_positive
  asymptotic i := isAsymptoticToCylinder_chordCylinder_iff.2 (D.asymptotic_negative i)

/-- A cylindrical structure is tamed by `dp ∧ dq`. -/
theorem IsCylindrical.liouvillePairing_pos (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0)
    {v : Phase} (hv : v ≠ 0) : 0 < liouvillePairing v (J x v) := by
  set q := x.2 with hq
  have hr : 0 < ‖q‖ := norm_pos_iff.2 hx
  have hqq : ⟪q, q⟫ = ‖q‖ ^ 2 := real_inner_self_eq_norm_sq q
  set a := ⟪q, v.2⟫ / ‖q‖ ^ 2 with ha
  set b := ⟪q, v.1⟫ / ‖q‖ ^ 2 with hb
  set w : Phase := (v.1 - b • q, v.2 - a • q) with hw
  have hwc : w ∈ contactSpace x := by
    constructor
    · rw [← hq, hw, inner_sub_right, real_inner_smul_right, hqq, hb]
      field_simp
      ring
    · rw [← hq, hw, inner_sub_right, real_inner_smul_right, hqq, ha]
      field_simp
      ring
  have hJw := hJ.mapsTo_contact x hx w hwc
  have hJ0 : J x (0, q) = (‖q‖⁻¹ • q, 0) := hJ.apply_radial x hx
  have hJ1 : J x (q, 0) = -(‖q‖ • ((0, q) : Phase)) := by
    have h1 : ((q, 0) : Phase) = ‖q‖ • J x (0, q) := by
      rw [hJ0, Prod.smul_mk, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_zero]
    rw [h1, map_smul, hJ.apply_apply x hx, smul_neg]
  have hvw : v = w + b • ((q, 0) : Phase) + a • ((0, q) : Phase) := by
    rw [hw]
    ext <;> simp
  have hJv : J x v = J x w - (b * ‖q‖) • ((0, q) : Phase) + (a * ‖q‖⁻¹) • ((q, 0) : Phase) := by
    conv_lhs => rw [hvw]
    rw [map_add, map_add, map_smul, map_smul, hJ0, hJ1]
    ext <;> simp [mul_assoc]; ring
  have hJw1 : ⟪q, (J x w).1⟫ = 0 := hJw.1
  have hJw2 : ⟪q, (J x w).2⟫ = 0 := hJw.2
  have hw1 : ⟪q, w.1⟫ = 0 := hwc.1
  have hw2 : ⟪q, w.2⟫ = 0 := hwc.2
  have key : liouvillePairing v (J x v) =
      liouvillePairing w (J x w) + a ^ 2 * ‖q‖ + b ^ 2 * ‖q‖ ^ 3 := by
    rw [hJv]
    conv_lhs => rw [hvw]
    simp only [liouvillePairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_zero, add_zero, sub_zero, inner_add_left, inner_add_right,
      inner_sub_left, real_inner_smul_left, real_inner_smul_right, hJw1, hw1,
      real_inner_comm q, hJw2, hw2, hqq]
    field_simp
    ring
  rw [key]
  have hp0 : 0 ≤ liouvillePairing w (J x w) := by
    rcases eq_or_ne w 0 with h | h
    · rw [h]
      simp [liouvillePairing]
    · exact (hJ.pairing_pos x hx w hwc h).le
  by_contra hneg
  have h1 : 0 ≤ a ^ 2 * ‖q‖ := by positivity
  have h2 : 0 ≤ b ^ 2 * ‖q‖ ^ 3 := by positivity
  have ha0 : a = 0 := by
    have : a ^ 2 * ‖q‖ = 0 := by linarith
    simpa [hr.ne'] using this
  have hb0 : b = 0 := by
    have : b ^ 2 * ‖q‖ ^ 3 = 0 := by linarith
    simpa [hr.ne'] using this
  have hw0 : w = 0 := by
    by_contra h
    linarith [hJ.pairing_pos x hx w hwc h]
  exact hv (by rw [hvw, hw0, ha0, hb0]; simp)

/-- The cotangent lift of a diffeomorphism of space: covectors move by the inverse transpose of
its derivative. -/
def cotangentLift (φ : Space → Space) (x : Phase) : Phase :=
  (φ x.1, (ContinuousLinearMap.adjoint (fderiv ℝ φ x.1)).inverse x.2)

/-- The pull-back of a field of endomorphisms. -/
def pullBack (Φ : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase) (x : Phase) : Phase →L[ℝ] Phase :=
  (fderiv ℝ Φ x).inverse.comp ((J (Φ x)).comp (fderiv ℝ Φ x))

theorem cotangentLift_id : cotangentLift id = id := by
  funext x
  have h : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ Space) =
      ContinuousLinearMap.id ℝ Space := ContinuousLinearMap.adjoint_id
  simp [cotangentLift, h]

theorem pullBack_id (J : Phase → Phase →L[ℝ] Phase) : pullBack id J = J := by
  funext x
  simp [pullBack]

/-- A cobordism from the data `K₀, p₀, J₀` below to the data `K₁, p₁, J₁` above: a diffeomorphism of
space that carries `K₀` to `K₁` and `p₀` to `p₁`, and an almost complex structure off the zero section,
tamed by `dp ∧ dq`, which is `J₀` where the covectors have length at most one, the pull-back of
`J₁` where their images have length at least `ratio`, and standard far away in `ℝ³`. -/
structure Cobordism (K₀ : SpaceKnot) (p₀ : Space) (J₀ : Phase → Phase →L[ℝ] Phase)
    (K₁ : SpaceKnot) (p₁ : Space) (J₁ : Phase → Phase →L[ℝ] Phase) where
  /-- The diffeomorphism. -/
  map : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space
  /-- It carries the lower knot to the upper one. -/
  map_knot : ∀ s, map (K₀ 0 s) = K₁ 0 s
  /-- It carries the lower point to the upper one. -/
  map_point : map p₀ = p₁
  /-- The almost complex structure. -/
  acs : Phase → Phase →L[ℝ] Phase
  /-- The length of the covectors above which it is that of the upper data. -/
  ratio : ℝ
  /-- The two ends are disjoint. -/
  lift_lt : ∀ x : Phase, ‖x.2‖ ≤ 1 → ‖(cotangentLift map x).2‖ < ratio
  /-- The structure is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ acs {x | x.2 ≠ 0}
  /-- Its square is minus the identity. -/
  apply_apply : ∀ x : Phase, x.2 ≠ 0 → ∀ v, acs x (acs x v) = -v
  /-- It is tamed. -/
  pairing_pos : ∀ x : Phase, x.2 ≠ 0 → ∀ v, v ≠ 0 → 0 < liouvillePairing v (acs x v)
  /-- The lower end. -/
  lower : ∀ x : Phase, x.2 ≠ 0 → ‖x.2‖ ≤ 1 → acs x = J₀ x
  /-- The upper end. -/
  upper : ∀ x : Phase, ratio ≤ ‖(cotangentLift map x).2‖ → acs x = pullBack (cotangentLift map) J₁ x
  /-- Far away in `ℝ³` the diffeomorphism is the identity and the structure standard. -/
  far : ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → map x.1 = x.1 ∧
    ∀ v : Phase, acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- The cylinder over a chord of the upper data. -/
def upperCylinder (c : LinkChord K₁ p₁) (reversed : Bool) (w : ℂ) : Phase :=
  cotangentLift C.map.symm (c.cylinder reversed w)

/-- The cylinder at a finite puncture: over a chord of the lower data at a negative one, over a chord
of the upper data, turned about, at a positive one. -/
def endCylinder (c : LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁) : ℂ → Phase :=
  c.elim (fun b => b.cylinder false) fun a => C.upperCylinder a true

/-- A disc of a cobordism, with a positive puncture at infinity and further punctures, negative ones
at chords of the lower data and positive ones at chords of the upper data. -/
structure Disc where
  /-- The number of finite punctures. -/
  arity : ℕ
  /-- The finite punctures. -/
  puncture : Fin arity → ℝ
  /-- The map. -/
  toFun : ℂ → Phase
  /-- The chord at infinity. -/
  top : LinkChord K₁ p₁
  /-- The chords at the finite punctures. -/
  chord : Fin arity → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁
  /-- It is a disc. -/
  isDisc : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs puncture toFun (C.upperCylinder top false)
    fun i => C.endCylinder (chord i)

/-- A cylindrical structure, standard far away in `ℝ³`, as a cobordism. -/
def refl (hJ : IsCylindrical J)
    (h : ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
      J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) : Cobordism K p J K p J where
  map := Diffeomorph.refl _ _ _
  map_knot _ := rfl
  map_point := rfl
  acs := J
  ratio := 2
  lift_lt x hx := by
    change ‖(cotangentLift id x).2‖ < 2
    rw [cotangentLift_id, id]
    linarith
  contDiffOn := hJ.contDiffOn
  apply_apply := hJ.apply_apply
  pairing_pos x hx v hv := hJ.liouvillePairing_pos hx hv
  lower _ _ _ := rfl
  upper x _ := by
    change J x = pullBack (cotangentLift id) J x
    rw [cotangentLift_id, pullBack_id]
  far := h.imp fun R hR x hx hxR => ⟨rfl, hR x hx hxR⟩

end Cobordism

end KnotContact
