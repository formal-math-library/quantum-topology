/-
Basic properties of singular links and of the families that unfold them.
-/
import Canon.Knot.FiniteType
import Canon.Lemmas.Vassiliev.Cube
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Singular links: basic lemmas

Consequences of the definitions of `Knot.MarkedSingularLink` and
`Knot.MarkedSingularLink.IsUnfolding`, and constructors for singular links and their unfoldings in a
normed space, where smoothness and velocities are those of ordinary calculus.

## Main results

* `Knot.SameParam.refl`, `Knot.SameParam.symm`, `Knot.SameParam.trans`: being the same point of the
  circles is an equivalence relation.
* `Knot.velocity_eq_deriv`: in a normed space the velocity of a curve is its derivative.
* `Knot.MarkedSingularLink.periodic`: the components of a singular link have period `2π`.
* `Knot.MarkedSingularLink.apply_branch`, `Knot.MarkedSingularLink.not_sameParam_branch`: the two
  preimages of a double point are different points of the circles with the same image.
* `Knot.MarkedSingularLink.sameParam_or_of_eq`: no point has three preimages.
* `Knot.MarkedSingularLink.toLink`, `Knot.MarkedSingularLink.ofLink`: singular links without double
  points are links.
* `Knot.MarkedSingularLink.ofContDiff`, `Knot.MarkedSingularLink.isUnfolding_of_contDiff`: singular
  links and unfoldings in a normed space from curves described by ordinary derivatives.
* `Knot.MarkedSingularLink.IsUnfolding.link`: the members of an unfolding with no vanishing
  coordinate are links; `Knot.MarkedSingularLink.IsUnfolding.isUnsignedResolution`: its corners form
  a complete resolution.
* `Knot.MarkedSingularLink.IsUnfolding.comp_negCoord`,
  `Knot.MarkedSingularLink.IsUnsignedResolution.flip`: an unfolding read backwards in its `j`-th
  coordinate is an unfolding, in which the two branches through the `j`-th double point separate
  with the opposite velocity; for complete resolutions this exchanges the names `true` and `false`
  at the `j`-th double point.
* `Knot.MarkedSingularLink.IsUnfolding.face`,
  `Knot.MarkedSingularLink.IsUnfolding.isUnfolding_face`,
  `Knot.MarkedSingularLink.IsUnsignedResolution.exists_face`: a member of an unfolding is a singular
  link, whose double points are those whose coordinate vanishes, and the unfolding restricted to the
  other coordinates unfolds it; so the faces of a complete resolution are complete resolutions of
  the partially resolved singular links.
* `Knot.Link.IsVassilievOfOrderLE.mul`: the product of Vassiliev invariants of orders at most `p`
  and `q` is a Vassiliev invariant of order at most `p + q`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-! ### Points of the circles -/

/-- Every parameter point is the same point of the circles as itself. -/
theorem SameParam.refl (p : Fin n × ℝ) : SameParam p p :=
  ⟨rfl, 0, by simp⟩

/-- Being the same point of the circles is symmetric. -/
theorem SameParam.symm {p q : Fin n × ℝ} (h : SameParam p q) : SameParam q p := by
  obtain ⟨h1, m, hm⟩ := h
  exact ⟨h1.symm, -m, by push_cast; linarith⟩

/-- Being the same point of the circles is transitive. -/
theorem SameParam.trans {p q r : Fin n × ℝ} (h : SameParam p q) (h' : SameParam q r) :
    SameParam p r := by
  obtain ⟨h1, m, hm⟩ := h
  obtain ⟨h2, m', hm'⟩ := h'
  exact ⟨h1.trans h2, m + m', by push_cast; linarith⟩

/-- Being the same point of the circles is symmetric. -/
theorem sameParam_comm {p q : Fin n × ℝ} : SameParam p q ↔ SameParam q p :=
  ⟨SameParam.symm, SameParam.symm⟩

/-- Moving a parameter by a whole number of periods gives the same point of the circles. -/
theorem sameParam_add_int_mul (i : Fin n) (t : ℝ) (m : ℤ) :
    SameParam (i, t + m * (2 * Real.pi)) (i, t) :=
  ⟨rfl, m, by simp⟩

/-- Moving a parameter by one period gives the same point of the circles. -/
theorem sameParam_add_two_pi (i : Fin n) (t : ℝ) : SameParam (i, t + 2 * Real.pi) (i, t) :=
  ⟨rfl, 1, by simp⟩

/-- Two parameters on one circle that are the same point and whose difference is less than a
period in absolute value are equal. -/
theorem SameParam.eq_of_abs_sub_lt {p q : Fin n × ℝ} (h : SameParam p q)
    (hlt : |p.2 - q.2| < 2 * Real.pi) : p = q := by
  obtain ⟨h1, m, hm⟩ := h
  have hpi := Real.pi_pos
  rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
  have h3 : |(m : ℝ)| < 1 := by
    by_contra hge
    rw [not_lt] at hge
    nlinarith
  have h4 : m = 0 := by
    have h5 : |m| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 h5
  rw [h4] at hm
  simp only [Int.cast_zero, zero_mul] at hm
  exact Prod.ext h1 (by linarith)

/-! ### Velocities -/

section Velocity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a normed space the velocity of a curve is its derivative. -/
theorem velocity_eq_deriv (γ : ℝ → F) (t : ℝ) : velocity 𝓘(ℝ, F) γ t = deriv γ t := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t = fderiv ℝ γ t := mfderiv_eq_fderiv
  rw [← fderiv_apply_one_eq_deriv]
  unfold velocity
  rw [h]
  rfl

/-- The velocity of a curve vanishes at `t` exactly when its differential at `t` does. -/
theorem velocity_eq_zero_iff (γ : ℝ → M) (t : ℝ) :
    velocity I γ t = 0 ↔ mfderiv 𝓘(ℝ, ℝ) I γ t = 0 := by
  constructor
  · intro h
    have h1 : ∀ φ : ℝ →L[ℝ] E, φ 1 = 0 → φ = 0 := fun φ hφ =>
      ContinuousLinearMap.ext_ring (by simpa using hφ)
    exact h1 _ h
  · intro h
    rw [velocity, h]
    rfl

/-- The velocity of a curve that is moved along the line by `c`. -/
theorem velocity_comp_add_right {γ : ℝ → M} {t c : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t + c)) :
    velocity I (fun s => γ (s + c)) t = velocity I γ (t + c) := by
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + c) t :=
    (differentiableAt_id.add_const c).mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun s : ℝ => s + c) t =
      (mfderiv 𝓘(ℝ, ℝ) I γ (t + c)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + c) t) :=
    mfderiv_comp t h h2
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + c) t = ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id t).add_const c).fderiv
  have h5 : velocity I (fun s => γ (s + c)) t =
      (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun s : ℝ => s + c) t) (1 : ℝ) := rfl
  rw [h5, h3, h4]
  rfl

/-- A differentiable curve of period `c` has the same velocity at `t + c` as at `t`. -/
theorem velocity_add_of_periodic {γ : ℝ → M} {c : ℝ} (hγ : Function.Periodic γ c) (t : ℝ)
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t + c)) : velocity I γ (t + c) = velocity I γ t := by
  rw [← velocity_comp_add_right h]
  have h1 : (fun s => γ (s + c)) = γ := funext hγ
  rw [h1]

end Velocity

namespace MarkedSingularLink

/-! ### The points of a singular link -/

/-- Parameter points that are the same point of the circles have the same image. -/
theorem apply_eq_of_sameParam (K : MarkedSingularLink I M n k) {p q : Fin n × ℝ}
    (h : SameParam p q) :
    K p.1 p.2 = K q.1 q.2 :=
  (K.eq_iff p q).2 (Or.inl h)

/-- The components of a singular link have period `2π`. -/
theorem periodic (K : MarkedSingularLink I M n k) (i : Fin n) : Function.Periodic (K i)
    (2 * Real.pi) :=
  fun t => K.apply_eq_of_sameParam (sameParam_add_two_pi i t)

/-- Going around a circle any whole number of times comes back to the same point. -/
theorem apply_add_int_mul (K : MarkedSingularLink I M n k) (i : Fin n) (t : ℝ) (m : ℤ) :
    K i (t + m * (2 * Real.pi)) = K i t :=
  K.apply_eq_of_sameParam (sameParam_add_int_mul i t m)

/-- The two preimages of a double point have the same image. -/
theorem apply_branch (K : MarkedSingularLink I M n k) (j : Fin k) :
    K (K.branch j true).1 (K.branch j true).2 = K (K.branch j false).1 (K.branch j false).2 :=
  (K.eq_iff _ _).2 (Or.inr ⟨j, true, SameParam.refl _, SameParam.refl _⟩)

/-- The two preimages of a double point are different points of the circles. -/
theorem not_sameParam_branch (K : MarkedSingularLink I M n k) (j : Fin k) :
    ¬ SameParam (K.branch j true) (K.branch j false) :=
  fun h => Bool.noConfusion (K.branch_injective _ _ _ _ h).2

/-- Preimages of two double points have the same image exactly when the double points have the
same number: differently numbered double points are different points of the ambient manifold. -/
theorem apply_branch_eq_iff (K : MarkedSingularLink I M n k) {j j' : Fin k} {b b' : Bool} :
    K (K.branch j b).1 (K.branch j b).2 = K (K.branch j' b').1 (K.branch j' b').2 ↔ j = j' := by
  constructor
  · intro h
    rcases (K.eq_iff _ _).1 h with h1 | ⟨l, c, h1, h2⟩
    · exact (K.branch_injective _ _ _ _ h1).1
    · exact (K.branch_injective _ _ _ _ h1).1.trans (K.branch_injective _ _ _ _ h2).1.symm
  · rintro rfl
    cases b <;> cases b'
    · rfl
    · exact (K.apply_branch j).symm
    · exact K.apply_branch j
    · rfl

/-- No point of a singular link has three preimages: of three parameter points with the same
image, two are the same point of the circles. -/
theorem sameParam_or_of_eq (K : MarkedSingularLink I M n k) {p q r : Fin n × ℝ}
    (h : K p.1 p.2 = K q.1 q.2) (h' : K p.1 p.2 = K r.1 r.2) :
    SameParam p q ∨ SameParam p r ∨ SameParam q r := by
  rcases (K.eq_iff p q).1 h with h1 | ⟨j, b, h1, h2⟩
  · exact Or.inl h1
  rcases (K.eq_iff p r).1 h' with h3 | ⟨j', b', h3, h4⟩
  · exact Or.inr (Or.inl h3)
  obtain ⟨rfl, rfl⟩ := K.branch_injective _ _ _ _ (h1.symm.trans h3)
  exact Or.inr (Or.inr (h2.trans h4.symm))

/-- Two different points of the circles with the same image are the two preimages of a double
point. -/
theorem exists_branch_of_eq (K : MarkedSingularLink I M n k) {p q : Fin n × ℝ}
    (h : K p.1 p.2 = K q.1 q.2) (hne : ¬ SameParam p q) :
    ∃ j b, SameParam p (K.branch j b) ∧ SameParam q (K.branch j !b) := by
  rcases (K.eq_iff p q).1 h with h1 | h1
  · exact absurd h1 hne
  · exact h1

/-! ### Velocities of a singular link -/

/-- The velocity of a component of a singular link vanishes nowhere. -/
theorem velocity_ne_zero (K : MarkedSingularLink I M n k) (i : Fin n) (t : ℝ) :
    velocity I (K i) t ≠ 0 :=
  fun h => K.mfderiv_ne_zero i t ((velocity_eq_zero_iff _ _).1 h)

/-- The velocity of a component of a singular link is the same after a whole number of turns. -/
theorem velocity_add_int_mul (K : MarkedSingularLink I M n k) (i : Fin n) (t : ℝ) (m : ℤ) :
    velocity I (K i) (t + m * (2 * Real.pi)) = velocity I (K i) t :=
  velocity_add_of_periodic ((K.periodic i).int_mul m) t
    (((K.contMDiff i).mdifferentiable (by simp)) _)

/-- Parameter points that are the same point of the circles carry the same velocity. -/
theorem velocity_eq_of_sameParam (K : MarkedSingularLink I M n k) {p q : Fin n × ℝ}
    (h : SameParam p q) : velocity I (K p.1) p.2 = velocity I (K q.1) q.2 := by
  obtain ⟨i, s⟩ := p
  obtain ⟨i', t⟩ := q
  obtain ⟨h1, m, hm⟩ := h
  simp only at h1 hm
  subst h1
  have hs : s = t + m * (2 * Real.pi) := by linarith
  rw [hs]
  exact K.velocity_add_int_mul i t m

/-- At every self-intersection of a singular link the two branches are transversal: two
different points of the circles with the same image have linearly independent velocities. -/
theorem linearIndependent_velocity_of_eq (K : MarkedSingularLink I M n k) {p q : Fin n × ℝ}
    (h : K p.1 p.2 = K q.1 q.2) (hne : ¬ SameParam p q) :
    LinearIndependent ℝ ![velocity I (K p.1) p.2, velocity I (K q.1) q.2] := by
  obtain ⟨j, b, h1, h2⟩ := K.exists_branch_of_eq h hne
  rw [K.velocity_eq_of_sameParam h1, K.velocity_eq_of_sameParam h2]
  cases b
  · exact LinearIndependent.pair_symm_iff.1 (K.transversal j)
  · exact K.transversal j

/-! ### Singular links without double points -/

/-- Two parameter points of a singular link without double points have the same image exactly
when they are the same point of the circles. -/
theorem eq_iff_of_zero (K : MarkedSingularLink I M n 0) (p q : Fin n × ℝ) :
    K p.1 p.2 = K q.1 q.2 ↔ SameParam p q := by
  rw [K.eq_iff]
  constructor
  · rintro (h | ⟨j, -⟩)
    · exact h
    · exact j.elim0
  · exact Or.inl

/-- A singular link without double points is a link. -/
def toLink (K : MarkedSingularLink I M n 0) : Link I M n where
  isManifold := K.isManifold
  t2Space := K.t2Space
  toFun := K
  contMDiff' := K.contMDiff
  periodic' := K.periodic
  mfderiv_ne_zero' := K.mfderiv_ne_zero
  injective' i j s t h := (K.eq_iff_of_zero (i, s) (j, t)).1 h

@[simp] theorem toLink_apply (K : MarkedSingularLink I M n 0) (i : Fin n) (t : ℝ) :
    K.toLink i t = K i t := rfl

/-- Two parameter points of a link have the same image exactly when they are the same point of
the circles. -/
theorem _root_.Knot.Link.apply_eq_iff_sameParam (L : Link I M n) (p q : Fin n × ℝ) :
    L p.1 p.2 = L q.1 q.2 ↔ SameParam p q := by
  constructor
  · exact fun h => L.injective h
  · obtain ⟨i, s⟩ := p
    obtain ⟨i', t⟩ := q
    rintro ⟨h1, m, hm⟩
    simp only at h1 hm
    subst h1
    have hs : s = t + m * (2 * Real.pi) := by linarith
    rw [hs]
    exact ((L.periodic i).int_mul m) t

/-- In a manifold without boundary a link is a singular link without double points. -/
def ofLink [BoundarylessManifold I M] (L : Link I M n) : MarkedSingularLink I M n 0 :=
  MarkedSingularLink.mk
    (isManifold := L.isManifold)
    (t2Space := L.t2Space)
    (toFun := L)
    (branch := fun j => j.elim0)
    (contMDiff := L.contMDiff)
    (mfderiv_ne_zero := L.mfderiv_ne_zero)
    (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
    (eq_iff := fun p q => by
      rw [L.apply_eq_iff_sameParam]
      constructor
      · exact Or.inl
      · rintro (h | ⟨j, -⟩)
        · exact h
        · exact j.elim0)
    (branch_injective := fun j => j.elim0)
    (transversal := fun j => j.elim0)

@[simp] theorem ofLink_apply [BoundarylessManifold I M] (L : Link I M n) (i : Fin n) (t : ℝ) : ofLink L i t = L i t := rfl

@[simp] theorem toLink_ofLink [BoundarylessManifold I M] (L : Link I M n) : (ofLink L).toLink = L := rfl

/-- A singular link without double points is the singular link of its link. -/
theorem ofLink_toLink [BoundarylessManifold I M] (K : MarkedSingularLink I M n 0) : ofLink K.toLink = K := by
  obtain ⟨K, br, hbr⟩ := K
  obtain rfl : br = fun j => j.elim0 := funext fun j => j.elim0
  rfl

/-! ### Singular links in a normed space -/

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A singular link in a real normed space from a family of smooth curves with nowhere vanishing
derivative whose coincidences are the prescribed pairs `br j true`, `br j false` of parameter
points, with linearly independent derivatives at each pair. -/
noncomputable def ofContDiff (γ : Fin n → ℝ → F) (br : Fin k → Bool → Fin n × ℝ)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (heq : ∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (br j b) ∧ SameParam q (br j !b))
    (hbr : ∀ j b j' b', SameParam (br j b) (br j' b') → j = j' ∧ b = b')
    (htr : ∀ j, LinearIndependent ℝ
      ![deriv (γ (br j true).1) (br j true).2, deriv (γ (br j false).1) (br j false).2]) :
    MarkedSingularLink 𝓘(ℝ, F) F n k :=
  MarkedSingularLink.mk
    (toFun := γ)
    (branch := br)
    (contMDiff := fun i => (hγ i).contMDiff)
    (mfderiv_ne_zero := fun i t => Link.mfderiv_ne_zero_of_deriv_ne_zero (hderiv i t))
    (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
    (eq_iff := heq)
    (branch_injective := hbr)
    (transversal := fun j => by
      rw [velocity_eq_deriv, velocity_eq_deriv]
      exact htr j)

@[simp] theorem ofContDiff_apply (γ : Fin n → ℝ → F) (br : Fin k → Bool → Fin n × ℝ)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (heq : ∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (br j b) ∧ SameParam q (br j !b))
    (hbr : ∀ j b j' b', SameParam (br j b) (br j' b') → j = j' ∧ b = b')
    (htr : ∀ j, LinearIndependent ℝ
      ![deriv (γ (br j true).1) (br j true).2, deriv (γ (br j false).1) (br j false).2])
    (i : Fin n) (t : ℝ) : ofContDiff γ br hγ hderiv heq hbr htr i t = γ i t := rfl

@[simp] theorem ofContDiff_branch (γ : Fin n → ℝ → F) (br : Fin k → Bool → Fin n × ℝ)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (heq : ∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (br j b) ∧ SameParam q (br j !b))
    (hbr : ∀ j b j' b', SameParam (br j b) (br j' b') → j = j' ∧ b = b')
    (htr : ∀ j, LinearIndependent ℝ
      ![deriv (γ (br j true).1) (br j true).2, deriv (γ (br j false).1) (br j false).2]) :
    (ofContDiff γ br hγ hderiv heq hbr htr).branch = br := rfl

/-- The components of a singular link in a normed space are smooth curves in the usual sense. -/
theorem contDiff (K : MarkedSingularLink 𝓘(ℝ, F) F n k) (i : Fin n) : ContDiff ℝ ∞ (K i) :=
  contMDiff_iff_contDiff.1 (K.contMDiff i)

/-- The derivative of a component of a singular link in a normed space vanishes nowhere. -/
theorem deriv_ne_zero (K : MarkedSingularLink 𝓘(ℝ, F) F n k) (i : Fin n) (t : ℝ) :
    deriv (K i) t ≠ 0 := by
  rw [← velocity_eq_deriv]
  exact K.velocity_ne_zero i t

/-- The two branches of a singular link in a normed space through a double point have linearly
independent derivatives there. -/
theorem linearIndependent_deriv (K : MarkedSingularLink 𝓘(ℝ, F) F n k) (j : Fin k) :
    LinearIndependent ℝ
      ![deriv (K (K.branch j true).1) (K.branch j true).2,
        deriv (K (K.branch j false).1) (K.branch j false).2] := by
  rw [← velocity_eq_deriv, ← velocity_eq_deriv]
  exact K.transversal j

/-- A family of curves in a normed space unfolds a singular link if it satisfies the conditions
of `Knot.MarkedSingularLink.IsUnfolding` read with ordinary derivatives: joint smoothness, nowhere
vanishing derivatives, the prescribed coincidences, and on the wall `u j = 0` linear independence
of the derivatives of the two branches and of the difference of the derivatives of the two
branch points in the direction of `u j`. -/
theorem isUnfolding_of_contDiff (K : MarkedSingularLink 𝓘(ℝ, F) F n k)
    (G : (Fin k → ℝ) → Fin n → ℝ → F)
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)
    (h0 : ∀ i t, G 0 i t = K i t) (hderiv : ∀ u i t, deriv (G u i) t ≠ 0)
    (heq : ∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, u j = 0 ∧ SameParam p (K.branch j b) ∧ SameParam q (K.branch j !b))
    (hwall : ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → LinearIndependent ℝ
      ![deriv (G u (K.branch j true).1) (K.branch j true).2,
        deriv (G u (K.branch j false).1) (K.branch j false).2,
        deriv (fun s => G (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
          deriv (fun s => G (Function.update u j s) (K.branch j false).1 (K.branch j false).2)
            0]) :
    K.IsUnfolding G := by
  refine ⟨fun i => ?_, h0, fun u i t => Link.mfderiv_ne_zero_of_deriv_ne_zero (hderiv u i t),
    heq, fun u j hu => ?_⟩
  · have h₁ : ContMDiff 𝓘(ℝ, (Fin k → ℝ) × ℝ) 𝓘(ℝ, F) ∞
        fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2 := (hG i).contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h₁
    exact h₁
  · rw [velocity_eq_deriv, velocity_eq_deriv, velocity_eq_deriv, velocity_eq_deriv]
    exact hwall u j hu

end NormedSpace

/-! ### Unfoldings -/

namespace IsUnfolding

variable {K : MarkedSingularLink I M n k} {F : (Fin k → ℝ) → Fin n → ℝ → M}

/-- An unfolding depends smoothly on the point of `ℝ ^ k` and the parameter of the circle. -/
theorem contMDiff_uncurry (hF : K.IsUnfolding F) (i : Fin n) :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun x : (Fin k → ℝ) × ℝ => F x.1 i x.2 :=
  hF.1 i

/-- The member of an unfolding at the origin is the singular link. -/
theorem apply_zero (hF : K.IsUnfolding F) (i : Fin n) (t : ℝ) : F 0 i t = K i t :=
  hF.2.1 i t

/-- Every member of an unfolding is an immersion. -/
theorem mfderiv_ne_zero (hF : K.IsUnfolding F) (u : Fin k → ℝ) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (F u i) t ≠ 0 :=
  hF.2.2.1 u i t

/-- The coincidences of the member `F u` of an unfolding: the double points of the singular link
whose coordinate of `u` vanishes. -/
theorem eq_iff (hF : K.IsUnfolding F) (u : Fin k → ℝ) (p q : Fin n × ℝ) :
    F u p.1 p.2 = F u q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, u j = 0 ∧ SameParam p (K.branch j b) ∧ SameParam q (K.branch j !b) :=
  hF.2.2.2.1 u p q

/-- On the wall `u j = 0` the two branches of `F u` through the `j`-th double point and the
velocity at which they separate are linearly independent. -/
theorem linearIndependent (hF : K.IsUnfolding F) (u : Fin k → ℝ) (j : Fin k) (hu : u j = 0) :
    LinearIndependent ℝ
      ![velocity I (F u (K.branch j true).1) (K.branch j true).2,
        velocity I (F u (K.branch j false).1) (K.branch j false).2,
        velocity I (fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
          velocity I (fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2)
            0] :=
  hF.2.2.2.2 u j hu

/-- Every member of an unfolding is a family of smooth curves. -/
theorem contMDiff (hF : K.IsUnfolding F) (u : Fin k → ℝ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (F u i) :=
  (hF.contMDiff_uncurry i).comp (contMDiff_const.prodMk contMDiff_id)

/-- Every member of an unfolding consists of curves of period `2π`. -/
theorem periodic (hF : K.IsUnfolding F) (u : Fin k → ℝ) (i : Fin n) :
    Function.Periodic (F u i) (2 * Real.pi) :=
  fun t => (hF.eq_iff u (i, t + 2 * Real.pi) (i, t)).2 (Or.inl (sameParam_add_two_pi i t))

/-- A member of an unfolding none of whose coordinates vanishes has no self-intersection. -/
theorem injective (hF : K.IsUnfolding F) {u : Fin k → ℝ} (hu : ∀ j, u j ≠ 0) (i j : Fin n)
    (s t : ℝ) (h : F u i s = F u j t) : i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  rcases (hF.eq_iff u (i, s) (j, t)).1 h with h1 | ⟨l, -, hl, -⟩
  · exact h1
  · exact absurd hl (hu l)

/-- The member of an unfolding at a point of `ℝ ^ k` none of whose coordinates vanishes, as a
link. -/
def link (hF : K.IsUnfolding F) (u : Fin k → ℝ) (hu : ∀ j, u j ≠ 0) : Link I M n where
  isManifold := K.isManifold
  t2Space := K.t2Space
  toFun := F u
  contMDiff' := hF.contMDiff u
  periodic' := hF.periodic u
  mfderiv_ne_zero' := hF.mfderiv_ne_zero u
  injective' := hF.injective hu

@[simp] theorem link_apply (hF : K.IsUnfolding F) (u : Fin k → ℝ) (hu : ∀ j, u j ≠ 0)
    (i : Fin n) (t : ℝ) : hF.link u hu i t = F u i t := rfl

/-- No coordinate of a corner `(± 1, …, ± 1)` vanishes. -/
theorem corner_ne_zero (ε : Fin k → Bool) (j : Fin k) : (if ε j then (1 : ℝ) else -1) ≠ 0 := by
  split_ifs <;> norm_num

/-- The corners `(± 1, …, ± 1)` of an unfolding of a singular link form a complete resolution
of it. -/
theorem isUnsignedResolution (hF : K.IsUnfolding F) :
    K.IsUnsignedResolution fun ε => hF.link (fun j => if ε j then 1 else -1) (corner_ne_zero ε) :=
  ⟨F, hF, fun _ _ _ => rfl⟩

end IsUnfolding

/-- A complete resolution of a singular link without double points consists of the link itself. -/
theorem isUnsignedResolution_iff_of_zero (K : MarkedSingularLink I M n 0)
    (T : (Fin 0 → Bool) → Link I M n) :
    K.IsUnsignedResolution T ↔ ∀ ε, T ε = K.toLink := by
  constructor
  · rintro ⟨F, hF, hT⟩ ε
    ext i t
    rw [hT ε i t, toLink_apply, ← hF.apply_zero i t]
    congr 1
    exact Subsingleton.elim _ _
  · intro h
    refine ⟨fun _ => K, ⟨fun i => (K.contMDiff i).comp contMDiff_snd, fun _ _ => rfl,
      fun _ => K.mfderiv_ne_zero, fun u p q => ?_, fun _ j => j.elim0⟩, fun ε i t => ?_⟩
    · rw [K.eq_iff_of_zero]
      constructor
      · exact Or.inl
      · rintro (h1 | ⟨j, -⟩)
        · exact h1
        · exact j.elim0
    · rw [h ε]
      rfl

/-! ### Exchanging the names of the two resolutions of a double point -/

section Flip

variable {K : MarkedSingularLink I M n k} {F : (Fin k → ℝ) → Fin n → ℝ → M}

/-- In the unfolding read backwards in the `j`-th coordinate, a point moves with the opposite
velocity as that coordinate passes through `0`. -/
theorem IsUnfolding.velocity_negCoord_update_self (hF : K.IsUnfolding F) (j : Fin k)
    (u : Fin k → ℝ) (i : Fin n) (t : ℝ) :
    velocity I (fun s => F (negCoord j (Function.update u j s)) i t) 0 =
      -velocity I (fun s => F (Function.update (negCoord j u) j s) i t) 0 :=
  mfderiv_negCoord_update_self (f := fun x : (Fin k → ℝ) × ℝ => F x.1 i x.2) (hF.1 i) j u t

/-- An unfolding of a singular link read backwards in one coordinate is an unfolding. -/
theorem IsUnfolding.comp_negCoord (hF : K.IsUnfolding F) (j : Fin k) :
    K.IsUnfolding fun u => F (negCoord j u) := by
  refine ⟨fun i => contMDiff_comp_negCoord j (hF.1 i), fun i t => ?_,
    fun u i t => hF.2.2.1 _ i t, fun u p q => ?_, fun u l hl => ?_⟩
  · show F (negCoord j 0) i t = K i t
    rw [negCoord_zero]
    exact hF.2.1 i t
  · rw [hF.2.2.2.1 (negCoord j u) p q]
    simp only [negCoord_apply_eq_zero_iff]
  · have h := hF.2.2.2.2 (negCoord j u) l ((negCoord_apply_eq_zero_iff j l u).2 hl)
    by_cases hjl : l = j
    · subst hjl
      rw [hF.velocity_negCoord_update_self l u, hF.velocity_negCoord_update_self l u,
        ← neg_sub']
      exact linearIndependent_neg_third h
    · simp only [negCoord_update_of_ne hjl]
      exact h

/-- Exchanging the names `true` and `false` of the two resolutions of the `j`-th double point in
a complete resolution gives a complete resolution. -/
theorem IsUnsignedResolution.flip {T : (Fin k → Bool) → Link I M n} (hT : K.IsUnsignedResolution T) (j : Fin k) :
    K.IsUnsignedResolution fun ε => T (Vassiliev.Cube.flip j ε) := by
  obtain ⟨F, hF, hT⟩ := hT
  refine ⟨fun u => F (negCoord j u), hF.comp_negCoord j, fun ε i t => ?_⟩
  show T (Vassiliev.Cube.flip j ε) i t = F (negCoord j fun l => if ε l then 1 else -1) i t
  rw [hT, negCoord_corner]

end Flip

/-! ### Faces: resolving some of the double points -/

section Face

variable [BoundarylessManifold I M]

variable {K : MarkedSingularLink I M n k} {F : (Fin k → ℝ) → Fin n → ℝ → M} {m : ℕ}

/-- The member `F u₀` of an unfolding of a singular link `K`, as a singular link: its double
points are the double points of `K` whose coordinate of `u₀` vanishes, numbered by the injective
map `e`. -/
def IsUnfolding.face (hF : K.IsUnfolding F) {e : Fin m → Fin k} (he : Function.Injective e)
    {u₀ : Fin k → ℝ} (hu₀ : ∀ j, u₀ j = 0 ↔ j ∈ Set.range e) : MarkedSingularLink I M n m :=
  MarkedSingularLink.mk
    (isManifold := K.isManifold)
    (t2Space := K.t2Space)
    (toFun := F u₀)
    (branch := fun l => K.branch (e l))
    (contMDiff := hF.contMDiff u₀)
    (mfderiv_ne_zero := hF.mfderiv_ne_zero u₀)
    (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
    (eq_iff := fun p q => by
      rw [hF.eq_iff u₀ p q]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨j, b, hj, h⟩
        obtain ⟨l, rfl⟩ := (hu₀ j).1 hj
        exact ⟨l, b, h⟩
      · rintro ⟨l, b, h⟩
        exact ⟨e l, b, (hu₀ _).2 ⟨l, rfl⟩, h⟩)
    (branch_injective := fun l b l' b' h => by
      obtain ⟨h1, h2⟩ := K.branch_injective _ _ _ _ h
      exact ⟨he h1, h2⟩)
    (transversal := fun l => by
      have h := hF.linearIndependent u₀ (e l) ((hu₀ _).2 ⟨l, rfl⟩)
      have h2 := h.comp Fin.castSucc (Fin.castSucc_injective 2)
      convert h2 using 1
      funext i
      fin_cases i <;> rfl)

@[simp] theorem IsUnfolding.face_apply (hF : K.IsUnfolding F) {e : Fin m → Fin k}
    (he : Function.Injective e) {u₀ : Fin k → ℝ} (hu₀ : ∀ j, u₀ j = 0 ↔ j ∈ Set.range e)
    (i : Fin n) (t : ℝ) : hF.face he hu₀ i t = F u₀ i t := rfl

@[simp] theorem IsUnfolding.face_branch (hF : K.IsUnfolding F) {e : Fin m → Fin k}
    (he : Function.Injective e) {u₀ : Fin k → ℝ} (hu₀ : ∀ j, u₀ j = 0 ↔ j ∈ Set.range e)
    (l : Fin m) : (hF.face he hu₀).branch l = K.branch (e l) := rfl

/-- The members of an unfolding of `K` whose coordinates outside the range of `e` are those of
`u₀` form an unfolding of the singular link `F u₀`. -/
theorem IsUnfolding.isUnfolding_face (hF : K.IsUnfolding F) {e : Fin m → Fin k}
    (he : Function.Injective e) {u₀ : Fin k → ℝ} (hu₀ : ∀ j, u₀ j = 0 ↔ j ∈ Set.range e) :
    (hF.face he hu₀).IsUnfolding fun w => F (Function.extend e w u₀) := by
  have hext : ∀ (w : Fin m → ℝ) (j : Fin k), Function.extend e w u₀ j = 0 ↔
      ∃ l, e l = j ∧ w l = 0 := by
    intro w j
    by_cases hj : ∃ l, e l = j
    · obtain ⟨l, rfl⟩ := hj
      rw [he.extend_apply]
      exact ⟨fun h => ⟨l, rfl, h⟩, fun ⟨l', h1, h2⟩ => he h1 ▸ h2⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨fun h => absurd ((hu₀ j).1 h) hj, fun ⟨l, h1, _⟩ => absurd ⟨l, h1⟩ hj⟩
  refine ⟨fun i => ?_, fun i t => ?_, fun w i t => hF.mfderiv_ne_zero _ i t, fun w p q => ?_,
    fun w l hl => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun x : (Fin m → ℝ) × ℝ => (Function.extend e x.1 u₀, x.2) :=
      ((contDiff_extend he u₀).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact (hF.contMDiff_uncurry i).comp h1
  · have h0 : Function.extend e (0 : Fin m → ℝ) u₀ = u₀ := by
      funext j
      by_cases hj : ∃ l, e l = j
      · obtain ⟨l, rfl⟩ := hj
        rw [he.extend_apply, Pi.zero_apply, (hu₀ _).2 ⟨l, rfl⟩]
      · rw [Function.extend_apply' _ _ _ hj]
    show F (Function.extend e 0 u₀) i t = F u₀ i t
    rw [h0]
  · rw [hF.eq_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨j, b, hj, h⟩
      obtain ⟨l, rfl, hl⟩ := (hext w j).1 hj
      exact ⟨l, b, hl, h⟩
    · rintro ⟨l, b, hl, h⟩
      exact ⟨e l, b, (hext w _).2 ⟨l, rfl, hl⟩, h⟩
  · have h := hF.linearIndependent (Function.extend e w u₀) (e l) ((hext w _).2 ⟨l, rfl, hl⟩)
    simp only [← he.extend_update] at h
    exact h

/-- The point of `ℝ ^ k` at the centre of the face of the cube `[-1, 1] ^ k` through the corner
named by `η` in the directions of the range of `e` has a vanishing coordinate exactly in those
directions. -/
theorem faceCentre_eq_zero_iff (e : Fin m → Fin k) (η : Fin k → Bool) (j : Fin k) :
    (if j ∈ Set.range e then (0 : ℝ) else if η j then 1 else -1) = 0 ↔ j ∈ Set.range e := by
  by_cases hj : j ∈ Set.range e
  · simp [hj]
  · simp only [hj, if_false, iff_false]
    split_ifs <;> norm_num

/-- **Faces of a complete resolution.**  Let `T` be a complete resolution of a singular link `K`
with `k` double points, `e` an injective map from `Fin m` to `Fin k` and `η` a sequence of `k`
truth values.  The members of `T` whose names agree with `η` outside the range of `e` form a
complete resolution of a singular link with `m` double points, whose `l`-th double point has the
preimages of the `e l`-th double point of `K`: the singular link `K` with the double points
outside the range of `e` resolved as `η` prescribes. -/
theorem IsUnsignedResolution.exists_face {T : (Fin k → Bool) → Link I M n} (hT : K.IsUnsignedResolution T)
    {e : Fin m → Fin k} (he : Function.Injective e) (η : Fin k → Bool) :
    ∃ K' : MarkedSingularLink I M n m, (∀ l, K'.branch l = K.branch (e l)) ∧
      K'.IsUnsignedResolution fun ε => T (Function.extend e ε η) := by
  obtain ⟨F, hF, hT⟩ := hT
  refine ⟨hF.face he (faceCentre_eq_zero_iff e η), fun l => rfl, _,
    hF.isUnfolding_face he (faceCentre_eq_zero_iff e η), fun ε i t => ?_⟩
  rw [hT, extend_corner he]

end Face

end MarkedSingularLink

/-! ### Products of Vassiliev invariants -/

namespace Link.IsVassilievOfOrderLE

open Vassiliev

variable [BoundarylessManifold I M]

/-- The alternating sum of a Vassiliev invariant of order at most `d` over every face of
dimension `d + 1` of a complete resolution vanishes. -/
theorem faceSum_eq_zero {A : Type*} [AddCommGroup A] {d : ℕ} {v : Link I M n → A}
    (hv : IsVassilievOfOrderLE d v) {K : MarkedSingularLink I M n k}
    {T : (Fin k → Bool) → Link I M n} (hT : K.IsUnsignedResolution T) {t : Finset (Fin k)}
    (ht : t.card = d + 1) (ε : Fin k → Bool) : Cube.faceSum (fun ε => v (T ε)) t ε = 0 := by
  have he : Function.Injective (t.orderEmbOfFin ht) := (t.orderEmbOfFin ht).injective
  obtain ⟨K', -, hK'⟩ := hT.exists_face he ε
  have h := hv.2 (d + 1) K' _ (Nat.lt_succ_self d) hK'
  have h2 := Cube.faceSum_comp_extend he (fun ε => v (T ε)) ε Finset.univ
    (fun l => ε (t.orderEmbOfFin ht l))
  rw [Cube.faceSum_univ] at h2
  have h3 : Function.extend (t.orderEmbOfFin ht) (fun l => ε (t.orderEmbOfFin ht l)) ε = ε := by
    funext j
    by_cases hj : ∃ l, t.orderEmbOfFin ht l = j
    · obtain ⟨l, rfl⟩ := hj
      rw [he.extend_apply]
    · rw [Function.extend_apply' _ _ _ hj]
  rw [h3, Finset.image_orderEmbOfFin_univ] at h2
  rw [← h2]
  exact h

/-- **The product of Vassiliev invariants.**  The product of a Vassiliev invariant of order at
most `p` and one of order at most `q`, with values in a ring, is a Vassiliev invariant of order
at most `p + q`. -/
theorem mul {R : Type*} [Ring R] {p q : ℕ} {v w : Link I M n → R}
    (hv : IsVassilievOfOrderLE p v) (hw : IsVassilievOfOrderLE q w) :
    IsVassilievOfOrderLE (p + q) (v * w) := by
  refine ⟨fun L L' h => by rw [Pi.mul_apply, Pi.mul_apply, hv.1 L L' h, hw.1 L L' h],
    fun k K T hk hT => ?_⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (show p + q + 1 ≤ (Finset.univ : Finset (Fin k)).card by rw [Finset.card_fin]; omega)
  have h1 : ∀ ε, Cube.faceSum ((fun ε => v (T ε)) * fun ε => w (T ε)) s ε = 0 :=
    Cube.faceSum_mul_eq_zero p q s _ _ hs (fun t _ ht ε => hv.faceSum_eq_zero hT ht ε)
      fun t _ ht ε => hw.faceSum_eq_zero hT ht ε
  have h2 := Cube.faceSum_eq_zero_of_subset (Finset.subset_univ s) h1 fun _ => true
  rw [Cube.faceSum_univ] at h2
  exact h2

end Link.IsVassilievOfOrderLE

end Knot
