/-
Changes of the polar angle which depend on the radius.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Families of angle changes

An angle family is a smooth family, over the logarithm `s` of the radius, of increasing
diffeomorphisms `θ ↦ P (s, θ)` of the line that commute with the turn by `2π`.  It is the
identity for large `s`.  Such families form a group; they are the maps along which the plane is
bent at a point to open or to smooth corners.

* `HandleCalculus.AngleFamily`: the families.
* `HandleCalculus.AngleFamily.symm`, `HandleCalculus.AngleFamily.trans`: inverse and composite.
* `HandleCalculus.AngleFamily.ofProfile`: the family that turns from a profile, for small
  radius, to the identity, for large radius.
-/

open Set Function
open scoped ContDiff Real Topology

noncomputable section

namespace HandleCalculus

/-- A smooth function increasing with nonzero speed in its second variable has a smooth inverse
in that variable. -/
theorem contDiff_fibrewiseInverse {g h : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ x y, 0 < deriv (fun t => g (x, t)) y) (hgh : ∀ x y, g (x, h (x, y)) = y)
    (hhg : ∀ x y, h (x, g (x, y)) = y) : ContDiff ℝ ∞ h := by
  set L : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, g p) with hLdef
  have hL : ContDiff ℝ ∞ L := contDiff_fst.prodMk hg
  set M : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, h p) with hMdef
  have hLM : ∀ p, L (M p) = p := fun p => Prod.ext rfl (hgh p.1 p.2)
  have hML : ∀ p, M (L p) = p := fun p => Prod.ext rfl (hhg p.1 p.2)
  suffices hM : ContDiff ℝ ∞ M from hM.snd
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  set p := M q with hp
  set F := fderiv ℝ L p with hF
  have hF' : HasFDerivAt L F p := (hL.differentiable (by simp) p).hasFDerivAt
  have h2 : HasDerivAt (fun t => g (p.1, t)) (deriv (fun t => g (p.1, t)) p.2) p.2 :=
    ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2).hasDerivAt
  have hcol : F (0, 1) = (0, deriv (fun t => g (p.1, t)) p.2) := by
    have h1 := hF'.comp_hasDerivAt_of_eq p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)) rfl
    exact h1.unique (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) h2)
  have hfst : ∀ v, (F v).1 = v.1 := fun v => by
    have h1 : HasFDerivAt (fun x => (L x).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp F) p :=
      hF'.fst
    exact congrFun (congrArg DFunLike.coe (h1.unique hasFDerivAt_fst)) v
  have hinj : Injective F := by
    refine (injective_iff_map_eq_zero F).2 fun v hv => ?_
    have hv1 : v.1 = 0 := by rw [← hfst v, hv]; rfl
    have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [hv1]
    rw [hv', map_smul, hcol] at hv
    have h0 : v.2 * deriv (fun t => g (p.1, t)) p.2 = 0 := by simpa using congrArg Prod.snd hv
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Prod.ext hv1 h0
    · exact absurd h0 (hpos _ _).ne'
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo F.toLinearMap hinj).toContinuousLinearEquiv
  have he : HasFDerivAt L (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := hF'
  have hloc := hL.contDiffAt.to_localInverse he (by simp)
  rw [hLM] at hloc
  refine hloc.congr_of_eventuallyEq ?_
  have hev := hL.contDiffAt.image_mem_toOpenPartialHomeomorph_target he
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [hLM] at hev
  set ε := hL.contDiffAt.toOpenPartialHomeomorph L he (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  filter_upwards [ε.open_target.mem_nhds hev] with x hx
  have hx' : L (ε.symm x) = x := ε.right_inv hx
  exact (congrArg M hx'.symm).trans (hML _)

/-- A smooth family, over the logarithm of the radius, of increasing diffeomorphisms of the
angle that commute with the full turn, the identity for large radius. -/
structure AngleFamily where
  /-- The new angle. -/
  toFun : ℝ × ℝ → ℝ
  /-- The family is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- The angle increases with nonzero speed. -/
  deriv_pos : ∀ s θ, 0 < deriv (fun t => toFun (s, t)) θ
  /-- The family commutes with the full turn. -/
  periodic : ∀ s θ, toFun (s, θ + 2 * π) = toFun (s, θ) + 2 * π
  /-- The family is the identity for large radius. -/
  eventually_id : ∃ b, ∀ s, b ≤ s → ∀ θ, toFun (s, θ) = θ

namespace AngleFamily

variable (P : AngleFamily)

instance : CoeFun AngleFamily fun _ => ℝ × ℝ → ℝ := ⟨AngleFamily.toFun⟩

theorem hasDerivAt (s θ : ℝ) :
    HasDerivAt (fun t => P (s, t)) (deriv (fun t => P (s, t)) θ) θ :=
  ((P.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ).hasDerivAt

theorem strictMono (s : ℝ) : StrictMono fun θ => P (s, θ) :=
  strictMono_of_deriv_pos (P.deriv_pos s)

/-- Turns go to turns, by any whole number of them. -/
theorem add_int_mul (s θ : ℝ) (n : ℤ) : P (s, θ + n * (2 * π)) = P (s, θ) + n * (2 * π) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [add_one_mul, ← add_assoc, P.periodic, ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := P.periodic s (θ + (-(k : ℝ) - 1) * (2 * π))
    rw [show θ + (-(k : ℝ) - 1) * (2 * π) + 2 * π = θ + -(k : ℝ) * (2 * π) by ring, ih] at h
    linarith

theorem bijective (s : ℝ) : Bijective fun θ => P (s, θ) := by
  refine ⟨(P.strictMono s).injective, fun y => ?_⟩
  obtain ⟨n, hn⟩ := exists_int_gt ((y - P (s, 0)) / (2 * π))
  obtain ⟨m, hm⟩ := exists_int_lt ((y - P (s, 0)) / (2 * π))
  rw [div_lt_iff₀ Real.two_pi_pos] at hn
  rw [lt_div_iff₀ Real.two_pi_pos] at hm
  have hn' := P.add_int_mul s 0 n
  have hm' := P.add_int_mul s 0 m
  simp only [zero_add] at hn' hm'
  refine intermediate_value_univ ((m : ℝ) * (2 * π)) ((n : ℝ) * (2 * π))
    ((P.contDiff.continuous.comp (by fun_prop))) ⟨?_, ?_⟩
  · show P (s, (m : ℝ) * (2 * π)) ≤ y
    rw [hm']; linarith
  · show y ≤ P (s, (n : ℝ) * (2 * π))
    rw [hn']; linarith

/-- The inverse angle. -/
def inv (p : ℝ × ℝ) : ℝ := (Equiv.ofBijective _ (P.bijective p.1)).symm p.2

theorem apply_inv (s y : ℝ) : P (s, P.inv (s, y)) = y :=
  (Equiv.ofBijective _ (P.bijective s)).apply_symm_apply y

theorem inv_apply (s θ : ℝ) : P.inv (s, P (s, θ)) = θ :=
  (Equiv.ofBijective _ (P.bijective s)).symm_apply_apply θ

/-- The inverse angle is smooth in radius and angle, by the inverse function theorem. -/
theorem contDiff_inv : ContDiff ℝ ∞ P.inv :=
  contDiff_fibrewiseInverse P.contDiff (fun x y => P.deriv_pos x y) P.apply_inv P.inv_apply

/-- The inverse family. -/
def symm : AngleFamily where
  toFun := P.inv
  contDiff := P.contDiff_inv
  deriv_pos s y := by
    have hd : HasDerivAt (fun t => P.inv (s, t)) (deriv (fun t => P.inv (s, t)) y) y :=
      ((P.contDiff_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) y).hasDerivAt
    have h := HasDerivAt.comp (h₂ := fun t => P (s, t)) (h := fun t => P.inv (s, t)) y
      (P.hasDerivAt s (P.inv (s, y))) hd
    have h1 : ((fun t => P (s, t)) ∘ fun t => P.inv (s, t)) = id := funext (P.apply_inv s)
    rw [h1] at h
    have := h.unique (hasDerivAt_id y)
    have hp := P.deriv_pos s (P.inv (s, y))
    nlinarith
  periodic s y := (P.bijective s).1 (by
    show P (s, P.inv (s, y + 2 * π)) = P (s, P.inv (s, y) + 2 * π)
    rw [P.apply_inv, P.periodic, P.apply_inv])
  eventually_id := by
    obtain ⟨b, hb⟩ := P.eventually_id
    exact ⟨b, fun s hs θ => (P.bijective s).1 (by
      show P (s, P.inv (s, θ)) = P (s, θ)
      rw [P.apply_inv, hb s hs])⟩

@[simp] theorem symm_apply_apply (s θ : ℝ) : P.symm (s, P (s, θ)) = θ := P.inv_apply s θ

@[simp] theorem apply_symm_apply (s y : ℝ) : P (s, P.symm (s, y)) = y := P.apply_inv s y

/-- The composite of two families, the first first. -/
def trans (Q : AngleFamily) : AngleFamily where
  toFun p := Q (p.1, P p)
  contDiff := Q.contDiff.comp (contDiff_fst.prodMk P.contDiff)
  deriv_pos s θ := by
    have h := (Q.hasDerivAt s (P (s, θ))).comp θ (P.hasDerivAt s θ)
    rw [show (fun t => Q (s, P (s, t))) = (fun t => Q (s, t)) ∘ fun t => P (s, t) from rfl,
      h.deriv]
    exact mul_pos (Q.deriv_pos _ _) (P.deriv_pos _ _)
  periodic s θ := by simp only [P.periodic, Q.periodic]
  eventually_id := by
    obtain ⟨a, ha⟩ := P.eventually_id
    obtain ⟨b, hb⟩ := Q.eventually_id
    exact ⟨max a b, fun s hs θ => by
      simp only [ha s (le_of_max_le_left hs), hb s (le_of_max_le_right hs)]⟩

@[simp] theorem trans_apply (Q : AngleFamily) (p : ℝ × ℝ) : P.trans Q p = Q (p.1, P p) := rfl

/-- A profile: one increasing diffeomorphism of the angle commuting with the full turn. -/
structure IsProfile (ψ : ℝ → ℝ) : Prop where
  /-- The profile is smooth. -/
  contDiff : ContDiff ℝ ∞ ψ
  /-- The angle increases with nonzero speed. -/
  deriv_pos : ∀ θ, 0 < deriv ψ θ
  /-- The profile commutes with the full turn. -/
  periodic : ∀ θ, ψ (θ + 2 * π) = ψ θ + 2 * π

/-- The family which follows the profile `ψ` for `s ≤ a` and is the identity for `a + 1 ≤ s`. -/
def ofProfile {ψ : ℝ → ℝ} (hψ : IsProfile ψ) (a : ℝ) : AngleFamily where
  toFun p := p.2 + (1 - Real.smoothTransition (p.1 - a)) * (ψ p.2 - p.2)
  contDiff := contDiff_snd.add ((contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const))).mul
      ((hψ.contDiff.comp contDiff_snd).sub contDiff_snd))
  deriv_pos s θ := by
    set t := 1 - Real.smoothTransition (s - a) with ht
    have hd : HasDerivAt (fun x => x + t * (ψ x - x)) (1 + t * (deriv ψ θ - 1)) θ :=
      (hasDerivAt_id θ).add
        (((hψ.contDiff.differentiable (by simp) θ).hasDerivAt.sub (hasDerivAt_id θ)).const_mul t)
    rw [show (fun x => (s, x).2 + (1 - Real.smoothTransition ((s, x).1 - a)) *
      (ψ (s, x).2 - (s, x).2)) = fun x => x + t * (ψ x - x) from rfl, hd.deriv]
    have h0 := Real.smoothTransition.nonneg (s - a)
    have h1 := Real.smoothTransition.le_one (s - a)
    nlinarith [hψ.deriv_pos θ, mul_nonneg (sub_nonneg.2 h1) (hψ.deriv_pos θ).le]
  periodic s θ := by simp only [hψ.periodic]; ring
  eventually_id := ⟨a + 1, fun s hs θ => by
    simp [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s - a by linarith)]⟩

theorem ofProfile_of_le {ψ : ℝ → ℝ} (hψ : IsProfile ψ) {a s : ℝ} (hs : s ≤ a) (θ : ℝ) :
    ofProfile hψ a (s, θ) = ψ θ := by
  simp [ofProfile, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]

theorem ofProfile_of_ge {ψ : ℝ → ℝ} (hψ : IsProfile ψ) {a s : ℝ} (hs : a + 1 ≤ s) (θ : ℝ) :
    ofProfile hψ a (s, θ) = θ := by
  simp [ofProfile, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s - a by linarith)]

end AngleFamily

end HandleCalculus

end
