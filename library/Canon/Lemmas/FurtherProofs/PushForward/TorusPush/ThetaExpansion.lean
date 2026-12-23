/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.BottProduct
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ThetaLine

/-!
# The line of the unit matrix

The line of type `1` on a product of tori is the product of the lines of degree one, each of which
is one plus a Bott class.  An additive function that vanishes on the classes constant along a circle
sees only the product of the Bott classes.

## Main results

* `KTheory.SpaceK.pull_thetaClass_one`: the line of type `1` as a product.
* `KTheory.SpaceK.map_prod_one_add`: the value of the function.
-/

noncomputable section

open Topology

/-- The circle is not trivial. -/
theorem Circle.exists_ne_one : ∃ s : Circle, s ≠ 1 :=
  ⟨Circle.exp Real.pi, fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h'⟩

namespace KTheory.SpaceK

variable {K κ : Type} [Group K] [TopologicalSpace K] [Fintype κ] [DecidableEq κ]

variable (K) in
omit [Fintype κ] in
/-- One coordinate in the first factor is made trivial. -/
def forgetCircle (i : κ) : C(TorusPair K κ, TorusPair K κ) :=
  ⟨fun p => WithTrivialAction.mk (Function.update p.out.1 i 1, p.out.2),
    show Continuous fun p : (κ → Circle) × (κ → Circle) =>
      ((Function.update p.1 i 1, p.2) : (κ → Circle) × (κ → Circle)) by fun_prop⟩

omit [DecidableEq κ] in
/-- The line of type `1` is the product of the lines of degree one. -/
theorem pull_thetaClass_one {n : ℕ} (ε : Fin n ≃ κ) (ℓ : SpaceK K (Circle × Circle)) :
    pull (torusCoordinates K ε) (thetaClass ℓ 1) = ∏ i, pull (torusPlaneMap K i) ℓ := by
  rw [thetaClass_eq_prod, ← ε.prod_comp]
  refine (map_prod (pullHom (torusCoordinates K ε)) _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
  refine pullHom_pull _ _ _ (fun x => Prod.ext rfl ?_) ℓ
  change ∏ j, x.out.2 (ε j) ^ (1 : Matrix (Fin n) (Fin n) ℤ) i j = x.out.2 (ε i)
  rw [Finset.prod_eq_single i] <;> simp +contextual [eq_comm]

variable {A : Type*} [AddCommGroup A] (N : SpaceK K (TorusPair K κ) →+ A)
  (hN : ∀ (σ : Circle →* (κ → Circle)), Continuous σ → (∃ s, σ s ≠ 1) → ∀ {Y : Type}
    [TopologicalSpace Y] [CompactSpace Y] (f : C(TorusPair K κ, Y)),
      (∀ s x, f (WithTrivialAction.mk (σ s * x.out.1, x.out.2)) = f x) → ∀ u, N (pull f u) = 0)

include hN in
/-- **The value at a product of classes `1 + b`** of an additive function that vanishes on the
classes which are constant along a circle. -/
theorem map_prod_one_add (b : SpaceK K (Circle × Circle)) :
    N (∏ i, pull (torusPlaneMap K i) (1 + b)) = N (∏ i, pull (torusPlaneMap K i) b) := by
  have h₁ : ∀ i : κ, pull (torusPlaneMap K i) (1 + b) = 1 + pull (torusPlaneMap K i) b :=
    fun i => by rw [map_add, pull_one]
  simp only [h₁]
  rw [Finset.prod_one_add, map_sum, Finset.sum_eq_single Finset.univ]
  · intro s _ hs
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra h
      push Not at h
      exact hs (Finset.eq_univ_iff_forall.2 h)
    have h : pull (forgetCircle K i) (∏ j ∈ s, pull (torusPlaneMap K j) b) =
        ∏ j ∈ s, pull (torusPlaneMap K j) b := by
      refine (map_prod (pullHom (forgetCircle K i)) _ _).trans
        (Finset.prod_congr rfl fun j hj => ?_)
      refine pullHom_pull _ _ _ (fun x => Prod.ext ?_ rfl) b
      exact Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
    rw [← h]
    refine hN (MonoidHom.mulSingle (fun _ => Circle) i)
      (continuous_mulSingle (A := fun _ : κ => Circle) i) ?_ _ (fun s x => ?_) _
    · obtain ⟨s, hs⟩ := Circle.exists_ne_one
      exact ⟨s, fun h => hs (by simpa using congrFun h i)⟩
    · refine congrArg WithTrivialAction.mk (Prod.ext (funext fun j => ?_) rfl)
      change Function.update (Pi.mulSingle i s * x.out.1) i 1 j = Function.update x.out.1 i 1 j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
  · simp

include hN in
/-- **The value at the line of type `M`.** -/
theorem map_pull_thetaClass {ℓ : SpaceK K (Circle × Circle)} (hℓ : IsTorusLine ℓ) {n : ℕ}
    (ε : Fin n ≃ κ) (M : Matrix κ κ ℤ) {b : SpaceK K (Circle × Circle)} (hb : ℓ = 1 + b) :
    N (pull (torusCoordinates K ε) (thetaClass ℓ (M.submatrix ε ε))) =
      M.det • N (∏ i, pull (torusPlaneMap K i) b) := by
  have h := map_thetaClass_eq_det hℓ (N.comp (pull (torusCoordinates K ε)))
    (fun i w hw => ?_) (fun i j w hij hw => ?_) (M.submatrix ε ε)
  · refine h.trans ?_
    rw [Matrix.det_submatrix_equiv_self, AddMonoidHom.comp_apply, pull_thetaClass_one, hb,
      map_prod_one_add N hN]
  · have h : pull (torusCoordinates K ε) w =
        pull ((⟨fun p => (Function.update p.1 i 1, p.2), by fun_prop⟩ : C(Torus n, Torus n)).comp
          (torusCoordinates K ε)) w := by
      conv_lhs => rw [← hw]
      exact pullHom_pull _ _ _ (fun _ => rfl) w
    rw [AddMonoidHom.comp_apply, h]
    refine hN (MonoidHom.mulSingle (fun _ => Circle) (ε i))
      (continuous_mulSingle (A := fun _ : κ => Circle) _) ?_ _ (fun s x => ?_) _
    · obtain ⟨s, hs⟩ := Circle.exists_ne_one
      exact ⟨s, fun h => hs (by simpa using congrFun h (ε i))⟩
    · refine Prod.ext (funext fun k => ?_) rfl
      change Function.update (fun k => (Pi.mulSingle (ε i) s * x.out.1 : κ → Circle) (ε k)) i 1 k =
        Function.update (fun k => x.out.1 (ε k)) i 1 k
      by_cases hk : k = i
      · subst hk
        simp
      · simp [hk]
  · have h : pull (torusCoordinates K ε) w =
        pull ((⟨fun p => (Function.update (Function.update p.1 i (p.1 i * p.1 j)) j 1, p.2),
          by fun_prop⟩ : C(Torus n, Torus n)).comp (torusCoordinates K ε)) w := by
      conv_lhs => rw [← hw]
      exact pullHom_pull _ _ _ (fun _ => rfl) w
    have hij' : ε i ≠ ε j := fun h => hij (ε.injective h)
    rw [AddMonoidHom.comp_apply, h]
    refine hN (MonoidHom.mulSingle (fun _ => Circle) (ε i) /
      MonoidHom.mulSingle (fun _ => Circle) (ε j))
      ((continuous_mulSingle (A := fun _ : κ => Circle) _).div'
        (continuous_mulSingle (A := fun _ : κ => Circle) _)) ?_ _ (fun s x => ?_) _
    · obtain ⟨s, hs⟩ := Circle.exists_ne_one
      exact ⟨s, fun h => hs (by simpa [hij'] using congrFun h (ε i))⟩
    · refine Prod.ext (funext fun k => ?_) rfl
      let z : κ → Circle := Pi.mulSingle (ε i) s / Pi.mulSingle (ε j) s * x.out.1
      change Function.update (Function.update (fun k => z (ε k)) i (z (ε i) * z (ε j))) j 1 k =
        Function.update (Function.update (fun k => x.out.1 (ε k)) i
          (x.out.1 (ε i) * x.out.1 (ε j))) j 1 k
      by_cases hk : k = j
      · subst hk
        simp
      · by_cases hk' : k = i
        · subst hk'
          simp [z, hk, hij', hij'.symm, mul_assoc, mul_left_comm s]
        · simp [z, hk, hk']

end KTheory.SpaceK

end
