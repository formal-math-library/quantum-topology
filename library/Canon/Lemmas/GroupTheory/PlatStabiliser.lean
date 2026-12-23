/-
Subgroups of quotients of the four-strand braid group that contain the moves of two cups.
-/
import Canon.Lemmas.GroupTheory.ModularGroupPresentation
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# The stabiliser of two cups under the four-strand braid group

Let `s, t, u` satisfy the relations of the generators of the braid group on four strands. A
subgroup that contains the braids `s`, `u`, `t s u t` and `t u u t`, which move the two cups
`(01)(23)` to themselves, contains a normal subgroup with `s u⁻¹` and the central element
`(s t) ^ 3`. So it contains every word in `s, t` whose matrix, `s` and `t` being sent to the two
transvections, fixes the vector `(1, 0)` up to sign.

## Main results

* `PlatStabiliser.exists_normal_le`
* `PlatStabiliser.lift_mem_of_apply_eq_zero`
-/

open MatrixGroups Matrix.SpecialLinearGroup

namespace PlatStabiliser

variable {G : Type*} [Group G]

/-- Conjugating the generators of a subgroup into it both ways conjugates the subgroup into
itself. -/
theorem conj_mem_closure {S : Set G} {g : G} (h : ∀ x ∈ S, g * x * g⁻¹ ∈ Subgroup.closure S)
    {n : G} (hn : n ∈ Subgroup.closure S) : g * n * g⁻¹ ∈ Subgroup.closure S := by
  induction hn using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul a b _ _ ha hb =>
    have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    exact this ▸ mul_mem ha hb
  | inv a _ ha =>
    have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    exact this ▸ inv_mem ha

variable {s t u : G} (hst : s * t * s = t * s * t) (htu : t * u * t = u * t * u)
  (hsu : s * u = u * s) (hgen : Subgroup.closure {s, t, u} = ⊤)
  {H : Subgroup G} (hs : s ∈ H) (hu : u ∈ H) (ha : t * s * u * t ∈ H) (hb : t * u * u * t ∈ H)

include hst htu hsu hgen hs hu ha hb

/-- A normal subgroup inside the stabiliser contains `s u⁻¹` and `(s t) ^ 3`. -/
theorem exists_normal_le :
    ∃ L : Subgroup G, L.Normal ∧ L ≤ H ∧ s * u⁻¹ ∈ L ∧ (s * t) ^ 3 ∈ L := by
  set x := s * u⁻¹ with hx
  set y := t * x * t⁻¹ with hy
  set c := (s * t) ^ 3 with hc
  set S : Set G := {x, y, c} with hS
  have xm : x ∈ Subgroup.closure S := Subgroup.subset_closure (Or.inl rfl)
  have ym : y ∈ Subgroup.closure S := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have cm : c ∈ Subgroup.closure S := Subgroup.subset_closure (Or.inr (Or.inr rfl))
  -- the conjugates of `x` and `y`
  have sx : s * x = x * s := by
    rw [hx, ← mul_assoc, mul_assoc s u⁻¹ s]
    rw [show u⁻¹ * s = s * u⁻¹ from ((Commute.inv_right (show Commute s u from hsu)).eq).symm,
      mul_assoc]
  have ux : u * x = x * u := by
    rw [hx, ← mul_assoc, ← hsu, mul_inv_cancel_right, inv_mul_cancel_right]
  have sy : s * y * s⁻¹ = y * x⁻¹ := by
    have h₁ : s * t * s = t * s * t := hst
    have h₂ : t * u * t = u * t * u := htu
    have e₁ : s * y * s⁻¹ = (s * t * s) * u⁻¹ * t⁻¹ * s⁻¹ := by simp only [hy, hx]; group
    have e₂ : t * u⁻¹ * t⁻¹ = u⁻¹ * t⁻¹ * u := by
      refine (mul_left_cancel (a := u) (mul_right_cancel (b := t * u) ?_)).symm
      calc u * (u⁻¹ * t⁻¹ * u) * (t * u) = t⁻¹ * (u * t * u) := by group
        _ = u * t := by rw [← htu]; group
        _ = u * (t * u⁻¹ * t⁻¹) * (t * u) := by group
    rw [e₁, h₁]
    calc t * s * t * u⁻¹ * t⁻¹ * s⁻¹ = t * s * (t * u⁻¹ * t⁻¹) * s⁻¹ := by group
      _ = t * s * (u⁻¹ * t⁻¹ * u) * s⁻¹ := by rw [e₂]
      _ = y * x⁻¹ := by simp only [hy, hx]; group
  have uy : u * y * u⁻¹ = x⁻¹ * y := by
    have e₁ : t * s * t⁻¹ = s⁻¹ * t * s := by
      refine mul_left_cancel (a := s) (mul_right_cancel (b := t) ?_)
      calc s * (t * s * t⁻¹) * t = s * t * s := by group
        _ = t * s * t := hst
        _ = s * (s⁻¹ * t * s) * t := by group
    have e₂ : u * t * u = t * u * t := htu.symm
    have e₃ : t * u⁻¹ * t⁻¹ * u⁻¹ = u⁻¹ * t⁻¹ := by
      calc t * u⁻¹ * t⁻¹ * u⁻¹ = t * (u * t * u)⁻¹ := by group
        _ = u⁻¹ * t⁻¹ := by rw [e₂]; group
    have hus : u * s⁻¹ = s⁻¹ * u := (Commute.inv_right (show Commute u s from hsu.symm)).eq
    calc u * y * u⁻¹ = u * (t * s * t⁻¹) * (t * u⁻¹ * t⁻¹ * u⁻¹) := by
          simp only [hy, hx]; group
      _ = u * (s⁻¹ * t * s) * (u⁻¹ * t⁻¹) := by rw [e₁, e₃]
      _ = x⁻¹ * y := by
          simp only [hy, hx, mul_assoc, mul_inv_rev, inv_inv]
  have ty : t * y * t⁻¹ = y * x⁻¹ * y := by
    -- apply the relation between `s` and `t` to `x`
    have h : s * t * s * x * (s * t * s)⁻¹ = t * s * t * x * (t * s * t)⁻¹ := by rw [hst]
    have l : s * t * s * x * (s * t * s)⁻¹ = y * x⁻¹ := by
      rw [show s * t * s * x * (s * t * s)⁻¹ = s * (t * (s * x) * (s⁻¹ * t⁻¹)) * s⁻¹ by
        group, sx, ← sy, hy]
      group
    have r : t * s * t * x * (t * s * t)⁻¹ = (t * y * t⁻¹) * y⁻¹ := by
      rw [show t * s * t * x * (t * s * t)⁻¹ = t * (s * y * s⁻¹) * t⁻¹ by simp only [hy]; group,
        sy, hy]
      group
    rw [l, r] at h
    calc t * y * t⁻¹ = t * y * t⁻¹ * y⁻¹ * y := by group
      _ = y * x⁻¹ * y := by rw [← h]
  have ty' : t⁻¹ * y * t = x := by simp only [hy]; group
  have tx' : t⁻¹ * x * t = x * y⁻¹ * x := by
    have e : t⁻¹ * (t * y * t⁻¹) * t = y := by group
    have k : y = x * (t⁻¹ * x * t)⁻¹ * x := by
      conv_lhs => rw [← e, ty]
      rw [show t⁻¹ * (y * x⁻¹ * y) * t =
        (t⁻¹ * y * t) * (t⁻¹ * x * t)⁻¹ * (t⁻¹ * y * t) by group, ty']
    rw [show x * y⁻¹ * x = x * (x * (t⁻¹ * x * t)⁻¹ * x)⁻¹ * x by rw [← k]]
    group
  -- `c` commutes with `s` and `t`
  have sc : Commute s c := by
    show s * c = c * s
    have d : c = (s * t * s) * (s * t * s) := by
      rw [hc, pow_succ, pow_two]
      calc s * t * (s * t) * (s * t) = (s * t * s) * (t * s * t) := by group
        _ = _ := by rw [← hst]
    have e : s * (s * t * s) = (s * t * s) * t := by
      conv_lhs => rw [hst]
      group
    have e' : t * (s * t * s) = (s * t * s) * s := by
      calc t * (s * t * s) = (t * s * t) * s := by group
        _ = _ := by rw [← hst]
    rw [d, ← mul_assoc, e, mul_assoc, e', ← mul_assoc]
  have tc : Commute t c := by
    have h : Commute (s * t) c := (Commute.refl (s * t)).pow_right 3
    simpa using (sc.inv_left).mul_left h
  have cstep : ∀ g : G, Commute g c → g * c * g⁻¹ ∈ Subgroup.closure S := fun g h => by
    rw [h.eq, mul_inv_cancel_right]; exact cm
  have conjs : ∀ z ∈ ({s, t, u} : Set G), ∀ n ∈ Subgroup.closure S,
      z * n * z⁻¹ ∈ Subgroup.closure S ∧ z⁻¹ * n * z ∈ Subgroup.closure S := by
    have hus : u = x⁻¹ * s := by simp only [hx, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    intro z hz n hn
    refine ⟨conj_mem_closure ?_ hn, (fun h : z⁻¹ * n * z⁻¹⁻¹ ∈ _ => by rwa [inv_inv] at h) (conj_mem_closure ?_ hn)⟩ <;>
      rintro w (rfl | rfl | rfl) <;> rcases hz with rfl | rfl | rfl
    -- forwards
    · rw [sx, mul_inv_cancel_right]; exact xm
    · exact ym
    · rw [ux, mul_inv_cancel_right]; exact xm
    · rw [sy]; exact mul_mem ym (inv_mem xm)
    · rw [ty]; exact mul_mem (mul_mem ym (inv_mem xm)) ym
    · rw [uy]; exact mul_mem (inv_mem xm) ym
    · exact cstep _ sc
    · exact cstep _ tc
    · rw [hus, show x⁻¹ * s * c * (x⁻¹ * s)⁻¹ = x⁻¹ * (s * c * s⁻¹) * x by group]
      exact mul_mem (mul_mem (inv_mem xm) (cstep _ sc)) xm
    -- backwards
    · rw [inv_inv, show z⁻¹ * x * z = z⁻¹ * (x * z) by group, ← sx, inv_mul_cancel_left]
      exact xm
    · rw [inv_inv, tx']; exact mul_mem (mul_mem xm (inv_mem ym)) xm
    · rw [inv_inv, show z⁻¹ * x * z = z⁻¹ * (x * z) by group, ← ux, inv_mul_cancel_left]
      exact xm
    · have : z⁻¹ * y * z = y * x := by
        calc z⁻¹ * y * z = z⁻¹ * (y * x⁻¹) * z * (z⁻¹ * x * z) := by group
          _ = z⁻¹ * (z * y * z⁻¹) * z * (z⁻¹ * (x * z)) := by rw [sy, mul_assoc z⁻¹ x z]
          _ = y * x := by rw [← sx]; group
      rw [inv_inv, this]; exact mul_mem ym xm
    · rw [inv_inv, ty']; exact xm
    · have : z⁻¹ * y * z = x * y := by
        calc z⁻¹ * y * z = (z⁻¹ * (x * z)) * (z⁻¹ * (x⁻¹ * y) * z) := by group
          _ = (z⁻¹ * (z * x)) * (z⁻¹ * (z * y * z⁻¹) * z) := by rw [uy, ux]
          _ = x * y := by group
      rw [inv_inv, this]; exact mul_mem xm ym
    · exact cstep _ sc.inv_left
    · exact cstep _ tc.inv_left
    · rw [hus, show (x⁻¹ * s)⁻¹ * c * (x⁻¹ * s)⁻¹⁻¹ = s⁻¹ * (x * c * x⁻¹) * s by group]
      have hin : x * c * x⁻¹ ∈ Subgroup.closure S := mul_mem (mul_mem xm cm) (inv_mem xm)
      rw [show s⁻¹ * (x * c * x⁻¹) * s =
        (s⁻¹ * (x * s)) * (s⁻¹ * c * s⁻¹⁻¹) * (s⁻¹ * (x * s))⁻¹ by group, ← sx,
        inv_mul_cancel_left]
      exact mul_mem (mul_mem xm (cstep _ sc.inv_left)) (inv_mem xm)
  refine ⟨Subgroup.closure S, ⟨fun n hn g => ?_⟩, ?_, xm, cm⟩
  · have hg : g ∈ Subgroup.closure {s, t, u} := hgen ▸ Subgroup.mem_top g
    suffices ∀ m ∈ Subgroup.closure S,
        g * m * g⁻¹ ∈ Subgroup.closure S ∧ g⁻¹ * m * g ∈ Subgroup.closure S from (this n hn).1
    induction hg using Subgroup.closure_induction with
    | mem z hz => exact conjs z hz
    | one => exact fun m hm => by simpa using hm
    | mul a b _ _ iha ihb =>
      refine fun m hm => ⟨?_, ?_⟩
      · rw [show a * b * m * (a * b)⁻¹ = a * (b * m * b⁻¹) * a⁻¹ by group]
        exact (iha _ (ihb m hm).1).1
      · rw [show (a * b)⁻¹ * m * (a * b) = b⁻¹ * (a⁻¹ * m * a) * b by group]
        exact (ihb _ (iha m hm).2).2
    | inv a _ iha => exact fun m hm => by simpa using (iha m hm).symm
  · have xH : x ∈ H := mul_mem hs (inv_mem hu)
    have yH : y ∈ H := by
      have hus : u⁻¹ * s = s * u⁻¹ := ((Commute.inv_right (show Commute s u from hsu)).eq).symm
      have : y = (t * s * u * t) * (t * u * u * t)⁻¹ := by
        rw [hy, hx, ← hus]
        calc t * (u⁻¹ * s) * t⁻¹ = t * (u⁻¹ * (s * u)) * (u⁻¹ * t⁻¹) := by group
          _ = t * (u⁻¹ * (u * s)) * (u⁻¹ * t⁻¹) := by rw [hsu]
          _ = t * (s * u) * (u⁻¹ * u⁻¹ * t⁻¹) := by group
          _ = _ := by group
      exact this ▸ mul_mem ha (inv_mem hb)
    rw [Subgroup.closure_le]
    rintro w (rfl | rfl | rfl)
    · exact xH
    · exact yH
    · have hsu' : s = x * u := by rw [hx, inv_mul_cancel_right]
      have e : c = s * ((t * s * u * t) * (t⁻¹ * x * t)) * s := by
        have d : c = (s * t * s) * (s * t * s) := by
          rw [hc, pow_succ, pow_two]
          calc s * t * (s * t) * (s * t) = (s * t * s) * (t * s * t) := by group
            _ = _ := by rw [← hst]
        rw [d]
        calc s * t * s * (s * t * s) = s * (t * s * (s * t)) * s := by group
          _ = s * (t * s * (u * x * t)) * s := by rw [ux, ← hsu']
          _ = _ := by group
      rw [SetLike.mem_coe, e, tx']
      exact mul_mem (mul_mem hs (mul_mem ha (mul_mem (mul_mem xH (inv_mem yH)) xH))) hs

variable {φ : FreeGroup (Fin 2) →* SL(2, ℤ)}
  (h₀ : ((φ (FreeGroup.of 0) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1])
  (h₁ : ((φ (FreeGroup.of 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1])

include h₀ h₁ in
/-- A word in `s` and `t` whose matrix fixes the line of `(1, 0)` lies in the stabiliser. -/
theorem lift_mem_of_apply_eq_zero {w : FreeGroup (Fin 2)} (hw : (φ w) 1 0 = 0) :
    FreeGroup.lift ![s, t] w ∈ H := by
  obtain ⟨L, hL, hLH, -, hc⟩ := exists_normal_le hst htu hsu hgen hs hu ha hb
  set μ := FreeGroup.lift ![s, t] with hμ
  have hker : φ.ker ≤ L.comap μ := by
    rw [ker_eq_normalClosure_of_transvections h₀ h₁]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, Subgroup.mem_comap,
        show μ (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
          (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) = 1 by simp [hμ, hst]]
      exact one_mem L
    · rw [SetLike.mem_coe, Subgroup.mem_comap,
        show μ ((FreeGroup.of 0 * FreeGroup.of 1) ^ 6) = ((s * t) ^ 3) ^ 2 by
          simp [hμ, ← pow_mul]]
      exact pow_mem hc 2
  have key : ∀ w', φ w' = φ w → μ w' ∈ H → μ w ∈ H := by
    intro w' he hw'
    have hm : μ (w'⁻¹ * w) ∈ H :=
      hLH (hker (show φ (w'⁻¹ * w) = 1 by rw [map_mul, map_inv, he, inv_mul_cancel]))
    simpa using mul_mem hw' hm
  have hdet := (φ w).det_coe
  rw [Matrix.det_fin_two, hw, mul_zero, sub_zero] at hdet
  have hT : φ (FreeGroup.of 0) = ModularGroup.T := Subtype.ext (h₀.trans ModularGroup.coe_T.symm)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · refine key (FreeGroup.of 0 ^ (φ w) 0 1) ?_ (by simpa [hμ] using zpow_mem hs _)
    ext i j
    rw [map_zpow, hT, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h00, h11, hw]
  · refine key ((FreeGroup.of 0 * FreeGroup.of 1) ^ 3 * FreeGroup.of 0 ^ (-(φ w) 0 1)) ?_
      (by simpa [hμ] using mul_mem (hLH hc) (zpow_mem hs (-(φ w) 0 1)))
    ext i j
    rw [map_mul, map_pow, map_mul, map_zpow, hT, coe_mul, coe_pow, coe_mul, h₁,
      ModularGroup.coe_T, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [pow_succ, h00, h11, hw]

end PlatStabiliser
