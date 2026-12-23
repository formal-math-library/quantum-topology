/-
Configurations of round discs as operations of the framed little discs operad.
-/
import Canon.Other.Proofs.FactorizationHomology.DiscEmbedding
import Canon.Published2.LittleDiscs
import Mathlib.Analysis.Complex.Isometry

/-!
# Configurations of round discs

In the proofs an operation of the framed little discs operad puts `s` round discs into `r` unit
discs of the complex plane; each disc is shrunk and turned by one complex factor.  Officially a disc
has a radius and a frame in a group of rotations, and it may also be forgotten.  So the operations
of the proofs are the official ones, with frames in the circle, that forget no disc.

## Main definition

* `Published2.Links.FramedDiscs.homeomorph`: the spaces of operations agree.

## Main result

* `Published2.Links.FramedDiscs.toFun_eq`: both give the same embedding of discs.
-/

noncomputable section

open Canon Published2.LittleDiscs Operad
open Metric (ball)

namespace Published2.Links.FramedDiscs

variable {s r : ℕ}

/-- The disc with centre `b` and complex factor `a`: its radius is the norm of `a` and its frame the
direction of `a`. -/
private def disc (b a : ℂ) (ha : a ≠ 0) (h : ‖b‖ + ‖a‖ ≤ 1) : LittleDisk ℂ × Circle :=
  (⟨‖a‖, b, norm_pos_iff.2 ha, (add_comm _ _).trans_le h, fun h => absurd h (not_subsingleton ℂ)⟩,
    ⟨a / ‖a‖, by simp [Submonoid.unitSphere, ha]⟩)

private theorem norm_radius_mul (d : LittleDisk ℂ × Circle) :
    ‖(d.1.radius : ℂ) * d.2‖ = d.1.radius := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg d.1.radius_pos.le]

private theorem disc_eq (d : LittleDisk ℂ × Circle) (h : (d.1.radius : ℂ) * d.2 ≠ 0)
    (h' : ‖d.1.centre‖ + ‖(d.1.radius : ℂ) * d.2‖ ≤ 1) :
    disc d.1.centre (d.1.radius * d.2) h h' = d := by
  refine Prod.ext (LittleDisk.ext (norm_radius_mul d) rfl) (Circle.ext ?_)
  change (d.1.radius : ℂ) * d.2 / ‖(d.1.radius : ℂ) * d.2‖ = d.2
  rw [norm_radius_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 d.1.radius_pos.ne')]

/-- The configurations of the proofs are the operations that forget no disc. -/
def equiv (s r : ℕ) : DiscConfiguration s r ≃
    {c : Operation ℂ Circle (Fin s) (Fin r) // ∀ i, (c.slot i).isSome} where
  toFun c := ⟨⟨fun i => some (c.target i,
      disc (c.centre i) (c.scale i) (c.scale_ne_zero i) (c.inside i)), fun i j t d d' hij h h' => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h h'
    obtain ⟨ht, rfl⟩ := h
    obtain ⟨ht', rfl⟩ := h'
    exact (LittleDisk.apart_iff _ _).2 (c.separated i j hij (ht.trans ht'.symm))⟩, fun _ => rfl⟩
  invFun c :=
    let x i := (c.1.slot i).get (c.2 i)
    { target := fun i => (x i).1
      centre := fun i => (x i).2.1.centre
      scale := fun i => (x i).2.1.radius * (x i).2.2
      scale_ne_zero := fun i => mul_ne_zero
        (Complex.ofReal_ne_zero.2 (x i).2.1.radius_pos.ne') (Circle.coe_ne_zero _)
      inside := fun i => by
        rw [norm_radius_mul, add_comm]
        exact LittleDisk.radius_add_norm_le _
      separated := fun i j hij h => by
        rw [norm_radius_mul, norm_radius_mul]
        exact (LittleDisk.apart_iff _ _).1 (c.1.apart i j _ _ _ hij (Option.some_get (c.2 i)).symm
          ((Option.some_get (c.2 j)).symm.trans (congrArg some (Prod.ext h.symm rfl)))) }
  left_inv c := by
    ext i
    · rfl
    · rfl
    · change (‖c.scale i‖ : ℂ) * (c.scale i / ‖c.scale i‖) = c.scale i
      exact mul_div_cancel₀ _ (by simpa using c.scale_ne_zero i)
  right_inv c := by
    refine Subtype.ext (Operation.ext (funext fun i => ?_))
    refine Eq.trans (b := some ((c.1.slot i).get (c.2 i))) ?_ (Option.some_get (c.2 i))
    exact congrArg (fun y => some (((c.1.slot i).get (c.2 i)).1, y))
      (disc_eq ((c.1.slot i).get (c.2 i)).2 _ _)

/-- The place and the disc into which an operation puts the disc `i` depend continuously on it. -/
private theorem continuous_slot (i : Fin s) : Continuous
    fun c : Operation ℂ Circle (Fin s) (Fin r) =>
      ((c.slot i).elim (Sum.inl ()) fun x => Sum.inr ⟨x.1, x.2⟩ :
        Unit ⊕ (Σ _ : Fin r, LittleDisk ℂ × Circle)) := by
  have h : Continuous fun (c : Operation ℂ Circle (Fin s) (Fin r)) i =>
      ((c.slot i).elim (Sum.inl ()) fun x => Sum.inr ⟨x.1, x.2⟩ :
        Unit ⊕ (Σ _ : Fin r, LittleDisk ℂ × Circle)) := continuous_induced_dom
  exact (continuous_apply i).comp h

private theorem continuous_get (i : Fin s) : Continuous
    fun c : {c : Operation ℂ Circle (Fin s) (Fin r) // ∀ i, (c.slot i).isSome} =>
      (c.1.slot i).get (c.2 i) := by
  refine continuous_iff_continuousAt.2 fun c₀ => ?_
  let G : Unit ⊕ (Σ _ : Fin r, LittleDisk ℂ × Circle) → Fin r × LittleDisk ℂ × Circle :=
    Sum.elim (fun _ => (c₀.1.slot i).get (c₀.2 i)) fun x => (x.1, x.2)
  have hG : Continuous G :=
    continuous_const.sumElim (continuous_sigma fun t => continuous_const.prodMk continuous_id)
  refine (hG.comp ((continuous_slot i).comp continuous_subtype_val)).continuousAt.congr
    (Filter.Eventually.of_forall fun c => ?_)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c.2 i)
  simp [G, hx]

/-- **Configurations of round discs.**  The space of operations of the proofs is the space of the
official operations, with frames in the circle, that forget no disc. -/
def homeomorph (s r : ℕ) : DiscConfiguration s r ≃ₜ
    {c : Operation ℂ Circle (Fin s) (Fin r) // ∀ i, (c.slot i).isSome} where
  toEquiv := equiv s r
  continuous_toFun := by
    have h : Continuous fun c : DiscConfiguration s r => (c.target, c.centre, c.scale) :=
      continuous_induced_dom
    have hσ : Continuous fun p : Fin r × LittleDisk ℂ × Circle =>
        (⟨p.1, p.2⟩ : Σ _ : Fin r, LittleDisk ℂ × Circle) :=
      continuous_prod_of_discrete_left.2 fun t =>
        continuous_sigmaMk (σ := fun _ : Fin r => LittleDisk ℂ × Circle)
    refine Continuous.subtype_mk (continuous_induced_rng.2 (continuous_pi fun i =>
      continuous_inr.comp (hσ.comp (((continuous_apply i).comp h.fst).prodMk ?_)))) _
    have ha := (continuous_apply i).comp h.snd.snd
    refine Continuous.prodMk (continuous_induced_rng.2
      (ha.norm.prodMk ((continuous_apply i).comp h.snd.fst))) (Continuous.subtype_mk ?_ _)
    exact ha.div (Complex.continuous_ofReal.comp ha.norm) fun c => by
      simpa using c.scale_ne_zero i
  continuous_invFun := by
    have hr : Continuous fun d : LittleDisk ℂ => (d.radius, d.centre) := continuous_induced_dom
    refine continuous_induced_rng.2 (Continuous.prodMk (continuous_pi fun i =>
      (continuous_get i).fst) (Continuous.prodMk (continuous_pi fun i =>
        (hr.comp (continuous_get i).snd.fst).snd) (continuous_pi fun i => ?_)))
    exact (Complex.continuous_ofReal.comp (hr.comp (continuous_get i).snd.fst).fst).mul
      (continuous_subtype_val.comp (continuous_get i).snd.snd)

/-- **The embedding of discs** given by a configuration of the proofs is the official one. -/
theorem toFun_eq (c : DiscConfiguration s r) (i : Fin s) (z : ball (0 : ℂ) 1) :
    c.toFun (i, z) =
      (homeomorph s r c).1.embedding rotation (⟨i, (homeomorph s r c).2 i⟩, z) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change c.centre i + c.scale i * z =
    ‖c.scale i‖ • ((c.scale i / ‖c.scale i‖) * (z : ℂ)) + c.centre i
  have h : (‖c.scale i‖ : ℂ) ≠ 0 := by simpa using c.scale_ne_zero i
  rw [Complex.real_smul]
  field_simp
  ring

end Published2.Links.FramedDiscs
