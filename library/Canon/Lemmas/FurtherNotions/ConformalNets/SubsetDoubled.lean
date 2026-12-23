/-
Sectors over the subset net on the functions of two sets.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.SubsetFusion

/-!
# Sectors on the functions of two sets

The vacuum sector of the identity defect of the subset net, fused with itself, has the functions of
two sets of points that agree along the gluing interval. Around a defect point the left part of an
interval sees the first set and the right part the second. The point between the two white quarters
belongs to neither half of the circle, so it may be read at another place without a change of the
halves.

## Main definitions

* `FurtherNotions.Subsets.gluedSector`: the sector of a map of the white half of the circle.
* `FurtherNotions.Subsets.doubled`: the fused sector.
* `FurtherNotions.Subsets.marked`: the sector on which the point between the white quarters is read at
  the upper defect point.

## Main results

* `FurtherNotions.Subsets.actsOnFirst_pullHom`, `FurtherNotions.Subsets.actsOnSecond_pullHom`: functions of
  one of the two sets act through it.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.SubsetNet FurtherNotions.Diagonal

noncomputable section

namespace FurtherNotions.Subsets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval FieldTheoryResults.ConformalNets.FusionAxioms

/-- The pairs of sets that agree along the gluing interval. -/
abbrev Glued : Type := Fibre glueFirst glueSecond

section GluedSector

variable {g w : ℝ → ℝ}

/-- The sets that an interval of the fused defect sees on two sets, if the points of its left part
are read at their images under `g`. -/
def pairAt (g : ℝ → ℝ) (I : BiInterval) (c : Glued) : Pair I :=
  (pull I.leftPart.oriented (fun x => g (I.sign * x)) c.1.1, pullLower id id I.rightPart c.1.2)

/-- The sets seen restrict along an inclusion of intervals. -/
theorem pairMap_pairAt (g : ℝ → ℝ) {I K : BiInterval} (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi)
    (c : Glued) : pairMap (Emb.incl h₁ h₂) (pairAt g K c) = pairAt g I c := by
  have hl : contLeft (Emb.incl h₁ h₂) = Emb.incl (I := I.leftPart) (J := K.leftPart) h₁ le_rfl :=
    (eq_contLeft fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩).symm
  have hr : contRight (Emb.incl h₁ h₂) = Emb.incl (I := I.rightPart) (J := K.rightPart) le_rfl h₂ :=
    (eq_contRight fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩).symm
  rw [pairMap, hl, hr]
  exact Prod.ext (preimage_pull (Emb.incl (I := I.leftPart) (J := K.leftPart) h₁ le_rfl).oriented
      (g := fun x => g (K.sign * x)) (g' := fun x => g (I.sign * x))
      (fun x => congrArg g (K.sign_mul_sign_mul (I.sign * x))) c.1.1)
    (preimage_pullLower id id (I := I.rightPart) (K := K.rightPart) le_rfl h₂ c.1.2)

/-- A white interval of the upper half circle sees the first set. -/
theorem pairWhite_pairAt (h' : ∀ x < 0, g x = w x) {J : Interval} {I : BiInterval}
    (h : I.lo ≤ J.lo) (hJ : J.hi < 0) (c : Glued) :
    pairWhite (WhiteEmb.incl h hJ) (pairAt g I c) = pull J w c.1.1 :=
  preimage_pull (I.leftPart.toOriented.comp (inLeftPart (WhiteEmb.incl h hJ)).toEmb)
    (g := fun x => g (I.sign * x))
    (fun x => (congrArg g (I.sign_mul_sign_mul x)).trans (h' x (x.2.2.trans hJ))) c.1.1

/-- A black interval of the upper half circle sees the second set. -/
theorem pairBlack_pairAt (g : ℝ → ℝ) {J : Interval} {I : BiInterval} (h : J.hi ≤ I.hi)
    (hJ : 0 < J.lo) (c : Glued) :
    pairBlack (BlackEmb.incl hJ h) (pairAt g I c) = pull J (blackMap id) c.1.2 :=
  preimage_pull (I.rightPart.toOriented.comp (inRightPart (BlackEmb.incl hJ h)).toEmb)
    (g := fun x => lowerMap id id (I.sign * x))
    (fun x => (congrArg (lowerMap id id) (I.sign_mul_sign_mul x)).trans
      (lowerMap_id_black (hJ.trans x.2.1))) c.1.2

/-- A white interval of the lower half circle sees the first set. -/
theorem pairWhite_below (h' : ∀ x > -2, g (-2 - x) = w x) {J : Interval} {I : BiInterval}
    (hJ : J.IsWhite) (h : I.lo ≤ -2 - J.hi) (c : Glued) :
    pairWhite (WhiteEmb.below hJ.1 h) (pairAt g I c) = pull J w c.1.1 :=
  preimage_pull (I.leftPart.toOriented.comp (inLeftPart (WhiteEmb.below hJ.1 h)).toEmb)
    (g := fun x => g (I.sign * x))
    (fun x => (congrArg g (I.sign_mul_sign_mul (-2 - x))).trans (h' x (hJ.1.trans x.2.1))) c.1.1

/-- A black interval of the lower half circle sees the second set. -/
theorem pairBlack_below (g : ℝ → ℝ) {J : Interval} {I : BiInterval} (hJ : J.IsBlack)
    (h : 2 - J.lo ≤ I.hi) (c : Glued) :
    pairBlack (BlackEmb.below hJ.2 h) (pairAt g I c) = pull J (blackMap id) c.1.2 :=
  preimage_pull (I.rightPart.toOriented.comp (inRightPart (BlackEmb.below hJ.2 h)).toEmb)
    (g := fun x => lowerMap id id (I.sign * x))
    (fun x => (congrArg (lowerMap id id) (I.sign_mul_sign_mul (2 - x))).trans
      (lowerMap_black id id (x.2.2.trans hJ.2))) c.1.2

/-- The sector of the fused defect on the functions of two sets that agree along the gluing
interval: black intervals see the second set, and white ones the first set, on which the point `x`
is read at `w x`, and at `g x` in the coordinate of either defect point. -/
def gluedSector (g w : ℝ → ℝ) (h : ∀ x < 0, g x = w x) (h' : ∀ x > -2, g (-2 - x) = w x) :
    Sector fused fused :=
  diagonalSector (S := Glued) (fun J _ => pullHom fun c => pull J w c.1.1)
    (fun J _ => pullHom fun c => pull J (blackMap id) c.1.2) (fun I _ => pullHom (pairAt g I))
    (fun I _ => pullHom (pairAt g I))
    (fun _ _ h₁ h₂ x => (pullback_eq (fun c : Glued => (preimage_pull (Interval.Emb.incl h₁ h₂)
      (fun _ => rfl) c.1.1).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun c : Glued => (preimage_pull (Interval.Emb.incl h₁ h₂)
      (fun _ => rfl) c.1.2).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun c => (pairMap_pairAt g h₁ h₂ c).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun c => (pairMap_pairAt g h₁ h₂ c).symm) x).symm)
    (fun hJ _ k x => (pullback_eq (fun c => (pairWhite_pairAt h k hJ.2 c).symm) x).symm)
    (fun hJ _ k x => (pullback_eq (fun c => (pairBlack_pairAt g k hJ.1 c).symm) x).symm)
    (fun hJ _ k x => (pullback_eq (fun c => (pairWhite_below h' hJ k c).symm) x).symm)
    (fun hJ _ k x => (pullback_eq (fun c => (pairBlack_below g hJ k c).symm) x).symm)

end GluedSector

/-- The sets that an interval of the fused defect sees on two sets. -/
abbrev pairOf : ∀ (I : BiInterval), Glued → Pair I := pairAt (lowerMap id id)

/-- The vacuum sector fused with itself: white intervals see the first set and black ones the
second. -/
def doubled : Sector fused fused :=
  gluedSector (lowerMap id id) (whiteMap id) (fun _ => lowerMap_id_white)
    fun _ => lowerMap_white id id

/-- The sector that differs from `doubled` in the point between the two white quarters alone: it
belongs to a set if the upper defect point belongs to the first one. -/
def marked : Sector fused fused :=
  gluedSector (fun x => if x = -1 then 0 else lowerMap id id x)
    (fun x => if x = -1 then 0 else whiteMap id x) (fun x hx => by rw [lowerMap_id_white hx])
    fun x hx => by
      rw [lowerMap_white id id hx]
      exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl

/-- Functions on the first space act on elementary tensors in the first place. -/
theorem toOp_pullHom_fst {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    {p : κ → ι} {q : μ → ι} (z : (alg κ).Elements)
    {ξ ξ' : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2} (h : ξ' = toOp z ∘L ξ)
    (η : lp (fun _ : μ => ℂ) 2) :
    toOp (pullHom (fun c : Fibre p q => c.1.1) z) (pair p q ξ η) = pair p q ξ' η :=
  lp.ext (funext fun c => by
    rw [toOp_apply, entry_pullHom, pair_apply, pair_apply, ← mul_assoc, ← toOp_apply, h]
    rfl)

/-- Functions of the first set act through the first space. -/
theorem actsOnFirst_pullHom {ι : Type} [DecidableEq ι] (r : Half → ι) (x : (alg ι).Elements) :
    gluing.ActsOnFirst (toOp (pullHom r x)) (toOp (pullHom (fun c : Glued => r c.1.1) x)) :=
  fun _ _ η h => (congrArg (fun z : (alg Glued).Elements => toOp z _)
    (pullback_eq (r := r) (s := fun c : Glued => c.1.1) (fun _ => rfl) x)).trans
      (toOp_pullHom_fst (pullHom r x) h η)

/-- Functions of the second set act through the second space. -/
theorem actsOnSecond_pullHom {ι : Type} [DecidableEq ι] (r : Half → ι) (y : (alg ι).Elements) :
    gluing.ActsOnSecond (toOp (pullHom r y)) (toOp (pullHom (fun c : Glued => r c.1.2) y)) :=
  fun _ η => (congrArg (fun z : (alg Glued).Elements => toOp z _)
    (pullback_eq (r := r) (s := fun c : Glued => c.1.2) (fun _ => rfl) y)).trans
      (toOp_pullHom_pair (pullHom r y) _ η)

/-- Around a defect point the first defect acts through the first space, if the points of the
interval are read where they are. -/
theorem actsOnFirst_pairAt {g : ℝ → ℝ} {I : BiInterval} (hg : ∀ x > I.lo, g x = lowerMap id id x)
    (x : (net.alg I.leftPart.oriented).Elements) :
    gluing.ActsOnFirst (toOp (pullHom (pullLower id id I.leftPart) x))
      (toOp (pullHom (pairAt g I) (fusion.left I x))) := fun ξ ξ' η h => by
  have e : ∀ c : Glued, pullLower id id I.leftPart c.1.1 = (pairAt g I c).1 := fun c =>
    Set.ext fun t => by
      have ht : I.lo < I.sign * t := by
        obtain ⟨h₁, h₂⟩ := t.2
        cases h : I.positive <;> simp [leftPart, oriented, h] at h₁ h₂ <;> simp [sign, h] <;>
          linarith
      show lowerMap id id (I.sign * t) ∈ points c.1.1 ↔ g (I.sign * t) ∈ points c.1.1
      rw [hg _ ht]
  exact (congrArg (fun z : (alg Glued).Elements => toOp z _)
    (pullback_eq (r := Prod.fst) (s := pairAt g I) e x).symm).trans
      (actsOnFirst_pullHom (pullLower id id I.leftPart) x ξ ξ' η h)

/-- Around a defect point the second defect acts through the second space. -/
theorem actsOnSecond_pairAt (g : ℝ → ℝ) {I : BiInterval}
    (y : (net.alg I.rightPart.oriented).Elements) :
    gluing.ActsOnSecond (toOp (pullHom (pullLower id id I.rightPart) y))
      (toOp (pullHom (pairAt g I) (fusion.right I y))) := fun ξ η =>
  (congrArg (fun z : (alg Glued).Elements => toOp z _)
    (pullback_eq (r := Prod.snd) (s := pairAt g I) (fun _ => rfl) y).symm).trans
      (actsOnSecond_pullHom (pullLower id id I.rightPart) y ξ η)

end FurtherNotions.Subsets

end
