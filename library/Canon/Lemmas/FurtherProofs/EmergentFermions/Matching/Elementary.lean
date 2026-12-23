import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.ClassesModPoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Moves
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Unique

/-!
# Elementary changes of a cocycle compare the data

If two cocycles on a supergroup differ by a coboundary or by another trivialisation of the twist,
then there is a comparison of their data.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

theorem AreComparable.nonempty_comparison {d d' : FermionDatum}
    {x : AssociatorCochain d.involution} {L : d.group → d.group → d.group → d.group → ℂˣ}
    {t : d.group → ZMod 2} {a : d.group → d.group → ZMod 2}
    {S : d.group → d.group → d.group → ℂˣ} (h : AreComparable d.cochain d.scalar x L t a S)
    (q : d.group ≃* d'.group)
    (hq : q d.involution.elt = d'.involution.elt)
    (ht : ∀ k l, d'.cochain.twist (q k) (q l) = x.twist k l)
    (ha : ∀ k l m, d'.cochain.charge (q k) (q l) (q m) = x.charge k l m)
    (hL : ∀ k l m n, d'.scalar (q k) (q l) (q m) (q n) = L k l m n) :
    Nonempty (d.Comparison d') := by
  obtain ⟨r, -, -, h₁, h₂, h₃⟩ := h
  obtain ⟨t, a, _, _⟩ := x
  obtain rfl : (fun k l => d'.cochain.twist (q k) (q l)) = t := funext fun k => funext (ht k)
  obtain rfl : (fun k l m => d'.cochain.charge (q k) (q l) (q m)) = a :=
    funext fun k => funext fun l => funext (ha k l)
  obtain rfl : (fun k l m n => d'.scalar (q k) (q l) (q m) (q n)) = L :=
    funext fun k => funext fun l => funext fun m => funext (hL k l m)
  exact ⟨⟨q, hq, r, h₁, S, h₂, h₃⟩⟩

variable {S : FiniteSupergroup.{0}} {y y' : Supersimplex S.carrier} {d d' : FermionDatum}

namespace IsInvariant

/-- Cocycles with comparable data over one group have comparable data. -/
theorem nonempty_comparison (hy : IsInvariant (move S) y') {p : d.group → S.carrier}
    (hp : IsIsoModulo d.involution (superInvolution S) p) {i : d.group → ZMod 2}
    (hi : ∀ e k, i (d.involution.shift e k) = i k + e)
    (hm : (Supersimplex.pullback p y').majorana = twist (stepBit i))
    (hd' : Matches y' d'.cochain d'.scalar) {t : d.group → ZMod 2}
    {a : d.group → d.group → ZMod 2} {R : d.group → d.group → d.group → ℂˣ}
    (h : ∀ {x L}, IsDatum (Supersimplex.pullback p y') i x L →
      AreComparable d.cochain d.scalar x L t a R) : Nonempty (d.Comparison d') := by
  obtain ⟨x, L, h'⟩ := (hy.isShiftInvariant hp).exists_isDatum hi hm
  obtain ⟨q, hq, ht, ha, hL⟩ := Matches.exists_equiv hy ⟨p, i, hp, h'⟩ hd'
  exact (h h').nonempty_comparison q hq ht ha hL

variable (hy : IsInvariant (move S) y) (hd : Matches y d.cochain d.scalar)
include hy hd

/-- A change of the phases by a coboundary compares the data. -/
theorem comparison_rephase {F : S.carrier → S.carrier → S.carrier → S.carrier → ℂˣ}
    (hF : ∀ e₀ e₁ e₂ e₃ g a₀ a₁ a₂ a₃,
      F (move S e₀ g a₀) (move S e₁ g a₁) (move S e₂ g a₂) (move S e₃ g a₃) = F a₀ a₁ a₂ a₃)
    (hd' : Matches (EmergentFermions.rephase F y) d'.cochain d'.scalar) :
    Nonempty (d.Comparison d') := by
  obtain ⟨p, i, hp, hd⟩ := hd
  refine (hy.rephase hF).nonempty_comparison hp hd.bit_shift hd.majorana hd' fun h =>
    areComparable_rephase hd (F := fun a b c e => F (p a) (p b) (p c) (p e))
      (fun e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g => ?_) h
  obtain ⟨f₀, h₀⟩ := hp.exists_shift_eq e₀ a₀ g
  obtain ⟨f₁, h₁⟩ := hp.exists_shift_eq e₁ a₁ g
  obtain ⟨f₂, h₂⟩ := hp.exists_shift_eq e₂ a₂ g
  obtain ⟨f₃, h₃⟩ := hp.exists_shift_eq e₃ a₃ g
  rw [h₀, h₁, h₂, h₃, hF]

/-- A change of the fermion layer by a coboundary compares the data. -/
theorem comparison_gauge {k : S.carrier → S.carrier → S.carrier → ZMod 2}
    (hk : ∀ e₀ e₁ e₂ g a₀ a₁ a₂,
      k (move S e₀ g a₀) (move S e₁ g a₁) (move S e₂ g a₂) = k a₀ a₁ a₂)
    (hd' : Matches (Supersimplex.gauge k 0 y) d'.cochain d'.scalar) :
    Nonempty (d.Comparison d') := by
  obtain ⟨p, i, hp, hd⟩ := hd
  refine (hy.gauge hk).nonempty_comparison hp hd.bit_shift hd.majorana hd' fun h =>
    areComparable_gauge hd (k := fun a b c => k (p a) (p b) (p c))
      (fun e₀ e₁ e₂ a₀ a₁ a₂ g => ?_) h
  obtain ⟨f₀, h₀⟩ := hp.exists_shift_eq e₀ a₀ g
  obtain ⟨f₁, h₁⟩ := hp.exists_shift_eq e₁ a₁ g
  obtain ⟨f₂, h₂⟩ := hp.exists_shift_eq e₂ a₂ g
  rw [h₀, h₁, h₂, hk]

/-- A change of the Majorana layer by a coboundary compares the data. -/
theorem comparison_stack {s : S.carrier → S.carrier → ZMod 2}
    (hs : ∀ e₀ e₁ g a₀ a₁, s (move S e₀ g a₀) (move S e₁ g a₁) = s a₀ a₁)
    (hd' : Matches (Supersimplex.stack y (EmergentFermions.boundary y.parity s) rfl) d'.cochain
      d'.scalar) : Nonempty (d.Comparison d') := by
  obtain ⟨p, i, hp, hd⟩ := hd
  have hs' e₀ e₁ a₀ a₁ g : s (p (d.involution.shift e₀ (a₀ * g)))
      (p (d.involution.shift e₁ (a₁ * g))) = s (p a₀) (p a₁) := by
    obtain ⟨f₀, h₀⟩ := hp.exists_shift_eq e₀ a₀ g
    obtain ⟨f₁, h₁⟩ := hp.exists_shift_eq e₁ a₁ g
    rw [h₀, h₁, hs]
  refine (hy.stack (.boundary hy.parity hs) rfl).nonempty_comparison hp
    (i := fun k => i k + s (p k) (p 1)) (fun e k => ?_) ?_ hd' fun h =>
      areComparable_majorana hd (s := fun a b => s (p a) (p b)) hs' h
  · have h1 := hs' e 0 k 1 1
    rw [mul_one, mul_one, d.involution.shift_zero] at h1
    rw [hd.bit_shift, h1, add_right_comm]
  · have h1 := stepBit_add (i := i) (s := fun a b => s (p a) (p b)) hs'
    rw [h1]
    refine (congrArg (fun n a b c => n a b c + twist (fun a b => s (p a) (p b)) a b c)
      hd.majorana).trans (funext fun a => funext fun b => funext fun c => ?_)
    simp only [twist]
    ring

/-- Another trivialisation of the twist compares the data. -/
theorem comparison_withParity {γ : S.carrier → S.carrier → ZMod 2}
    (hγ : ∀ e₀ e₁ g a₀ a₁, γ (move S e₀ g a₀) (move S e₁ g a₁) = γ a₀ a₁ + (e₀ + e₁))
    (hd' : Matches (Supersimplex.withParity γ y) d'.cochain d'.scalar) :
    Nonempty (d.Comparison d') := by
  obtain ⟨p, i, hp, hd⟩ := hd
  refine (hy.withParity hγ).nonempty_comparison hp hd.bit_shift hd.majorana hd' fun h =>
    areComparable_retwist hd (r := fun a b => y.parity (p a) (p b) + γ (p a) (p b))
      (fun e₀ e₁ a₀ a₁ g => ?_) h
  obtain ⟨f₀, h₀⟩ := hp.exists_shift_eq e₀ a₀ g
  obtain ⟨f₁, h₁⟩ := hp.exists_shift_eq e₁ a₁ g
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h₀, h₁, hγ, hy.parity]
  linear_combination (f₀ + f₁) * h2

/-- The data of one cocycle compare. -/
theorem comparison_of_matches (hd' : Matches y d'.cochain d'.scalar) : Nonempty (d.Comparison d') :=
  hy.comparison_withParity hd hy.parity (by rwa [withParity_parity])

end IsInvariant

variable {γ γ' : S.carrier → S.carrier → ZMod 2}

/-- An elementary change of a cocycle compares the data, unless it adds the class of the point. -/
theorem comparison_of_move {x y : GroupCocycle S γ} (h : Move x y)
    (hd : Matches x.val d.cochain d.scalar) (hd' : Matches y.val d'.cochain d'.scalar) :
    y.val = x.addTwist.val ∨ Nonempty (d.Comparison d') := by
  obtain ⟨F, hF, -, h⟩ | ⟨k, hk, -, h⟩ | ⟨s, hs, -, h⟩ | h := h
  · exact .inr (x.isInvariant.comparison_rephase hd (fun e₀ e₁ e₂ e₃ g a₀ a₁ a₂ a₃ =>
      hF ![e₀, e₁, e₂, e₃] g ![a₀, a₁, a₂, a₃]) (h ▸ hd'))
  · exact .inr (x.isInvariant.comparison_gauge hd (fun e₀ e₁ e₂ g a₀ a₁ a₂ =>
      hk ![e₀, e₁, e₂] g ![a₀, a₁, a₂]) (h ▸ hd'))
  · exact .inr (x.isInvariant.comparison_stack hd (fun e₀ e₁ g a₀ a₁ =>
      hs ![e₀, e₁] g ![a₀, a₁]) (h ▸ hd'))
  · exact .inl h

/-- **The data of cocycles of one class compare**, through those of two other cocycles. -/
theorem GroupCocycle.comparable_of_cls_eq (hS : S.IsFermionic) {x y : GroupCocycle S γ}
    (h : x.cls = y.cls) (hd : Matches x.val d.cochain d.scalar)
    (hd' : Matches y.val d'.cochain d'.scalar) :
    Relation.EqvGen (fun d d' : FermionDatum => Nonempty (d.Comparison d')) d d' := by
  obtain ⟨X, hX⟩ := exists_isHomotopy_of_cls_eq hS h
  obtain ⟨s, k, F, y₂, y₃, ⟨hs, -, hy₂⟩, ⟨hk, -, hy₃⟩, hF, -, hx⟩ :=
    exists_steps_of_isHomotopy hX
  obtain ⟨d₂, h₂⟩ := y₂.isInvariant.exists_matches hS
  obtain ⟨d₃, h₃⟩ := y₃.isInvariant.exists_matches hS
  refine .symm _ _ (.trans _ _ _ (.rel _ _ (y.isInvariant.comparison_stack hd'
    (fun e₀ e₁ g a₀ a₁ => hs ![e₀, e₁] g ![a₀, a₁]) (hy₂ ▸ h₂))) (.trans _ _ _ (.rel _ _
      (y₂.isInvariant.comparison_gauge h₂ (fun e₀ e₁ e₂ g a₀ a₁ a₂ =>
        hk ![e₀, e₁, e₂] g ![a₀, a₁, a₂]) (hy₃ ▸ h₃))) (.rel _ _
      (y₃.isInvariant.comparison_rephase h₃ (fun e₀ e₁ e₂ e₃ g a₀ a₁ a₂ a₃ =>
        hF ![e₀, e₁, e₂, e₃] g ![a₀, a₁, a₂, a₃]) (hx ▸ hd)))))

end FurtherProofs.EmergentFermions
