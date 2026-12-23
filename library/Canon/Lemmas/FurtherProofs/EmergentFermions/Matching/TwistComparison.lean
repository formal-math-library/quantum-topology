import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Adjustment
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.ExchangeBits
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Moves
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Pullback
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.DatumHom

/-!
# The twist on the Majorana layer and the marked data

On the group of marked elements the twist is a coboundary. Thus the marked data of a cocycle compare
with those of its sum with the twist. The deck transformation goes to its product with the
involution, and its half-braiding to the one in which the fermion crosses the lines of the marks.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- A cochain that bounds the twist bounds the cocycle with the twist as its Majorana layer. -/
theorem boundary_eq_ofTwist {ι : Type} {γ s : ι → ι → ZMod 2} (h : twist s = twist γ) :
    boundary γ s = ofTwist γ := by
  refine Supersimplex.ext rfl h ?_ ?_
  · funext a b c d
    change (twist γ a b c + twist s a b c) * s c d = 0
    rw [h, CharTwo.add_self_eq_zero, zero_mul]
  · funext a b c d e
    change root (-trivialisationRoot s (twist γ) (twist s) _ a b c d e) = 1
    simp [trivialisationRoot, closedFermion, h, CharTwo.add_self_eq_zero, lift_zero, root_zero]

/-- The scalars of a change of the Majorana layer by the coboundary of `f`, when one of the elements
is an element `u` over the unit, which `f` sees. -/
theorem majoranaCell_deck {G K : Type} [Group G] [Group K] {π : G →* K} {y : Supersimplex K}
    (hy : IsNormalised y) {i : K → ZMod 2} (i1 : i 1 = 0) {f : G → ZMod 2} {u : G} (hu : π u = 1)
    (hc : ∀ g, g * u = u * g) (fu : f u = 1)
    (hf : ∀ g h, f (g * h) = f g + f h + twist y.parity (π g * π h) (π h) 1) (g h : G) :
    let N k l m := majoranaCell (fun a b => f (a * b⁻¹)) (stepBit (i ∘ π))
      (twist (pullback π y).parity) (pullback π y).majorana (pullback π y).fermion
      (k * (l * m)) (l * m) m 1
    let n := y.majorana (π g * π h) (π h) 1
    N u g h + N g h u + (2 * (2 * lift ((f g * i (π h) + f (g * h) * n) *
      (1 + (i (π g) + i (π h) + n)))) + lift n) = N g u h := by
  intro N n
  have ht (a b c : G) : twist (pullback π y).parity a b c = twist y.parity (π a) (π b) (π c) := rfl
  have hm (a b c : G) : (pullback π y).majorana a b c = y.majorana (π a) (π b) (π c) := rfl
  have hβ (a b c d : G) : (pullback π y).fermion a b c d = y.fermion (π a) (π b) (π c) (π d) := rfl
  have hc' (g h : G) : g * (u * h) = u * (g * h) := by rw [← mul_assoc, hc, mul_assoc]
  have e1 (k l m : G) : k * (l * m) * m⁻¹ = k * l := by simp [mul_assoc]
  have e2 (k l m : G) : twist (fun a b => f (a * b⁻¹)) k l m =
    f (l * m⁻¹) + f (k * m⁻¹) + f (k * l⁻¹) := rfl
  have fl (g : G) : f (u * g) = 1 + f g := by
    rw [hf, hu, one_mul, (twist_self hy.parity _ _).1, add_zero, fu]
  simp only [N, n, majoranaCell, cupOne, e2, ht, hm, hβ, stepBit, Function.comp,
    mul_inv_cancel_right, e1, inv_one, mul_one, hc, hc', fl, fu, map_mul, hu, one_mul, map_one, i1,
    hy.majorana, hy.fermion, twist_self hy.parity]
  rw [hf g h]
  generalize f g = a₀, f h = a₁, twist y.parity (π g * π h) (π h) 1 = a₂, i (π g) = a₃,
    i (π h) = a₄, y.majorana (π g * π h) (π h) 1 = a₅
  revert a₀ a₁ a₂ a₃ a₄ a₅
  decide +kernel

/-- The scalars of this change when two of the elements are `u`. -/
theorem majoranaCell_deck_deck {G K : Type} [Group G] [Group K] {π : G →* K} {y : Supersimplex K}
    (hy : IsNormalised y) {i : K → ZMod 2} (i1 : i 1 = 0) {f : G → ZMod 2} {u : G} (hu : π u = 1)
    (hc : ∀ g, g * u = u * g) (huu : u * u = 1) (fu : f u = 1)
    (hf : ∀ g h, f (g * h) = f g + f h + twist y.parity (π g * π h) (π h) 1) (g : G) :
    let N k l m := majoranaCell (fun a b => f (a * b⁻¹)) (stepBit (i ∘ π))
      (twist (pullback π y).parity) (pullback π y).majorana (pullback π y).fermion
      (k * (l * m)) (l * m) m 1
    N u u g + N g u u + 2 * lift (i (π g)) = N u g u := by
  intro N
  have ht (a b c : G) : twist (pullback π y).parity a b c = twist y.parity (π a) (π b) (π c) := rfl
  have hm (a b c : G) : (pullback π y).majorana a b c = y.majorana (π a) (π b) (π c) := rfl
  have hβ (a b c d : G) : (pullback π y).fermion a b c d = y.fermion (π a) (π b) (π c) (π d) := rfl
  have huu' (h : G) : u * (u * h) = h := by rw [← mul_assoc, huu, one_mul]
  have e1 (k l m : G) : k * (l * m) * m⁻¹ = k * l := by simp [mul_assoc]
  have e2 (k l m : G) : twist (fun a b => f (a * b⁻¹)) k l m =
    f (l * m⁻¹) + f (k * m⁻¹) + f (k * l⁻¹) := rfl
  have fl (g : G) : f (u * g) = 1 + f g := by
    rw [hf, hu, one_mul, (twist_self hy.parity _ _).1, add_zero, fu]
  have f1 : f 1 = 0 := by rw [← huu, fl, fu, CharTwo.add_self_eq_zero]
  simp only [N, majoranaCell, cupOne, e2, ht, hm, hβ, stepBit, Function.comp, mul_inv_cancel_right,
    e1, inv_one, mul_one, hc, huu, huu', fl, fu, f1, map_mul, hu, one_mul, map_one, i1,
    hy.majorana, hy.fermion, twist_self hy.parity]
  generalize f g = a₀, i (π g) = a₁
  revert a₀ a₁
  decide +kernel

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2} {d d' : FermionDatum}

/-- The marks of the marked elements. -/
theorem FermionDatum.isMark_marked (d : FermionDatum) (hd : d.cochain.IsNormal) :
    d.marked.cochain.IsMark BitExtension.bit := by
  refine ⟨BitExtension.bit_mul, fun e k => ?_⟩
  obtain rfl | rfl := bit_cases e
  · rw [CentralInvolution.shift_zero, add_zero]
  · rw [CentralInvolution.shift_one]
    change d.cochain.twist 1 1 + 1 + k.bit + d.cochain.twist d.involution.elt k.elt = k.bit + 1
    rw [d.twist_involution_left, hd.twist_one_left]
    ring

/-- A homomorphism of data that takes an element `u` to the product of `u'` with the involution and
twists it, with marks on both groups and the values of its scalars. -/
structure FermionDatum.Hom.Twists (E : d.Hom d') (u : d.group) (u' : d'.group)
    (b : d.group → ZMod 2) (b' : d'.group → ZMod 2) : Prop where
  map_eq : E.map u = d'.involution.elt * u'
  isNormal : IsNormalComparison E.cochain.twist E.cochain.charge E.scalar
  twist_eq : E.cochain.twist u = 1
  mark_map (g : d.group) : b' (E.map g) = b g + E.cochain.twist g
  mark_eq (g : d.group) : b' (E.map g) = E.cochain.charge u g + E.cochain.charge g u
  charge_self : E.cochain.charge u u = 0
  scalar_eq (g h : d.group) : (E.scalar u g h * E.scalar g h u * (sign (E.cochain.charge g h *
    (1 + b' (E.map (g * h)))) * root (lift (d'.cochain.twist (E.map g) (E.map h)))) : ℂ) =
      E.scalar g u h
  scalar_self (g : d.group) : E.scalar u u g * E.scalar g u u * root (2 * lift (b' (E.map g))) =
    E.scalar u g u

/-- **The marked data of a cocycle compare with those of its sum with the twist.** The deck
transformation goes to its product with the involution. -/
theorem GroupCocycle.exists_comparison_addTwist (x : GroupCocycle S γ)
    (hd : Matches x.val d.cochain d.scalar) (hd' : Matches x.addTwist.val d'.cochain d'.scalar) :
    ∃ E : d.marked.Comparison d'.marked,
      E.toHom.Twists d.deck.elt d'.deck.elt BitExtension.bit BitExtension.bit := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hb := d.isMark_marked (hd.isNormal x.isNormalised)
  obtain ⟨p, i, hp, h⟩ := hd
  obtain ⟨p', i', hp', h'⟩ := hd'
  obtain ⟨q, hqc, hqu, hq⟩ := x.exists_equiv_marked hp hp' h h'
  let y := pullback p x.val
  have hy : IsNormalised y := x.isNormalised.pullback p
  have i1 := h.bit_one hy
  let z : Supersimplex d.marked.group := pullback (fun g => p g.elt) x.val
  have h₁ : IsDatum z (i ∘ d.markedProj) d.marked.cochain d.marked.scalar :=
    h.pullback (c := d.marked.involution) d.markedProj rfl
  -- a cochain that bounds the twist
  let f (g : d.marked.group) : ZMod 2 := i g.elt + g.bit
  let s (a b : d.marked.group) : ZMod 2 := f (a * b⁻¹)
  have hs (e₀ e₁ a₀ a₁ g) : s (d.marked.involution.shift e₀ (a₀ * g))
      (d.marked.involution.shift e₁ (a₁ * g)) = s a₀ a₁ := by
    have h3 := h₁.bit_shift (e₀ + e₁) (a₀ * a₁⁻¹)
    have h4 := hb.shift (e₀ + e₁) (a₀ * a₁⁻¹)
    change i (BitExtension.elt _) = i (BitExtension.elt _) + _ at h3
    change f _ = f _
    rw [IsDatum.shift_mul_inv_shift]
    change i (BitExtension.elt _) + BitExtension.bit _ = i (BitExtension.elt _) + BitExtension.bit _
    rw [h3, h4]
    linear_combination (e₀ + e₁) * h2
  have hts : twist s = twist z.parity := by
    funext a b e
    have h3 := h₁.majorana_apply a b e
    have h4 := h₁.twist_apply a b e
    have h5 := hb.mul (a * b⁻¹) (b * e⁻¹)
    have h6 : a * b⁻¹ * (b * e⁻¹) = a * e⁻¹ := by simp [mul_assoc]
    rw [h6, h4, h3] at h5
    change _ = _ + _ + (_ + (i (BitExtension.elt _) + i (BitExtension.elt _) +
      i (BitExtension.elt _))) at h5
    change i (BitExtension.elt _) + _ + (i (BitExtension.elt _) + _) +
      (i (BitExtension.elt _) + _) = _
    linear_combination h5 + (i (b * e⁻¹).elt + i (a * e⁻¹).elt + i (a * b⁻¹).elt +
      (a * b⁻¹).bit + (b * e⁻¹).bit) * h2
  have h₂ : IsDatum (stack z (boundary z.parity s) rfl)
      (fun k => (i ∘ d.markedProj) k + s k 1) (d'.marked.cochain.pullback q.toMonoidHom hqc)
      (fun k l m n => d'.marked.scalar (q k) (q l) (q m) (q n)) := by
    have h3 := (h'.pullback (c := d'.marked.involution) d'.markedProj rfl).pullback
      q.toMonoidHom hqc
    have h4 : (i' ∘ d'.markedProj) ∘ q = fun k => (i ∘ d.markedProj) k + s k 1 := by
      funext k
      refine (hq k).2.1.trans ?_
      change _ = i k.elt + (i (k * 1⁻¹).elt + (k * 1⁻¹).bit)
      rw [inv_one, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have h5 : stack z (boundary z.parity s) rfl =
        pullback (fun k : d.marked.group => p k.elt) x.addTwist.val := by
      simp only [boundary_eq_ofTwist hts]
      rfl
    obtain ⟨e, he⟩ := x.addTwist.isInvariant.exists_pullback_eq fun k => (hq k).2.2
    rw [h5]
    exact (congrArg (IsDatum (c := d.marked.involution) _ · _ _) h4).mp (h3.congr
      ((congrArg (fun y => twist y.parity) he).trans (twist_add _ _))
      (congrArg (·.majorana) he :) (congrArg (·.fermion) he :)
      (congrArg (·.phase) he :))
  obtain ⟨r, hr₁, hr₂, h₅, h₆, h₇⟩ := areComparable_majorana h₁ hs h₂
  -- the values at the deck transformation
  have hu : d.markedProj d.deck.elt = 1 := rfl
  have fu : f d.deck.elt = 1 := by
    change i 1 + (d.cochain.twist 1 1 + 1) = 1
    rw [i1, (h.isNormal hy).twist_one_left, zero_add, zero_add]
  have hf (g k : d.marked.group) : f (g * k) = f g + f k +
      twist y.parity (d.markedProj g * d.markedProj k) (d.markedProj k) 1 := by
    have h3 := congrFun (congrFun (congrFun hts (g * k)) k) 1
    change f _ + f _ + f _ = twist y.parity (d.markedProj g * d.markedProj k) (d.markedProj k) 1
      at h3
    rw [inv_one, mul_one, mul_one, mul_inv_cancel_right] at h3
    linear_combination h3 - (f g + f k) * h2
  have hr (g k : d.marked.group) : r.charge g k = f g * i (d.markedProj k) + f (g * k) *
      y.majorana (d.markedProj g * d.markedProj k) (d.markedProj k) 1 := by
    rw [hr₂]
    change f (g * k * k⁻¹) * i (d.markedProj (k * 1⁻¹ : d.marked.group)) + f (g * k * 1⁻¹) * _ = _
    rw [inv_one, mul_one, mul_one, mul_inv_cancel_right]
    rfl
  have hz : IsNormalised z := x.isNormalised.pullback _
  have hπ : d.markedProj (1 : d.marked.group) = 1 := rfl
  have f1 : f 1 = 0 := by
    have h3 := hf 1 1
    rw [mul_one, hπ, mul_one, (twist_self hy.parity _ _).1, add_zero] at h3
    exact left_eq_add.1 h3
  have hs₁ (a : d.marked.group) : s a a = 0 := (congrArg f (mul_inv_cancel a)).trans f1
  have hS := majoranaCell_self hs₁ (h₁.stepBit_self hz) (twist_self hz.parity) hz.majorana
    hz.fermion
  have hr₃ (g : d.marked.group) : r.twist g = f g := by
    rw [hr₁]
    change f _ = f _
    rw [inv_one, mul_one]
  refine ⟨⟨q, hqc, r, h₅, _, h₆, h₇⟩, hqu, ⟨(hr₃ 1).trans f1, fun k => ⟨?_, ?_⟩, fun k l =>
    ⟨?_, ?_, ?_⟩⟩, (hr₃ _).trans fu, fun g => ?_, fun g => ?_, ?_, fun g k => ?_, fun g => ?_⟩
  · change r.charge _ _ = 0
    rw [hr, f1, zero_mul, zero_add, one_mul, hπ, one_mul, (hy.majorana _ _).1, mul_zero]
  · change r.charge _ _ = 0
    rw [hr, hπ, i1, mul_zero, zero_add, (hy.majorana _ _).2, mul_zero]
  · change root (majoranaCell _ _ _ _ _ (1 * (k * l)) _ _ _) = 1
    rw [one_mul, (hS _ _ _).1, root_zero]
  · change root (majoranaCell _ _ _ _ _ _ (1 * l) _ _) = 1
    rw [one_mul, (hS _ _ _).2.1, root_zero]
  · change root (majoranaCell _ _ _ _ _ _ (l * 1) _ _) = 1
    rw [mul_one, (hS _ _ _).2.2, root_zero]
  · change BitExtension.bit (q g) = g.bit + r.twist g
    rw [hr₃, (hq g).1]
    change i g.elt = g.bit + (i g.elt + g.bit)
    rw [add_comm (i g.elt), CharTwo.add_cancel_left]
  · change BitExtension.bit (q g) = r.charge _ _ + r.charge _ _
    rw [hr, hr, hu, one_mul, (hy.majorana _ _).1, (hy.majorana _ _).2, i1, fu, one_mul, mul_zero,
      mul_zero, mul_zero, add_zero, add_zero, add_zero]
    exact (hq g).1
  · change r.charge _ _ = 0
    rw [hr, hu, i1, mul_zero, zero_add, (hy.majorana _ _).2, mul_zero]
  · change (root _ * root _ * (sign (r.charge g k * (1 + BitExtension.bit (q (g * k)))) *
      root (lift (d'.cochain.twist (q g).elt (q k).elt))) : ℂ) = root _
    let n := y.majorana (d.markedProj g * d.markedProj k) (d.markedProj k) 1
    have h3 : BitExtension.bit (q (g * k)) = i (d.markedProj g) + i (d.markedProj k) + n := by
      have h3 : i (d.markedProj g * d.markedProj k) + _ + _ = n := h.bit_add _ _
      refine (hq _).1.trans ?_
      change i (d.markedProj g * d.markedProj k) = _
      linear_combination h3 - (i (d.markedProj g) + i (d.markedProj k)) * h2
    have h4 : d'.cochain.twist (q g).elt (q k).elt = n := by
      have h4 := (congrArg BitExtension.bit (map_mul q g k)).symm.trans h3
      change (q g).bit + (q k).bit + d'.cochain.twist (q g).elt (q k).elt = _ at h4
      rw [(hq g).1, (hq k).1] at h4
      exact add_left_cancel h4
    rw [hr, h3, h4, sign_eq_root, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← root_add,
      ← root_add, ← root_add]
    exact congrArg (fun n => (root n : ℂ))
      (majoranaCell_deck hy i1 (π := d.markedProj) hu d.deck.comm fu hf g k)
  · change root _ * root _ * root (2 * lift (BitExtension.bit (q g))) = root _
    rw [(hq g).1, ← root_add, ← root_add]
    exact congrArg root (majoranaCell_deck_deck hy i1 (π := d.markedProj) hu d.deck.comm
      d.deck.mul_self fu hf g)

end FurtherProofs.EmergentFermions
