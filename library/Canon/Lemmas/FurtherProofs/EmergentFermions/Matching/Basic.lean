import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.InvariantClass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Datum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.FermionDatum

/-!
# Cocycles of a supergroup and data of fermion deloopings

The cochains and scalars of the delooping of a fermion over a group with a central involution are
those of an invariant supercohomology cocycle on a finite supergroup, and every such cocycle has
them. The two groups are extensions of one group by `ℤ/2`: the bits of one are the Majorana layer,
those of the other one the twist.

## Main definitions

* `FurtherProofs.EmergentFermions.IsIsoModulo`: isomorphisms of groups modulo central involutions.
* `FurtherProofs.EmergentFermions.Matches`: the cochains and scalars belong to the cocycle.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- Fermion parity as a central involution. -/
def superInvolution (S : FiniteSupergroup.{0}) : CentralInvolution S.carrier where
  elt := S.parity
  mul_self := S.parity_mul_self
  comm k := Subgroup.mem_center_iff.1 S.parity_mem_center k

variable {K G : Type} [Group K] [Group G]

/-- A map that is an isomorphism of groups modulo central involutions. -/
structure IsIsoModulo (c : CentralInvolution K) (d : CentralInvolution G) (p : K → G) : Prop where
  map_mul (k l : K) : d.Congruent (p (k * l)) (p k * p l)
  congruent_iff {k l : K} : d.Congruent (p k) (p l) ↔ c.Congruent k l
  exists_congruent (a : G) : ∃ k, d.Congruent (p k) a

variable {S : FiniteSupergroup.{0}} {c : CentralInvolution K}

/-- A cocycle on a supergroup matches the scalars of a pentagonator over a group with a central
involution if they come from it by a map that is an isomorphism modulo the involutions. -/
def Matches (y : Supersimplex S.carrier) (x : AssociatorCochain c) (L : K → K → K → K → ℂˣ) :
    Prop :=
  ∃ (p : K → S.carrier) (i : K → ZMod 2), IsIsoModulo c (superInvolution S) p ∧
    IsDatum (pullback p y) i x L

theorem move_eq (z : ZMod 2) (g a : S.carrier) :
    move S z g a = (superInvolution S).shift z (a * g) := by
  obtain rfl | rfl := bit_cases z
  · simp [move]
  · simp [move, superInvolution, mul_assoc]

theorem IsIsoModulo.exists_shift_eq {p : K → S.carrier} (hp : IsIsoModulo c (superInvolution S) p)
    (e : ZMod 2) (k g : K) : ∃ e', p (c.shift e (k * g)) = move S e' (p g) (p k) := by
  obtain ⟨e', h⟩ := (hp.congruent_iff.2 (.shift e (k * g))).trans (hp.map_mul k g)
  exact ⟨e', h.trans (move_eq _ _ _).symm⟩

theorem IsInvariant.isShiftInvariant {y : Supersimplex S.carrier} (hy : IsInvariant (move S) y)
    {p : K → S.carrier} (hp : IsIsoModulo c (superInvolution S) p) :
    IsShiftInvariant c (pullback p y) where
  pullback_shift v f g := by
    choose e he using fun a => hp.exists_shift_eq (f a) (v a) g
    exact ⟨e, (congrArg (pullback · y) (funext he)).trans (hy.pullback_act _ e (p g))⟩

/-- **Every invariant cocycle on a supergroup has data.** -/
theorem IsInvariant.exists_matches (hS : S.IsFermionic) {y : Supersimplex S.carrier}
    (hy : IsInvariant (move S) y) : ∃ d : FermionDatum, Matches y d.cochain d.scalar := by
  obtain ⟨Q, _, t, e, he⟩ := (superInvolution S).exists_bitExtension hS
  let s (q : Q) : S.carrier := e ⟨q, 0⟩
  have hs (q : Q) (b : ZMod 2) : e ⟨q, b⟩ = (superInvolution S).shift b (s q) := by
    rw [← CentralInvolution.equiv_shift e he, BitExtension.shift_involution, zero_add]
  have hmul (q r : Q) : s (q * r) = (superInvolution S).shift (t.val q r) (s q * s r) := by
    have h : s q * s r = (superInvolution S).shift (t.val q r) (s (q * r)) := by
      rw [← hs, ← map_mul]
      exact congrArg e (BitExtension.ext rfl (by simp))
    rw [h, CentralInvolution.shift_shift, CharTwo.add_self_eq_zero, CentralInvolution.shift_zero]
  have hinv (a b d r : Q) : y.majorana (s (a * r)) (s (b * r)) (s (d * r)) =
      y.majorana (s a) (s b) (s d) := by
    rw [hmul, hmul, hmul, ← move_eq, ← move_eq, ← move_eq, hy.majorana]
  have hQ : Finite Q := Finite.of_injective s fun a b h =>
    congrArg BitExtension.elt (e.injective h)
  let n : BitCocycle Q :=
    { val := fun q r => y.majorana (s (q * r)) (s r) (s 1)
      closed := fun p q r => by
        have h := y.majorana_coboundary (s (p * (q * r))) (s (q * r)) (s r) (s 1)
        have h1 := hinv (p * q) q 1 r
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [one_mul, mul_assoc] at h1
        rw [mul_assoc]
        linear_combination h - h1 - (y.majorana (s (p * (q * r))) (s r) (s 1) +
          y.majorana (s (p * q)) (s q) (s 1)) * h2 }
  let p (k : BitExtension n) : S.carrier := s k.elt
  have hp : IsIsoModulo (BitExtension.involution n) (superInvolution S) p := by
    refine ⟨fun k l => ⟨_, hmul _ _⟩, fun {k l} => ?_, fun a =>
      ⟨⟨(e.symm a).elt, 0⟩, .symm ⟨(e.symm a).bit, ?_⟩⟩⟩
    · rw [BitExtension.congruent_iff]
      refine ⟨fun ⟨b, hb⟩ => ?_, fun h => .of_eq (congrArg s h)⟩
      exact congrArg (fun a : BitExtension t => a.elt) (e.injective (hb.trans (hs _ _).symm))
    · exact (e.apply_symm_apply a).symm.trans (hs _ _)
  have hz := hy.isShiftInvariant hp
  obtain ⟨x, L, h⟩ := hz.exists_isDatum (i := BitExtension.bit) (fun e k => by
    rw [BitExtension.shift_involution]) (by
    funext k l m
    have h := BitExtension.bit_mul (k * l⁻¹) (l * m⁻¹)
    have h1 := hinv (k.elt * m.elt⁻¹) (l.elt * m.elt⁻¹) 1 m.elt
    have h2 : (2 : ZMod 2) = 0 := rfl
    have h3 : n.val (k * l⁻¹).elt (l * m⁻¹).elt =
        y.majorana (s (k.elt * m.elt⁻¹)) (s (l.elt * m.elt⁻¹)) (s 1) := by
      simp [n, mul_assoc]
    have h4 : k * l⁻¹ * (l * m⁻¹) = k * m⁻¹ := by simp [mul_assoc]
    rw [h3, ← h1, h4, one_mul, inv_mul_cancel_right, inv_mul_cancel_right] at h
    change y.majorana (s k.elt) (s l.elt) (s m.elt) =
      (l * m⁻¹).bit + (k * m⁻¹).bit + (k * l⁻¹).bit
    linear_combination -h - ((k * l⁻¹).bit + (l * m⁻¹).bit) * h2)
  exact ⟨⟨BitExtension n, BitExtension.involution n, BitExtension.involution_ne_one, x, h.isCocycle,
    L, h.isPentagonScalar hz, h.isAssociahedronScalar⟩, p, BitExtension.bit, hp, h⟩

/-- Another trivialisation of the same twist. -/
def withSameTwist {ι : Type} (w : Supersimplex ι) (γ : ι → ι → ZMod 2)
    (h : twist γ = twist w.parity) : Supersimplex ι :=
  { w with
    parity := γ
    twistCocycle_eq := w.twistCocycle_eq.trans h.symm }

/-- **All data are those of an invariant cocycle on a supergroup.** -/
theorem FermionDatum.exists_matches (d : FermionDatum) :
    ∃ (S : FiniteSupergroup.{0}) (_ : S.IsFermionic) (y : Supersimplex S.carrier)
      (_ : IsInvariant (move S) y), (∀ a b, y.majorana a a b = 0 ∧ y.majorana a b b = 0) ∧
        Matches y d.cochain d.scalar := by
  obtain ⟨K, c, hc, x, hx, L, hL, hL'⟩ := d
  obtain ⟨Q, _, n, e, he⟩ := c.exists_bitExtension hc
  let s (q : Q) : K := e ⟨q, 0⟩
  have hs (q : Q) (b : ZMod 2) : e ⟨q, b⟩ = c.shift b (s q) := by
    rw [← CentralInvolution.equiv_shift e he, BitExtension.shift_involution, zero_add]
  have hmul (q r : Q) : s (q * r) = c.shift (n.val q r) (s q * s r) := by
    have h : s q * s r = c.shift (n.val q r) (s (q * r)) := by
      rw [← hs, ← map_mul]
      exact congrArg e (BitExtension.ext rfl (by simp))
    rw [h, CentralInvolution.shift_shift, CharTwo.add_self_eq_zero, CentralInvolution.shift_zero]
  have hQ : Finite Q := Finite.of_injective s fun a b h =>
    congrArg BitExtension.elt (e.injective h)
  have he' : e.symm c.elt = (BitExtension.involution n).elt := by rw [← he, e.symm_apply_apply]
  let j (k : K) : ZMod 2 := (e.symm k).bit
  let i (k : K) : ZMod 2 := j k + j 1
  have hi (b : ZMod 2) (k : K) : i (c.shift b k) = i k + b := by
    change (e.symm (c.shift b k)).bit + j 1 = _
    rw [CentralInvolution.equiv_shift e.symm he', BitExtension.shift_involution]
    exact add_right_comm _ _ _
  obtain ⟨z, h⟩ := exists_isDatum hx hL' hi
  have hz := h.isShiftInvariant hL
  have hinv (a b d r : Q) : twist z.parity (s (a * r)) (s (b * r)) (s (d * r)) =
      twist z.parity (s a) (s b) (s d) := by
    rw [hmul, hmul, hmul, hz.twist]
  let t : BitCocycle Q :=
    { val := fun q r => twist z.parity (s (q * r)) (s r) (s 1)
      closed := fun p q r => by
        have h := twist_closed z.parity (s (p * (q * r))) (s (q * r)) (s r) (s 1)
        have h1 := hinv (p * q) q 1 r
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [one_mul, mul_assoc] at h1
        rw [mul_assoc]
        linear_combination h - h1 - (twist z.parity (s (p * (q * r))) (s r) (s 1) +
          twist z.parity (s (p * q)) (s q) (s 1)) * h2 }
  let γ (a b : BitExtension t) : ZMod 2 := (a * b⁻¹).bit
  let v (a : BitExtension t) : K := s a.elt
  have hγ : twist γ = twist (pullback v z).parity := by
    funext a b d
    have h := BitExtension.bit_mul (a * b⁻¹) (b * d⁻¹)
    have h1 := hinv (a.elt * d.elt⁻¹) (b.elt * d.elt⁻¹) 1 d.elt
    have h2 : (2 : ZMod 2) = 0 := rfl
    have h3 : t.val (a * b⁻¹).elt (b * d⁻¹).elt =
        twist z.parity (s (a.elt * d.elt⁻¹)) (s (b.elt * d.elt⁻¹)) (s 1) := by
      simp [t, mul_assoc]
    have h4 : a * b⁻¹ * (b * d⁻¹) = a * d⁻¹ := by simp [mul_assoc]
    rw [h3, ← h1, h4, one_mul, inv_mul_cancel_right, inv_mul_cancel_right] at h
    change (b * d⁻¹).bit + (a * d⁻¹).bit + (a * b⁻¹).bit =
      twist z.parity (s a.elt) (s b.elt) (s d.elt)
    linear_combination h + ((a * b⁻¹).bit + (b * d⁻¹).bit) * h2
  let S : FiniteSupergroup.{0} :=
    { carrier := BitExtension t
      parity := (BitExtension.involution t).elt
      parity_mem_center := Subgroup.mem_center_iff.2 (BitExtension.involution t).comm
      parity_mul_self := (BitExtension.involution t).mul_self }
  let y : Supersimplex S.carrier := withSameTwist (pullback v z) γ hγ
  have hy : IsInvariant (move S) y := by
    refine ⟨fun {κ} u f g => ?_⟩
    let u' (a : κ) : BitExtension t := (BitExtension.involution t).shift (f a) (u a * g)
    have hu : (fun a => move S (f a) g (u a)) = u' := funext fun a => move_eq _ _ _
    rw [hu]
    obtain ⟨r, hr⟩ := hz.pullback_shift (fun a => v (u a))
      (fun a => n.val (BitExtension.elt (u a)) (BitExtension.elt g)) (v g)
    have hv (a : κ) : v (u' a) =
        c.shift (n.val (BitExtension.elt (u a)) (BitExtension.elt g)) (v (u a) * v g) := by
      change s ((BitExtension.involution t).shift (f a) (u a * g : BitExtension t)).elt = _
      rw [BitExtension.shift_involution]
      exact hmul _ _
    have hr' : pullback (fun a => v (u' a)) z = translate r (pullback (fun a => v (u a)) z) :=
      (congrArg (pullback · z) (funext hv)).trans hr
    refine Supersimplex.ext (funext fun a => funext fun b => ?_)
      (congrArg (·.majorana) hr' :)
      (congrArg (·.fermion) hr' :)
      (congrArg (·.phase) hr' :)
    · change (u' a * (u' b)⁻¹).bit = (u a * (u b)⁻¹ : BitExtension t).bit + (f a + f b)
      rw [IsDatum.shift_mul_inv_shift, BitExtension.shift_involution]
  let p (k : K) : BitExtension t := ⟨(e.symm k).elt, 0⟩
  have hp (k : K) : k = c.shift (j k) (v (p k) * 1) := by
    rw [mul_one]
    exact (e.apply_symm_apply k).symm.trans (hs _ _)
  obtain ⟨r, hr⟩ := hz.pullback_shift (fun k => v (p k)) j 1
  have hr' : z = translate r (pullback (fun k => v (p k)) z) :=
    (congrArg (pullback · z) (funext hp)).trans hr
  refine ⟨S, BitExtension.involution_ne_one, y, hy, fun a b => ?_, p, i,
    ⟨fun k l => ?_, fun {k l} => ?_, fun a => ⟨e ⟨BitExtension.elt a, 0⟩, ?_⟩⟩,
    h.congr ?_ (congrArg (·.majorana) hr' :).symm
      (congrArg (·.fermion) hr' :).symm (congrArg (·.phase) hr' :).symm⟩
  · have h1 : z.majorana = twist (stepBit i) := h.majorana
    have h2 : ∀ k, stepBit i k k = 0 := fun k => by
      rw [stepBit, mul_inv_cancel]
      exact CharTwo.add_self_eq_zero _
    change z.majorana (v a) (v a) (v b) = 0 ∧ z.majorana (v a) (v b) (v b) = 0
    rw [h1]
    exact twist_self h2 _ _
  · exact BitExtension.congruent_iff.2 (congrArg BitExtension.elt (map_mul e.symm k l) :)
  · rw [← CentralInvolution.congruent_map_iff e.symm he', BitExtension.congruent_iff]
    exact BitExtension.congruent_iff (k := p k)
  · exact BitExtension.congruent_iff.2
      (congrArg BitExtension.elt (e.symm_apply_apply ⟨BitExtension.elt a, 0⟩) :)
  · refine Eq.trans (congrArg (fun w a b d => w (p a) (p b) (p d)) hγ) ?_
    refine Eq.trans ?_ (congrArg (fun w : Supersimplex K => twist w.parity) hr').symm
    exact (twist_add _ _).symm

end FurtherProofs.EmergentFermions
