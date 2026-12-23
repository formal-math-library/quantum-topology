import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Descent

/-!
# Data that compare have one class

If the data of two cocycles on supergroups compare along an isomorphism of their groups, then the
supergroups are isomorphic, and the isomorphism carries the class of one cocycle to that of the
other.
-/

open CategoryTheory Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {K : Type} [Group K] {c : CentralInvolution K} {S T : FiniteSupergroup.{0}}
  {γ : S.carrier → S.carrier → ZMod 2} {δ : T.carrier → T.carrier → ZMod 2}

/-- Cocycles on one supergroup whose layers on a group differ by coboundaries have one class. -/
theorem GroupCocycle.cls_eq_of_rephase_gauge {x y : GroupCocycle S γ} {p : K → S.carrier}
    (hp : IsIsoModulo c (superInvolution S) p) {k : K → K → K → ZMod 2}
    (hk : ∀ e₀ e₁ e₂ a₀ a₁ a₂ g, k (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
      (c.shift e₂ (a₂ * g)) = k a₀ a₁ a₂) {F : K → K → K → K → ℂˣ}
    (hF : ∀ e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g, F (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
      (c.shift e₂ (a₂ * g)) (c.shift e₃ (a₃ * g)) = F a₀ a₁ a₂ a₃)
    (h₁ : (pullback p x.val).majorana = (pullback p y.val).majorana)
    (h₂ : (pullback p x.val).fermion = (rephase F (gauge k 0 (pullback p y.val))).fermion)
    (h₃ : (pullback p x.val).phase = (rephase F (gauge k 0 (pullback p y.val))).phase) :
    x.cls = y.cls := by
  obtain ⟨q, hq, hpq, -⟩ := hp.exists_inverse
  obtain ⟨f, hf⟩ := x.isInvariant.exists_pullback_eq (v := fun a => a) hpq
  obtain ⟨f', hf'⟩ := y.isInvariant.exists_pullback_eq (v := fun a => a) hpq
  have hk' (e₀ e₁ e₂ g a₀ a₁ a₂) : k (q (move S e₀ g a₀)) (q (move S e₁ g a₁))
      (q (move S e₂ g a₂)) = k (q a₀) (q a₁) (q a₂) :=
    hq.apply_move (f := fun v : Fin 3 → K => k (v 0) (v 1) (v 2)) (fun e v g => hk _ _ _ _ _ _ _)
      ![e₀, e₁, e₂] g ![a₀, a₁, a₂]
  have hF' (e₀ e₁ e₂ e₃ g a₀ a₁ a₂ a₃) : F (q (move S e₀ g a₀)) (q (move S e₁ g a₁))
      (q (move S e₂ g a₂)) (q (move S e₃ g a₃)) = F (q a₀) (q a₁) (q a₂) (q a₃) :=
    hq.apply_move (f := fun v : Fin 4 → K => F (v 0) (v 1) (v 2) (v 3))
      (fun e v g => hF _ _ _ _ _ _ _ _ _) ![e₀, e₁, e₂, e₃] g ![a₀, a₁, a₂, a₃]
  have hy := y.isInvariant.gauge (k := fun a b d => k (q a) (q b) (q d)) hk'
  have hy' := hy.rephase (F := fun a b d e => F (q a) (q b) (q d) (q e)) hF'
  have hx : x.val = rephase (fun a b d e => F (q a) (q b) (q d) (q e))
      (gauge (fun a b d => k (q a) (q b) (q d)) 0 y.val) := by
    have hr : rephase (fun a b d e => F (q a) (q b) (q d) (q e))
        (gauge (fun a b d => k (q a) (q b) (q d)) 0 (pullback q (pullback p y.val))) =
        translate f' (rephase (fun a b d e => F (q a) (q b) (q d) (q e))
          (gauge (fun a b d => k (q a) (q b) (q d)) 0 y.val)) :=
      (congrArg (fun z => rephase _ (gauge _ 0 z)) hf').trans
        ((congrArg (rephase _) (gauge_translate _ _ _ _)).trans rfl)
    refine Supersimplex.ext (x.parity_eq.trans y.parity_eq.symm) ?_ ?_ ?_
    · refine (congrArg (·.majorana) hf :).symm.trans (Eq.trans ?_ (congrArg (·.majorana) hf' :))
      exact congrArg (fun m a b d => m (q a) (q b) (q d)) h₁
    · refine (congrArg (·.fermion) hf :).symm.trans (Eq.trans ?_ (congrArg (·.fermion) hr :))
      exact congrArg (fun m a b d e => m (q a) (q b) (q d) (q e)) h₂
    · refine (congrArg (·.phase) hf :).symm.trans (Eq.trans ?_ (congrArg (·.phase) hr :))
      exact congrArg (fun m a b d e r => m (q a) (q b) (q d) (q e) (q r)) h₃
  exact GroupCocycle.cls_congr hy' hx ((hy.cls_rephase hF').trans (y.isInvariant.cls_gauge hk'))

/-- **Data that compare belong to classes that agree**, up to an isomorphism of the supergroups. -/
theorem FermionDatum.Comparison.exists_iso {x : GroupCocycle S γ} {y : GroupCocycle T δ}
    {d d' : FermionDatum} (E : d.Comparison d') (hd : Matches x.val d.cochain d.scalar)
    (hd' : Matches y.val d'.cochain d'.scalar) :
    ∃ e : FiniteSupergroup.Iso S T,
      (supercohomologyFour.map (classifyingMap ⟨e.1.toMonoidHom, e.2⟩).op).hom y.cls = x.cls := by
  obtain ⟨p, i, hp, h⟩ := hd
  obtain ⟨p', i', hp', h'⟩ := hd'
  obtain ⟨f, hf, r, hr, R, hR, hR'⟩ := E
  replace hp' := hp'.comp_left f hf
  replace h' := h'.pullback f.toMonoidHom hf
  have hn := x.isNormalised.pullback p
  have hn' := y.isNormalised.pullback (p' ∘ f)
  have h₁ : r.twist 1 = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    have h3 := hr.twist 1 1
    rw [h.twist_one hn, h'.twist_one hn', mul_one] at h3
    linear_combination h3 + r.twist 1 * h2
  obtain ⟨δ', y₁, hy₁, X₁, L₁, h₂, a₁, S₁, c₁, -⟩ :=
    y.exists_datum hp' h' h.bit_shift (h.bit_one hn) r.twist_shift h₁
  have E₁ := AreComparable.trans ⟨r, rfl, rfl, hr, hR, hR'⟩ c₁
  have h0 : r.twist + r.twist = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  rw [h0] at E₁
  obtain ⟨hF, h₃, h₄⟩ := E₁.eq_rephase_gauge h h₂ (y₁.isInvariant.isShiftInvariant hp')
  have ht : ∀ k l, d.cochain.twist k l = X₁.twist k l := by
    obtain ⟨r, hr, -, h2, -⟩ := id E₁
    intro k l
    have h3 := h2.twist k l
    rw [hr] at h3
    exact add_right_cancel (h3.trans (congrArg _ (add_zero 0)))
  obtain ⟨e, he, hep⟩ := x.isInvariant.exists_iso y₁.isInvariant hp hp' (by
    funext k l m
    have h3 := (h.twist_apply k l m).symm.trans ((ht _ _).trans (h₂.twist_apply k l m))
    rwa [h.majorana, h₂.majorana, add_left_inj] at h3)
  obtain ⟨y₂, hy₂, hy₂'⟩ := exists_cls_comap ⟨e.1.toMonoidHom, e.2⟩ y₁
  obtain rfl : (fun a b => δ' (e.1 a) (e.1 b)) = γ :=
    (congrArg (fun δ a b => δ (e.1 a) (e.1 b)) y₁.parity_eq).symm.trans (he.trans x.parity_eq)
  refine ⟨e, ?_⟩
  rw [← hy₁, ← hy₂']
  obtain ⟨g, hg⟩ := y₁.isInvariant.exists_pullback_eq hep
  have hg' : pullback p y₂.val = translate g (pullback (p' ∘ f) y₁.val) :=
    (congrArg (pullback p) hy₂).trans hg
  have hr (k : d.group → d.group → d.group → ZMod 2)
      (F : d.group → d.group → d.group → d.group → ℂˣ) :
      rephase F (gauge k 0 (pullback p y₂.val)) =
        translate g (rephase F (gauge k 0 (pullback (p' ∘ f) y₁.val))) := by
    rw [hg', gauge_translate]
    rfl
  refine (GroupCocycle.cls_eq_of_rephase_gauge hp (fun e₀ e₁ e₂ a₀ a₁ a₂ g => ?_)
    (fun e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g => ?_) (h.majorana.trans (h₂.majorana.symm.trans
      (congrArg (·.majorana) hg' :).symm)) (h₃.trans (congrArg (·.fermion) (hr _ _) :).symm)
      (h₄.trans (congrArg (·.phase) (hr _ _) :).symm)).symm
  · simp only [homogeneousPair, IsDatum.shift_mul_inv_shift, E₁.charge_shift]
  · simp only [IsDatum.shift_mul_inv_shift, hF]

end FurtherProofs.EmergentFermions
