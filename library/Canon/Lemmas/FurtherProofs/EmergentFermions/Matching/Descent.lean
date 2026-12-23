import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.CentralComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Central
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Cover

/-!
# Comparisons over a double cover as changes of a cocycle

Let the data of two cocycles on supergroups compare over a double cover, and let the deck
transformation pass the comparison. Then the supergroups are isomorphic, and after changes that keep
its class one cocycle differs from the other by cochains on the supergroup that fermion parity
passes.
-/

open CategoryTheory Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {G K : Type} [Group G] [Group K]

theorem IsDatum.twist_one {c : CentralInvolution K} {z : Supersimplex K} {i : K → ZMod 2}
    {x : AssociatorCochain c} {L : K → K → K → K → ℂˣ} (h : IsDatum z i x L) (hz : IsNormalised z)
    (k : K) : x.twist 1 k = 0 := by
  rw [h.twist 1 k 1]
  simp [twist_self hz.parity, hz.majorana]

theorem IsDatum.bit_one {c : CentralInvolution K} {z : Supersimplex K} {i : K → ZMod 2}
    {x : AssociatorCochain c} {L : K → K → K → K → ℂˣ} (h : IsDatum z i x L)
    (hz : IsNormalised z) : i 1 = 0 := by
  have h1 := h.stepBit_self hz 1
  rwa [stepBit, mul_inv_cancel] at h1

/-- The twists of a comparison that a deck transformation passes come from the quotient. -/
theorem AreComparable.exists_twist {c : CentralInvolution K} {c' u : CentralInvolution G}
    {π : G →* K} {hc : π c'.elt = c.elt} (hπ : Function.Surjective π)
    (hu : ∀ g, π g = 1 ↔ g = 1 ∨ g = u.elt) {x x' : AssociatorCochain c}
    {L L' : G → G → G → G → ℂˣ} {r : G → ZMod 2} {q : G → G → ZMod 2} {R : G → G → G → ℂˣ}
    (h : AreComparable (x.pullback π hc) L (x'.pullback π hc) L' r q R)
    (hx : ∀ k, x.twist 1 k = 0) (hx' : ∀ k, x'.twist 1 k = 0) (hq : ∀ g, q u.elt g = q g u.elt) :
    ∃ t : K → ZMod 2, (∀ g, t (π g) = r g) ∧ (∀ e k, t (c.shift e k) = t k) ∧ t 1 = 0 := by
  obtain ⟨r, rfl, rfl, h, -⟩ := h
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hu' : π u.elt = 1 := (hu _).2 (.inr rfl)
  have h₁ : r.twist 1 = 0 := by
    have h := h.twist 1 1
    change x.twist (π 1) (π 1) + _ = x'.twist (π 1) (π 1) + _ at h
    rw [map_one, hx, hx', mul_one] at h
    linear_combination h + r.twist 1 * h2
  have h₂ : r.twist u.elt = 0 := by
    have h3 := r.charge_shift 0 1 u.elt 1
    have h4 := r.charge_shift 1 0 1 u.elt
    rw [c'.shift_zero] at h3 h4
    rw [hq, h4, hq] at h3
    linear_combination -h3
  have h₃ (g) : r.twist (u.elt * g) = r.twist g := by
    have h := h.twist u.elt g
    change x.twist (π _) _ + _ = x'.twist (π _) _ + _ at h
    rw [hu', hx, hx', h₂] at h
    linear_combination h
  choose s hs using hπ
  have h₄ (g) : r.twist (s (π g)) = r.twist g := by
    have h : π (s (π g) * g⁻¹) = 1 := by rw [map_mul, map_inv, hs, mul_inv_cancel]
    obtain h | h := (hu _).1 h
    · rw [mul_inv_eq_one.1 h]
    · rw [mul_inv_eq_iff_eq_mul.1 h, h₃]
  refine ⟨fun k => r.twist (s k), h₄, fun e k => ?_, ?_⟩
  · have h5 := h₄ (c'.shift e (s k))
    rwa [CentralInvolution.map_shift π hc, hs, r.twist_shift] at h5
  · have h5 := h₄ 1
    rwa [map_one, h₁] at h5

variable {S : FiniteSupergroup.{0}}

/-- Cochains on a double cover that the involution keeps are cochains on the quotient. -/
theorem exists_eq_rephase_gauge {c u : CentralInvolution G} {φ : G →* S.carrier}
    (hφ : Function.Surjective φ) (hφ₁ : φ u.elt = S.parity)
    (hφ₂ : ∀ g h, φ g = φ h → c.Congruent g h) {a : G → G → ZMod 2}
    (ha : ∀ e e' g h, a (c.shift e g) (c.shift e' h) = a g h) (ha' : ∀ g, a u.elt g = a g u.elt)
    {F : G → G → G → ℂˣ}
    (hF : ∀ e₀ e₁ e₂ g h k, F (c.shift e₀ g) (c.shift e₁ h) (c.shift e₂ k) = F g h k)
    {κ : G → Additive ℂˣ} (hκ : ∀ e g, κ (c.shift e g) = κ g)
    (h : IsCentralTriple u (fun g h k => .ofMul (F g h k)) κ) {x y : Supersimplex S.carrier}
    (hxy : pullback φ x = rephase (fun a₀ a₁ a₂ a₃ => F (a₀ * a₁⁻¹) (a₁ * a₂⁻¹) (a₂ * a₃⁻¹))
      (gauge (homogeneousPair a) 0 (pullback φ y))) :
    ∃ (q : S.carrier → S.carrier → ZMod 2)
      (f : S.carrier → S.carrier → S.carrier → Additive ℂˣ) (κ' : S.carrier → Additive ℂˣ),
      (∀ s, q S.parity s = q s S.parity) ∧ IsCentralTriple (superInvolution S) f κ' ∧
        x = rephase (fun a b c d => (f (a * b⁻¹) (b * c⁻¹) (c * d⁻¹)).toMul)
          (gauge (fun a b c => q (a * b⁻¹) (b * c⁻¹)) 0 y) := by
  choose σ hσ using hφ
  have ha₀ {g g' h h'} (hg : c.Congruent g g') (hh : c.Congruent h h') : a g h = a g' h' := by
    obtain ⟨e, rfl⟩ := hg
    obtain ⟨e', rfl⟩ := hh
    exact ha ..
  have hF₀ {g g' h h' k k'} (hg : c.Congruent g g') (hh : c.Congruent h h')
      (hk : c.Congruent k k') : F g h k = F g' h' k' := by
    obtain ⟨e, rfl⟩ := hg
    obtain ⟨e', rfl⟩ := hh
    obtain ⟨e'', rfl⟩ := hk
    exact hF ..
  have hu : c.Congruent (σ S.parity) u.elt := hφ₂ _ _ ((hσ _).trans hφ₁.symm)
  have rfl' (s) : c.Congruent (σ s) (σ s) := .of_eq rfl
  have hσ' (a b) : c.Congruent (σ a * (σ b)⁻¹) (σ (a * b⁻¹)) :=
    hφ₂ _ _ (by rw [map_mul, map_inv, hσ, hσ, hσ])
  have hy (y : Supersimplex S.carrier) : pullback σ (pullback φ y) = y :=
    congrArg (pullback · y) (funext hσ)
  refine ⟨fun s t => a (σ s) (σ t), fun r s t => .ofMul (F (σ r) (σ s) (σ t)), fun s => κ (σ s),
    fun s => ?_, fun s t => ?_, ?_⟩
  · exact (ha₀ hu (rfl' s)).trans ((ha' _).trans (ha₀ (rfl' s) hu).symm)
  · obtain ⟨e, he⟩ := hφ₂ (σ (s * t)) (σ s * σ t) (by rw [map_mul, hσ, hσ, hσ])
    change Additive.ofMul (F (σ S.parity) _ _) - .ofMul (F _ (σ S.parity) _) +
      .ofMul (F _ _ (σ S.parity)) = κ (σ s) + κ (σ t) - κ (σ (s * t))
    rw [hF₀ hu (rfl' s) (rfl' t), hF₀ (rfl' s) hu (rfl' t), hF₀ (rfl' s) (rfl' t) hu, he, hκ]
    exact h _ _
  · refine (hy x).symm.trans ((congrArg (pullback σ) hxy).trans ?_)
    change rephase (fun a₀ a₁ a₂ a₃ => F (σ a₀ * (σ a₁)⁻¹) (σ a₁ * (σ a₂)⁻¹) (σ a₂ * (σ a₃)⁻¹))
      (gauge (fun a₀ a₁ a₂ => a (σ a₀ * (σ a₁)⁻¹) (σ a₁ * (σ a₂)⁻¹)) 0
        (pullback σ (pullback φ y))) = _
    simp only [hy, ha₀ (hσ' _ _) (hσ' _ _), hF₀ (hσ' _ _) (hσ' _ _) (hσ' _ _), toMul_ofMul]

variable {T : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}
  {δ : T.carrier → T.carrier → ZMod 2}

section Cover

variable {c : CentralInvolution K} {c' u : CentralInvolution G} {π : G →* K}
  {hc : π c'.elt = c.elt} (hπ : Function.Surjective π) (hu : ∀ g, π g = 1 ↔ g = 1 ∨ g = u.elt)
  {p : K → S.carrier} {p' : K → T.carrier} (hp : IsIsoModulo c (superInvolution S) p)
  (hp' : IsIsoModulo c (superInvolution T) p') {i i' : K → ZMod 2} {X X' : AssociatorCochain c}
  {L L' : K → K → K → K → ℂˣ} {x : GroupCocycle S γ} {y : GroupCocycle T δ}
  (h : IsDatum (pullback p x.val) i X L) (h' : IsDatum (pullback p' y.val) i' X' L')
  {r : G → ZMod 2} {q : G → G → ZMod 2} {R : G → G → G → ℂˣ} {κ : G → Additive ℂˣ}
include hπ hu hp' h h'

/-- A change of one cocycle makes the twists of a comparison trivial. -/
theorem exists_areComparable_zero
    (E : AreComparable (X.pullback π hc) (fun k l m n => L (π k) (π l) (π m) (π n))
      (X'.pullback π hc) (fun k l m n => L' (π k) (π l) (π m) (π n)) r q R)
    (hq : ∀ g, q u.elt g = q g u.elt) (hR : IsCentralTriple u (fun g h k => .ofMul (R g h k)) κ) :
    ∃ (δ' : T.carrier → T.carrier → ZMod 2) (y' : GroupCocycle T δ'), y'.cls = y.cls ∧
      ∃ X₁ L₁ q₁ R₁, IsDatum (pullback p' y'.val) i X₁ L₁ ∧
        AreComparable (X.pullback π hc) (fun k l m n => L (π k) (π l) (π m) (π n))
          (X₁.pullback π hc) (fun k l m n => L₁ (π k) (π l) (π m) (π n)) 0 q₁ R₁ ∧
            IsCentralPair u q₁ ∧ IsCentralTriple u (fun g h k => .ofMul (R₁ g h k)) κ := by
  have hn := x.isNormalised.pullback p
  have hn' := y.isNormalised.pullback p'
  have hu' : π u.elt = 1 := (hu _).2 (.inr rfl)
  obtain ⟨t, ht, ht', ht₁⟩ := E.exists_twist hπ hu (h.twist_one hn) (h'.twist_one hn') hq
  obtain rfl : (fun g => t (π g)) = r := funext ht
  obtain ⟨δ', y₁, hy₁, X₁, L₁, h₁, a₁, S₁, c₁, n₁⟩ :=
    y.exists_datum hp' h' h.bit_shift (h.bit_one hn) ht' ht₁
  have E₁ := E.trans (c₁.pullback π hc)
  have h0 : ((fun g => t (π g)) + fun g => t (π g)) = 0 :=
    funext fun _ => CharTwo.add_self_eq_zero _
  rw [h0] at E₁
  refine ⟨δ', y₁, hy₁, X₁, L₁, _, _, h₁, E₁, ?_, hR.trans ?_ n₁ hu'⟩
  · refine E₁.isCentralPair hu' (h.isNormal hn) (h₁.isNormal (y₁.isNormalised.pullback p'))
      fun g => ?_
    simp [n₁.charge, hu', hq]
  · exact E.isCentralPair hu' (h.isNormal hn) (h'.isNormal hn') hq

include hp

/-- Cocycles whose data compare over a double cover differ by changes on the supergroup. -/
theorem exists_groupCocycle_of_areComparable {m : G → ZMod 2}
    (hm : ∀ g h, m (g * h) = m g + m h + X.twist (π g) (π h)) (hmu : m u.elt = 1)
    (hmc : m c'.elt = 1)
    (E : AreComparable (X.pullback π hc) (fun k l m n => L (π k) (π l) (π m) (π n))
      (X'.pullback π hc) (fun k l m n => L' (π k) (π l) (π m) (π n)) r q R)
    (hq : ∀ g, q u.elt g = q g u.elt) (hκ : ∀ e g, κ (c'.shift e g) = κ g)
    (hR : IsCentralTriple u (fun g h k => .ofMul (R g h k)) κ) :
    ∃ (e : FiniteSupergroup.Iso S T) (y' : GroupCocycle S γ) (q : S.carrier → S.carrier → ZMod 2)
      (f : S.carrier → S.carrier → S.carrier → Additive ℂˣ) (κ' : S.carrier → Additive ℂˣ),
      y'.cls = (supercohomologyFour.map (classifyingMap ⟨e.1.toMonoidHom, e.2⟩).op).hom y.cls ∧
        (∀ s, q S.parity s = q s S.parity) ∧ IsCentralTriple (superInvolution S) f κ' ∧
          x.val = rephase (fun a b c d => (f (a * b⁻¹) (b * c⁻¹) (c * d⁻¹)).toMul)
            (gauge (fun a b c => q (a * b⁻¹) (b * c⁻¹)) 0 y'.val) := by
  have hn := x.isNormalised.pullback p
  have hu' : π u.elt = 1 := (hu _).2 (.inr rfl)
  obtain ⟨δ', y₁, hy₁, X₁, L₁, q₁, R₁, h₁, E₁, hq₁, hR₁⟩ :=
    exists_areComparable_zero hπ hu hp' h h' E hq hR
  obtain ⟨hF, hf, hph⟩ := E₁.eq_rephase_gauge (h.pullback π hc) (h₁.pullback π hc)
    ((y₁.isInvariant.isShiftInvariant hp').pullback π hc)
  have hR₂ := hR₁.gaugeScalar hq₁ (y₁.isNormalised.pullback p') (h.stepBit_self hn) hu'
  have hr : ∀ k l, X.twist k l = X₁.twist k l := by
    obtain ⟨r, hr, -, h2, -⟩ := id E₁
    refine hπ.forall₂.2 fun g h => ?_
    have h3 := h2.twist g h
    rw [hr] at h3
    exact add_right_cancel (h3.trans (congrArg _ (add_zero 0)))
  obtain ⟨e, he, hep⟩ := x.isInvariant.exists_iso y₁.isInvariant hp hp' (by
    funext k l m
    have h2 := (h.twist_apply k l m).symm.trans ((hr _ _).trans (h₁.twist_apply k l m))
    rwa [h.majorana, h₁.majorana, add_left_inj] at h2)
  obtain ⟨y₂, hy₂, hy₂'⟩ := exists_cls_comap ⟨e.1.toMonoidHom, e.2⟩ y₁
  obtain rfl : (fun a b => δ' (e.1 a) (e.1 b)) = γ :=
    (congrArg (fun δ a b => δ (e.1 a) (e.1 b)) y₁.parity_eq).symm.trans (he.trans x.parity_eq)
  obtain ⟨φ, hφ, hφu, hφ₂, hφp⟩ := x.isInvariant.exists_hom (x.isNormalised.parity 1) hp hπ hc
    hu (b := fun g => m g + i (π g)) (fun g k => by
      have h2 := h.twist (π g) (π k) 1
      have h3 := h.bit_add (π g) (π k)
      have h4 : (2 : ZMod 2) = 0 := rfl
      rw [mul_one, ← h3, ← map_mul] at h2
      rw [hm, h2]
      linear_combination i (π (g * k)) * h4) (by rw [hmu, hu', h.bit_one hn, add_zero]) (by
      have h2 := h.bit_shift 1 1
      rw [c.shift_one, mul_one, h.bit_one hn, zero_add] at h2
      rw [hmc, hc, h2]
      rfl)
  obtain ⟨q', f, κ', k₁, k₂, k₃⟩ := exists_eq_rephase_gauge (x := x.val) (y := y₂.val) hφ hφu hφ₂
    E₁.charge_shift hq₁.comm hF hκ hR₂ (by
      obtain ⟨f₁, hf₁⟩ := x.isInvariant.exists_pullback_eq hφp
      obtain ⟨f₂, hf₂⟩ := y₁.isInvariant.exists_pullback_eq fun g =>
        ((CentralInvolution.congruent_map_iff e.1 e.2).2 (hφp g)).trans (hep (π g))
      have hy : pullback φ y₂.val = translate f₂ (pullback π (pullback p' y₁.val)) :=
        (congrArg (pullback φ) hy₂).trans hf₂
      refine Supersimplex.ext ?_ ?_ ?_ ?_
      · exact congrArg (fun δ a b => δ (φ a) (φ b)) (x.parity_eq.trans y₂.parity_eq.symm)
      · exact (congrArg (·.majorana) hf₁).trans ((h.pullback π hc).majorana.trans
          ((h₁.pullback π hc).majorana.symm.trans (congrArg (·.majorana) hy).symm))
      · rw [hy, gauge_translate]
        exact (congrArg (·.fermion) hf₁).trans hf
      · rw [hy, gauge_translate]
        exact (congrArg (·.phase) hf₁).trans hph)
  exact ⟨e, y₂, q', f, κ', hy₂'.trans (by rw [hy₁]), k₁, k₂, k₃⟩

end Cover

/-- Two quotients of a group with the same kernel are isomorphic. -/
theorem exists_equiv_comp {K' : Type} [Group K'] {f : G →* K} {f' : G →* K'}
    (hf : Function.Surjective f) (hf' : Function.Surjective f') (h : ∀ g, f g = 1 ↔ f' g = 1) :
    ∃ e : K ≃* K', ∀ g, e (f g) = f' g := by
  let e := f.liftOfSurjective hf ⟨f', fun g => (h g).1⟩
  have he (g) : e (f g) = f' g := MonoidHom.liftOfRightInverse_comp_apply ..
  refine ⟨MulEquiv.ofBijective e ⟨(injective_iff_map_eq_one e).2 (hf.forall.2 fun g hg => ?_),
    fun k => ?_⟩, he⟩
  · exact (h g).2 ((he g).symm.trans hg)
  · obtain ⟨g, rfl⟩ := hf' k
    exact ⟨f g, he g⟩

/-- **Cocycles whose data compare over a double cover differ by changes on the supergroup.** -/
theorem FermionDatum.CentralComparison.exists_groupCocycle {x : GroupCocycle S γ}
    {y : GroupCocycle T δ} {d d' : FermionDatum} (E : d.CentralComparison d')
    (hd : Matches x.val d.cochain d.scalar) (hd' : Matches y.val d'.cochain d'.scalar) :
    ∃ (e : FiniteSupergroup.Iso S T) (y' : GroupCocycle S γ) (q : S.carrier → S.carrier → ZMod 2)
      (f : S.carrier → S.carrier → S.carrier → Additive ℂˣ) (κ : S.carrier → Additive ℂˣ),
      y'.cls = (supercohomologyFour.map (classifyingMap ⟨e.1.toMonoidHom, e.2⟩).op).hom y.cls ∧
        (∀ s, q S.parity s = q s S.parity) ∧ IsCentralTriple (superInvolution S) f κ ∧
          x.val = rephase (fun a b c d => (f (a * b⁻¹) (b * c⁻¹) (c * d⁻¹)).toMul)
            (gauge (fun a b c => q (a * b⁻¹) (b * c⁻¹)) 0 y'.val) := by
  obtain ⟨p, i, hp, h⟩ := hd
  obtain ⟨p', i', hp', h'⟩ := hd'
  obtain ⟨G, c, u, π, π', hπ, hπ', hu, hu', hc, hc', m, hm, hmu, hmc, r, hr, R, hR, hR', hq, κ, hκ,
    hκ'⟩ := E
  obtain ⟨f, hf⟩ := exists_equiv_comp hπ hπ' fun g => (hu g).trans (hu' g).symm
  obtain rfl : f.toMonoidHom.comp π = π' := MonoidHom.ext hf
  have hf' : f d.involution.elt = d'.involution.elt := by
    rw [← hc, ← hc']
    rfl
  exact exists_groupCocycle_of_areComparable hπ hu hp (hp'.comp_left f hf') h
    (h'.pullback f.toMonoidHom hf') hm hmu hmc ⟨r, rfl, rfl, hr, hR, hR'⟩ hq
    (κ := fun g => .ofMul (κ g)) (fun e g => congrArg _ (hκ e g)) fun g g' => by
      have h1 := congrArg Additive.ofMul (hκ' g g')
      simp only [ofMul_mul] at h1
      linear_combination (norm := module) h1

end FurtherProofs.EmergentFermions
