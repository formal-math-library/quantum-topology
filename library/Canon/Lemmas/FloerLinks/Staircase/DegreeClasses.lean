/-
Homology classes of one degree in blocks of a graded full knot complex.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Staircase

/-!
# Classes of one degree in blocks

Let `D` be a differential on the span of the basis elements `[x, a]` that lowers the degree
`M x + 2 a` by one.  A set of basis elements has a class of degree `d` when some cycle of the
block on it, supported in degree `d`, does not bound in the block.  When a block is the union of
a sub block and a quotient block of which one is acyclic, a class of the union is one of the other
part, and when the union is acyclic a class of the quotient gives one of the sub block in one
degree lower.

## Main results

* `FloerLinks.Staircase.HasClass.unique`: one degree when the homology has dimension one.
* `FloerLinks.Staircase.HasClass.to_sub`, `FloerLinks.Staircase.HasClass.to_quotient`,
  `FloerLinks.Staircase.HasClass.connecting`: the three transfers.
-/

namespace FloerLinks.Staircase

open Finsupp Module FloerAnalysis HeegaardFloer KnotFloer

variable {G : Type*}

/-- The degree `M x + 2 a` of the basis element `[x, a]`. -/
def degree (M : G → ℤ) (p : G × ℤ) : ℤ := M p.1 + 2 * p.2

/-- The chain `v` is supported on `P`. -/
def IsOn (P : Set (G × ℤ)) (v : G × ℤ →₀ ZMod 2) : Prop := ∀ p, v p ≠ 0 → p ∈ P

/-- The chain `v` of `P` bounds in the block of `D` on `P`. -/
def Bounds (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (P : Set (G × ℤ))
    (v : G × ℤ →₀ ZMod 2) : Prop :=
  ∃ y, IsOn P y ∧ ∀ q ∈ P, D y q = v q

/-- Every cycle of the block of `D` on `P` bounds. -/
def IsAcyclic (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (P : Set (G × ℤ)) : Prop :=
  ∀ v, IsOn P v → (∀ q ∈ P, D v q = 0) → Bounds D P v

/-- Some cycle of degree `d` of the block of `D` on `P` does not bound. -/
def HasClass (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (M : G → ℤ)
    (P : Set (G × ℤ)) (d : ℤ) : Prop :=
  ∃ v, IsOn {p | p ∈ P ∧ degree M p = d} v ∧ (∀ q ∈ P, D v q = 0) ∧ ¬Bounds D P v

/-- The basis elements translated into `P`. -/
def translated (P : Set (G × ℤ)) : Set (G × ℤ) := {p | (p.1, p.2 + 1) ∈ P}

variable {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {M : G → ℤ}
  {P S Q : Set (G × ℤ)} {d : ℤ} {v : G × ℤ →₀ ZMod 2}

/-- A coefficient of an image comes from a basis element of the chain. -/
theorem exists_apply_ne_zero {v : G × ℤ →₀ ZMod 2} {q : G × ℤ} (h : D v q ≠ 0) :
    ∃ p, v p ≠ 0 ∧ D (single p 1) q ≠ 0 := by
  by_contra hne
  push Not at hne
  refine h ?_
  rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  show D (single p (v p)) q = 0
  rw [← smul_single_one p (v p), map_smul, Finsupp.smul_apply,
    hne p (Finsupp.mem_support_iff.1 hp), smul_zero]

/-- An image vanishes at a basis element that no element of the chain reaches. -/
theorem apply_eq_zero {v : G × ℤ →₀ ZMod 2} {q : G × ℤ}
    (h : ∀ p, v p ≠ 0 → D (single p 1) q = 0) : D v q = 0 := by
  by_contra hne
  obtain ⟨p, hp, hpq⟩ := exists_apply_ne_zero hne
  exact hpq (h p hp)

/-- Chains on a smaller set are chains on a larger one. -/
theorem IsOn.mono (h : IsOn S v) (hSP : S ⊆ P) : IsOn P v := fun p hp => hSP (h p hp)

/-- The sum of two chains on a set is one. -/
theorem IsOn.add {w : G × ℤ →₀ ZMod 2} (h : IsOn P v) (h' : IsOn P w) : IsOn P (v + w) :=
  fun p hp => by
    by_cases hv : v p = 0
    · exact h' p (by simpa [hv] using hp)
    · exact h p hv

/-- A chain off a set vanishes there. -/
theorem IsOn.eq_zero (h : IsOn P v) {p : G × ℤ} (hp : p ∉ P) : v p = 0 := by
  by_contra hne
  exact hp (h p hne)

/-- The part of a chain on a set. -/
theorem isOn_filter (P : Set (G × ℤ)) [DecidablePred (· ∈ P)] (v : G × ℤ →₀ ZMod 2) :
    IsOn P (v.filter (· ∈ P)) := fun p hp => by
  by_contra hne
  exact hp (Finsupp.filter_apply_neg (fun x => x ∈ P) v hne)

/-- A block with a class is not acyclic. -/
theorem HasClass.not_isAcyclic (h : HasClass D M P d) : ¬IsAcyclic D P :=
  fun hP => let ⟨v, hv, hd, hne⟩ := h; hne (hP v (hv.mono fun _ hp => hp.1) hd)

section Graded

variable (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)

include hdeg in
/-- Outside one degree lower the image of a chain of degree `d` vanishes. -/
theorem apply_eq_zero_of_degree (hv : IsOn {p | degree M p = d} v) {q : G × ℤ}
    (hq : degree M q ≠ d - 1) : D v q = 0 :=
  apply_eq_zero fun p hp => by
    by_contra h
    have h1 := hdeg _ _ h
    have h2 : degree M p = d := hv p hp
    unfold degree at h2 hq
    omega

include hdeg in
/-- A chain of degree `d` that bounds, bounds by a chain of degree `d + 1`. -/
theorem Bounds.exists_homogeneous (h : Bounds D P v) (hv : IsOn {p | degree M p = d} v) :
    ∃ y, IsOn {p | p ∈ P ∧ degree M p = d + 1} y ∧ ∀ q ∈ P, D y q = v q := by
  classical
  obtain ⟨y, hy, hDy⟩ := h
  refine ⟨y.filter (fun p => degree M p = d + 1), fun p hp => ?_, fun q hq => ?_⟩
  · by_cases hpd : degree M p = d + 1
    · exact ⟨hy p (by rwa [Finsupp.filter_apply_pos (fun x => degree M x = d + 1) y hpd] at hp),
        hpd⟩
    · exact absurd (Finsupp.filter_apply_neg (fun x => degree M x = d + 1) y hpd) hp
  · by_cases hqd : degree M q = d
    · rw [← hDy q hq]
      conv_rhs => rw [← Finsupp.filter_add_filter_not y (fun p => degree M p = d + 1)]
      rw [map_add, Finsupp.add_apply, left_eq_add]
      refine apply_eq_zero fun p hp => ?_
      by_contra hne
      have h1 := hdeg _ _ hne
      have h2 : degree M p ≠ d + 1 := fun h2 => hp
        (Finsupp.filter_apply_neg (fun x => ¬degree M x = d + 1) y (not_not.2 h2))
      unfold degree at h2 hqd
      omega
    · rw [hv.eq_zero (p := q) hqd]
      refine apply_eq_zero_of_degree hdeg (d := d + 1) (fun p hp => ?_) (by simpa using hqd)
      by_contra hne
      exact hp (Finsupp.filter_apply_neg (fun x => degree M x = d + 1) y hne)

variable (hD : D ∘ₗ D = 0)

include hD in
/-- The part on a set of a boundary is a cycle there, when `D` passes from the set to itself only
through it. -/
theorem apply_filter_apply [DecidablePred (· ∈ P)]
    (hconv : ∀ p ∈ P, ∀ r ∈ P, ∀ y, D (single p 1) y ≠ 0 → D (single y 1) r ≠ 0 → y ∈ P)
    {y : G × ℤ →₀ ZMod 2} (hy : IsOn P y) {q : G × ℤ} (hq : q ∈ P) :
    D ((D y).filter (· ∈ P)) q = 0 := by
  have h0 : D (D y) q = 0 := DFunLike.congr_fun (LinearMap.congr_fun hD y) q
  rw [← Finsupp.filter_add_filter_not (D y) (· ∈ P), map_add, Finsupp.add_apply] at h0
  have h1 : D ((D y).filter (fun p => ¬p ∈ P)) q = 0 := apply_eq_zero fun p hp => by
    by_cases hpP : p ∈ P
    · exact absurd (Finsupp.filter_apply_neg (fun x => ¬x ∈ P) (D y) (not_not.2 hpP)) hp
    · by_contra hne
      rw [Finsupp.filter_apply_pos (fun x => ¬x ∈ P) (D y) hpP] at hp
      obtain ⟨r, hr, hrp⟩ := exists_apply_ne_zero hp
      exact hpP (hconv r (hy r hr) q hq p hrp hne)
  rwa [h1, add_zero] at h0

variable (hlow : ∀ s ∈ S, ∀ q ∈ Q, D (single s 1) q = 0)
  (hconv : ∀ p ∈ S ∪ Q, ∀ r ∈ S ∪ Q, ∀ y, D (single p 1) y ≠ 0 → D (single y 1) r ≠ 0 →
    y ∈ S ∪ Q)

include hdeg hD hlow hconv in
/-- With an acyclic quotient part a class of the union is one of the sub part. -/
theorem HasClass.to_sub (h : HasClass D M (S ∪ Q) d) (hQ : IsAcyclic D Q) :
    HasClass D M S d := by
  classical
  obtain ⟨v, hv, hcyc, hne⟩ := h
  have hvQ : ∀ q ∈ Q, D (v.filter (· ∈ Q)) q = 0 := fun q hq => by
    have h0 := hcyc q (Or.inr hq)
    rw [← Finsupp.filter_add_filter_not v (· ∈ Q), map_add, Finsupp.add_apply] at h0
    have h1 : D (v.filter (fun p => ¬p ∈ Q)) q = 0 := apply_eq_zero fun p hp => by
      by_cases hpQ : p ∈ Q
      · exact absurd (Finsupp.filter_apply_neg (fun x => ¬x ∈ Q) v (not_not.2 hpQ)) hp
      · rw [Finsupp.filter_apply_pos (fun x => ¬x ∈ Q) v hpQ] at hp
        exact hlow p ((hv p hp).1.resolve_right hpQ) q hq
    rwa [h1, add_zero] at h0
  have hdegv : IsOn {p | degree M p = d} (v.filter (· ∈ Q)) := fun p hp => by
    by_cases hpQ : p ∈ Q
    · rw [Finsupp.filter_apply_pos (fun x => x ∈ Q) v hpQ] at hp
      exact (hv p hp).2
    · exact absurd (Finsupp.filter_apply_neg (fun x => x ∈ Q) v hpQ) hp
  obtain ⟨y, hy, hDy⟩ := (hQ _ (isOn_filter Q v) hvQ).exists_homogeneous hdeg hdegv
  have hyU : IsOn (S ∪ Q) y := hy.mono fun _ hp => Or.inr hp.1
  set w := v + (D y).filter (· ∈ S ∪ Q) with hw
  have hwU : ∀ q ∈ S ∪ Q, w q = v q + D y q := fun q hq => by
    rw [hw, Finsupp.add_apply, Finsupp.filter_apply_pos (fun x => x ∈ S ∪ Q) _ hq]
  have hwS : IsOn {p | p ∈ S ∧ degree M p = d} w := fun p hp => by
    by_cases hpU : p ∈ S ∪ Q
    · refine ⟨hpU.resolve_right fun hpQ => hp ?_, ?_⟩
      · rw [hwU p hpU, hDy p hpQ, Finsupp.filter_apply_pos (fun x => x ∈ Q) v hpQ,
          CharTwo.add_self_eq_zero]
      · by_contra hpd
        refine hp ?_
        rw [hwU p hpU, hv.eq_zero (p := p) fun h => hpd h.2, apply_eq_zero_of_degree hdeg
          (d := d + 1) (hy.mono fun _ hr => hr.2) (by simpa using hpd), add_zero]
    · refine absurd ?_ hp
      rw [hw, Finsupp.add_apply, hv.eq_zero (p := p) fun h => hpU h.1,
        Finsupp.filter_apply_neg (fun x => x ∈ S ∪ Q) _ hpU, add_zero]
  refine ⟨w, hwS, fun q hq => ?_, fun ⟨y', hy', hDy'⟩ => hne ⟨y' + y, ?_, fun q hq => ?_⟩⟩
  · rw [hw, map_add, Finsupp.add_apply, hcyc q (Or.inl hq),
      apply_filter_apply hD hconv hyU (Or.inl hq), add_zero]
  · exact (hy'.mono Set.subset_union_left).add hyU
  · have h1 : D y' q = w q := by
      by_cases hqS : q ∈ S
      · exact hDy' q hqS
      · rw [hwS.eq_zero (p := q) fun h => hqS h.1,
          apply_eq_zero fun p hp => hlow p (hy' p hp) q (hq.resolve_left hqS)]
    rw [map_add, Finsupp.add_apply, h1, hwU q hq, add_assoc, CharTwo.add_self_eq_zero, add_zero]

include hD hlow hconv in
/-- With an acyclic sub part a class of the union is one of the quotient part. -/
theorem HasClass.to_quotient (h : HasClass D M (S ∪ Q) d) (hS : IsAcyclic D S) :
    HasClass D M Q d := by
  classical
  obtain ⟨v, hv, hcyc, hne⟩ := h
  have hvQ : ∀ q ∈ Q, v.filter (· ∈ Q) q = v q := fun q hq =>
    Finsupp.filter_apply_pos (fun x => x ∈ Q) v hq
  refine ⟨v.filter (· ∈ Q), fun p hp => ?_, fun q hq => ?_, fun hb => hne ?_⟩
  · by_cases hpQ : p ∈ Q
    · rw [hvQ p hpQ] at hp
      exact ⟨hpQ, (hv p hp).2⟩
    · exact absurd (Finsupp.filter_apply_neg (fun x => x ∈ Q) v hpQ) hp
  · have h0 := hcyc q (Or.inr hq)
    rw [← Finsupp.filter_add_filter_not v (· ∈ Q), map_add, Finsupp.add_apply] at h0
    have h1 : D (v.filter (fun p => ¬p ∈ Q)) q = 0 := apply_eq_zero fun p hp => by
      by_cases hpQ : p ∈ Q
      · exact absurd (Finsupp.filter_apply_neg (fun x => ¬x ∈ Q) v (not_not.2 hpQ)) hp
      · rw [Finsupp.filter_apply_pos (fun x => ¬x ∈ Q) v hpQ] at hp
        exact hlow p ((hv p hp).1.resolve_right hpQ) q hq
    rwa [h1, add_zero] at h0
  · obtain ⟨y, hy, hDy⟩ := hb
    have hyU : IsOn (S ∪ Q) y := hy.mono Set.subset_union_right
    set w := v + (D y).filter (· ∈ S ∪ Q) with hw
    have hwU : ∀ q ∈ S ∪ Q, w q = v q + D y q := fun q hq => by
      rw [hw, Finsupp.add_apply, Finsupp.filter_apply_pos (fun x => x ∈ S ∪ Q) _ hq]
    have hwS : IsOn S w := fun p hp => by
      by_cases hpU : p ∈ S ∪ Q
      · refine hpU.resolve_right fun hpQ => hp ?_
        rw [hwU p hpU, hDy p hpQ, hvQ p hpQ, CharTwo.add_self_eq_zero]
      · refine absurd ?_ hp
        rw [hw, Finsupp.add_apply, hv.eq_zero (p := p) fun h => hpU h.1,
          Finsupp.filter_apply_neg (fun x => x ∈ S ∪ Q) _ hpU, add_zero]
    obtain ⟨y', hy', hDy'⟩ := hS w hwS fun q hq => by
      rw [hw, map_add, Finsupp.add_apply, hcyc q (Or.inl hq),
        apply_filter_apply hD hconv hyU (Or.inl hq), add_zero]
    refine ⟨y' + y, (hy'.mono Set.subset_union_left).add hyU, fun q hq => ?_⟩
    have h1 : D y' q = w q := by
      by_cases hqS : q ∈ S
      · exact hDy' q hqS
      · rw [hwS.eq_zero hqS,
          apply_eq_zero fun p hp => hlow p (hy' p hp) q (hq.resolve_left hqS)]
    rw [map_add, Finsupp.add_apply, h1, hwU q hq, add_assoc, CharTwo.add_self_eq_zero, add_zero]

include hdeg hD hlow hconv in
/-- In an acyclic union a class of the quotient part gives one of the sub part, one degree
lower. -/
theorem HasClass.connecting (h : HasClass D M Q d) (hdis : Disjoint S Q)
    (hU : IsAcyclic D (S ∪ Q)) : HasClass D M S (d - 1) := by
  classical
  obtain ⟨v, hv, hcyc, hne⟩ := h
  have hvU : IsOn (S ∪ Q) v := hv.mono fun _ hp => Or.inr hp.1
  set w := (D v).filter (· ∈ S ∪ Q) with hw
  have hwS : ∀ q ∈ S, w q = D v q := fun q hq =>
    Finsupp.filter_apply_pos (fun x => x ∈ S ∪ Q) _ (Or.inl hq)
  have hwd : IsOn {p | p ∈ S ∧ degree M p = d - 1} w := fun p hp => by
    by_cases hpU : p ∈ S ∪ Q
    · rw [hw, Finsupp.filter_apply_pos (fun x => x ∈ S ∪ Q) _ hpU] at hp
      refine ⟨hpU.resolve_right fun hpQ => hp (hcyc p hpQ), ?_⟩
      by_contra hpd
      exact hp (apply_eq_zero_of_degree hdeg (hv.mono fun _ hr => hr.2) hpd)
    · exact absurd (Finsupp.filter_apply_neg (fun x => x ∈ S ∪ Q) _ hpU) hp
  refine ⟨w, hwd, fun q hq => apply_filter_apply hD hconv hvU (Or.inl hq), fun ⟨y', hy', hDy'⟩ =>
    hne ?_⟩
  obtain ⟨y, hy, hDy⟩ := hU (v + y') (hvU.add (hy'.mono Set.subset_union_left)) fun q hq => by
    rw [map_add, Finsupp.add_apply]
    by_cases hqS : q ∈ S
    · rw [hDy' q hqS, hwS q hqS, CharTwo.add_self_eq_zero]
    · rw [hcyc q (hq.resolve_left hqS),
        apply_eq_zero fun p hp => hlow p (hy' p hp) q (hq.resolve_left hqS), add_zero]
  refine ⟨y.filter (· ∈ Q), isOn_filter Q y, fun q hq => ?_⟩
  have h1 : D (y.filter (fun p => ¬p ∈ Q)) q = 0 := apply_eq_zero fun p hp => by
    by_cases hpQ : p ∈ Q
    · exact absurd (Finsupp.filter_apply_neg (fun x => ¬x ∈ Q) y (not_not.2 hpQ)) hp
    · rw [Finsupp.filter_apply_pos (fun x => ¬x ∈ Q) y hpQ] at hp
      exact hlow p ((hy p hp).resolve_right hpQ) q hq
  have h2 := hDy q (Or.inr hq)
  rw [← Finsupp.filter_add_filter_not y (· ∈ Q), map_add, Finsupp.add_apply, h1, add_zero,
    Finsupp.add_apply] at h2
  rw [h2, IsOn.eq_zero hy' fun hqS => Set.disjoint_left.1 hdis hqS hq, add_zero]

end Graded

section Translate

variable (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))

include hU in
/-- Translation by one raises the degree of a class by two. -/
theorem HasClass.translate (h : HasClass D M (translated P) d) : HasClass D M P (d + 2) := by
  classical
  let τ : G × ℤ ≃ G × ℤ := (Equiv.refl G).prodCongr (Equiv.addRight (1 : ℤ))
  have key : ∀ (w : G × ℤ →₀ ZMod 2) q, D (w.equivMapDomain τ) (τ q) = D w q := fun w q => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => simp [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_add,
        map_add] at hu hu' ⊢; rw [hu, hu']
    | single p c =>
      rw [Finsupp.equivMapDomain_single, ← smul_single_one (τ p) c, ← smul_single_one p c,
        map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
      exact congrArg (c * ·) (hU p.1 q.1 p.2 q.2)
  obtain ⟨v, hv, hcyc, hne⟩ := h
  refine ⟨v.equivMapDomain τ, fun p hp => ?_, fun q hq => ?_, fun ⟨y, hy, hDy⟩ => hne ?_⟩
  · obtain ⟨q, rfl⟩ := τ.surjective p
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at hp
    refine ⟨(hv q hp).1, ?_⟩
    have h2 : degree M q = d := (hv q hp).2
    show M q.1 + 2 * (q.2 + 1) = d + 2
    unfold degree at h2
    omega
  · obtain ⟨q, rfl⟩ := τ.surjective q
    rw [key]
    exact hcyc q hq
  · refine ⟨y.equivMapDomain τ.symm, fun p hp => ?_, fun q hq => ?_⟩
    · rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm] at hp
      exact hy (τ p) hp
    · have h1 := key (y.equivMapDomain τ.symm) q
      rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl,
        hDy (τ q) hq, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at h1
      exact h1.symm

end Translate

section Rank

/-- The block of `D` on a chain of `P` keeps the coefficients on `P`. -/
theorem projection_subtypeDomain (hv : IsOn P v) (q : P) :
    projection D P P (v.subtypeDomain (· ∈ P)) q = D v q := by
  show D (mapDomain Subtype.val (v.subtypeDomain (· ∈ P))) q.1 = D v q
  congr 2
  ext p
  by_cases hp : p ∈ P
  · rw [show p = Subtype.val (⟨p, hp⟩ : P) from rfl, mapDomain_apply Subtype.val_injective]
    rfl
  · rw [hv.eq_zero hp, mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hp (hz ▸ z.2)]

/-- The cycle of the block given by a cycle on `P`. -/
theorem subtypeDomain_mem_ker (hv : IsOn P v) (h : ∀ q ∈ P, D v q = 0) :
    v.subtypeDomain (· ∈ P) ∈ LinearMap.ker (projection D P P) :=
  LinearMap.mem_ker.2 (Finsupp.ext fun q => (projection_subtypeDomain hv q).trans (h q q.2))

/-- A chain whose class in the block vanishes bounds. -/
theorem bounds_of_mem_range
    (h : v.subtypeDomain (· ∈ P) ∈ LinearMap.range (projection D P P)) : Bounds D P v := by
  obtain ⟨w, hw⟩ := h
  refine ⟨mapDomain Subtype.val w, fun p hp => ?_, fun q hq => ?_⟩
  · by_contra hne
    exact hp (mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hne (hz ▸ z.2))
  · exact DFunLike.congr_fun hw ⟨q, hq⟩

variable [Finite P]

/-- A block without homology is acyclic. -/
theorem isAcyclic_of_finrank_eq_zero
    (h : finrank (ZMod 2) (differentialHomology (projection D P P)) = 0) : IsAcyclic D P :=
  fun v hv hcyc => by
    have := finite_differentialHomology (projection D P P)
    have : Subsingleton (differentialHomology (projection D P P)) := Module.finrank_zero_iff.1 h
    exact bounds_of_mem_range (homologyMk_eq_zero_iff.1
      (Subsingleton.elim (homologyMk _ ⟨_, subtypeDomain_mem_ker hv hcyc⟩) 0))

omit [Finite P] in
/-- An acyclic block has no homology. -/
theorem finrank_eq_zero_of_isAcyclic (h : IsAcyclic D P) :
    finrank (ZMod 2) (differentialHomology (projection D P P)) = 0 := by
  have : Subsingleton (differentialHomology (projection D P P)) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨⟨c, hc⟩, rfl⟩ := homologyMk_surjective _ x
    rw [homologyMk_eq_zero_iff]
    obtain ⟨y, hy, hDy⟩ := h (mapDomain Subtype.val c)
      (fun p hp => by
        by_contra hne
        exact hp (mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hne (hz ▸ z.2)))
      (fun q hq => DFunLike.congr_fun (LinearMap.mem_ker.1 hc) ⟨q, hq⟩)
    refine ⟨y.subtypeDomain (· ∈ P), Finsupp.ext fun q => ?_⟩
    rw [projection_subtypeDomain hy, hDy q q.2, mapDomain_apply Subtype.val_injective]
  exact Module.finrank_zero_of_subsingleton

variable (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)

include hdeg in
/-- When the homology of a block has dimension one its classes have one degree. -/
theorem HasClass.unique (h1 : finrank (ZMod 2) (differentialHomology (projection D P P)) = 1)
    {d d' : ℤ} (h : HasClass D M P d) (h' : HasClass D M P d') : d = d' := by
  classical
  by_contra hne
  obtain ⟨v, hv, hcyc, hnb⟩ := h
  obtain ⟨w, hw, hcyc', hnb'⟩ := h'
  have hvP : IsOn P v := hv.mono fun _ hp => hp.1
  have hwP : IsOn P w := hw.mono fun _ hp => hp.1
  have := finite_differentialHomology (projection D P P)
  set a := homologyMk _ ⟨_, subtypeDomain_mem_ker hvP hcyc⟩ with ha
  set b := homologyMk _ ⟨_, subtypeDomain_mem_ker hwP hcyc'⟩ with hb
  have ha0 : a ≠ 0 := fun h0 => hnb (bounds_of_mem_range (homologyMk_eq_zero_iff.1 h0))
  have hb0 : b ≠ 0 := fun h0 => hnb' (bounds_of_mem_range (homologyMk_eq_zero_iff.1 h0))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 ha0 b
  have hc1 : c = 1 := by
    revert hc
    fin_cases c
    · intro hc
      exact absurd (hc.symm.trans (zero_smul (ZMod 2) a)) hb0
    · exact fun _ => rfl
  rw [hc1, one_smul] at hc
  have hsub : (v + w).subtypeDomain (· ∈ P) ∈ LinearMap.range (projection D P P) := by
    have h2 := homologyMk_eq_iff.1 hc
    rw [Finsupp.subtypeDomain_add]
    rwa [ZModModule.sub_eq_add] at h2
  obtain ⟨y, hy, hDy⟩ := bounds_of_mem_range hsub
  refine hnb ⟨y.filter (fun p => degree M p = d + 1),
    fun p hp => hy p fun h0 => hp ?_, fun q hq => ?_⟩
  · by_cases hpd : degree M p = d + 1
    · rw [Finsupp.filter_apply_pos (fun x => degree M x = d + 1) y hpd, h0]
    · rw [Finsupp.filter_apply_neg (fun x => degree M x = d + 1) y hpd]
  · by_cases hqd : degree M q = d
    · have h3 := hDy q hq
      rw [← Finsupp.filter_add_filter_not y (fun p => degree M p = d + 1), map_add,
        Finsupp.add_apply, Finsupp.add_apply,
        hw.eq_zero (p := q) fun h4 => hne (hqd.symm.trans h4.2), add_zero] at h3
      rw [← h3, left_eq_add]
      refine apply_eq_zero fun p hp => ?_
      by_contra hne'
      have h5 := hdeg _ _ hne'
      have h6 : degree M p ≠ d + 1 := fun h6 => hp
        (Finsupp.filter_apply_neg (fun x => ¬degree M x = d + 1) y (not_not.2 h6))
      unfold degree at h6 hqd
      omega
    · rw [hv.eq_zero (p := q) fun h4 => hqd h4.2]
      refine apply_eq_zero_of_degree hdeg (d := d + 1) (fun p hp => ?_) (by simpa using hqd)
      by_contra hp'
      exact hp (Finsupp.filter_apply_neg (fun x => degree M x = d + 1) y hp')

include hdeg in
/-- A block with homology has a class. -/
theorem exists_hasClass (h : finrank (ZMod 2) (differentialHomology (projection D P P)) ≠ 0) :
    ∃ d, HasClass D M P d := by
  classical
  by_contra hne
  push Not at hne
  refine h (finrank_eq_zero_of_isAcyclic fun v hv hcyc => ?_)
  suffices H : ∀ s : Finset ℤ, ∀ v, IsOn P v → (∀ q ∈ P, D v q = 0) →
      (∀ p, v p ≠ 0 → degree M p ∈ s) → Bounds D P v from
    H (v.support.image (degree M)) v hv hcyc fun p hp =>
      Finset.mem_image.2 ⟨p, Finsupp.mem_support_iff.2 hp, rfl⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ _ hs
    refine ⟨0, fun p hp => absurd rfl hp, fun q _ => ?_⟩
    rw [map_zero, Finsupp.zero_apply]
    by_contra hq
    exact absurd (hs q (Ne.symm hq)) (Finset.notMem_empty _)
  | insert d s hds ih =>
    intro v hv hcyc hs
    set u := v.filter (fun p => degree M p = d) with hu
    set r := v.filter (fun p => ¬degree M p = d) with hr
    have hud : IsOn {p | p ∈ P ∧ degree M p = d} u := fun p hp => by
      by_cases hpd : degree M p = d
      · rw [hu, Finsupp.filter_apply_pos (fun x => degree M x = d) v hpd] at hp
        exact ⟨hv p hp, hpd⟩
      · exact absurd (Finsupp.filter_apply_neg (fun x => degree M x = d) v hpd) hp
    have hrP : ∀ p, r p ≠ 0 → p ∈ P ∧ degree M p ∈ s := fun p hp => by
      by_cases hpd : degree M p = d
      · exact absurd (Finsupp.filter_apply_neg (fun x => ¬degree M x = d) v (not_not.2 hpd)) hp
      · rw [hr, Finsupp.filter_apply_pos (fun x => ¬degree M x = d) v hpd] at hp
        exact ⟨hv p hp, (Finset.mem_insert.1 (hs p hp)).resolve_left hpd⟩
    have hucyc : ∀ q ∈ P, D u q = 0 := fun q hq => by
      by_cases hqd : degree M q = d - 1
      · have h0 := hcyc q hq
        rw [← Finsupp.filter_add_filter_not v (fun p => degree M p = d), map_add,
          Finsupp.add_apply, ← hu, ← hr] at h0
        have h1 : D r q = 0 := apply_eq_zero fun p hp => by
          by_contra hne'
          have h2 := hdeg _ _ hne'
          refine hp (Finsupp.filter_apply_neg (fun x => ¬degree M x = d) v (not_not.2 ?_))
          unfold degree at hqd ⊢
          omega
        rwa [h1, add_zero] at h0
      · exact apply_eq_zero_of_degree hdeg (hud.mono fun _ h => h.2) hqd
    obtain ⟨y, hy, hDy⟩ : Bounds D P u := by
      by_contra hb
      exact hne d ⟨u, hud, hucyc, hb⟩
    obtain ⟨y', hy', hDy'⟩ := ih r (fun p hp => (hrP p hp).1) (fun q hq => by
      have h0 := hcyc q hq
      rw [← Finsupp.filter_add_filter_not v (fun p => degree M p = d), map_add,
        Finsupp.add_apply, ← hu, ← hr, hucyc q hq, zero_add] at h0
      exact h0) fun p hp => (hrP p hp).2
    refine ⟨y + y', IsOn.add hy hy', fun q hq => ?_⟩
    rw [map_add, Finsupp.add_apply, hDy q hq, hDy' q hq, hu, hr, ← Finsupp.add_apply,
      Finsupp.filter_add_filter_not]

end Rank

end FloerLinks.Staircase
