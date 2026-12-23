/-
Infinite sums of maps between direct sums whose composites add up to bijections.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.CompositeSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SumMaps
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.Int.Order.Units

/-!
# Sums of maps between direct sums

Families of maps are given from the groups `A s` to the groups `B r` and back.  If the composites
add up to bijections on both sides, the sum of the maps is an isomorphism of the direct sums.

## Main results

* `FurtherProofs.MonopoleKnot.exists_addEquiv_of_compositeSum`: the isomorphism.
* `FurtherProofs.MonopoleKnot.CompositeSum.congr`: the maps may have other names and signs.
-/

open Function
open scoped DirectSum

namespace FurtherProofs.MonopoleKnot

variable {I K : Type*} {A : I → Type*} {B : K → Type*} [∀ s, AddCommGroup (A s)]
  [∀ r, AddCommGroup (B r)] {P : I → K → Type*} {Q : K → I → Type*} {m : ∀ s r, P s r → A s →+ B r}
  {n : ∀ r s, Q r s → B r →+ A s}

namespace CompositeSum

/-- The composites from one group to another one vanish. -/
theorem comp_eq_zero (h : CompositeSum m n) {s s' : I} (hs : s' ≠ s) {r : K} (t : P s r)
    (t' : Q r s') : (n r s' t').comp (m s r t) = 0 := by
  obtain ⟨ε, hε⟩ := h.exists_comp_eq
  obtain ⟨F, -, -, hF⟩ := hε s r s' t t'
  rw [hF, Finset.sum_eq_zero fun x _ => h.map_eq_zero s s' hs x, smul_zero]

/-- The composites from a group to itself add up to a bijection. -/
theorem exists_sum_comp (h : CompositeSum m n) (s : I) : ∃ (φ : A s →+ A s)
    (F : Finset (Σ r, P s r × Q r s)), Bijective φ ∧
      (∀ q ∉ F, (n q.1 s q.2.2).comp (m s q.1 q.2.1) = 0) ∧
        ∑ q ∈ F, (n q.1 s q.2.2).comp (m s q.1 q.2.1) = φ := by
  classical
  obtain ⟨ε, hε⟩ := h.exists_comp_eq
  obtain ⟨G, hG, hb⟩ := h.exists_bijective s
  rw [← AddMonoidHom.coe_finsetSum] at hb
  have hsum : ∀ q : Σ r, P s r × Q r s, (n q.1 s q.2.2).comp (m s q.1 q.2.1) =
      (ε : ℤ) • ∑ x ∈ G with h.pair s s x = q, h.map s s x := fun q => by
    obtain ⟨F, h₁, h₂, h₃⟩ := hε s q.1 s q.2.1 q.2.2
    rw [h₃]
    refine congrArg _ (Finset.sum_congr_of_eq_on_inter (fun x hx hx' => hG x fun hx'' => hx'
      (Finset.mem_filter.2 ⟨hx'', h₁ x hx⟩)) (fun x hx hx' => h₂ x hx' (Finset.mem_filter.1 hx).2)
        fun _ _ _ => rfl)
  refine ⟨(ε : ℤ) • ∑ x ∈ G, h.map s s x, G.image (h.pair s s), ?_, fun q hq => ?_, ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · rwa [Units.val_one, one_smul]
    · rw [Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact (Equiv.neg (A s)).bijective.comp hb
  · rw [hsum, Finset.filter_eq_empty_iff.2 fun x hx h' => hq (Finset.mem_image.2 ⟨x, hx, h'⟩),
      Finset.sum_empty, smul_zero]
  · rw [Finset.sum_congr rfl fun q _ => hsum q, ← Finset.smul_sum,
      Finset.sum_fiberwise_of_maps_to fun x hx => Finset.mem_image_of_mem _ hx]

/-- The maps may be numbered by other sets and change their signs. -/
protected theorem congr {P' : I → K → Type*} {Q' : K → I → Type*} {m' : ∀ s r, P' s r → A s →+ B r}
    {n' : ∀ r s, Q' r s → B r →+ A s} (h : Nonempty (CompositeSum m n)) {ε ε' : ℤˣ}
    (f : ∀ s r, P' s r ≃ P s r) (hf : ∀ s r t, m s r (f s r t) = (ε : ℤ) • m' s r t)
    (g : ∀ r s, Q' r s ≃ Q r s) (hg : ∀ r s t, n r s (g r s t) = (ε' : ℤ) • n' r s t) :
    Nonempty (CompositeSum m' n') := by
  obtain ⟨C⟩ := h
  obtain ⟨ε₀, hε₀⟩ := C.exists_comp_eq
  have hp (s s' r) (t : P' s r) (t' : Q' r s') (x : Σ r, P s r × Q r s') :
      (⟨x.1, (f s x.1).symm x.2.1, (g x.1 s').symm x.2.2⟩ : Σ r, P' s r × Q' r s') = ⟨r, t, t'⟩ ↔
        x = ⟨r, f s r t, g r s' t'⟩ := by
    refine ⟨fun h => ?_, by rintro rfl; simp⟩
    obtain ⟨r₀, p, q⟩ := x
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
    simp
  refine ⟨⟨C.Index, C.map, fun s s' x => ⟨(C.pair s s' x).1, (f s _).symm (C.pair s s' x).2.1,
    (g _ s').symm (C.pair s s' x).2.2⟩, ⟨ε' * ε * ε₀, fun s r s' t t' => ?_⟩, C.map_eq_zero,
    C.exists_bijective⟩⟩
  obtain ⟨F, h₁, h₂, h₃⟩ := hε₀ s r s' (f s r t) (g r s' t')
  refine ⟨F, fun x hx => (hp ..).2 (h₁ x hx), fun x hx h => h₂ x hx ((hp ..).1 h), ?_⟩
  have h₄ : ((ε' * ε : ℤˣ) : ℤ) • ((n' r s' t').comp (m' s r t)) =
      (ε₀ : ℤ) • ∑ x ∈ F, C.map s s' x := by
    rw [← h₃, hf, hg]
    ext a
    simp [mul_smul]
  rw [Units.val_mul, mul_smul, ← h₄, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul]

variable [DecidableEq I] [DecidableEq K]

/-- The composites of the maps between the direct sums add up to a bijection, with finitely many
terms on each element. -/
theorem exists_bijective_directSum (h : CompositeSum m n) : ∃ φ : (⨁ s, A s) →+ ⨁ s, A s,
    Bijective φ ∧ ∀ a, ∃ F : Finset ((Σ s r, P s r) × Σ r s, Q r s),
      (∀ p ∉ F, DirectSum.of A p.2.2.1 (n p.2.1 p.2.2.1 p.2.2.2
        (DirectSum.of B p.1.2.1 (m p.1.1 p.1.2.1 p.1.2.2 (a p.1.1)) p.2.1)) = 0) ∧
      ∑ p ∈ F, DirectSum.of A p.2.2.1 (n p.2.1 p.2.2.1 p.2.2.2
        (DirectSum.of B p.1.2.1 (m p.1.1 p.1.2.1 p.1.2.2 (a p.1.1)) p.2.1)) = φ a := by
  classical
  choose φ F hφ h₀ h₁ using h.exists_sum_comp
  refine ⟨DirectSum.map φ, ⟨(DirectSum.map_injective _).2 fun s => (hφ s).1,
    (DirectSum.map_surjective _).2 fun s => (hφ s).2⟩, fun a => ?_⟩
  let e : (Σ s r, P s r × Q r s) → (Σ s r, P s r) × Σ r s, Q r s := fun q =>
    (⟨q.1, q.2.1, q.2.2.1⟩, ⟨q.2.1, q.1, q.2.2.2⟩)
  have he : Injective e := by
    rintro ⟨s, r, t, t'⟩ ⟨s', r', u, u'⟩ h
    simp only [e, Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨⟨rfl, h⟩, h'⟩ := h
    simp only [heq_eq_eq, Sigma.mk.injEq] at h h'
    obtain ⟨⟨rfl, h⟩, h'⟩ := And.intro h h'
    simp only [heq_eq_eq, Sigma.mk.injEq, true_and] at h h'
    rw [h, h']
  refine ⟨(a.support.sigma F).map ⟨e, he⟩, fun p hp => ?_, ?_⟩
  · obtain ⟨⟨s, r, t⟩, ⟨r', s', t'⟩⟩ := p
    dsimp only
    rcases eq_or_ne r' r with rfl | hr
    · rw [DirectSum.of_eq_same]
      rcases eq_or_ne s' s with rfl | hs
      · by_cases ha : a s' = 0
        · simp [ha]
        · have hq : (⟨r', t, t'⟩ : Σ r, P s' r × Q r s') ∉ F s' := fun hq => hp
            (Finset.mem_map.2 ⟨⟨s', r', t, t'⟩, Finset.mem_sigma.2
              ⟨DFinsupp.mem_support_iff.2 ha, hq⟩, rfl⟩)
          exact (congrArg _ (DFunLike.congr_fun (h₀ s' _ hq) (a s'))).trans (map_zero _)
      · exact (congrArg _ (DFunLike.congr_fun (h.comp_eq_zero hs t t') (a s))).trans (map_zero _)
    · rw [DirectSum.of_eq_of_ne _ _ _ hr, map_zero, map_zero]
  · rw [Finset.sum_map, Finset.sum_sigma]
    conv_rhs => rw [← DirectSum.sum_support_of a, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [DirectSum.map_of, ← h₁ s, AddMonoidHom.finsetSum_apply, map_sum]
    exact Finset.sum_congr rfl fun q _ => by
      simp only [Embedding.coeFn_mk, e, DirectSum.of_eq_same]
      rfl

end CompositeSum

/-- **The sum of the maps is an isomorphism** if the composites on both sides add up to
bijections. -/
theorem exists_addEquiv_of_compositeSum [DecidableEq I] [DecidableEq K]
    (h : Nonempty (CompositeSum m n)) (h' : Nonempty (CompositeSum n m)) :
    ∃ E : (⨁ s, A s) ≃+ ⨁ r, B r, ∀ s a r, E (DirectSum.of A s a) r ≠ 0 → Nonempty (P s r) := by
  obtain ⟨φ, hφ, hA⟩ := h.some.exists_bijective_directSum
  obtain ⟨ψ, hψ, hB⟩ := h'.some.exists_bijective_directSum
  let M (p : Σ s r, P s r) : (⨁ s, A s) →+ ⨁ r, B r := (DirectSum.of B p.2.1).comp
    ((m p.1 p.2.1 p.2.2).comp ((Pi.evalAddMonoidHom A p.1).comp (DirectSum.coeFnAddMonoidHom A)))
  let N (q : Σ r s, Q r s) : (⨁ r, B r) →+ ⨁ s, A s := (DirectSum.of A q.2.1).comp
    ((n q.1 q.2.1 q.2.2).comp ((Pi.evalAddMonoidHom B q.1).comp (DirectSum.coeFnAddMonoidHom B)))
  obtain ⟨E, hE⟩ := exists_addEquiv_of_sum_bijective M N hφ hψ hA fun b => by
    obtain ⟨F, h₀, h₁⟩ := hB b
    exact ⟨F.map (Equiv.prodComm _ _).toEmbedding, fun p hp => h₀ p.swap fun h => hp <|
      Finset.mem_map.2 ⟨_, h, p.swap_swap⟩, by rw [Finset.sum_map]; exact h₁⟩
  refine ⟨E, fun s a r hr => ?_⟩
  rw [(hE _).2] at hr
  have h₀ := ((Pi.evalAddMonoidHom B r).comp (DirectSum.coeFnAddMonoidHom B)).map_finsum
    (hE (DirectSum.of A s a)).1
  obtain ⟨⟨s', r', t⟩, h₁⟩ : ∃ p, M p (DirectSum.of A s a) r ≠ 0 := by
    by_contra! h₁
    exact hr (h₀.trans (finsum_eq_zero_of_forall_eq_zero h₁))
  obtain rfl : r = r' := by_contra fun h => h₁ (DirectSum.of_eq_of_ne _ _ _ h)
  obtain rfl : s' = s := by_contra fun h => h₁ (by simp [M, DirectSum.of_eq_of_ne _ _ _ h])
  exact ⟨t⟩

end FurtherProofs.MonopoleKnot
