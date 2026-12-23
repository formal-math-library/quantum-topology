/-
Two spaces built from the same pieces, a frame being placed differently, are homeomorphic.
-/
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Spaces made of a frame and of cores

Two spaces `P` and `Q` are covered by copies of the same frame and of the same core.  The points of
the frame have places in a third space, which tell what is identified in `P` and in `Q`.  A change
`E` of the places which agrees with the frame where it meets the core gives a homeomorphism of `P`
with `Q` which is the identity on the core.

## Main results

* `FurtherTheory.HandleSlide.exists_homeomorph_of_reglued`: the homeomorphism.
-/

open Set Function Topology

namespace FurtherTheory.HandleSlide

variable {X P Q : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
  [CompactSpace X] [T2Space P] [T2Space Q]

/-- Two Hausdorff quotients of a compact space with the same fibres are homeomorphic. -/
theorem exists_homeomorph_of_fibres (s : C(X, P)) (t : C(X, Q)) (hs : Surjective s)
    (ht : Surjective t) (h : ∀ x y, s x = s y ↔ t x = t y) : ∃ F : P ≃ₜ Q, ∀ x, F (s x) = t x := by
  have hs' : IsQuotientMap s := s.continuous.isClosedMap.isQuotientMap s.continuous hs
  have ht' : IsQuotientMap t := t.continuous.isClosedMap.isQuotientMap t.continuous ht
  have h1 : FactorsThrough t s := fun a b e => (h a b).1 e
  have h2 : FactorsThrough s t := fun a b e => (h a b).2 e
  let F : C(P, Q) := hs'.lift t h1
  let G : C(Q, P) := ht'.lift s h2
  have hF : ∀ x, F (s x) = t x := fun x => DFunLike.congr_fun (hs'.lift_comp t h1) x
  have hG : ∀ x, G (t x) = s x := fun x => DFunLike.congr_fun (ht'.lift_comp s h2) x
  exact ⟨{  toFun := F
            invFun := G
            left_inv := hs.forall.2 fun x => by rw [hF, hG]
            right_inv := ht.forall.2 fun x => by rw [hG, hF]
            continuous_toFun := F.continuous
            continuous_invFun := G.continuous }, hF⟩

/-- **Regluing.**  The frame `A` and the core `C` cover `P` by `s` and `c`, and `Q` by `t` and `d`.
The points of the frame have the places `π` and `ρ`, which are equal when the points are identified
in `P` and in `Q`.  Then a change `E` of the places induces a homeomorphism. -/
theorem exists_homeomorph_of_reglued {A C K : Type*} [TopologicalSpace A] [TopologicalSpace C]
    [TopologicalSpace K] [CompactSpace A] [CompactSpace C] [T2Space K] (s : C(A, P)) (t : C(A, Q))
    (c : C(C, P)) (d : C(C, Q)) (π ρ : C(A, K)) (E : C(K, K)) (hE : Injective E)
    (hc : Injective c) (hd : Injective d) (hs : ∀ a b, s a = s b ↔ π a = π b)
    (ht : ∀ a b, t a = t b ↔ ρ a = ρ b) (hP : ∀ p, p ∈ range s ∨ p ∈ range c)
    (hQ : ∀ q, q ∈ range t ∨ q ∈ range d) (hAP : ∀ a, ∃ b, E (π a) = ρ b)
    (hAQ : ∀ b, ∃ a, E (π a) = ρ b) (hsc : ∀ a x, s a = c x → E (π a) = ρ a ∧ t a = d x)
    (htd : ∀ a x, t a = d x → E (π a) = ρ a ∧ s a = c x) :
    ∃ F : P ≃ₜ Q, (∀ x, F (c x) = d x) ∧ ∀ a b, E (π a) = ρ b → F (s a) = t b := by
  let R : Set (A × A) := {p | E (π p.1) = ρ p.2}
  have : CompactSpace R :=
    isCompact_iff_compactSpace.1 (isClosed_eq (by fun_prop) (by fun_prop)).isCompact
  have key : ∀ (p : R) x, s p.1.1 = c x ↔ t p.1.2 = d x := fun ⟨⟨a, b⟩, h⟩ x => by
    constructor
    · intro e
      obtain ⟨h1, h2⟩ := hsc a x e
      exact ((ht b a).2 (h.symm.trans h1)).trans h2
    · intro e
      obtain ⟨h1, h2⟩ := htd b x e
      exact ((hs a b).2 (hE (h.trans h1.symm))).trans h2
  let s' : C(R ⊕ C, P) := ⟨Sum.elim (fun p => s p.1.1) c, by fun_prop⟩
  let t' : C(R ⊕ C, Q) := ⟨Sum.elim (fun p => t p.1.2) d, by fun_prop⟩
  have hs' : Surjective s' := fun p => by
    rcases hP p with ⟨a, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨b, hb⟩ := hAP a
      exact ⟨Sum.inl ⟨(a, b), hb⟩, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  have ht' : Surjective t' := fun q => by
    rcases hQ q with ⟨b, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨a, ha⟩ := hAQ b
      exact ⟨Sum.inl ⟨(a, b), ha⟩, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  obtain ⟨F, hF⟩ := exists_homeomorph_of_fibres s' t' hs' ht' (by
    rintro (p | x) (q | y)
    · show s p.1.1 = s q.1.1 ↔ t p.1.2 = t q.1.2
      rw [hs, ht, ← hE.eq_iff, p.2, q.2]
    · exact key p y
    · exact eq_comm.trans ((key q x).trans eq_comm)
    · exact hc.eq_iff.trans hd.eq_iff.symm)
  exact ⟨F, fun x => hF (Sum.inr x), fun a b h => hF (Sum.inl ⟨(a, b), h⟩)⟩

end FurtherTheory.HandleSlide
