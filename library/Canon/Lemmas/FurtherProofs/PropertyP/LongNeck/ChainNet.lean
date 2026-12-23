/-
Halves of twisted spaces in the order of a chain.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetUnion

/-!
# Chains of halves

A half has two ends for each neck `a`.  In the neck there are `m a` halves with two ends each, and
these and the ends of the first half are joined by `m a + 1` tubes.

## Main definitions

* `FurtherProofs.PropertyP.ChainEnd`: the ends of the halves.
* `FurtherProofs.PropertyP.chainJoint`: the tubes at these ends.
* `FurtherProofs.PropertyP.NetPiece.chain`: the halves.
* `FurtherProofs.PropertyP.NetPiece.IsTube`: tubes with given places.
-/

open scoped Manifold Quaternion
open Function Set

namespace FurtherProofs.PropertyP

variable {ι α E : Type}

/-- The ends of the halves in a chain: `E` for the first half, and two for all others. -/
def ChainEnd (α E : Type) : Option α → Type
  | none => E
  | some _ => ℤˣ

instance [Fintype E] : ∀ a, Fintype (ChainEnd α E a)
  | none => inferInstanceAs (Fintype E)
  | some _ => inferInstanceAs (Fintype ℤˣ)

instance [DecidableEq E] : ∀ a, DecidableEq (ChainEnd α E a)
  | none => inferInstanceAs (DecidableEq E)
  | some _ => inferInstanceAs (DecidableEq ℤˣ)

/-- The first or last tube in a neck. -/
def outerTube (m : ι → ℕ) (i : ι × ℤˣ) : (Σ a, Fin (m a + 1)) × ℤˣ :=
  (⟨i.1, if i.2 = 1 then 0 else Fin.last _⟩, i.2)

variable (η : E ≃ ι × ℤˣ) (m : ι → ℕ)

/-- The tube at an end of a half in a chain, and its end. -/
def chainTube : (Σ a, ChainEnd (Σ a, Fin (m a)) E a) → (Σ a, Fin (m a + 1)) × ℤˣ
  | ⟨none, e⟩ => outerTube m (η e)
  | ⟨some a, (s : ℤˣ)⟩ => (⟨a.1, if s = 1 then a.2.castSucc else a.2.succ⟩, -s)

theorem bijective_chainTube : Bijective (chainTube η m) := by
  have hm : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨?_, ?_⟩
  · have h1 : ∀ (i : ι × ℤˣ) (a : Σ a, Fin (m a)) (s : ℤˣ),
        outerTube m i ≠ chainTube η m ⟨some a, s⟩ := by
      rintro ⟨i, t⟩ ⟨a, p⟩ s hi
      obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 hi
      obtain ⟨h3, h4⟩ := Sigma.ext_iff.1 h2
      obtain rfl : i = a := h3
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp only [outerTube, chainTube, hm, if_true, if_false, heq_eq_eq] at h4
        exact (Fin.castSucc_lt_last p).ne' h4
      · simp only [outerTube, chainTube, hm, neg_neg, if_true, if_false, heq_eq_eq] at h4
        exact p.succ_ne_zero h4.symm
    rintro ⟨_ | a, i⟩ ⟨_ | a', i'⟩ hi
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hi
      exact congrArg _ (η.injective (Prod.ext (Sigma.ext_iff.1 h2).1 h3))
    · exact (h1 _ _ _ hi).elim
    · exact (h1 _ _ _ hi.symm).elim
    · obtain ⟨a, p⟩ := a
      obtain ⟨a', p'⟩ := a'
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hi
      obtain ⟨h4, h5⟩ := Sigma.ext_iff.1 h2
      obtain rfl : a = a' := h4
      obtain rfl : i = i' := neg_injective (G := ℤˣ) h3
      obtain rfl : p = p' := by
        rcases Int.units_eq_one_or i with rfl | rfl
        · simp only [chainTube, if_true, heq_eq_eq] at h5
          exact Fin.castSucc_injective _ h5
        · simp only [chainTube, hm, if_false, heq_eq_eq] at h5
          exact Fin.succ_injective _ h5
      rfl
  · have h1 : ∀ i, ∃ z, chainTube η m z = outerTube m i := fun i =>
      ⟨⟨none, η.symm i⟩, congrArg (outerTube m) (η.apply_symm_apply i)⟩
    rintro ⟨⟨a, q⟩, s⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · refine Fin.cases ?_ (fun p => ⟨⟨some ⟨a, p⟩, (-1 : ℤˣ)⟩, ?_⟩) q
      · simpa [outerTube] using h1 (a, 1)
      · simp [chainTube, hm]
    · refine Fin.lastCases ?_ (fun p => ⟨⟨some ⟨a, p⟩, (1 : ℤˣ)⟩, ?_⟩) q
      · simpa [outerTube, hm] using h1 (a, -1)
      · simp [chainTube]

/-- **The tubes at the ends of the halves** in a chain. -/
noncomputable def chainJoint : (Σ a, ChainEnd (Σ a, Fin (m a)) E a) ≃ (Σ a, Fin (m a + 1)) × ℤˣ :=
  Equiv.ofBijective _ (bijective_chainTube η m)

namespace NetPiece

variable {ϑ N K : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The halves of a chain: the first one, and one for each element of `α`. -/
def chain (o : NetPiece ϑ N E K) (p : α → NetPiece ϑ N ℤˣ K) :
    ∀ a : Option α, NetPiece ϑ N (ChainEnd α E a) K
  | none => o
  | some a => p a

variable [MulAction (Fin 2 → ℤˣ) N]

/-- The half of `p` is a tube over the framed manifold `N` with the rotation `A` of the frame and
the complex structure `c`.  The places in its middle are given by the functions `h`. -/
structure IsTube (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y) (A : N → Matrix (Fin 4) (Fin 4) ℝ)
    (c : N → ℍ[ℝ]) (h : List (ℝ × N → ℂ)) (p : NetPiece ϑ N ℤˣ K) : Prop where
  hasEnds : p.HasEnds f (fun s => -s) (fun _ => A) fun _ => c
  exists_isTube : ∃ (τ : p.half.toPiece → ℝ) (w : OpenPartialHomeomorph (ℝ × N) p.half.toPiece),
    p.half.IsTube f A c p.copy τ w ∧ List.Forall₂ (fun h l =>
      l.region = w '' {z | z.1 ∈ Ioo (-1) 1} ∧ ∀ z, l.toFun (w z) = h z) h p.places

end NetPiece

end FurtherProofs.PropertyP
