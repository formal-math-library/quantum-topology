/-
The numbers of solutions on composites of which one part has no other ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Collared
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CompositeCounts

/-!
# Composites with closed parts

A bordism is cut into two parts of which one has no other ends.  If the generators on the necks are
equivalent and have degree zero, then the numbers of solutions modulo automorphisms on the bordism
are those on the other part, multiplied by a constant.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsComposite.isOrbitCount_of_subsingleton`
-/

open scoped Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

namespace LongNeck

open InstantonKnot (laterSum_eq_sum)

/-- The function vanishes for degrees zero on the neck if the second four-orbifold has no other ends
and the others keep their order. -/
theorem IsFormDegree.apply_eq_zero {η κ κ' : Type*} [Fintype η] [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] [IsEmpty κ'] {ε : κ → ℝ} {ε' : κ' → ℝ} {r₁ : η ⊕ κ → ℕ}
    {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ} {q} (h : IsFormDegree ε ε' r₁ r₂ r q)
    (hr : ∀ j k, ε j = ε k → (r (.inl k) < r (.inl j) ↔ r₁ (.inr k) < r₁ (.inr j)))
    (a : κ → ZMod 2) (b : κ' → ZMod 2) : q a b 0 = 0 := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  have h1 (a : κ → ZMod 2) (k u) : q (update a k u) 0 0 = q a 0 0 := by
    have h2 := h.left 0 a 0 (a k + u) k
    have h3 : InstantonKnot.laterSum (Sum.elim ε ε') r (Sum.elim a (0 : κ' → ZMod 2)) (.inl k) =
        InstantonKnot.laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim (0 : η → ZMod 2) a)
          (.inr k) := by
      rw [laterSum_eq_sum, laterSum_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
      exact congrArg₂ (· + ·) ((Fintype.sum_empty _).trans (Finset.sum_eq_zero fun _ _ =>
        ite_self 0).symm) (Finset.sum_congr rfl fun j _ =>
          if_congr (and_congr_right (hr j k)) rfl rfl)
    rw [h3, CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h2
    simpa [CharTwo.add_eq_zero] using h2
  have h2 (s : Finset κ) : q (s.piecewise a 0) 0 0 = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using h.apply_zero
    | insert k s _ hs => rw [Finset.piecewise_insert, h1, hs]
  simpa using h2 Finset.univ

end LongNeck

namespace Bordism

open Join (noSymmetry)

variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq η] {N : ι → FloerSlice} {N' : κ → FloerSlice} {K : η → FloerSlice}
  {X : Bordism (Sum.elim N noSlice) (Sum.elim N' noSlice)}
  {L : Bordism (Sum.elim N noSlice) (Sum.elim N' K)}
  {C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice : Empty ⊕ Empty → FloerSlice)}
  {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} {SK : ∀ k, (K k).Symmetry}
  {left right c c'} [Nonempty L.Space] [Nonempty C.Space]

/-- **Composites of which one part has no other ends**: if the generators on the necks are
equivalent and have degree zero, then the numbers of solutions are multiplied by a constant. -/
theorem IsComposite.isOrbitCount_of_subsingleton (h : X.IsComposite L C left right c c')
    {a : X.OrientingForm (Sum.rec S noSymmetry) (Sum.rec S' noSymmetry)}
    {a₁ : L.OrientingForm (Sum.rec S noSymmetry) (Sum.rec S' SK)}
    {a₂ : C.OrientingForm (Sum.rec noSymmetry SK) (Sum.rec noSymmetry noSymmetry)}
    (ha₁ : a₁.IsPullback a left) (ha₂ : a₂.IsPullback a right)
    (hX : ∀ U ∈ X.symmetries (Sum.rec S noSymmetry) (Sum.rec S' noSymmetry), ∀ k, ∃ ε > 0, ∀ t,
      |t| < ε → (fun y => U (c k (t, y))) ∈ (SK k).group)
    (hL : ∀ u : ∀ k, (K k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ k, u k ∈ (SK k).group) →
      ∃ U ∈ L.symmetries (Sum.rec S noSymmetry) (Sum.rec S' SK), ∀ k, ∃ q, ∀ t > q,
        (fun y : (K k).Space => U (L.outgoing (.inr k) (t, y))) * (u k)⁻¹ ∈
          (K k).bundle.innerAutomorphisms) [∀ k, Subsingleton (SK k).Orbit]
    (hd : ∀ k, (SK k).degree = 0) {r : ι ⊕ Empty → ℕ} {r' : κ ⊕ Empty → ℕ} {r₁' : κ ⊕ η → ℕ}
    {r₂ : Empty ⊕ η → ℕ} {r₂' : Empty ⊕ Empty → ℕ} (hr : Injective r) (hr' : Injective r')
    (h₁ : ∀ k k', r' (.inl k) < r' (.inl k') ↔ r₁' (.inl k) < r₁' (.inl k'))
    (h₂ : ∀ j j', r₁' (.inr j) < r₁' (.inr j') ↔ r₂ (.inr j) < r₂ (.inr j'))
    (h₃ : ∀ k j, r₁' (.inl k) < r₁' (.inr j)) {n n'} (hn : L.IsOrbitCount r r₁' a₁ n)
    (hn' : C.IsOrbitCount r₂ r₂' a₂ n') (u : ∀ k, (SK k).Orbit) :
    X.IsOrbitCount r r' a fun s t => n s (Sum.rec (fun k => t (.inl k)) u) *
      n' (Sum.rec isEmptyElim u) isEmptyElim := by
  have hε : ∀ k, endSign ι κ k = 1 ∨ endSign ι κ k = -1 :=
    Sum.rec (fun _ => .inr rfl) fun _ => .inl rfl
  have h0 : (-1 : ℝ) ≠ 1 := by norm_num
  have hj {s : ι → ℕ} {s' : κ → ℕ} (hs : Injective s) (hs' : Injective s') (j k) :
      endSign ι κ j = endSign ι κ k → Sum.elim s s' j = Sum.elim s s' k → j = k := by
    rcases j with j | j <;> rcases k with k | k
    exacts [fun _ h => congrArg _ (hs h), fun h => absurd h h0, fun h => absurd h.symm h0,
      fun _ h => congrArg _ (hs' h)]
  have hrl := hr.comp Sum.inl_injective
  have hr₁' := hn.2.1
  obtain ⟨q, hq⟩ := LongNeck.exists_isFormDegree (ε := endSign ι κ) (ε' := endSign Empty Empty)
    (r₁ := Sum.elim (fun k => r₁' (.inr k)) (Sum.elim (fun i => r (.inl i)) fun k => r₁' (.inl k)))
    (r₂ := Sum.elim (fun k => r₂ (.inr k)) (Sum.elim (fun i => r₂ (.inl i)) fun k => r₂' (.inl k)))
    (r := Sum.elim (Sum.elim (fun i => r (.inl i)) fun k => r' (.inl k))
      (Sum.elim (fun i => r (.inr i)) fun k => r' (.inr k))) hε isEmptyElim
    (hj hrl (hr₁'.comp Sum.inl_injective)) isEmptyElim
    (Sum.rec (fun j => Sum.rec (fun k h h' => congrArg _
      (hj hrl (hr'.comp Sum.inl_injective) j k h h')) isEmptyElim) isEmptyElim) h₂
    (Sum.rec (fun _ h => absurd h h0) fun k _ j => h₃ k j) isEmptyElim
  have hq0 (a b) : q a b 0 = 0 := hq.apply_eq_zero (by
    rintro (j | j) (k | k) h
    exacts [.rfl, absurd h h0, absurd h.symm h0, h₁ k j]) a b
  refine (congrArg (X.IsOrbitCount r r' a) (funext₂ fun s t => ?_)).mp
    (h.isOrbitCount ha₁ ha₂ hX hL hr hr' hq hn hn')
  rw [Fintype.sum_subsingleton _ u]
  simp only [hd, Pi.zero_apply, Finset.sum_const_zero, hq0, ZMod.val_zero, pow_zero, one_mul]
  refine congrArg₂ (· * ·) (congrArg (n · _) (funext ?_)) (congrArg₂ n' (funext ?_) (funext ?_))
  exacts [Sum.rec (fun _ => rfl) isEmptyElim, Sum.rec isEmptyElim fun _ => rfl, isEmptyElim]

end Bordism

end FurtherProofs.Orbifold
