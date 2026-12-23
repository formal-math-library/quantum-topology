import Canon.Lemmas.Khovanov.CubeCommutes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Basic

/-!
# Change of basis in a cube of resolutions

Change of basis of the Frobenius algebra in an abstract cube of resolutions.

The incidence matrix of the cube of resolutions is built from the structure constants of a
multiplication and a comultiplication on a module with the basis `false`, `true`.  A change of
basis of that module, applied to every circle of every smoothing, conjugates the incidence matrix
of one pair of structure constants into that of another pair.  With the change of basis that
diagonalises `ℤ[x]/(x² - 1)` this turns Lee's complex into a complex whose edge maps keep the
labels of the circles.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset

section LocalSums

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The product of a commutative monoid valued function over a finite type, with the factors at
two different points taken out. -/
theorem prod_eq_mul_mul_prod_filter {M : Type*} [CommMonoid M] {P Q : A} (hPQ : P ≠ Q)
    (h : A → M) :
    ∏ a, h a = h P * h Q * ∏ a ∈ univ.filter (fun a => a ≠ P ∧ a ≠ Q), h a := by
  have h1 : (univ.filter fun a => a ≠ P ∧ a ≠ Q) = (univ.erase P).erase Q := by
    ext a
    simp [and_comm]
  have hQ : Q ∈ univ.erase P := by simp [hPQ.symm]
  rw [h1, mul_assoc, Finset.mul_prod_erase _ _ hQ, Finset.mul_prod_erase _ _ (mem_univ P)]

/-- A sum over the labellings `c` of the circles in `A` that are prescribed away from two circles
`P ≠ Q`: the sum runs over the two labels of `P` and `Q`, and the factors of the other circles
come out. -/
theorem sum_fine_labellings {P Q : A} (hPQ : P ≠ Q) (F : Bool → Bool → ℤ) (ℓ ref : A → Bool)
    (w : Bool → Bool → ℤ) :
    ∑ c : A → Bool, (if ∀ a, a ≠ P → a ≠ Q → c a = ref a then w (c P) (c Q) else 0) *
        ∏ a, F (ℓ a) (c a) =
      (∑ r₁, ∑ r₂, w r₁ r₂ * (F (ℓ P) r₁ * F (ℓ Q) r₂)) *
        ∏ a ∈ univ.filter (fun a => a ≠ P ∧ a ≠ Q), F (ℓ a) (ref a) := by
  classical
  set k : Bool × Bool → A → Bool :=
    fun r => Function.update (Function.update ref P r.1) Q r.2 with hk
  have hkP : ∀ r, k r P = r.1 := fun r => by
    simp only [hk]
    rw [Function.update_of_ne hPQ, Function.update_self]
  have hkQ : ∀ r, k r Q = r.2 := fun r => by
    simp only [hk]
    rw [Function.update_self]
  have hkoff : ∀ r a, a ≠ P → a ≠ Q → k r a = ref a := fun r a h1 h2 => by
    simp only [hk]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hinj : Function.Injective k := by
    intro r r' h
    have h1 := congrFun h P
    have h2 := congrFun h Q
    rw [hkP, hkP] at h1
    rw [hkQ, hkQ] at h2
    exact Prod.ext h1 h2
  have himage : (univ.filter fun c : A → Bool => ∀ a, a ≠ P → a ≠ Q → c a = ref a) =
      univ.image k := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hc
      refine ⟨(c P, c Q), ?_⟩
      funext a
      by_cases h1 : a = P
      · subst h1
        exact hkP _
      · by_cases h2 : a = Q
        · subst h2
          exact hkQ _
        · rw [hkoff _ a h1 h2, hc a h1 h2]
    · rintro ⟨r, rfl⟩ a h1 h2
      exact hkoff r a h1 h2
  calc ∑ c : A → Bool, (if ∀ a, a ≠ P → a ≠ Q → c a = ref a then w (c P) (c Q) else 0) *
          ∏ a, F (ℓ a) (c a)
      = ∑ c ∈ univ.filter (fun c : A → Bool => ∀ a, a ≠ P → a ≠ Q → c a = ref a),
          w (c P) (c Q) * ∏ a, F (ℓ a) (c a) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs
        · rfl
        · rw [zero_mul]
    _ = ∑ r : Bool × Bool, w r.1 r.2 * ∏ a, F (ℓ a) (k r a) := by
        rw [himage, Finset.sum_image (fun x _ y _ h => hinj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hkP, hkQ]
    _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [prod_eq_mul_mul_prod_filter hPQ, hkP, hkQ]
        have : ∏ a ∈ univ.filter (fun a => a ≠ P ∧ a ≠ Q), F (ℓ a) (k (r₁, r₂) a) =
            ∏ a ∈ univ.filter (fun a => a ≠ P ∧ a ≠ Q), F (ℓ a) (ref a) := by
          refine Finset.prod_congr rfl fun a ha => ?_
          rw [mem_filter] at ha
          rw [hkoff _ a ha.2.1 ha.2.2]
        rw [this]
        ring

/-- A sum over the labellings `k` of the circles in `B`, where `f : A → B` merges the two circles
`P`, `Q` and is bijective elsewhere, and `k` is prescribed away from the merged circle: the sum
runs over the label of the merged circle, and the factors of the other circles come out. -/
theorem sum_coarse_labellings {f : A → B} {P Q : A} (hf : Function.Surjective f)
    (hfPQ : f P = f Q)
    (hinj : ∀ a a', f a = f a' → a = a' ∨ ((a = P ∨ a = Q) ∧ (a' = P ∨ a' = Q)))
    (F : Bool → Bool → ℤ) (ℓ : A → Bool) (c' : B → Bool) (w : Bool → ℤ) :
    ∑ k : B → Bool, (if ∀ a, a ≠ P → a ≠ Q → k (f a) = ℓ a then w (k (f P)) else 0) *
        ∏ b, F (k b) (c' b) =
      (∑ r, w r * F r (c' (f P))) *
        ∏ a ∈ univ.filter (fun a => a ≠ P ∧ a ≠ Q), F (ℓ a) (c' (f a)) := by
  classical
  set τ : B → A := Function.surjInv hf with hτ
  have hfτ : ∀ b, f (τ b) = b := Function.surjInv_eq hf
  have hoff : ∀ a, a ≠ P → a ≠ Q → f a ≠ f P := by
    intro a h1 h2 h
    rcases hinj a P h with h3 | ⟨h3, -⟩
    · exact h1 h3
    · exact h3.elim h1 h2
  have hτf : ∀ a, a ≠ P → a ≠ Q → τ (f a) = a := by
    intro a h1 h2
    rcases hinj _ _ (hfτ (f a)) with h3 | ⟨-, h3⟩
    · exact h3
    · exact (h3.elim h1 h2).elim
  have hτoff : ∀ b, b ≠ f P → τ b ≠ P ∧ τ b ≠ Q := by
    intro b hb
    constructor
    · intro h
      apply hb
      rw [← hfτ b, h]
    · intro h
      apply hb
      rw [← hfτ b, h, hfPQ]
  set k : Bool → B → Bool := fun r => Function.update (fun b => ℓ (τ b)) (f P) r with hk
  have hkR : ∀ r, k r (f P) = r := fun r => by
    simp only [hk]
    rw [Function.update_self]
  have hkoff : ∀ r b, b ≠ f P → k r b = ℓ (τ b) := fun r b hb => by
    simp only [hk]
    rw [Function.update_of_ne hb]
  have hkinj : Function.Injective k := by
    intro r r' h
    have := congrFun h (f P)
    rwa [hkR, hkR] at this
  have himage : (univ.filter fun k' : B → Bool => ∀ a, a ≠ P → a ≠ Q → k' (f a) = ℓ a) =
      univ.image k := by
    ext k'
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hc
      refine ⟨k' (f P), ?_⟩
      funext b
      by_cases hb : b = f P
      · rw [hb, hkR]
      · rw [hkoff _ b hb]
        have := hc (τ b) (hτoff b hb).1 (hτoff b hb).2
        rw [hfτ] at this
        exact this.symm
    · rintro ⟨r, rfl⟩ a h1 h2
      rw [hkoff r _ (hoff a h1 h2), hτf a h1 h2]
  calc ∑ k' : B → Bool, (if ∀ a, a ≠ P → a ≠ Q → k' (f a) = ℓ a then w (k' (f P)) else 0) *
          ∏ b, F (k' b) (c' b)
      = ∑ k' ∈ univ.filter (fun k' : B → Bool => ∀ a, a ≠ P → a ≠ Q → k' (f a) = ℓ a),
          w (k' (f P)) * ∏ b, F (k' b) (c' b) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs
        · rfl
        · rw [zero_mul]
    _ = ∑ r : Bool, w r * ∏ b, F (k r b) (c' b) := by
        rw [himage, Finset.sum_image (fun x _ y _ h => hkinj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hkR]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_prod_erase univ _ (mem_univ (f P)), hkR]
        have : ∏ b ∈ univ.erase (f P), F (k r b) (c' b) =
            ∏ a ∈ univ.filter (fun a => a ≠ P ∧ a ≠ Q), F (ℓ a) (c' (f a)) := by
          refine Finset.prod_nbij' τ f ?_ ?_ ?_ ?_ ?_
          · intro b hb
            rw [mem_erase] at hb
            rw [mem_filter]
            exact ⟨mem_univ _, hτoff b hb.1⟩
          · intro a ha
            rw [mem_filter] at ha
            rw [mem_erase]
            exact ⟨hoff a ha.2.1 ha.2.2, mem_univ _⟩
          · intro b _
            exact hfτ b
          · intro a ha
            rw [mem_filter] at ha
            exact hτf a ha.2.1 ha.2.2
          · intro b hb
            rw [mem_erase] at hb
            rw [hkoff r b hb.1, hfτ]
        rw [this]
        ring

end LocalSums

section Local

variable {X A B : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The weight of a pair of labellings of the circles in `A` for a change of basis `g` of the
module with basis `false`, `true`: the product over the circles of the entries of `g`. -/
def labelWeight (g : Bool → Bool → ℤ) (ℓ c : A → Bool) : ℤ := ∏ a, g (ℓ a) (c a)

omit [Fintype B] [DecidableEq B] in
/-- The coefficient of a merge edge, read on the circles of the finer smoothing through the map
`f` that sends a circle to the circle containing it after the merge. -/
theorem Refines.edgeCoeff_merge {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q)
    (hφ : Function.Surjective φ) {f : A → B} (hf : ∀ u, f (φ u) = ψ u)
    (m Δ : Bool → Bool → Bool → ℤ) (ℓ : A → Bool) (k : B → Bool) :
    edgeCoeff φ ψ p q m Δ ℓ k =
      if ∀ a, a ≠ φ p → a ≠ φ q → k (f a) = ℓ a then m (ℓ (φ p)) (ℓ (φ q)) (k (f (φ p)))
      else 0 := by
  unfold edgeCoeff
  rw [if_neg h.1, hf]
  refine if_congr ⟨fun H a h1 h2 => ?_, fun H z h1 h2 => ?_⟩ rfl rfl
  · obtain ⟨z, rfl⟩ := hφ a
    rw [hf]
    exact H z h1 h2
  · rw [← hf]
    exact H (φ z) h1 h2

omit [Fintype B] in
/-- The coefficient of a split edge, read on the circles of the finer smoothing through the map
`f` that sends a circle to the circle containing it before the split. -/
theorem Refines.edgeCoeff_split {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q)
    (hφ : Function.Surjective φ) {f : A → B} (hf : ∀ u, f (φ u) = ψ u)
    (m Δ : Bool → Bool → Bool → ℤ) (ℓ : B → Bool) (k : A → Bool) :
    edgeCoeff ψ φ p q m Δ ℓ k =
      if ∀ a, a ≠ φ p → a ≠ φ q → k a = ℓ (f a) then Δ (ℓ (f (φ p))) (k (φ p)) (k (φ q))
      else 0 := by
  unfold edgeCoeff
  rw [if_pos h.2.1, hf]
  refine if_congr ⟨fun H a h1 h2 => ?_, fun H z h1 h2 => ?_⟩ rfl rfl
  · obtain ⟨z, rfl⟩ := hφ a
    rw [hf]
    refine H z (fun h3 => ?_) (fun h3 => ?_)
    · rcases (h.coarse_eq_iff z).1 h3 with h4 | h4
      · exact h1 h4
      · exact h2 h4
    · rw [← h.2.1] at h3
      rcases (h.coarse_eq_iff z).1 h3 with h4 | h4
      · exact h1 h4
      · exact h2 h4
  · rw [← hf]
    refine H (φ z) (fun h3 => h1 (h.of_fine_eq h3)) (fun h3 => h2 (h.of_fine_eq h3))

/-- **Change of basis along a merge edge.**  If the change of basis `g` intertwines the
multiplication `m` with the multiplication `m'`, then on a merge edge the weights of `g`
intertwine the coefficients of `m` with those of `m'`. -/
theorem Refines.sum_edgeCoeff_mul_labelWeight_merge {φ : X → A} {ψ : X → B} {p q : X}
    (h : Refines φ ψ p q) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    {g : Bool → Bool → ℤ} {m m' : Bool → Bool → Bool → ℤ} (Δ Δ' : Bool → Bool → Bool → ℤ)
    (Hm : ∀ a b γ, ∑ r, m a b r * g r γ = ∑ r₁, ∑ r₂, m' r₁ r₂ γ * (g a r₁ * g b r₂))
    (ℓ : A → Bool) (c' : B → Bool) :
    ∑ k : B → Bool, edgeCoeff φ ψ p q m Δ ℓ k * labelWeight g k c' =
      ∑ c : A → Bool, labelWeight g ℓ c * edgeCoeff φ ψ p q m' Δ' c c' := by
  classical
  set f : A → B := fun a => ψ (Function.surjInv hφ a) with hfdef
  have hf : ∀ u, f (φ u) = ψ u := fun u => h.of_fine_eq (Function.surjInv_eq hφ (φ u))
  have hfs : Function.Surjective f := fun b => by
    obtain ⟨u, rfl⟩ := hψ b
    exact ⟨φ u, hf u⟩
  have hfPQ : f (φ p) = f (φ q) := by rw [hf, hf, h.2.1]
  have hinj : ∀ a a', f a = f a' →
      a = a' ∨ ((a = φ p ∨ a = φ q) ∧ (a' = φ p ∨ a' = φ q)) := by
    intro a a' haa
    obtain ⟨u, rfl⟩ := hφ a
    obtain ⟨v, rfl⟩ := hφ a'
    rw [hf, hf] at haa
    exact (h.2.2 u v).1 haa
  have e1 : ∀ k : B → Bool, edgeCoeff φ ψ p q m Δ ℓ k * labelWeight g k c' =
      (if ∀ a, a ≠ φ p → a ≠ φ q → k (f a) = ℓ a then m (ℓ (φ p)) (ℓ (φ q)) (k (f (φ p)))
        else 0) * ∏ b, g (k b) (c' b) := fun k => by
    rw [h.edgeCoeff_merge hφ hf]
    rfl
  have e2 : ∀ c : A → Bool, labelWeight g ℓ c * edgeCoeff φ ψ p q m' Δ' c c' =
      (if ∀ a, a ≠ φ p → a ≠ φ q → c a = c' (f a) then m' (c (φ p)) (c (φ q)) (c' (f (φ p)))
        else 0) * ∏ a, g (ℓ a) (c a) := fun c => by
    rw [h.edgeCoeff_merge hφ hf, mul_comm]
    congr 1
    exact if_congr (forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ => eq_comm)
      rfl rfl
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun c _ => e2 c,
    sum_coarse_labellings hfs hfPQ hinj g ℓ c' (fun r => m (ℓ (φ p)) (ℓ (φ q)) r),
    sum_fine_labellings h.1 g ℓ (fun a => c' (f a)) (fun r₁ r₂ => m' r₁ r₂ (c' (f (φ p)))), Hm]

/-- **Change of basis along a split edge.**  If the change of basis `g` intertwines the
comultiplication `Δ` with the comultiplication `Δ'`, then on a split edge the weights of `g`
intertwine the coefficients of `Δ` with those of `Δ'`. -/
theorem Refines.sum_edgeCoeff_mul_labelWeight_split {φ : X → A} {ψ : X → B} {p q : X}
    (h : Refines φ ψ p q) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    {g : Bool → Bool → ℤ} (m m' : Bool → Bool → Bool → ℤ) {Δ Δ' : Bool → Bool → Bool → ℤ}
    (HΔ : ∀ a γ₁ γ₂, ∑ r₁, ∑ r₂, Δ a r₁ r₂ * (g r₁ γ₁ * g r₂ γ₂) = ∑ r, Δ' r γ₁ γ₂ * g a r)
    (ℓ : B → Bool) (c' : A → Bool) :
    ∑ k : A → Bool, edgeCoeff ψ φ p q m Δ ℓ k * labelWeight g k c' =
      ∑ c : B → Bool, labelWeight g ℓ c * edgeCoeff ψ φ p q m' Δ' c c' := by
  classical
  set f : A → B := fun a => ψ (Function.surjInv hφ a) with hfdef
  have hf : ∀ u, f (φ u) = ψ u := fun u => h.of_fine_eq (Function.surjInv_eq hφ (φ u))
  have hfs : Function.Surjective f := fun b => by
    obtain ⟨u, rfl⟩ := hψ b
    exact ⟨φ u, hf u⟩
  have hfPQ : f (φ p) = f (φ q) := by rw [hf, hf, h.2.1]
  have hinj : ∀ a a', f a = f a' →
      a = a' ∨ ((a = φ p ∨ a = φ q) ∧ (a' = φ p ∨ a' = φ q)) := by
    intro a a' haa
    obtain ⟨u, rfl⟩ := hφ a
    obtain ⟨v, rfl⟩ := hφ a'
    rw [hf, hf] at haa
    exact (h.2.2 u v).1 haa
  have e1 : ∀ k : A → Bool, edgeCoeff ψ φ p q m Δ ℓ k * labelWeight g k c' =
      (if ∀ a, a ≠ φ p → a ≠ φ q → k a = ℓ (f a) then Δ (ℓ (f (φ p))) (k (φ p)) (k (φ q))
        else 0) * ∏ a, (fun u v => g v u) (c' a) (k a) := fun k => by
    rw [h.edgeCoeff_split hφ hf]
    rfl
  have e2 : ∀ c : B → Bool, labelWeight g ℓ c * edgeCoeff ψ φ p q m' Δ' c c' =
      (if ∀ a, a ≠ φ p → a ≠ φ q → c (f a) = c' a then Δ' (c (f (φ p))) (c' (φ p)) (c' (φ q))
        else 0) * ∏ b, (fun u v => g v u) (c b) (ℓ b) := fun c => by
    rw [h.edgeCoeff_split hφ hf, mul_comm]
    congr 1
    exact if_congr (forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ => eq_comm)
      rfl rfl
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun c _ => e2 c,
    sum_fine_labellings h.1 (fun u v => g v u) c' (fun a => ℓ (f a))
      (fun r₁ r₂ => Δ (ℓ (f (φ p))) r₁ r₂),
    sum_coarse_labellings hfs hfPQ hinj (fun u v => g v u) c' ℓ
      (fun r => Δ' r (c' (φ p)) (c' (φ q))), HΔ]

/-- **Change of basis along an edge of the cube.**  If the change of basis `g` intertwines the
multiplication `m` with `m'` and the comultiplication `Δ` with `Δ'`, then on an edge that is a
merge or a split the weights of `g` intertwine the coefficients of `(m, Δ)` with those of
`(m', Δ')`. -/
theorem MergeOrSplit.sum_edgeCoeff_mul_labelWeight {f : X → A} {f' : X → B} {p q : X}
    (h : MergeOrSplit f f' p q) (hf : Function.Surjective f) (hf' : Function.Surjective f')
    {g : Bool → Bool → ℤ} {m m' Δ Δ' : Bool → Bool → Bool → ℤ}
    (Hm : ∀ a b γ, ∑ r, m a b r * g r γ = ∑ r₁, ∑ r₂, m' r₁ r₂ γ * (g a r₁ * g b r₂))
    (HΔ : ∀ a γ₁ γ₂, ∑ r₁, ∑ r₂, Δ a r₁ r₂ * (g r₁ γ₁ * g r₂ γ₂) = ∑ r, Δ' r γ₁ γ₂ * g a r)
    (ℓ : A → Bool) (c' : B → Bool) :
    ∑ k : B → Bool, edgeCoeff f f' p q m Δ ℓ k * labelWeight g k c' =
      ∑ c : A → Bool, labelWeight g ℓ c * edgeCoeff f f' p q m' Δ' c c' := by
  rcases h with h | h
  · exact h.sum_edgeCoeff_mul_labelWeight_merge hf hf' Δ Δ' Hm ℓ c'
  · exact h.sum_edgeCoeff_mul_labelWeight_split hf' hf m m' HΔ ℓ c'

end Local

section Global

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The change of basis `g` applied to every circle of every smoothing, as a matrix on the
enhanced states: the entry at two enhanced states of one smoothing is the weight of their
labellings, and the entry at enhanced states of different smoothings is zero. -/
def transfer (g : Bool → Bool → ℤ) (x y : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  if h : x.1 = y.1 then labelWeight g x.2 (fun C => y.2 (cast (congrArg Circ h) C)) else 0

omit [∀ s, DecidableEq (Circ s)] in
/-- The change of basis on two enhanced states of one smoothing. -/
theorem transfer_mk (g : Bool → Bool → ℤ) (s : Fin n → Bool) (ℓ c : Circ s → Bool) :
    transfer g (⟨s, ℓ⟩ : Σ s : Fin n → Bool, Circ s → Bool) ⟨s, c⟩ = labelWeight g ℓ c := by
  unfold transfer
  rw [dif_pos rfl]
  rfl

omit [∀ s, DecidableEq (Circ s)] in
/-- The change of basis vanishes on enhanced states of different smoothings. -/
theorem transfer_of_ne (g : Bool → Bool → ℤ) {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : x.1 ≠ y.1) : transfer g x y = 0 :=
  dif_neg h

/-- A sum against a column of the change of basis runs over the labellings of one smoothing. -/
theorem sum_mul_transfer (g : Bool → Bool → ℤ) (F : (Σ s : Fin n → Bool, Circ s → Bool) → ℤ)
    (z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, F y * transfer g y z = ∑ k : Circ z.1 → Bool, F ⟨z.1, k⟩ * labelWeight g k z.2 := by
  obtain ⟨t, c⟩ := z
  rw [Fintype.sum_sigma, Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [transfer_mk]
  · intro s _ hs
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [transfer_of_ne g (x := ⟨s, k⟩) (y := ⟨t, c⟩) hs, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- A sum against a row of the change of basis runs over the labellings of one smoothing. -/
theorem sum_transfer_mul (g : Bool → Bool → ℤ) (F : (Σ s : Fin n → Bool, Circ s → Bool) → ℤ)
    (x : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, transfer g x y * F y = ∑ c : Circ x.1 → Bool, labelWeight g x.2 c * F ⟨x.1, c⟩ := by
  obtain ⟨s, ℓ⟩ := x
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [transfer_mk]
  · intro t _ ht
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [transfer_of_ne g (x := ⟨s, ℓ⟩) (y := ⟨t, k⟩) (Ne.symm ht), zero_mul]
  · intro h
    exact absurd (mem_univ _) h

/-- **Change of basis in the cube of resolutions.**  Let every map `circleOf s` be surjective and
every edge of the cube a merge or a split.  If the change of basis `g` intertwines the
multiplication `m` with `m'` and the comultiplication `Δ` with `Δ'`, then the matrix of `g` on
enhanced states intertwines the incidence matrix of `(m, Δ)` with that of `(m', Δ')`. -/
theorem cubeIncidence_mul_transfer (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {g : Bool → Bool → ℤ} {m m' Δ Δ' : Bool → Bool → Bool → ℤ}
    (Hm : ∀ a b γ, ∑ r, m a b r * g r γ = ∑ r₁, ∑ r₂, m' r₁ r₂ γ * (g a r₁ * g b r₂))
    (HΔ : ∀ a γ₁ γ₂, ∑ r₁, ∑ r₂, Δ a r₁ r₂ * (g r₁ γ₁ * g r₂ γ₂) = ∑ r, Δ' r γ₁ γ₂ * g a r)
    (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, cubeIncidence circleOf p q m Δ x y * transfer g y z =
      ∑ y, transfer g x y * cubeIncidence circleOf p q m' Δ' y z := by
  rw [sum_mul_transfer, sum_transfer_mul]
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, c'⟩ := z
  simp only [cubeIncidence_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : s c = false ∧ t = Function.update s c true
  · have key := (hMS s t c hc.1 hc.2).sum_edgeCoeff_mul_labelWeight (hsurj s) (hsurj t) Hm HΔ
      ℓ c'
    have e1 : ∀ k : Circ t → Bool, edgeSign s c *
        edgeEntry circleOf p q m Δ c (⟨s, ℓ⟩ : Σ s : Fin n → Bool, Circ s → Bool) ⟨t, k⟩ *
          labelWeight g k c' =
        edgeSign s c * (edgeCoeff (circleOf s) (circleOf t) (p c) (q c) m Δ ℓ k *
          labelWeight g k c') := fun k => by
      unfold edgeEntry
      rw [if_pos hc, mul_assoc]
    have e2 : ∀ k : Circ s → Bool, labelWeight g ℓ k * (edgeSign s c *
        edgeEntry circleOf p q m' Δ' c (⟨s, k⟩ : Σ s : Fin n → Bool, Circ s → Bool) ⟨t, c'⟩) =
        edgeSign s c * (labelWeight g ℓ k *
          edgeCoeff (circleOf s) (circleOf t) (p c) (q c) m' Δ' k c') := fun k => by
      unfold edgeEntry
      rw [if_pos hc, mul_left_comm]
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun k _ => e2 k,
      ← Finset.mul_sum, ← Finset.mul_sum, key]
  · have e1 : ∀ k : Circ t → Bool,
        edgeEntry circleOf p q m Δ c (⟨s, ℓ⟩ : Σ s : Fin n → Bool, Circ s → Bool) ⟨t, k⟩ = 0 :=
      fun k => if_neg hc
    have e2 : ∀ k : Circ s → Bool,
        edgeEntry circleOf p q m' Δ' c (⟨s, k⟩ : Σ s : Fin n → Bool, Circ s → Bool) ⟨t, c'⟩ = 0 :=
      fun k => if_neg hc
    simp only [e1, e2, mul_zero, zero_mul, Finset.sum_const_zero]

end Global

section Hadamard

/-- The change of basis that diagonalises the multiplication of `ℤ[x]/(x² - 1)`: the matrix with
rows `(1, 1)` and `(1, -1)`. -/
def hadamard (a b : Bool) : ℤ := if a && b then -1 else 1

/-- The square of the matrix `hadamard` is twice the identity. -/
theorem sum_hadamard_mul_hadamard (a b : Bool) :
    ∑ r, hadamard a r * hadamard r b = if a = b then 2 else 0 := by
  revert a b
  decide

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The square of the matrix of weights of `hadamard` on the labellings of the circles in `A` is
`2 ^ Fintype.card A` times the identity. -/
theorem sum_labelWeight_hadamard_mul (ℓ k : A → Bool) :
    ∑ c : A → Bool, labelWeight hadamard ℓ c * labelWeight hadamard c k =
      if ℓ = k then 2 ^ Fintype.card A else 0 := by
  have h1 : ∀ c : A → Bool, labelWeight hadamard ℓ c * labelWeight hadamard c k =
      ∏ a, hadamard (ℓ a) (c a) * hadamard (c a) (k a) := fun c => by
    unfold labelWeight
    rw [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun c _ => h1 c,
    ← Fintype.prod_sum (fun a r => hadamard (ℓ a) r * hadamard r (k a)),
    Finset.prod_congr rfl fun a _ => sum_hadamard_mul_hadamard (ℓ a) (k a), Finset.prod_ite_zero]
  by_cases h : ℓ = k
  · rw [if_pos h, if_pos (fun a _ => congrFun h a), Finset.prod_const, Finset.card_univ]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (funext fun a => h' a (mem_univ a))

variable {n : ℕ} {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]
  [∀ s, Fintype (Circ s)]

/-- The square of the matrix of `hadamard` on enhanced states is diagonal, with the entry
`2 ^ k` at an enhanced state whose smoothing has `k` circles. -/
theorem sum_transfer_hadamard_mul (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, transfer hadamard x y * transfer hadamard y z =
      if x = z then 2 ^ Fintype.card (Circ x.1) else 0 := by
  rw [sum_transfer_mul]
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, k⟩ := z
  by_cases hst : s = t
  · subst hst
    simp only [transfer_mk]
    rw [sum_labelWeight_hadamard_mul]
    by_cases hℓk : ℓ = k
    · rw [if_pos hℓk, if_pos (by rw [hℓk])]
    · rw [if_neg hℓk, if_neg]
      intro h
      exact hℓk (eq_of_heq (Sigma.mk.inj h).2)
  · rw [if_neg (fun h => hst (congrArg Sigma.fst h))]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [transfer_of_ne hadamard (x := ⟨s, c⟩) (y := ⟨t, k⟩) hst, mul_zero]

end Hadamard

end CubeCommutes

end KhovanovB
