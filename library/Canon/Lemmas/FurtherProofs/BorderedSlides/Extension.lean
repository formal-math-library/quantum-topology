/-
Morphisms of A-infinity modules are determined by a quasi-isomorphic subalgebra.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Boundary
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extension of morphisms from a subalgebra

Let `B` be a subalgebra with the idempotents that the differential preserves, such that the
quotient by it has no homology.  The algebra then contracts onto `B`, compatibly with the
idempotents.  The contraction acts on the families of maps between two modules, one input after
the other, and shows that a closed family that vanishes on `B` is the boundary of such a family.

## Main results

* `FurtherProofs.exists_contraction`: the contraction onto a subalgebra.
* `FurtherProofs.exists_boundary_eq`: closed families that vanish on the subalgebra.
-/

namespace FurtherProofs

open BorderedFloer AInfinityModule FurtherNotions

section Contraction

/-- An endomorphism of square zero of a vector space over `F₂` without homology has a
contraction. -/
theorem exists_linear_contraction {Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q]
    (d : Q →ₗ[ZMod 2] Q) (hd : ∀ x, d (d x) = 0) (h : ∀ x, d x = 0 → ∃ y, d y = x) :
    ∃ s : Q →ₗ[ZMod 2] Q, ∀ x, d (s x) + s (d x) = x := by
  have two : ∀ x : Q, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  obtain ⟨g, hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨π, hπ⟩ := (LinearMap.range d).subtype.exists_leftInverse_of_injective
    (LinearMap.range d).ker_subtype
  have key : ∀ x, d (g (π (d x))) = d x := fun x => by
    have h1 : π (d x) = d.rangeRestrict x := LinearMap.congr_fun hπ (d.rangeRestrict x)
    rw [h1]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (d.rangeRestrict x))
  -- `e` is the projection onto a complement of the cycles
  let e : Q →ₗ[ZMod 2] Q := (g ∘ₗ π) ∘ₗ d
  have he : ∀ x, d (e x) = d x := key
  refine ⟨e ∘ₗ (g ∘ₗ π) ∘ₗ (LinearMap.id + e), fun x => ?_⟩
  have hx : d (x + e x) = 0 := by rw [map_add, he, two]
  obtain ⟨y, hy⟩ := h _ hx
  have h1 : d (e (g (π (x + e x)))) = x + e x := by rw [he, ← hy, key]
  have h2 : e (g (π (d x + e (d x)))) = e x := by
    have h0 : e (d x) = 0 := by simp [e, hd]
    rw [h0, add_zero]
    change g (π (d (g (π (d x))))) = g (π (d x))
    rw [key]
  change d (e (g (π (x + e x)))) + e (g (π (d x + e (d x)))) = x
  rw [h1, h2, add_assoc, two, add_zero]

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]

/-- **The contraction onto a subalgebra.**  If the quotient by the subalgebra has no homology,
there is a homotopy that vanishes on the subalgebra, is linear over the idempotents and joins the
identity to a map into the subalgebra. -/
theorem exists_contraction (D : GroundedDGA A I) {B : Subalgebra (ZMod 2) A}
    (hι : ∀ i, D.ι i ∈ B) (hd : ∀ b ∈ B, D.d b ∈ B)
    (h : ∀ a, D.d a ∈ B → ∃ a', a + D.d a' ∈ B) :
    ∃ s : A →ₗ[ZMod 2] A, (∀ b ∈ B, s b = 0) ∧ (∀ a, a + D.d (s a) + s (D.d a) ∈ B) ∧
      (∀ i a, s (D.ι i * a) = D.ι i * s a) ∧ ∀ i a, s (a * D.ι i) = s a * D.ι i := by
  have two : ∀ x : A, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  let N := Subalgebra.toSubmodule B
  have hN : N ≤ N.comap D.d := fun b hb => hd b hb
  obtain ⟨s₀, hs₀⟩ := exists_linear_contraction (N.mapQ N D.d hN)
    (fun x => by
      obtain ⟨a, rfl⟩ := N.mkQ_surjective x
      simp [D.d_d])
    fun x hx => by
      obtain ⟨a, rfl⟩ := N.mkQ_surjective x
      obtain ⟨a', ha'⟩ := h a ((Submodule.Quotient.mk_eq_zero N).1 hx)
      refine ⟨N.mkQ a', (Submodule.Quotient.eq N).2 ?_⟩
      have : D.d a' - a = a + D.d a' := by
        rw [sub_eq_iff_eq_add, add_comm a, add_assoc, two, add_zero]
      exact this ▸ ha'
  obtain ⟨σ, hσ⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  have hσ' : ∀ x, N.mkQ (σ x) = x := LinearMap.congr_fun hσ
  let s₁ : A →ₗ[ZMod 2] A := σ ∘ₗ s₀ ∘ₗ N.mkQ
  have h₁ : ∀ b ∈ B, s₁ b = 0 := fun b hb => by
    have : N.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero N).2 hb
    simp [s₁, this]
  have h₂ : ∀ a, a + D.d (s₁ a) + s₁ (D.d a) ∈ B := fun a => by
    refine (Submodule.Quotient.mk_eq_zero N).1 ?_
    change N.mkQ (a + D.d (σ (s₀ (N.mkQ a))) + σ (s₀ (N.mkQ (D.d a)))) = 0
    have e₁ : N.mkQ (D.d (σ (s₀ (N.mkQ a)))) = N.mapQ N D.d hN (s₀ (N.mkQ a)) := by
      conv_rhs => rw [← hσ' (s₀ (N.mkQ a))]
      rfl
    have e₂ : N.mkQ (D.d a) = N.mapQ N D.d hN (N.mkQ a) := rfl
    rw [map_add, map_add, hσ', e₁, e₂, add_assoc, hs₀, ← map_add, two, map_zero]
  let s : A →ₗ[ZMod 2] A := ∑ i, ∑ j, LinearMap.mulLeftRight (ZMod 2) (D.ι i, D.ι j) ∘ₗ s₁ ∘ₗ
    LinearMap.mulLeftRight (ZMod 2) (D.ι i, D.ι j)
  have hs : ∀ a, s a = ∑ i, ∑ j, D.ι i * s₁ (D.ι i * a * D.ι j) * D.ι j := fun a => by
    simp [s, LinearMap.sum_apply]
  have hdl : ∀ i a, D.d (D.ι i * a) = D.ι i * D.d a := fun i a => by
    rw [D.d_mul, D.d_ι, zero_mul, zero_add]
  have hdr : ∀ i a, D.d (a * D.ι i) = D.d a * D.ι i := fun i a => by
    rw [D.d_mul, D.d_ι, mul_zero, add_zero]
  have hsum : ∀ a : A, a = ∑ i, ∑ j, D.ι i * (D.ι i * a * D.ι j) * D.ι j := fun a => by
    have h1 : ∀ i j, D.ι i * (D.ι i * a * D.ι j) * D.ι j = D.ι i * a * D.ι j := fun i j => by
      rw [mul_assoc (D.ι i) a, ← mul_assoc (D.ι i), D.ι_mul_ι, if_pos rfl, mul_assoc, mul_assoc,
        D.ι_mul_ι, if_pos rfl]
    simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul, D.sum_ι, mul_one, one_mul]
  refine ⟨s, fun b hb => ?_, fun a => ?_, fun i a => ?_, fun i a => ?_⟩
  · rw [hs]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [h₁ _ (B.mul_mem (B.mul_mem (hι i) hb) (hι j)), mul_zero, zero_mul]
  · have e : a + D.d (s a) + s (D.d a) = ∑ i, ∑ j, D.ι i * (D.ι i * a * D.ι j +
        D.d (s₁ (D.ι i * a * D.ι j)) + s₁ (D.d (D.ι i * a * D.ι j))) * D.ι j := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, ← hsum, hs, map_sum, hdl, hdr]
    rw [e]
    exact B.sum_mem fun i _ => B.sum_mem fun j _ => B.mul_mem (B.mul_mem (hι i) (h₂ _)) (hι j)
  · simp only [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc (D.ι j) (D.ι i) a, ← mul_assoc (D.ι i) _ (D.ι l), ← mul_assoc (D.ι i) (D.ι j),
      D.ι_mul_ι, D.ι_mul_ι]
    by_cases e : i = j
    · subst e
      simp
    · simp [e, Ne.symm e]
  · simp only [hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc (D.ι l) a, mul_assoc (D.ι l * a) (D.ι i), mul_assoc _ (D.ι j) (D.ι i),
      D.ι_mul_ι, D.ι_mul_ι]
    by_cases e : i = j
    · subst e
      simp
    · simp [e, Ne.symm e]

end Contraction

section PlaceSum

variable {A N : Type*}

/-- The sum over the places of a list: the inputs before the place are moved by `π`, the one at the
place by `s`. -/
def placeSum [AddCommMonoid N] (π s : A → A) : List A → (List A → N) → N
  | [], _ => 0
  | a :: as, F => F (s a :: as) + placeSum π s as fun l => F (π a :: l)

variable (π s : A → A)

/-- The sum over the places is additive in the family. -/
theorem placeSum_add [AddCommMonoid N] (as : List A) (F F' : List A → N) :
    placeSum π s as (fun l => F l + F' l) = placeSum π s as F + placeSum π s as F' := by
  induction as generalizing F F' with
  | nil => simp [placeSum]
  | cons a as ih =>
    rw [placeSum, placeSum, placeSum, ih]
    exact add_add_add_comm _ _ _ _

/-- The sum over the places of zero. -/
theorem placeSum_zero [AddCommMonoid N] (as : List A) :
    placeSum π s as (fun _ => (0 : N)) = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [placeSum, ih, add_zero]

/-- The sum over the places reads lists of the same length. -/
theorem placeSum_congr [AddCommMonoid N] {as : List A} {F F' : List A → N}
    (h : ∀ l, l.length = as.length → F l = F' l) : placeSum π s as F = placeSum π s as F' := by
  induction as generalizing F F' with
  | nil => rfl
  | cons a as ih =>
    rw [placeSum, placeSum, h _ (by simp), ih fun l hl => h _ (by simp [hl])]

/-- The sum over the places commutes with additive maps. -/
theorem map_placeSum [AddCommMonoid N] {N' : Type*} [AddCommMonoid N'] (f : N →+ N') (as : List A)
    (F : List A → N) : f (placeSum π s as F) = placeSum π s as fun l => f (F l) := by
  induction as generalizing F with
  | nil => exact f.map_zero
  | cons a as ih => rw [placeSum, placeSum, map_add, ih]

/-- The places of a list in two parts. -/
theorem placeSum_append [AddCommMonoid N] (pre post : List A) (F : List A → N) :
    placeSum π s (pre ++ post) F = placeSum π s pre (fun l => F (l ++ post)) +
      placeSum π s post fun l => F (pre.map π ++ l) := by
  induction pre generalizing F with
  | nil => simp [placeSum]
  | cons a pre ih => simp [placeSum, ih, add_assoc]

end PlaceSum

section Extension

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {G G' : Type*}

/-- The terms with a differentiated input are a sum over the places. -/
theorem sum_set_eq_placeSum (as : List A) (F : List A → G → G' →₀ ZMod 2) :
    ∑ l : Fin as.length, F (as.set (l : ℕ) (D.d as[(l : ℕ)])) = placeSum id D.d as F := by
  induction as generalizing F with
  | nil => simp [placeSum]
  | cons a as ih =>
    rw [placeSum, ← ih]
    simp [Fin.sum_univ_succ]

/-- **The homotopy formula.** -/
theorem placeSum_placeSum {π s : A →ₗ[ZMod 2] A} (hπ : ∀ a, π a = a + D.d (s a) + s (D.d a))
    {F : List A → G → G' →₀ ZMod 2}
    (hF : ∀ pre a b post, F (pre ++ (a + b) :: post) = F (pre ++ a :: post) + F (pre ++ b :: post))
    (as : List A) :
    placeSum id D.d as (fun l => placeSum π s l F) +
      placeSum π s as (fun l => placeSum id D.d l F) = F as + F (as.map π) := by
  induction as generalizing F with
  | nil => simp [placeSum, matrix_add_self]
  | cons a as ih =>
    have ih' := ih (F := fun l => F (π a :: l)) fun pre x y post => hF (π a :: pre) x y post
    have h1 : F (π a :: as) = F (a :: as) + F (D.d (s a) :: as) + F (s (D.d a) :: as) := by
      rw [hπ]
      exact (hF [] _ _ as).trans (congrArg (· + _) (hF [] _ _ as))
    have h2 : D.d (π a) = π (D.d a) := by simp [hπ, D.d_d]
    have t := fun X : G → G' →₀ ZMod 2 => matrix_add_self X
    simp only [placeSum, id, placeSum_add, List.map_cons] at ih' ⊢
    rw [h2]
    calc _ = (placeSum id D.d as (fun l => placeSum π s l fun l' => F (π a :: l')) +
            placeSum π s as fun l => placeSum id D.d l fun l' => F (π a :: l')) +
          (F (D.d (s a) :: as) + F (s (D.d a) :: as)) +
          (placeSum id D.d as (fun l => F (s a :: l)) + placeSum id D.d as fun l => F (s a :: l)) +
          (placeSum π s as (fun l => F (π (D.d a) :: l)) +
            placeSum π s as fun l => F (π (D.d a) :: l)) := by abel
      _ = F (a :: as) + F (π a :: as.map π) + (F (D.d (s a) :: as) + F (D.d (s a) :: as)) +
          (F (s (D.d a) :: as) + F (s (D.d a) :: as)) := by
        rw [ih', h1, t, t, add_zero, add_zero]
        abel
      _ = _ := by rw [t, t, add_zero, add_zero]

/-- The sum over the places of a balanced family is balanced, for maps that are linear over the
idempotents. -/
theorem isBalanced_placeSum {π s : A →ₗ[ZMod 2] A} (hπ : ∀ i a, π (D.ι i * a) = D.ι i * π a)
    (hπ' : ∀ i a, π (a * D.ι i) = π a * D.ι i) (hs : ∀ i a, s (D.ι i * a) = D.ι i * s a)
    (hs' : ∀ i a, s (a * D.ι i) = s a * D.ι i) {p : G → I} {q : G' → I}
    {F : List A → G → G' →₀ ZMod 2} (hF : IsBalanced D p q F) :
    IsBalanced D p q fun as => placeSum π s as F where
  add pre a b post := by
    simp only [placeSum_append, placeSum, map_add, hF.add, placeSum_add]
    abel
  middle pre a i b post := by
    simp only [placeSum_append, placeSum, hπ, hπ', hs, hs', hF.middle]
  head i a post x y := by
    have e : ∀ (l : List A) (F : List A → G → G' →₀ ZMod 2),
        (placeSum π s l F) x y = placeSum π s l fun l => F l x y := fun l F =>
      map_placeSum π s ((Finsupp.applyAddHom y).comp (Pi.evalAddMonoidHom _ x)) l F
    simp only [placeSum, Pi.add_apply, Finsupp.add_apply, e, hπ, hs, hF.head]
    split_ifs
    · rfl
    · rw [placeSum_zero, add_zero]
  tail pre a i x y := by
    have e : ∀ (l : List A) (F : List A → G → G' →₀ ZMod 2),
        (placeSum π s l F) x y = placeSum π s l fun l => F l x y := fun l F =>
      map_placeSum π s ((Finsupp.applyAddHom y).comp (Pi.evalAddMonoidHom _ x)) l F
    simp only [placeSum_append, placeSum, Pi.add_apply, Finsupp.add_apply, e, hs', hF.tail]
    split_ifs
    · rfl
    · rw [placeSum_zero]
      simp
  nil x y h := absurd rfl h

/-- The sum over the places vanishes on the unit with the family. -/
theorem vanishesOnOne_placeSum {π s : A →ₗ[ZMod 2] A} (hπ : π 1 = 1) (hs : s 1 = 0)
    {F : List A → G → G' →₀ ZMod 2}
    (hF : ∀ pre a b post, F (pre ++ (a + b) :: post) = F (pre ++ a :: post) + F (pre ++ b :: post))
    (hF' : VanishesOnOne F) : VanishesOnOne fun as => placeSum π s as F := by
  intro as h
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem h
  simp only [placeSum_append, placeSum, hπ, hs, apply_zero_input hF]
  have h1 : ∀ l, F (l ++ 1 :: post) = 0 := fun l => hF' _ (by simp)
  have h2 : ∀ l, F (pre.map π ++ 1 :: l) = 0 := fun l => hF' _ (by simp)
  simp only [h1, h2, placeSum_zero, add_zero]

/-- The sum over the places vanishes where the map at the place does. -/
theorem placeSum_eq_zero {π s : A →ₗ[ZMod 2] A} {F : List A → G → G' →₀ ZMod 2}
    (hF : ∀ pre a b post, F (pre ++ (a + b) :: post) = F (pre ++ a :: post) + F (pre ++ b :: post))
    {as : List A} (h : ∀ a ∈ as, s a = 0) : placeSum π s as F = 0 := by
  induction as generalizing F with
  | nil => rfl
  | cons a as ih =>
    rw [placeSum, h a (List.mem_cons_self ..),
      ih (F := fun l => F (π a :: l)) (fun pre x y post => hF (π a :: pre) x y post)
        fun b hb => h b (List.mem_cons_of_mem _ hb)]
    exact (add_zero _).trans (apply_zero_input hF [] as)

variable {M M' : AInfinityModule D}

/-- The boundary at a list reads the lists that are not longer. -/
theorem boundary_congr {f g : List A → M.Gen → M'.Gen →₀ ZMod 2} {as : List A}
    (h : ∀ l, l.length ≤ as.length → f l = g l) : boundary M M' f as = boundary M M' g as := by
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · rw [splitSum_eq_sum, splitSum_eq_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h _ (by simp)]
  · rw [splitSum_eq_sum, splitSum_eq_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h _ (by simp)]
  · exact Finset.sum_congr rfl fun j _ => h _ (by simp)
  · exact Finset.sum_congr rfl fun j _ => h _ (by have := j.2; simp; omega)

/-- The boundary at a list of a family that vanishes on shorter lists. -/
theorem boundary_of_short {f : List A → M.Gen → M'.Gen →₀ ZMod 2} {as : List A}
    (h : ∀ l, l.length < as.length → f l = 0) :
    boundary M M' f as = rowMul (f as) (M'.op []) + rowMul (M.op []) (f as) +
      placeSum id D.d as f := by
  rw [← sum_set_eq_placeSum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [splitSum_eq_sum, Finset.sum_eq_single as.length]
    · simp
    · intro j hj hj'
      rw [Finset.mem_range] at hj
      rw [h _ (by simp; omega), zero_rowMul]
    · simp
  · rw [splitSum_eq_sum, Finset.sum_eq_single 0]
    · simp
    · intro j hj hj'
      rw [Finset.mem_range] at hj
      rw [h _ (by simp; omega), rowMul_zero]
    · simp
  · refine (congrArg _ (Finset.sum_eq_zero fun j _ => h _ ?_)).trans (add_zero _)
    have := j.2
    simp
    omega

/-- The boundary vanishes on the lists from a subalgebra with the family. -/
theorem boundary_eq_zero_of_mem {B : Subalgebra (ZMod 2) A} (hd : ∀ b ∈ B, D.d b ∈ B)
    {f : List A → M.Gen → M'.Gen →₀ ZMod 2} (hf : ∀ as : List A, (∀ a ∈ as, a ∈ B) → f as = 0)
    {as : List A} (h : ∀ a ∈ as, a ∈ B) : boundary M M' f as = 0 := by
  have ht : ∀ j, f (as.take j) = 0 := fun j => hf _ fun a ha => h a (List.mem_of_mem_take ha)
  have hr : ∀ j, f (as.drop j) = 0 := fun j => hf _ fun a ha => h a (List.mem_of_mem_drop ha)
  have hg : ∀ j (hj : j < as.length), as[j] ∈ B := fun j hj => h _ (List.getElem_mem hj)
  simp only [boundary, splitSum_eq_sum, algebraTerms, ht, hr, zero_rowMul, rowMul_zero,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · refine fun j _ => hf _ fun a ha => ?_
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | rfl | ha
    · exact h a (List.mem_of_mem_take ha)
    · exact B.mul_mem (hg _ _) (hg _ _)
    · exact h a (List.mem_of_mem_drop ha)
  · refine fun j _ => hf _ fun a ha => ?_
    rcases List.mem_or_eq_of_mem_set ha with ha | rfl
    · exact h a ha
    · exact hd _ (hg _ _)

/-- **Closed families that vanish on a subalgebra** are boundaries, if the quotient by the
subalgebra has no homology. -/
theorem exists_boundary_eq {B : Subalgebra (ZMod 2) A} (hι : ∀ i, D.ι i ∈ B)
    (hd : ∀ b ∈ B, D.d b ∈ B) (h : ∀ a, D.d a ∈ B → ∃ a', a + D.d a' ∈ B)
    {V : List A → M.Gen → M'.Gen →₀ ZMod 2} (hV : IsMorphism M M' V)
    (hB : ∀ as : List A, (∀ a ∈ as, a ∈ B) → V as = 0) :
    ∃ W, IsBalanced D M.idem M'.idem W ∧ VanishesOnOne W ∧ W [] = 0 ∧ boundary M M' W = V := by
  obtain ⟨s, hs₀, hs₁, hsl, hsr⟩ := exists_contraction D hι hd h
  let π : A →ₗ[ZMod 2] A := LinearMap.id + D.d ∘ₗ s + s ∘ₗ D.d
  have hπ : ∀ a, π a = a + D.d (s a) + s (D.d a) := fun a => rfl
  have hπl : ∀ i a, π (D.ι i * a) = D.ι i * π a := fun i a => by
    simp only [hπ, hsl, D.d_mul, D.d_ι, zero_mul, zero_add, mul_add]
  have hπr : ∀ i a, π (a * D.ι i) = π a * D.ι i := fun i a => by
    simp only [hπ, hsr, D.d_mul, D.d_ι, mul_zero, add_zero, add_mul]
  have hs1 : s 1 = 0 := hs₀ 1 B.one_mem
  have hπ1 : π 1 = 1 := by rw [hπ, hs1, differential_one, map_zero, map_zero, add_zero, add_zero]
  let T : (List A → M.Gen → M'.Gen →₀ ZMod 2) → List A → M.Gen → M'.Gen →₀ ZMod 2 :=
    fun F as => placeSum π s as F
  have hT : ∀ {F}, IsMorphism M M' F → IsBalanced D M.idem M'.idem (T F) ∧ VanishesOnOne (T F) :=
    fun hF => ⟨isBalanced_placeSum hπl hπr hsl hsr hF.balanced,
      vanishesOnOne_placeSum hπ1 hs1 hF.balanced.add hF.vanishesOnOne⟩
  let F : ℕ → List A → M.Gen → M'.Gen →₀ ZMod 2 := fun n =>
    Nat.rec V (fun _ F => F + boundary M M' (T F)) n
  have hF : ∀ n, F (n + 1) = F n + boundary M M' (T (F n)) := fun n => rfl
  have h₁ : ∀ n, IsMorphism M M' (F n) := fun n => by
    induction n with
    | zero => exact hV
    | succ n ih =>
      have hb := isMorphism_boundary (hT ih).1 (hT ih).2
      rw [hF]
      refine ⟨ih.balanced.add_family D hb.balanced, fun as h1 => ?_, fun as => ?_⟩
      · rw [Pi.add_apply, ih.vanishesOnOne as h1, hb.vanishesOnOne as h1, add_zero]
      · rw [boundary_add, ih.boundary_eq_zero, hb.boundary_eq_zero, add_zero]
  have h₂ : ∀ n (as : List A), (∀ a ∈ as, a ∈ B) → F n as = 0 := fun n => by
    induction n with
    | zero => exact hB
    | succ n ih =>
      intro as has
      rw [hF, Pi.add_apply, ih as has, boundary_eq_zero_of_mem hd (fun l hl =>
        placeSum_eq_zero (h₁ n).balanced.add fun a ha => hs₀ a (hl a ha)) has, add_zero]
  have h₃ : ∀ n (as : List A), as.length < n → F n as = 0 := fun n => by
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro as has
      have hT0 : ∀ l : List A, l.length < n → T (F n) l = 0 := fun l hl =>
        (placeSum_congr π s fun l' hl' => ih l' (hl'.trans_lt hl)).trans (placeSum_zero π s l)
      have hc : ∀ l : List A, l.length = as.length →
          rowMul (F n l) (M'.op []) + rowMul (M.op []) (F n l) = placeSum id D.d l (F n) := fun l hl => by
        have e := (h₁ n).boundary_eq_zero l
        rw [boundary_of_short fun l' hl' => ih l' (by omega)] at e
        calc _ = rowMul (F n l) (M'.op []) + rowMul (M.op []) (F n l) + placeSum id D.d l (F n) +
              placeSum id D.d l (F n) := by rw [add_assoc _ (placeSum _ _ _ _), matrix_add_self,
                add_zero]
          _ = _ := by rw [e, zero_add]
      have e₁ : rowMul (T (F n) as) (M'.op []) + rowMul (M.op []) (T (F n) as) =
          placeSum π s as fun l => placeSum id D.d l (F n) := by
        rw [← placeSum_congr π s hc, placeSum_add]
        exact congrArg₂ (· + ·)
          (map_placeSum π s (AddMonoidHom.mk' (fun X : M.Gen → M'.Gen →₀ ZMod 2 => rowMul X (M'.op []))
            fun X Y => add_rowMul X Y _) as (F n))
          (map_placeSum π s (AddMonoidHom.mk' (fun X : M.Gen → M'.Gen →₀ ZMod 2 => rowMul (M.op []) X)
            fun X Y => rowMul_add _ X Y) as (F n))
      rw [hF, Pi.add_apply, boundary_of_short fun l hl => hT0 l (by omega), e₁,
        add_comm (placeSum _ _ _ _), placeSum_placeSum hπ (h₁ n).balanced.add,
        h₂ n (as.map π), add_zero, matrix_add_self]
      intro a ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact hs₁ b
  -- the sum of all corrections, finite at every list
  let S : ℕ → List A → M.Gen → M'.Gen →₀ ZMod 2 := fun N => ∑ n ∈ Finset.range N, T (F n)
  have hS : ∀ N, S (N + 1) = S N + T (F N) := fun N => Finset.sum_range_succ _ _
  have hS₀ : ∀ N, IsBalanced D M.idem M'.idem (S N) ∧ VanishesOnOne (S N) ∧
      ∀ as, boundary M M' (S N) as = V as + F N as := fun N => by
    induction N with
    | zero =>
      refine ⟨isBalanced_zero D _ _, fun _ _ => rfl, fun as => ?_⟩
      exact (boundary_zero as).trans (matrix_add_self _).symm
    | succ N ih =>
      rw [hS]
      refine ⟨ih.1.add_family D (hT (h₁ N)).1, fun as h1 => ?_, fun as => ?_⟩
      · rw [Pi.add_apply, ih.2.1 as h1, (hT (h₁ N)).2 as h1, add_zero]
      · rw [boundary_add, ih.2.2, hF, Pi.add_apply, add_assoc]
  let W : List A → M.Gen → M'.Gen →₀ ZMod 2 := fun as => S (as.length + 1) as
  have hW : ∀ N (as : List A), as.length < N → W as = S N as := fun N as hN => by
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [hS, Pi.add_apply, ← ih]
      refine ((congrArg _ ?_).trans (add_zero _)).symm
      exact (placeSum_congr π s fun l hl => h₃ N l (by omega)).trans (placeSum_zero π s as)
  refine ⟨W, ⟨fun pre a b post => ?_, fun pre a i b post => ?_, fun i a post x y => ?_,
    fun pre a i x y => ?_, (hS₀ 1).1.nil⟩, fun as h1 => (hS₀ _).2.1 as h1, ?_, funext fun as => ?_⟩
  · have e : ∀ c, W (pre ++ c :: post) = S (pre.length + post.length + 2) (pre ++ c :: post) :=
      fun c => hW _ _ (by simp; omega)
    rw [e, e, e, (hS₀ _).1.add]
  · have e : ∀ c c', W (pre ++ c :: c' :: post) =
        S (pre.length + post.length + 3) (pre ++ c :: c' :: post) :=
      fun c c' => hW _ _ (by simp; omega)
    rw [e, e, (hS₀ _).1.middle]
  · have e : ∀ c, W (c :: post) = S (post.length + 2) (c :: post) := fun c => hW _ _ (by simp)
    rw [e, e, (hS₀ _).1.head]
  · have e : ∀ c, W (pre ++ [c]) = S (pre.length + 2) (pre ++ [c]) := fun c => hW _ _ (by simp)
    rw [e, e, (hS₀ _).1.tail]
  · change S 1 [] = 0
    rw [hS, Pi.add_apply]
    exact add_zero _
  · rw [boundary_congr fun l hl => hW (as.length + 1) l (by omega), (hS₀ _).2.2,
      h₃ _ as (Nat.lt_succ_self _), add_zero]

end Extension

end FurtherProofs
