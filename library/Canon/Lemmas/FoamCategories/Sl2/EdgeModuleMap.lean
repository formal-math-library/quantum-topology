/-
A module map along an edge of the cube is the multiplication or the comultiplication up to sign.
-/
import Canon.Lemmas.Khovanov.CubeCommutes
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Group.Int.Units

/-!
# Edge maps determined by linearity over the dots

On the chains of a resolution the dot of an arc acts by the variable of its circle.  A map from one
resolution to a neighbouring one that commutes with all dots and has the degree of a saddle is a
multiple of the multiplication or comultiplication; if there is such a map back whose composite
with it is the sum of the two variables at the crossing up to sign, the multiple is a sign.  This
is how the maps of the zip and unzip foams are identified with Khovanov's.

## Main results

* `FoamCat.Sl2.edgeLin_labelVar`: the edge map commutes with the variables.
* `FoamCat.Sl2.eq_smul_edgeLin`: a map commuting with the variables is the multiple of the edge
  map read off at the unit.
* `FoamCat.Sl2.exists_signs_eq_edgeLin`: with a map back, both multiples are signs.
* `FoamCat.Sl2.edgeShift_eq`: the numbers of circles on the two sides of an edge.
-/

namespace FoamCat.Sl2

open Finset hiding image
open KhovanovB.CubeCommutes Function

variable {X A B : Type*}

/-- The number of circles labelled `x`. -/
def xCount [Fintype A] (ℓ : A → Bool) : ℕ :=
  (univ.filter fun a => ℓ a = true).card

/-- Multiplication by the variable of the circle `a` on the chains of one resolution. -/
def labelVar [DecidableEq A] (a : A) : ((A → Bool) → ℤ) →ₗ[ℤ] ((A → Bool) → ℤ) where
  toFun F ℓ := if ℓ a = true then F (update ℓ a false) else 0
  map_add' F G := by
    funext ℓ
    by_cases h : ℓ a = true <;> simp [h]
  map_smul' r F := by
    funext ℓ
    by_cases h : ℓ a = true <;> simp [h]

/-- The value of the product with a variable at a labelling. -/
theorem labelVar_apply [DecidableEq A] (a : A) (F : (A → Bool) → ℤ) (ℓ : A → Bool) :
    labelVar a F ℓ = if ℓ a = true then F (update ℓ a false) else 0 :=
  rfl

/-- The variable of a circle labelled `1` relabels it by `x`. -/
theorem labelVar_single [Fintype A] [DecidableEq A] {a : A} {ℓ : A → Bool} (h : ℓ a = false) :
    labelVar a (Pi.single ℓ 1) = Pi.single (update ℓ a true) 1 := by
  funext ℓ'
  rw [labelVar_apply]
  simp only [Pi.single_apply]
  by_cases h' : ℓ' = update ℓ a true
  · subst h'
    simp [← h]
  · rw [if_neg h']
    split_ifs with h1 h2
    · exact absurd (by rw [← h2, update_idem, ← h1, update_eq_self]) h'
    · rfl
    · rfl

/-- The variable of a circle labelled `x` kills the labelling. -/
theorem labelVar_single_of_true [Fintype A] [DecidableEq A] {a : A} {ℓ : A → Bool}
    (h : ℓ a = true) : labelVar a (Pi.single ℓ 1) = 0 := by
  funext ℓ'
  rw [labelVar_apply, Pi.zero_apply]
  split_ifs with h1
  · rw [Pi.single_apply, if_neg]
    intro e
    have := congrFun e a
    rw [update_self, h] at this
    exact Bool.noConfusion this
  · rfl

/-- The unit of the algebra of a resolution: every circle is labelled `1`. -/
def unit (A : Type*) [Fintype A] : (A → Bool) → ℤ :=
  Pi.single (fun _ => false) 1

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The unsigned map of an edge on the chains of the resolution at its start. -/
def edgeLin (f : X → A) (g : X → B) (p q : X) [Fintype X] :
    ((A → Bool) → ℤ) →ₗ[ℤ] ((B → Bool) → ℤ) where
  toFun F ℓ' := ∑ ℓ, F ℓ * edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ'
  map_add' F G := by
    funext ℓ'
    simp [add_mul, sum_add_distrib]
  map_smul' r F := by
    funext ℓ'
    simp [mul_sum, mul_assoc]

variable [Fintype X] [DecidableEq X] {f : X → A} {g : X → B} {p q : X}

omit [DecidableEq X] [Fintype B] [DecidableEq B] in
/-- The edge map on a basis labelling. -/
theorem edgeLin_single (ℓ : A → Bool) (ℓ' : B → Bool) :
    edgeLin f g p q (Pi.single ℓ 1) ℓ' = edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' := by
  simp [edgeLin, Pi.single_apply]

/-- The images of the labellings intertwine the variable of a circle with that of its point. -/
theorem sum_labelVar_mul_image (F : (A → Bool) → ℤ) (e : X) (L : X → Bool) :
    ∑ ℓ, labelVar (f e) F ℓ * KhovanovB.CubeCommutes.image f ℓ L =
      mulVar e (fun L' => ∑ ℓ, F ℓ * KhovanovB.CubeCommutes.image f ℓ L') L := by
  rw [mulVar_sum]
  have key : ∀ ℓ : A → Bool, mulVar e (image f ℓ) L =
      if ℓ (f e) = true then 0 else image f (update ℓ (f e) true) L := by
    intro ℓ
    rw [mulVar_image]
    unfold image InImage
    by_cases hℓ : ℓ (f e) = true
    · rw [if_pos hℓ, if_neg]
      intro h
      have := h (f e)
      simp [hℓ] at this
    · rw [if_neg hℓ]
      refine if_congr (forall_congr' fun a => ?_) rfl rfl
      by_cases ha : a = f e
      · subst ha
        simp [Bool.eq_false_iff.2 hℓ]
      · rw [update_of_ne ha, if_neg ha, add_zero]
  simp only [key, mul_ite, mul_zero, labelVar_apply, ite_mul, zero_mul, ← sum_filter,
    sum_ite, sum_const_zero, zero_add]
  refine sum_bij' (fun ℓ _ => update ℓ (f e) false) (fun ℓ _ => update ℓ (f e) true) ?_ ?_ ?_ ?_ ?_
  · intro ℓ _
    simp
  · intro ℓ _
    simp
  · intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    rw [update_idem, ← hℓ, update_eq_self]
  · intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true] at hℓ
    rw [update_idem, ← hℓ, update_eq_self]
  · intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    rw [update_idem, ← hℓ, update_eq_self]

/-- The edge map commutes with the variable of every point. -/
theorem edgeLin_labelVar (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g)
    (e : X) (F : (A → Bool) → ℤ) :
    edgeLin f g p q (labelVar (f e) F) = labelVar (g e) (edgeLin f g p q F) := by
  have himg : ∀ (F : (A → Bool) → ℤ) L, ∑ ℓ', edgeLin f g p q F ℓ' * image g ℓ' L =
      edgeOp f p q (fun L' => ∑ ℓ, F ℓ * image f ℓ L') L := by
    intro F L
    rw [edgeOp_sum]
    simp only [edgeLin, LinearMap.coe_mk, AddHom.coe_mk, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun ℓ _ => by rw [← mul_sum, sum_edgeCoeff h hf hg]
  refine coeff_eq_of_sum_mul_image_eq hg _ _ fun L => ?_
  rw [himg, sum_labelVar_mul_image]
  simp only [himg, sum_labelVar_mul_image]
  unfold edgeOp
  split_ifs with he
  · rfl
  · rw [mulVar_comm p e, mulVar_comm q e]
    unfold mulVar
    by_cases hL : L e = true <;> simp [hL]

/-- A map that commutes with the variables is the multiple of the edge map read off at the
unit. -/
theorem eq_smul_edgeLin (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g)
    (φ : ((A → Bool) → ℤ) →ₗ[ℤ] ((B → Bool) → ℤ))
    (hφ : ∀ e F, φ (labelVar (f e) F) = labelVar (g e) (φ F)) (r : ℤ)
    (hunit : φ (unit A) = r • edgeLin f g p q (unit A)) : φ = r • edgeLin f g p q := by
  have key : ∀ n (ℓ : A → Bool), xCount ℓ = n →
      φ (Pi.single ℓ 1) = r • edgeLin f g p q (Pi.single ℓ 1) := by
    intro n
    induction n with
    | zero =>
      intro ℓ hn
      obtain rfl : ℓ = fun _ => false := funext fun a => by
        have := filter_eq_empty_iff.1 (card_eq_zero.1 hn) (mem_univ a)
        simpa using this
      exact hunit
    | succ n ih =>
      intro ℓ hn
      obtain ⟨a, ha⟩ := card_pos.1 (show 0 < xCount ℓ by omega)
      simp only [mem_filter, mem_univ, true_and] at ha
      obtain ⟨e, rfl⟩ := hf a
      have hn' : xCount (update ℓ (f e) false) = n := by
        have : (univ.filter fun a => update ℓ (f e) false a = true) =
            (univ.filter fun a => ℓ a = true).erase (f e) := by
          ext b
          by_cases hb : b = f e <;> simp [hb]
        have hn2 : (univ.filter fun a => ℓ a = true).card = n + 1 := hn
        rw [xCount, this, card_erase_of_mem (by simp [ha]), hn2]
        omega
      have he : Pi.single ℓ (1 : ℤ) = labelVar (f e) (Pi.single (update ℓ (f e) false) 1) := by
        rw [labelVar_single (update_self ..), update_idem, ← ha, update_eq_self]
      rw [he, hφ, ih _ hn', map_smul, edgeLin_labelVar h hf hg]
  refine LinearMap.pi_ext fun ℓ x => ?_
  have hx : Pi.single ℓ x = x • Pi.single (M := fun _ => ℤ) ℓ (1 : ℤ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hx, map_smul, map_smul, key _ ℓ rfl, LinearMap.smul_apply]

omit [DecidableEq X] in
/-- The unit goes to the unit along a merge. -/
theorem edgeLin_unit_merge (h : Refines f g p q) (hg : Surjective g) :
    edgeLin f g p q (unit A) = unit B := by
  funext ℓ'
  rw [unit, edgeLin_single, unit, Pi.single_apply]
  unfold edgeCoeff
  by_cases h0 : ℓ' = fun _ => false
  · subst h0
    simp [h.1, mulCoeff]
  · rw [if_neg h0]
    split_ifs with hoff hpq
    · exact absurd hpq h.1
    · by_contra hne
      refine h0 (funext fun b => ?_)
      have hp : ℓ' (g p) = false := by
        by_contra hp
        exact hne (by simp [mulCoeff, hp])
      obtain ⟨z, rfl⟩ := hg b
      by_cases hz : g z = g p
      · rw [hz, hp]
      · exact hoff z (fun e => hz ((h.coarse_eq_iff z).2 (Or.inl e)))
          (fun e => hz ((h.coarse_eq_iff z).2 (Or.inr e)))
    · rfl

omit [DecidableEq X] in
/-- The unit goes to the sum of the two variables along a split. -/
theorem edgeLin_unit_split (h : Refines g f p q) (hg : Surjective g) :
    edgeLin f g p q (unit A) = labelVar (g p) (unit B) + labelVar (g q) (unit B) := by
  funext ℓ'
  rw [unit, edgeLin_single, Pi.add_apply, unit, labelVar_single rfl, labelVar_single rfl,
    Pi.single_apply, Pi.single_apply]
  unfold edgeCoeff
  rw [if_pos h.2.1]
  by_cases hP : ℓ' = update (fun _ => false) (g p) true
  · subst hP
    have hne : update (fun _ : B => false) (g p) true ≠ update (fun _ => false) (g q) true :=
      fun e => by simpa [h.1] using congrFun e (g p)
    rw [if_pos rfl, if_neg hne, if_pos, update_self, update_of_ne (Ne.symm h.1)]
    · simp [comulCoeff]
    · intro z hz _
      rw [update_of_ne fun e => hz (h.of_fine_eq e)]
  · by_cases hQ : ℓ' = update (fun _ => false) (g q) true
    · subst hQ
      rw [if_neg hP, if_pos rfl, if_pos, update_self, update_of_ne h.1]
      · simp [comulCoeff]
      · intro z hz hz'
        rw [update_of_ne fun e => hz' (h.of_fine_eq e)]
    · rw [if_neg hP, if_neg hQ, add_zero]
      split_ifs with hoff
      · by_contra hne
        have hb : (ℓ' (g p) = true ∧ ℓ' (g q) = false) ∨ (ℓ' (g p) = false ∧ ℓ' (g q) = true) := by
          revert hne
          cases ℓ' (g p) <;> cases ℓ' (g q) <;> simp [comulCoeff]
        have hrest : ∀ b, b ≠ g p → b ≠ g q → ℓ' b = false := by
          intro b hb1 hb2
          obtain ⟨z, rfl⟩ := hg b
          have hz : f z ≠ f p := fun e => by
            rcases (h.coarse_eq_iff z).1 e with e | e
            · exact hb1 e
            · exact hb2 e
          exact hoff z hz fun e => hz (e.trans h.2.1.symm)
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine hP (funext fun b => ?_)
          by_cases e1 : b = g p
          · rw [e1, h1, update_self]
          · rw [update_of_ne e1]
            by_cases e2 : b = g q
            · rw [e2, h2]
            · exact hrest b e1 e2
        · refine hQ (funext fun b => ?_)
          by_cases e2 : b = g q
          · rw [e2, h2, update_self]
          · rw [update_of_ne e2]
            by_cases e1 : b = g p
            · rw [e1, h1]
            · exact hrest b e1 e2
      · rfl

omit [DecidableEq A] in
/-- A chain without circles labelled `x` is a multiple of the unit. -/
theorem eq_smul_unit_of_support {F : (A → Bool) → ℤ} (h : ∀ ℓ, F ℓ ≠ 0 → xCount ℓ = 0) :
    F = F (fun _ => false) • unit A := by
  funext ℓ
  rw [Pi.smul_apply, unit, Pi.single_apply]
  by_cases h0 : ℓ = fun _ => false
  · simp [h0]
  · rw [if_neg h0, smul_zero]
    by_contra hF
    exact h0 (funext fun a => by
      simpa using filter_eq_empty_iff.1 (card_eq_zero.1 (h ℓ hF)) (mem_univ a))

/-- A chain with one circle labelled `x` on which the variables of two circles agree is a
multiple of their sum. -/
theorem eq_smul_add_of_support {P Q : A} (hPQ : P ≠ Q) {F : (A → Bool) → ℤ}
    (h : ∀ ℓ, F ℓ ≠ 0 → xCount ℓ = 1) (hagree : labelVar P F = labelVar Q F) :
    F = F (update (fun _ => false) P true) • (labelVar P (unit A) + labelVar Q (unit A)) := by
  let δ : A → A → Bool := fun a => update (fun _ => false) a true
  have hP : ∀ a, a ≠ P → F (δ a) = if a = Q then F (δ P) else 0 := by
    intro a haP
    have e1 : update (update (δ a) P true) P false = δ a := by
      funext b
      simp only [δ, update_apply]
      grind
    have e := congrFun hagree (update (δ a) P true)
    rw [labelVar_apply, labelVar_apply, update_self, if_pos rfl, e1] at e
    rw [e]
    by_cases haQ : a = Q
    · subst haQ
      rw [if_pos (by simp [δ, haP]), if_pos rfl]
      congr 1
      funext b
      simp only [δ, update_apply]
      grind
    · rw [if_neg (by simp [δ, Ne.symm hPQ, Ne.symm haQ]), if_neg haQ]
  funext ℓ
  rw [Pi.smul_apply, Pi.add_apply, unit, labelVar_single rfl, labelVar_single rfl,
    Pi.single_apply, Pi.single_apply, smul_eq_mul]
  change F ℓ = F (δ P) * ((if ℓ = δ P then 1 else 0) + if ℓ = δ Q then 1 else 0)
  have hinj : δ P ≠ δ Q := fun e => by simpa [δ, hPQ] using congrFun e P
  by_cases hc : xCount ℓ = 1
  · obtain ⟨a, ha⟩ := card_eq_one.1 hc
    have hℓ : ℓ = δ a := by
      funext b
      have hb := Finset.ext_iff.1 ha b
      simp only [mem_filter, mem_univ, true_and, mem_singleton] at hb
      by_cases hab : b = a
      · subst hab
        simp [δ, hb.2 rfl]
      · simp only [δ, update_of_ne hab]
        simpa [hab] using hb
    subst hℓ
    by_cases haP : a = P
    · subst haP
      rw [if_pos rfl, if_neg hinj]
      ring
    · rw [hP a haP]
      have h1 : δ a ≠ δ P := fun e => by simpa [δ, haP] using congrFun e a
      by_cases haQ : a = Q
      · subst haQ
        rw [if_pos rfl, if_neg h1, if_pos rfl]
        ring
      · have h2 : δ a ≠ δ Q := fun e => by simpa [δ, haQ] using congrFun e a
        rw [if_neg haQ, if_neg h1, if_neg h2]
        ring
  · have h0 : F ℓ = 0 := by
      by_contra hne
      exact hc (h ℓ hne)
    have hone : ∀ a, xCount (δ a) = 1 := by
      intro a
      rw [xCount, card_eq_one]
      exact ⟨a, by ext b; simp [δ, update_apply]⟩
    rw [h0, if_neg fun e => hc (by rw [e]; exact hone P),
      if_neg fun e => hc (by rw [e]; exact hone Q), add_zero, mul_zero]

/-- The shift of the number of circles labelled `x` along an edge: one at a split, none at a
merge. -/
def edgeShift (f : X → A) (p q : X) : ℕ :=
  if f p = f q then 1 else 0

omit [DecidableEq B] [Fintype X] [DecidableEq X] in
/-- The finer of two refining families of circles has one circle more. -/
theorem card_of_refines (h : Refines f g p q) (hf : Surjective f) (hg : Surjective g) :
    Fintype.card A = Fintype.card B + 1 := by
  choose z hz using hf
  have hb : (univ.erase (f q)).card = (univ : Finset B).card := by
    refine card_bij (fun a _ => g (z a)) (fun _ _ => mem_univ _) (fun a ha b hb e => ?_)
      fun b _ => ?_
    · simp only [mem_erase, mem_univ, and_true] at ha hb
      rcases (h.2.2 (z a) (z b)).1 e with e' | ⟨ha', hb'⟩
      · rwa [hz, hz] at e'
      · rw [hz] at ha' hb'
        rw [ha'.resolve_right ha, hb'.resolve_right hb]
    · obtain ⟨u, rfl⟩ := hg b
      by_cases hu : f u = f q
      · exact ⟨f p, by simp [h.1],
          (h.2.2 (z (f p)) u).2 (Or.inr ⟨Or.inl (hz _), Or.inr hu⟩)⟩
      · exact ⟨f u, by simp [hu], h.of_fine_eq (hz _)⟩
  rw [card_erase_of_mem (mem_univ _), card_univ, card_univ] at hb
  have hpos := Fintype.card_pos_iff.2 ⟨f q⟩
  omega

omit [Fintype X] [DecidableEq X] in
/-- The numbers of circles on the two sides of an edge differ by one. -/
theorem edgeShift_eq (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g) :
    (2 * edgeShift f p q + Fintype.card A : ℤ) = Fintype.card B + 1 := by
  unfold edgeShift
  split_ifs with he
  · have := card_of_refines (h.split he) hg hf
    omega
  · have := card_of_refines (h.merge he) hf hg
    omega

/-- A map that commutes with the variables and has the degree of the edge is a multiple of the
edge map. -/
theorem exists_eq_smul_edgeLin (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g)
    (φ : ((A → Bool) → ℤ) →ₗ[ℤ] ((B → Bool) → ℤ))
    (hφ : ∀ e F, φ (labelVar (f e) F) = labelVar (g e) (φ F))
    (hdeg : ∀ ℓ, φ (unit A) ℓ ≠ 0 → xCount ℓ = edgeShift f p q) :
    ∃ r : ℤ, φ = r • edgeLin f g p q := by
  by_cases he : f p = f q
  · rw [edgeShift, if_pos he] at hdeg
    have hr := h.split he
    refine ⟨φ (unit A) (update (fun _ => false) (g p) true), eq_smul_edgeLin h hf hg φ hφ _ ?_⟩
    rw [edgeLin_unit_split hr hg]
    refine eq_smul_add_of_support hr.1 hdeg ?_
    rw [← hφ, ← hφ, he]
  · rw [edgeShift, if_neg he] at hdeg
    refine ⟨φ (unit A) (fun _ => false), eq_smul_edgeLin h hf hg φ hφ _ ?_⟩
    rw [edgeLin_unit_merge (h.merge he) hg]
    exact eq_smul_unit_of_support hdeg

/-- **The edge maps are signed saddles.** A map along an edge and one back that commute with the
variables and have the degrees of saddles, whose composite sends the unit to the sum of the two
variables at the crossing up to a sign, are both edge maps up to signs. -/
theorem exists_signs_eq_edgeLin (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g)
    (φ : ((A → Bool) → ℤ) →ₗ[ℤ] ((B → Bool) → ℤ))
    (ψ : ((B → Bool) → ℤ) →ₗ[ℤ] ((A → Bool) → ℤ))
    (hφ : ∀ e F, φ (labelVar (f e) F) = labelVar (g e) (φ F))
    (hψ : ∀ e F, ψ (labelVar (g e) F) = labelVar (f e) (ψ F))
    (hdφ : ∀ ℓ, φ (unit A) ℓ ≠ 0 → xCount ℓ = edgeShift f p q)
    (hdψ : ∀ ℓ, ψ (unit B) ℓ ≠ 0 → xCount ℓ = edgeShift g p q) (ε : ℤˣ)
    (hcomp : ψ (φ (unit A)) =
      (ε : ℤ) • (labelVar (f p) (unit A) + labelVar (f q) (unit A))) :
    ∃ σ σ' : ℤˣ, φ = (σ : ℤ) • edgeLin f g p q ∧ ψ = (σ' : ℤ) • edgeLin g f p q := by
  obtain ⟨r, hr⟩ := exists_eq_smul_edgeLin h hf hg φ hφ hdφ
  obtain ⟨r', hr'⟩ := exists_eq_smul_edgeLin (g := f) h.symm hg hf ψ hψ hdψ
  have hprod : edgeLin g f p q (edgeLin f g p q (unit A)) =
      labelVar (f p) (unit A) + labelVar (f q) (unit A) := by
    by_cases he : f p = f q
    · have hs := h.split he
      rw [edgeLin_unit_split hs hg, map_add, edgeLin_labelVar h.symm hg hf,
        edgeLin_labelVar h.symm hg hf, edgeLin_unit_merge hs hf]
    · have hm := h.merge he
      rw [edgeLin_unit_merge hm hg, edgeLin_unit_split hm hf]
  have hval : ∀ a, labelVar a (unit A) (update (fun _ => false) (f p) true) =
      if a = f p then 1 else 0 := by
    intro a
    rw [unit, labelVar_single rfl, Pi.single_apply]
    by_cases ha : a = f p
    · rw [if_pos ha, if_pos (by rw [ha])]
    · rw [if_neg ha, if_neg]
      intro e
      simpa [ha, Ne.symm ha] using congrFun e a
  simp only [hr, hr', LinearMap.smul_apply, map_smul, smul_smul, hprod] at hcomp
  have h1 := congrFun hcomp (update (fun _ => false) (f p) true)
  simp only [Pi.smul_apply, Pi.add_apply, hval, smul_eq_mul, if_pos] at h1
  have hne : (1 + if f q = f p then (1 : ℤ) else 0) ≠ 0 := by split_ifs <;> omega
  have h2 : r * r' = ε := mul_right_cancel₀ hne h1
  have hu : IsUnit r := isUnit_of_mul_isUnit_left (h2 ▸ ε.isUnit)
  have hu' : IsUnit r' := isUnit_of_mul_isUnit_right (h2 ▸ ε.isUnit)
  exact ⟨hu.unit, hu'.unit, hr, hr'⟩

end FoamCat.Sl2
