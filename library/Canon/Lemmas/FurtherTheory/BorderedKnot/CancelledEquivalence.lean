/-
Cancelling pairs of generators gives a homotopy equivalent type DA bimodule.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.BimoduleMorphisms
import Canon.Lemmas.FurtherTheory.BorderedKnot.PerturbedRetraction
import Mathlib.Data.Matrix.Basic

/-!
# Cancellation is a homotopy equivalence

The sums over zigzags through cancelled pairs are the perturbation series of the arrows of the
pairs.  So they give homomorphisms between a bimodule and what remains of it after cancellation,
and the two are homotopy equivalent.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `FurtherTheory.DAHomotopyEquivalent.cancel`: the homotopy equivalence.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra DAOperations Coefficients

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

namespace DAMaps

/-- Arrows with coefficient one and no inputs between related generators. -/
noncomputable def arrows (r : X.Gen → X.Gen → Prop) : DAMaps X X := fun x as y =>
  if as = [] ∧ r x y then X.leftIdem x else 0

/-- The value of an arrow. -/
theorem arrows_of {r : X.Gen → X.Gen → Prop} {x y : X.Gen} (h : r x y) :
    arrows r x [] y = X.leftIdem x :=
  if_pos ⟨rfl, h⟩

/-- Values where there is no arrow. -/
theorem arrows_of_not {r : X.Gen → X.Gen → Prop} {x y : X.Gen} {as : List (PureElement m₁ k₁ S₁)}
    (h : ¬ (as = [] ∧ r x y)) : arrows r x as y = 0 :=
  if_neg h

/-- Arrows followed by other maps. -/
theorem arrows_comp (r : X.Gen → X.Gen → Prop) (f : DAMaps X Y) (x : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (y : Y.Gen) :
    (arrows r).comp f x as y = ∑ z, if r x z then X.leftIdem x * f z as y else 0 := by
  show ∑ j ∈ Finset.range (as.length + 1), ∑ z : X.Gen,
    (if as.take j = [] ∧ r x z then X.leftIdem x else 0) * f z (as.drop j) y = _
  rw [Finset.sum_eq_single 0]
  · exact Finset.sum_congr rfl fun z _ => by
      by_cases h : r x z <;> simp [h]
  · refine fun j hj hj0 => Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨h, -⟩
    rcases List.take_eq_nil_iff.1 h with h | rfl
    · exact hj0 h
    · exact hj0 (by simpa using hj)
  · simp

/-- Maps followed by arrows. -/
theorem comp_arrows (r : Y.Gen → Y.Gen → Prop) (f : DAMaps X Y) (x : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (z : Y.Gen) :
    f.comp (arrows r) x as z = ∑ y, if r y z then f x as y * Y.leftIdem y else 0 := by
  show ∑ j ∈ Finset.range (as.length + 1), ∑ y : Y.Gen, f x (as.take j) y *
    (if as.drop j = [] ∧ r y z then Y.leftIdem y else 0) = _
  rw [Finset.sum_eq_single as.length]
  · exact Finset.sum_congr rfl fun y _ => by
      by_cases h : r y z <;> simp [h]
  · refine fun j hj hj0 => Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨h, -⟩
    rw [List.drop_eq_nil_iff] at h
    have := Finset.mem_range.1 hj
    omega
  · simp

/-- Arrows are closed under the boundary of the convolution ring. -/
theorem map_boundary_arrows (r : X.Gen → X.Gen → Prop) :
    (matrix (arrows r)).map Convolution.boundary = 0 := by
  refine funext fun x => funext fun y => ?_
  have h0 : SliceAlgebra.differential (arrows r x [] y) = 0 := by
    unfold arrows
    split_ifs
    · exact differential_idem _
    · exact map_zero _
  have h1 : ∀ a l, arrows r x (a :: l) y = 0 := fun a l =>
    if_neg fun h => List.cons_ne_nil a l h.1
  exact boundary_eq_zero h0 h1

/-- Two arrows that follow one another, when the first has at most one target. -/
theorem arrows_comp_arrows {r r' : X.Gen → X.Gen → Prop} (hl : ∀ x y, r x y → X.left y = X.left x)
    (hu : ∀ x y y', r x y → r x y' → y = y') :
    (arrows r).comp (arrows r') = arrows fun x z => ∃ y, r x y ∧ r' y z := by
  refine funext fun x => funext fun as => funext fun z => ?_
  rw [arrows_comp]
  by_cases h : ∃ y, r x y
  · obtain ⟨y, hy⟩ := h
    rw [Finset.sum_eq_single y (fun y' _ hne => if_neg fun hy' => hne (hu x y' y hy' hy))
      (by simp), if_pos hy]
    have he : (∃ y, r x y ∧ r' y z) ↔ r' y z :=
      ⟨fun ⟨y', h1, h2⟩ => hu x y' y h1 hy ▸ h2, fun h => ⟨y, hy, h⟩⟩
    unfold arrows
    by_cases h : as = [] ∧ r' y z
    · rw [if_pos h, if_pos ⟨h.1, he.2 h.2⟩, leftIdem, leftIdem, hl x y hy]
      exact leftIdem_mul_self x
    · rw [if_neg h, mul_zero, if_neg fun h' => h ⟨h'.1, he.1 h'.2⟩]
  · rw [Finset.sum_eq_zero fun y _ => if_neg fun hy => h ⟨y, hy⟩]
    exact (if_neg fun h' => h (h'.2.imp fun _ h => h.1)).symm

/-- Related arrows. -/
theorem arrows_congr {r r' : X.Gen → X.Gen → Prop} (h : ∀ x y, r x y ↔ r' x y) :
    arrows r = arrows r' := by
  rw [show r = r' from funext fun x => funext fun y => propext (h x y)]

/-- No arrows. -/
theorem arrows_eq_zero {r : X.Gen → X.Gen → Prop} (h : ∀ x y, ¬ r x y) : arrows r = 0 :=
  funext fun x => funext fun _ => funext fun y => if_neg fun h' => h x y h'.2

/-- Arrows that lower the Maslov grading by a fixed amount form a morphism. -/
theorem isMorphism_arrows {r : X.Gen → X.Gen → Prop} {d : ℤ}
    (h : ∀ x y, r x y → X.left y = X.left x ∧ X.right y = X.right x ∧
      X.maslov y = X.maslov x + d ∧ X.alexander y = X.alexander x) :
    (arrows r).IsMorphism d := fun x as y b hb => by
  by_cases hr : as = [] ∧ r x y
  · obtain ⟨rfl, hr⟩ := hr
    have hb' : coeff (X.leftIdem x) b ≠ 0 :=
      fun h0 => hb ((congrArg (coeff · b) (if_pos ⟨rfl, hr⟩)).trans h0)
    obtain rfl : b = PureElement.idem (X.left x) := by
      by_contra hne
      exact hb' (Finsupp.single_eq_of_ne hne)
    obtain ⟨h1, h2, h3, h4⟩ := h x y hr
    refine ⟨⟨rfl, h1.symm⟩, h2.symm, ?_, ?_⟩
    · rw [(PureElement.idem_gradings _).1, h3]
      simp
    · rw [(PureElement.idem_gradings _).2.1, h4]
      simp
  · exact absurd (congrArg (coeff · b) (if_neg hr)) hb

end DAMaps

section Zigzags

open DAMaps

variable {Pair : X.Gen → X.Gen → Prop} {ρ : X.Gen → ℕ}

/-- The sums over zigzags do not change once all zigzags that contribute are counted. -/
theorem zigzagSum_eq
    (hρ : ∀ {s t s' t'}, Pair s t → Pair s' t' → X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s)
    {g h : X.Gen} {as : List (PureElement m₁ k₁ S₁)} {n : ℕ}
    (hn : stepBound Pair ρ g as.length ≤ n) :
    X.zigzagSum Pair n g as h = X.zigzagSum Pair (stepBound Pair ρ g as.length) g as h := by
  refine (Finset.sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
  · obtain ⟨h1, h2⟩ := (mem_zigzagsOf _ as p).1 hp
    exact (mem_zigzagsOf n as p).2 ⟨h1.trans hn, h2⟩
  · by_contra hne
    obtain ⟨-, h2⟩ := (mem_zigzagsOf n as p).1 hp
    have h1 := length_le_stepBound (Pair := Pair) hρ p.1 g p.2 h hne
    rw [h2] at h1
    exact hp' ((mem_zigzagsOf _ as p).2 ⟨h1, h2⟩)

variable (Pair ρ) in
/-- The sums over all zigzags. -/
noncomputable def zigzags : DAMaps X X := fun g as h =>
  X.zigzagSum Pair (stepBound Pair ρ g as.length) g as h

variable (Pair) in
/-- The way back along the arrows of the pairs. -/
noncomputable def backArrows : DAMaps X X := arrows fun t s => Pair s t

/-- A reduced operation followed by the way back and other maps. -/
theorem reduced_comp_backArrows_comp (hP : X.IsCancellable Pair) (hX : X.IsDABimodule)
    (f : DAMaps X Y) (g : X.Gen) (as : List (PureElement m₁ k₁ S₁)) (h : Y.Gen) :
    (comp (X := X) (Y := X) (X.reduced Pair) ((backArrows Pair).comp f)) g as h =
      ∑ j ∈ Finset.range (as.length + 1), ∑ t : X.Gen, ∑ s : X.Gen,
        if Pair s t then X.reduced Pair g (as.take j) t * f s (as.drop j) h else 0 := by
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  rw [backArrows, arrows_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [← mul_assoc]
    congr 1
    exact mul_idem_of_right fun b hb => (hX.outgoing g _ t b (hP.coeff_op_of_reduced hb)).2
  · exact mul_zero _

/-- The sums over zigzags split off their first step. -/
theorem zigzags_eq (hP : X.IsCancellable Pair) (hX : X.IsDABimodule)
    (hρ : ∀ {s t s' t'}, Pair s t → Pair s' t' → X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s) :
    zigzags Pair ρ = X.reduced Pair +
      comp (X := X) (Y := X) (X.reduced Pair) ((backArrows Pair).comp (zigzags Pair ρ)) := by
  refine funext fun g => funext fun as => funext fun h => ?_
  refine (zigzagSum_eq hρ (Nat.le_succ _)).symm.trans ((zigzagSum_succ _ g as h).trans ?_)
  refine congrArg (_ + ·) (Eq.trans ?_
    (reduced_comp_backArrows_comp hP hX (zigzags Pair ρ) g as h).symm)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hst
  · by_cases h0 : X.reduced Pair g (as.take j) t = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [zigzagSum_eq hρ (stepBound_lt (Pair := Pair) hρ hst (List.take_append_drop j as) h0).le]
      rfl
  · rfl

/-- A family that passes through the first step of a zigzag vanishes. -/
theorem eq_zero_of_zigzag (hP : X.IsCancellable Pair) (hX : X.IsDABimodule)
    (hρ : ∀ {s t s' t'}, Pair s t → Pair s' t' → X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s)
    {f : DAMaps X Y}
    (hf : f = comp (X := X) (Y := X) (X.reduced Pair) ((backArrows Pair).comp f)) : f = 0 := by
  refine funext fun g => funext fun as => funext fun h => ?_
  induction hn : stepBound Pair ρ g as.length using Nat.strong_induction_on generalizing g as with
  | _ n ih =>
  rw [hf, reduced_comp_backArrows_comp hP hX]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hst
  · by_cases h0 : X.reduced Pair g (as.take j) t = 0
    · rw [h0, zero_mul]
    · rw [ih _ (hn ▸ stepBound_lt (Pair := Pair) hρ hst (List.take_append_drop j as) h0) s _ rfl]
      exact mul_zero _
  · rfl

/-- The operations of a bimodule raise the grading like a morphism of degree minus one. -/
theorem isMorphism_op (hX : X.IsDABimodule) : IsMorphism (X := X) (Y := X) (-1) X.op :=
  fun x as y b hb => ⟨hX.outgoing x as y b hb, hX.incoming x as y fun h => hb (by rw [h]; rfl),
    hX.maslov_op x as y b hb, hX.alexander_op x as y b hb⟩

/-- So do the sums over zigzags. -/
theorem isMorphism_zigzags (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) :
    (zigzags Pair ρ).IsMorphism (-1) := fun g as h b hb => by
  have hb : coeff (∑ p ∈ X.zigzagsOf (stepBound Pair ρ g as.length) as,
    X.zigzag Pair g p.1 p.2 h) b ≠ 0 := hb
  rw [coeff_eq, map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨p, hp, hpb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [← ((mem_zigzagsOf _ as p).1 hp).2]
  refine hP.zigzag_induction (fun x u y c => (c.left = X.left x ∧ c.right = X.left y) ∧
    Composable (X.right x) u (X.right y) ∧
      c.maslov + X.maslov y = X.maslov x + (u.map PureElement.maslov).sum + u.length + -1 ∧
      c.alexander + X.alexander y = X.alexander x + (u.map PureElement.alexander).sum)
    (isMorphism_op hX) (fun x u t s v y b₁ b₂ c h1 hst h2 hm => ?_) p.1 g p.2 h b hpb
  obtain ⟨-, -, h3, h4⟩ := isMorphism_op hX s [] t _ (hP.arrow hst)
  rw [(PureElement.idem_gradings _).1] at h3
  rw [(PureElement.idem_gradings _).2.1] at h4
  simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero] at h3 h4
  obtain ⟨h5, h6, h7, h8⟩ := h1
  obtain ⟨h5', h6', h7', h8'⟩ := h2
  refine ⟨⟨(PureElement.of_mul_eq_some hm).2.2.1.trans h5.1,
    (PureElement.of_mul_eq_some hm).2.2.2.1.trans h5'.2⟩,
    composable_append h6 ((hP.right_eq hX hst) ▸ h6'), ?_, ?_⟩
  · rw [PureElement.maslov_mul hm]
    simp only [List.map_append, List.sum_append, List.length_append, Nat.cast_add]
    omega
  · rw [PureElement.alexander_mul hm]
    simp only [List.map_append, List.sum_append]
    linarith

variable (Pair) in
/-- The identity of the unpaired generators. -/
noncomputable def unpairedId : DAMaps X X := arrows fun x y => x = y ∧ IsUnpaired Pair x

/-- An operation is the reduced one and the arrows of the pairs. -/
theorem op_eq_reduced_add : X.op = X.reduced Pair + arrows (X := X) Pair := by
  refine funext fun x => funext fun as => funext fun y => ?_
  have h1 : X.reduced Pair x as y =
    X.op x as y + (if as = [] ∧ Pair x y then X.leftIdem x else 0) := rfl
  have h2 : arrows Pair x as y = if as = [] ∧ Pair x y then X.leftIdem x else 0 := rfl
  show X.op x as y = X.reduced Pair x as y + arrows Pair x as y
  rw [h1, h2, add_assoc, ZModModule.add_self, add_zero]

/-- The relations between the arrows of the pairs, the way back and the unpaired identity. -/
theorem arrows_relations (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) :
    ((arrows Pair).comp (arrows Pair) = 0 ∧ (backArrows Pair).comp (backArrows Pair) = 0) ∧
      ((unpairedId Pair).comp (arrows Pair) = 0 ∧ (arrows Pair).comp (unpairedId Pair) = 0) ∧
      ((unpairedId Pair).comp (backArrows Pair) = 0 ∧
        (backArrows Pair).comp (unpairedId Pair) = 0) ∧
      (unpairedId Pair).comp (unpairedId Pair) = unpairedId Pair ∧
      (arrows Pair).comp (backArrows Pair) + (backArrows Pair).comp (arrows Pair) +
        unpairedId Pair + DAMaps.id X = 0 := by
  have hE := fun r' => arrows_comp_arrows (r := Pair) (r' := r') (fun x y h => hP.left_eq hX h)
    fun x y y' h h' => hP.target_unique h h'
  have hB := fun r' => arrows_comp_arrows (r := fun t s => Pair s t) (r' := r')
    (fun x y h => (hP.left_eq hX h).symm) fun x y y' h h' => hP.source_unique h h'
  have hI := fun r' => arrows_comp_arrows (r := fun x y => x = y ∧ IsUnpaired Pair x) (r' := r')
    (fun x y h => by rw [h.1]) fun x y y' h h' => h.1.symm.trans h'.1
  unfold backArrows unpairedId
  rw [hE, hB, hI, hE, hI, hB, hI, hE, hB]
  refine ⟨⟨arrows_eq_zero ?_, arrows_eq_zero ?_⟩, ⟨arrows_eq_zero ?_, arrows_eq_zero ?_⟩,
    ⟨arrows_eq_zero ?_, arrows_eq_zero ?_⟩, arrows_congr fun x y => ?_, ?_⟩
  · rintro x z ⟨y, h, h'⟩; exact hP.disjoint h h'
  · rintro x z ⟨y, h, h'⟩; exact hP.disjoint h' h
  · rintro x z ⟨y, ⟨rfl, hu⟩, h'⟩; exact (hu z).1 h'
  · rintro x z ⟨y, h, rfl, hu⟩; exact (hu x).2 h
  · rintro x z ⟨y, ⟨rfl, hu⟩, h'⟩; exact (hu z).2 h'
  · rintro x z ⟨y, h, rfl, hu⟩; exact (hu x).1 h
  · exact ⟨fun ⟨z, h, h'⟩ => ⟨h.1.trans h'.1, h.2⟩, fun h => ⟨x, ⟨rfl, h.2⟩, h⟩⟩
  · refine funext fun x => funext fun as => funext fun y => ?_
    let r₁ : X.Gen → X.Gen → Prop := fun x y => ∃ t, Pair x t ∧ Pair y t
    let r₂ : X.Gen → X.Gen → Prop := fun x y => ∃ s, Pair s x ∧ Pair s y
    let r₃ : X.Gen → X.Gen → Prop := fun x y => x = y ∧ IsUnpaired Pair x
    show arrows r₁ x as y + arrows r₂ x as y + arrows r₃ x as y + arrows (· = ·) x as y = 0
    by_cases h : as = [] ∧ x = y
    · obtain ⟨rfl, rfl⟩ := h
      rw [arrows_of (r := (· = ·)) rfl]
      by_cases h1 : ∃ t, Pair x t
      · obtain ⟨t, h1⟩ := h1
        rw [arrows_of (r := r₁) ⟨t, h1, h1⟩,
          arrows_of_not (r := r₂) fun ⟨_, s, h, _⟩ => hP.disjoint h h1,
          arrows_of_not (r := r₃) fun h => (h.2.2 t).1 h1, add_zero, add_zero]
        exact ZModModule.add_self _
      rw [arrows_of_not (r := r₁) fun ⟨_, t, h, _⟩ => h1 ⟨t, h⟩, zero_add]
      by_cases h2 : ∃ s, Pair s x
      · obtain ⟨s, h2⟩ := h2
        rw [arrows_of (r := r₂) ⟨s, h2, h2⟩, arrows_of_not (r := r₃) fun h => (h.2.2 s).2 h2,
          add_zero]
        exact ZModModule.add_self _
      rw [arrows_of_not (r := r₂) fun ⟨_, s, h, _⟩ => h2 ⟨s, h⟩, zero_add,
        arrows_of (r := r₃) ⟨rfl, fun z => ⟨fun h => h1 ⟨z, h⟩, fun h => h2 ⟨z, h⟩⟩⟩]
      exact ZModModule.add_self _
    · rw [arrows_of_not (r := r₁) fun ⟨h1, _, h2, h3⟩ => h ⟨h1, hP.source_unique h2 h3⟩,
        arrows_of_not (r := r₂) fun ⟨h1, _, h2, h3⟩ => h ⟨h1, hP.target_unique h2 h3⟩,
        arrows_of_not (r := r₃) fun h1 => h ⟨h1.1, h1.2.1⟩, arrows_of_not h, add_zero, add_zero,
        add_zero]

variable (Pair ρ) in
/-- The inclusion of what remains after cancellation. -/
noncomputable def inclusion : DAMaps X X :=
  unpairedId Pair + ((unpairedId Pair).comp (zigzags Pair ρ)).comp (backArrows Pair)

variable (Pair ρ) in
/-- The projection to what remains after cancellation. -/
noncomputable def projection : DAMaps X X :=
  unpairedId Pair + ((backArrows Pair).comp (zigzags Pair ρ)).comp (unpairedId Pair)

variable (Pair ρ) in
/-- The homotopy of the perturbed retraction. -/
noncomputable def homotopy : DAMaps X X :=
  backArrows Pair + ((backArrows Pair).comp (zigzags Pair ρ)).comp (backArrows Pair)

variable (Pair ρ) in
/-- The operations that remain after cancellation. -/
noncomputable def remaining : DAMaps X X :=
  ((unpairedId Pair).comp (zigzags Pair ρ)).comp (unpairedId Pair)

/-- The identities of homological perturbation for the sums over zigzags. -/
theorem zigzags_retraction (hP : X.IsCancellable Pair) (hX : X.IsDABimodule)
    (hρ : ∀ {s t s' t'}, Pair s t → Pair s' t' → X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s) :
    ((matrix (inclusion Pair ρ)).map Convolution.boundary +
        (matrix (remaining Pair ρ) * matrix (inclusion Pair ρ) +
          matrix (inclusion Pair ρ) * matrix (X := X) (Y := X) X.op) = 0 ∧
      (matrix (projection Pair ρ)).map Convolution.boundary +
        (matrix (X := X) (Y := X) X.op * matrix (projection Pair ρ) +
          matrix (projection Pair ρ) * matrix (remaining Pair ρ)) = 0) ∧
      (inclusion Pair ρ).comp (projection Pair ρ) = unpairedId Pair ∧
      (projection Pair ρ).comp (inclusion Pair ρ) + DAMaps.id X =
        (homotopy Pair ρ).differential := by
  have h2 : ∀ M : Matrix X.Gen X.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)),
      M + M = 0 := fun M => funext fun x => funext fun y => funext fun as =>
    ZModModule.add_self (M x y as)
  obtain ⟨⟨hEE, hBB⟩, ⟨hPE, hEP⟩, ⟨hPB, hBP⟩, hPP, hU⟩ := arrows_relations hP hX
  have hop : matrix (X := X) (Y := X) X.op =
      matrix (X := X) (Y := X) (X.reduced Pair) + matrix (arrows Pair) :=
    congrArg matrix (op_eq_reduced_add (Pair := Pair))
  have hA : matrix (zigzags Pair ρ) + matrix (X := X) (Y := X) (X.reduced Pair) +
      matrix (X := X) (Y := X) (X.reduced Pair) * matrix (backArrows Pair) *
        matrix (zigzags Pair ρ) = 0 := by
    rw [mul_assoc, ← matrix_comp, ← matrix_comp, add_assoc, ← matrix_add, ← zigzags_eq hP hX hρ]
    exact h2 _
  have hu : ∀ Z : Matrix X.Gen X.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)),
      Z = matrix (X := X) (Y := X) (X.reduced Pair) * matrix (backArrows Pair) * Z → Z = 0 := by
    intro Z hZ
    let f : DAMaps X X := fun x as y => Z x y as
    have hf : f = comp (X := X) (Y := X) (X.reduced Pair) ((backArrows Pair).comp f) :=
      matrix_injective (by rw [matrix_comp, matrix_comp, ← mul_assoc]; exact hZ)
    exact congrArg matrix (eq_zero_of_zigzag hP hX hρ hf)
  have hN : (matrix (X := X) (Y := X) (X.reduced Pair)).map Convolution.boundary +
      matrix (X := X) (Y := X) (X.reduced Pair) * matrix (X := X) (Y := X) (X.reduced Pair) +
      matrix (X := X) (Y := X) (X.reduced Pair) * matrix (arrows Pair) +
      matrix (arrows Pair) * matrix (X := X) (Y := X) (X.reduced Pair) = 0 := by
    have h := matrix_op hX
    rw [hop, Matrix.map_add _ (map_add Convolution.boundary), map_boundary_arrows, add_zero,
      mul_add, add_mul, add_mul, ← matrix_comp (arrows Pair) (arrows Pair), hEE] at h
    rw [← h]
    show _ = _ + (_ + _ + (_ + 0))
    abel
  have hU' : matrix (arrows Pair) * matrix (backArrows Pair) +
      matrix (backArrows Pair) * matrix (arrows Pair) + matrix (unpairedId Pair) +
        matrix (DAMaps.id X) = 0 := by
    rw [← matrix_comp, ← matrix_comp]
    exact congrArg matrix hU
  have hAm := isMorphism_zigzags (ρ := ρ) hP hX
  have hUA : matrix (DAMaps.id X) * matrix (zigzags Pair ρ) = matrix (zigzags Pair ρ) := by
    rw [← matrix_comp, id_comp fun x as y b hb => (hAm x as y b hb).1.1]
  have hAU : matrix (zigzags Pair ρ) * matrix (DAMaps.id X) = matrix (zigzags Pair ρ) := by
    rw [← matrix_comp, comp_id fun x as y b hb => (hAm x as y b hb).1.2]
  let δ : Matrix X.Gen X.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)) →+
      Matrix X.Gen X.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)) :=
    AddMonoidHom.mapMatrix Convolution.boundary
  have hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b := map_boundary_mul
  have hK := Perturbation.boundary_series (δ := δ) h2 hδ hu hA hN (map_boundary_arrows _) hU' hUA
  have key := Perturbation.retraction (δ := δ) h2 hδ (map_boundary_arrows _)
    (map_boundary_arrows _) hK hA (Perturbation.series_right h2 hu hA) hU' hUA hAU
    ((matrix_comp _ _).symm.trans (congrArg matrix hPE))
    ((matrix_comp _ _).symm.trans (congrArg matrix hEP))
    ((matrix_comp _ _).symm.trans (congrArg matrix hPB))
    ((matrix_comp _ _).symm.trans (congrArg matrix hBP))
    ((matrix_comp _ _).symm.trans (congrArg matrix hBB))
    ((matrix_comp _ _).symm.trans (congrArg matrix hPP))
  rw [← hop] at key
  have hI : matrix (inclusion Pair ρ) = matrix (unpairedId Pair) +
      matrix (unpairedId Pair) * matrix (zigzags Pair ρ) * matrix (backArrows Pair) := by
    rw [inclusion, matrix_add, matrix_comp, matrix_comp]
  have hQ : matrix (projection Pair ρ) = matrix (unpairedId Pair) +
      matrix (backArrows Pair) * matrix (zigzags Pair ρ) * matrix (unpairedId Pair) := by
    rw [projection, matrix_add, matrix_comp, matrix_comp]
  have hH : matrix (homotopy Pair ρ) = matrix (backArrows Pair) +
      matrix (backArrows Pair) * matrix (zigzags Pair ρ) * matrix (backArrows Pair) := by
    rw [homotopy, matrix_add, matrix_comp, matrix_comp]
  have hR : matrix (remaining Pair ρ) = matrix (unpairedId Pair) * matrix (zigzags Pair ρ) *
      matrix (unpairedId Pair) := by rw [remaining, matrix_comp, matrix_comp]
  refine ⟨⟨?_, ?_⟩, matrix_injective ?_, matrix_injective ?_⟩
  · rw [hI, hR]; exact key.1
  · rw [hQ, hR]; exact key.2.1
  · rw [matrix_comp, hI, hQ]; exact key.2.2.1
  · rw [matrix_differential, matrix_add, matrix_comp, hI, hQ, hH]; exact key.2.2.2

/-- The remaining operations between unpaired generators are the sums over zigzags. -/
theorem remaining_apply (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) {x : X.Gen}
    (hx : IsUnpaired Pair x) (as : List (PureElement m₁ k₁ S₁)) (z : X.Gen) :
    remaining Pair ρ x as z = if IsUnpaired Pair z then zigzags Pair ρ x as z else 0 := by
  have h1 : ∀ y, (unpairedId Pair).comp (zigzags Pair ρ) x as y = zigzags Pair ρ x as y := by
    refine fun y => (arrows_comp _ _ x as y).trans ((Finset.sum_eq_single x (fun y' _ hne => ?_)
      fun h => absurd (Finset.mem_univ x) h).trans ((if_pos ⟨rfl, hx⟩).trans ?_))
    · exact if_neg fun h => hne h.1.symm
    · exact idem_mul_of_left fun b hb => (isMorphism_zigzags hP hX x as y b hb).1.1
  refine (comp_arrows _ _ x as z).trans ((Finset.sum_eq_single z (fun y' _ hne => ?_)
    fun h => absurd (Finset.mem_univ z) h).trans ?_)
  · exact if_neg fun h => hne h.1
  by_cases hz : IsUnpaired Pair z
  · rw [if_pos ⟨rfl, hz⟩, if_pos hz]
    refine (congrArg (· * _) (h1 z)).trans ?_
    exact mul_idem_of_right fun b hb => (isMorphism_zigzags hP hX x as z b hb).1.2
  · rw [if_neg fun h => hz h.2, if_neg hz]

/-- Maps after the unpaired identity vanish on paired generators. -/
theorem unpairedId_comp_apply {x : X.Gen} (hx : ¬ IsUnpaired Pair x) (f : DAMaps X Y)
    (as : List (PureElement m₁ k₁ S₁)) (y : Y.Gen) : (unpairedId Pair).comp f x as y = 0 :=
  (arrows_comp _ f x as y).trans (Finset.sum_eq_zero fun _ _ => if_neg fun h => hx h.2)

/-- The remaining operations and the inclusion vanish on paired generators. -/
theorem retraction_apply_of_paired {x : X.Gen} (hx : ¬ IsUnpaired Pair x)
    (as : List (PureElement m₁ k₁ S₁)) (y : X.Gen) :
    remaining Pair ρ x as y = 0 ∧ inclusion Pair ρ x as y = 0 := by
  rw [remaining, inclusion, comp_assoc, comp_assoc]
  refine ⟨unpairedId_comp_apply hx _ as y, ?_⟩
  show arrows _ x as y + (unpairedId Pair).comp _ x as y = 0
  rw [unpairedId_comp_apply hx, add_zero]
  exact arrows_of_not fun h => hx h.2.2

/-- The perturbed inclusion and projection are morphisms of degree zero, the homotopy is one of
degree one. -/
theorem isMorphism_retraction (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) :
    (inclusion Pair ρ).IsMorphism 0 ∧ (projection Pair ρ).IsMorphism 0 ∧
      (homotopy Pair ρ).IsMorphism 1 := by
  have hI : (unpairedId (X := X) Pair).IsMorphism 0 :=
    isMorphism_arrows fun x y h => by obtain ⟨rfl, -⟩ := h; simp
  have hB : (backArrows (X := X) Pair).IsMorphism 1 := isMorphism_arrows fun x y h => by
    obtain ⟨-, -, h3, h4⟩ := isMorphism_op hX y [] x _ (hP.arrow h)
    rw [(PureElement.idem_gradings _).1] at h3
    rw [(PureElement.idem_gradings _).2.1] at h4
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero] at h3 h4
    exact ⟨(hP.left_eq hX h).symm, (hP.right_eq hX h).symm, by omega, by linarith⟩
  have hA := isMorphism_zigzags (ρ := ρ) hP hX
  exact ⟨hI.add ((hI.comp hA).comp hB), hI.add ((hB.comp hA).comp hI),
    hB.add ((hB.comp hA).comp hB)⟩

/-- What remains after cancellation is homotopy equivalent to the bimodule. -/
theorem DAHomotopyEquivalent.cancel (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) :
    DAHomotopyEquivalent (X.cancel Pair) X := by
  obtain ⟨ρ, hρ, hop⟩ := hP.cancel_op
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := zigzags_retraction hP hX hρ
  obtain ⟨m1, m2, m3⟩ := isMorphism_retraction (ρ := ρ) hP hX
  have hA : ∀ (g : (X.cancel Pair).Gen) as (h : (X.cancel Pair).Gen),
      (X.cancel Pair).op g as h = remaining Pair ρ g.1 as h.1 := fun g as h => by
    rw [remaining_apply hP hX g.2, if_pos h.2]
    exact hop g h as _ le_rfl
  let f : DAMaps (X.cancel Pair) X := fun g as y => inclusion Pair ρ g.1 as y
  let q : DAMaps X (X.cancel Pair) := fun x as h => projection Pair ρ x as h.1
  have hz : ∀ (g x : X.Gen), IsUnpaired Pair g → x ∉ Set.range (Subtype.val :
      (X.cancel Pair).Gen → X.Gen) → matrix (remaining Pair ρ) g x = 0 := fun g x hg hx =>
    funext fun as => (remaining_apply hP hX hg as x).trans (if_neg fun h => hx ⟨⟨x, h⟩, rfl⟩)
  have hf : f.differential = 0 := by
    refine matrix_injective ((matrix_differential f).trans ?_)
    refine funext fun g => funext fun y => Eq.trans ?_ (congrFun (congrFun h1 g.1) y)
    have hm : (matrix (X := X.cancel Pair) (Y := X.cancel Pair) (X.cancel Pair).op * matrix f) g y =
        (matrix (remaining Pair ρ) * matrix (inclusion Pair ρ)) g.1 y := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun x hx => by
        rw [hz g.1 x g.2 hx, zero_mul]) fun h => congrArg (· * _) (funext fun as => hA g as h)
    show _ + ((matrix (X := X.cancel Pair) (Y := X.cancel Pair) (X.cancel Pair).op * matrix f) g y
      + _) = _ + ((matrix (remaining Pair ρ) * matrix (inclusion Pair ρ)) g.1 y + _)
    rw [hm]
    rfl
  have hq : q.differential = 0 := by
    refine matrix_injective ((matrix_differential q).trans ?_)
    refine funext fun x => funext fun h => Eq.trans ?_ (congrFun (congrFun h2 x) h.1)
    have hm : (matrix q * matrix (X := X.cancel Pair) (Y := X.cancel Pair) (X.cancel Pair).op) x h =
        (matrix (projection Pair ρ) * matrix (remaining Pair ρ)) x h.1 := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun y hy => ?_)
        fun g => congrArg (_ * ·) (funext fun as => hA g as h)
      rw [show matrix (remaining Pair ρ) y h.1 = 0 from funext fun as =>
        (retraction_apply_of_paired (fun h => hy ⟨⟨y, h⟩, rfl⟩) as h.1).1, mul_zero]
    show _ + (_ + (matrix q * matrix (X := X.cancel Pair) (Y := X.cancel Pair) (X.cancel Pair).op)
      x h) = _ + (_ + (matrix (projection Pair ρ) * matrix (remaining Pair ρ)) x h.1)
    rw [hm]
    rfl
  have hfq : f.comp q = DAMaps.id (X.cancel Pair) := by
    refine funext fun g => funext fun as => funext fun h => ?_
    refine (congrFun (congrFun (congrFun h3 g.1) as) h.1).trans ?_
    by_cases he : as = [] ∧ g = h
    · obtain ⟨rfl, rfl⟩ := he
      exact (arrows_of (r := fun x y => x = y ∧ IsUnpaired Pair x) ⟨rfl, g.2⟩).trans
        (if_pos ⟨rfl, rfl⟩).symm
    · exact (arrows_of_not (r := fun x y => x = y ∧ IsUnpaired Pair x) fun e =>
        he ⟨e.1, Subtype.ext e.2.1⟩).trans (if_neg he).symm
  have hqf : q.comp f = (projection Pair ρ).comp (inclusion Pair ρ) := by
    refine funext fun x => funext fun as => funext fun y => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun z hz => by
      rw [(retraction_apply_of_paired (fun h => hz ⟨⟨z, h⟩, rfl⟩) _ y).2, mul_zero]) fun g => rfl
  refine ⟨hP.isDABimodule_cancel hX, hX, f, q, 0, homotopy Pair ρ,
    ⟨fun g as y b hb => m1 g.1 as y b hb, hf⟩, ⟨fun x as h b hb => m2 x as h.1 b hb, hq⟩,
    ⟨fun _ _ _ _ hb => absurd rfl hb, ?_⟩, m3, ?_⟩
  · rw [hfq, sub_self, differential_zero]
  · rw [hqf, sub_eq_add, h4]

end Zigzags

end FurtherTheory
