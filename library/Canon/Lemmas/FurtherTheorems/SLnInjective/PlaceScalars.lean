/-
Places of a word at which a tangle acts as a scalar.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ArcMoves

/-!
# Places at which a tangle acts as a scalar

A function of the framed tangles on top of a word may see a tangle at some place as a scalar. The
places beside another tangle keep their scalars when that tangle is put below the others.

## Main definitions

* `FurtherTheorems.SLnInjective.IsEigen`: a tangle at some place acts as a scalar.

## Main results

* `FurtherTheorems.SLnInjective.IsEigen.put_left`, `FurtherTheorems.SLnInjective.IsEigen.put_right`:
  places beside a tangle.
* `FurtherTheorems.SLnInjective.IsEigen.put_back_front`,
  `FurtherTheorems.SLnInjective.IsEigen.put_back_behind`: places at strands that pass.
* `FurtherTheorems.SLnInjective.IsEigen.arc_left`, `FurtherTheorems.SLnInjective.IsEigen.arc_right`:
  places beside the ends of an arc.
* `FurtherTheorems.SLnInjective.front_row_eq`: exchange of a word and a row of equal words.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a b b₁ b₂ d e s t v w D : List Bool} {R Q : Type*} [CommRing R] [AddCommGroup Q]
  [Module R Q]

/-- The tangle `g` at the place `i` acts on `l` as the scalar `μ`. -/
def IsEigen (l : (FT.of s ⟶ FT.of []) → Q) (g : FT.of v ⟶ FT.of v) (i : ℕ) (μ : R) : Prop :=
  ∀ (a b : List Bool) (h : s = a ++ v ++ b), a.length = i → ∀ f, l (put g a b h h ≫ f) = μ • l f

/-- The word at one place is enough. -/
theorem isEigen_of_put {l : (FT.of s ⟶ FT.of []) → Q} {g : FT.of v ⟶ FT.of v} {i : ℕ} {μ : R}
    (h : s = a ++ v ++ b) (ha : a.length = i) (hg : ∀ f, l (put g a b h h ≫ f) = μ • l f) :
    IsEigen l g i μ := by
  intro a' b' h' ha' f
  have h₁ : a' ++ (v ++ b') = a ++ (v ++ b) := by
    rw [← List.append_assoc, ← h', h, List.append_assoc]
  obtain ⟨rfl, h₂⟩ := List.append_inj h₁ (ha'.trans ha.symm)
  obtain rfl := List.append_cancel_left h₂
  exact hg f

/-- A word that begins with `a ++ w` in two parts, with `a ++ w` in the first one. -/
theorem exists_append_left {A B : List Bool} (h : A ++ B = a ++ w ++ b)
    (ha : a.length + w.length ≤ A.length) : ∃ c, A = a ++ w ++ c ∧ b = c ++ B := by
  have h₁ : (A ++ B).take (a ++ w).length = a ++ w := by
    rw [h]
    exact List.take_left
  rw [List.take_append_of_le_length (by simpa using ha)] at h₁
  obtain ⟨c, hc⟩ : ∃ c, A = a ++ w ++ c :=
    ⟨_, (List.take_append_drop (a ++ w).length A).symm.trans (by rw [h₁])⟩
  refine ⟨c, hc, ?_⟩
  subst hc
  simpa using h.symm

/-- A word `a ++ w ++ b` in two parts, with `w ++ b` in the second one. -/
theorem exists_append_right {A B : List Bool} (h : A ++ B = a ++ w ++ b)
    (ha : A.length ≤ a.length) : ∃ c, a = A ++ c ∧ B = c ++ w ++ b := by
  have h₁ : (a ++ (w ++ b)).take A.length = A := by
    rw [← List.append_assoc, ← h]
    exact List.take_left
  rw [List.take_append_of_le_length ha] at h₁
  obtain ⟨c, hc⟩ : ∃ c, a = A ++ c :=
    ⟨_, (List.take_append_drop A.length a).symm.trans (by rw [h₁])⟩
  refine ⟨c, hc, ?_⟩
  subst hc
  simpa using h

/-- A crossing that acts as a unit acts so for both signs. -/
theorem IsEigen.back {l : (FT.of s ⟶ FT.of []) → Q} {x : List Bool} {i : ℕ} {μ : Rˣ}
    (h : IsEigen l (front x x) i (μ : R)) : IsEigen l (back x x) i ((μ⁻¹ : Rˣ) : R) := by
  intro a b hab ha f
  have h₁ := h a b hab ha (put (SLnInjective.back x x) a b hab hab ≫ f)
  rw [← Category.assoc, put_front_back, eqToHom_refl, Category.id_comp] at h₁
  rw [h₁, smul_smul, Units.inv_mul, one_smul]

variable {l : (FT.of s ⟶ FT.of []) → Q} {g : FT.of w ⟶ FT.of w} {i : ℕ} {μ : R}

/-- A place to the left of a tangle. -/
theorem IsEigen.put_left (h : IsEigen l g i μ) (k : FT.of v ⟶ FT.of D) (hs : s = a ++ v ++ b)
    (ht : t = a ++ D ++ b) (hi : i + w.length ≤ a.length) :
    IsEigen (fun f => l (put k a b hs ht ≫ f)) g i μ := by
  intro a₁ b₁ hab ha₁ f
  obtain ⟨c, rfl, rfl⟩ := exists_append_left
    ((List.append_assoc a D b).symm.trans (ht.symm.trans hab)) (by omega)
  have h₁ : put k (a₁ ++ w ++ c) b hs ht ≫ put g a₁ (c ++ (D ++ b)) hab hab =
      put g a₁ (c ++ v ++ b) (by simp [hs]) (by simp [hs]) ≫ put k (a₁ ++ w ++ c) b hs ht :=
    (put_comm g k c rfl rfl rfl (by simp)).symm
  change l (_ ≫ _ ≫ f) = μ • l (_ ≫ f)
  rw [← Category.assoc, h₁, Category.assoc]
  exact h a₁ _ _ ha₁ _

/-- A place to the right of a tangle. -/
theorem IsEigen.put_right {j : ℕ} (h : IsEigen l g i μ) (k : FT.of v ⟶ FT.of D)
    (hs : s = a ++ v ++ b) (ht : t = a ++ D ++ b) (hi : a.length + v.length ≤ i)
    (hj : j + v.length = i + D.length) :
    IsEigen (fun f => l (put k a b hs ht ≫ f)) g j μ := by
  intro a₁ b₁ hab ha₁ f
  obtain ⟨c, rfl, rfl⟩ := exists_append_right (ht.symm.trans hab) (by simp; omega)
  have h₁ : put k a (c ++ w ++ b₁) hs ht ≫ put g (a ++ D ++ c) b₁ hab hab =
      put g (a ++ v ++ c) b₁ (by simp [hs]) (by simp [hs]) ≫ put k a (c ++ w ++ b₁) hs ht :=
    put_comm k g c rfl rfl rfl rfl
  change l (_ ≫ _ ≫ f) = μ • l (_ ≫ f)
  rw [← Category.assoc, h₁, Category.assoc]
  exact h _ _ _ (by simp at ha₁ ⊢; omega) _

/-- A place at strands that pass to the left in front of others. -/
theorem IsEigen.put_back_front {j : ℕ} (h : IsEigen l g i μ) (hs : s = a ++ (v ++ D) ++ b)
    (ht : t = a ++ (D ++ v) ++ b) (hi : a.length ≤ j) (hj : j + v.length = i)
    (hi' : j + w.length ≤ a.length + D.length) :
    IsEigen (fun f => l (put (SLnInjective.back D v) a b hs ht ≫ f)) g j μ := by
  intro a₁ b₁ hab ha₁ f
  obtain ⟨c, rfl, hc⟩ := exists_append_right (A := a) (B := D ++ (v ++ b))
    (Eq.trans (by simp [ht]) hab) (by omega)
  obtain ⟨c', rfl, rfl⟩ := exists_append_left hc (by simp at ha₁; omega)
  have h₁ : put (SLnInjective.back (c ++ w ++ c') v) a b hs ht ≫ put (put g c c' rfl rfl) a (v ++ b)
      (by simp [ht]) (by simp [ht]) = put (put g c c' rfl rfl) (a ++ v) b (by simp [hs])
        (by simp [hs]) ≫ put (SLnInjective.back (c ++ w ++ c') v) a b hs ht :=
    (put_slide_back_left _ v rfl rfl).symm
  rw [put_put' g (hs' := hab) (ht' := hab) rfl rfl, put_put' g (b₁ := a ++ v ++ c) (b₂ := c' ++ b)
    (hs' := by simp [hs]) (ht' := by simp [hs]) rfl rfl] at h₁
  change l (_ ≫ _ ≫ f) = μ • l (_ ≫ f)
  rw [← Category.assoc, h₁, Category.assoc]
  exact h _ _ _ (by simp at ha₁ ⊢; omega) _

/-- A place at strands behind others that pass to the left. -/
theorem IsEigen.put_back_behind {j : ℕ} (h : IsEigen l g i μ) (hs : s = a ++ (v ++ D) ++ b)
    (ht : t = a ++ (D ++ v) ++ b) (hi : a.length ≤ i) (hj : j = i + D.length)
    (hi' : i + w.length ≤ a.length + v.length) :
    IsEigen (fun f => l (put (SLnInjective.back D v) a b hs ht ≫ f)) g j μ := by
  intro a₁ b₁ hab ha₁ f
  obtain ⟨c, rfl, hc⟩ := exists_append_right (A := a ++ D) (B := v ++ b)
    (Eq.trans (by simp [ht]) hab) (by simp; omega)
  obtain ⟨c', rfl, rfl⟩ := exists_append_left hc (by simp at ha₁; omega)
  have h₁ : put (SLnInjective.back D (c ++ w ++ c')) a b hs ht ≫ put (put g c c' rfl rfl) (a ++ D) b
      (by simp [ht]) (by simp [ht]) = put (put g c c' rfl rfl) a (D ++ b) (by simp [hs])
        (by simp [hs]) ≫ put (SLnInjective.back D (c ++ w ++ c')) a b hs ht :=
    (put_slide_back _ D rfl rfl).symm
  rw [put_put' g (hs' := hab) (ht' := hab) rfl rfl, put_put' g (b₁ := a ++ c)
    (b₂ := c' ++ (D ++ b)) (hs' := by simp [hs]) (ht' := by simp [hs]) rfl rfl] at h₁
  change l (_ ≫ _ ≫ f) = μ • l (_ ≫ f)
  rw [← Category.assoc, h₁, Category.assoc]
  exact h _ _ _ (by simp at ha₁ ⊢; omega) _

/-- If a word may change places with equal neighbours, it may change places with a row of them. -/
theorem front_row_eq {d A B : List Bool} (k : ℕ) (hs : s = A ++ (d ++ B) ++ [])
    (ht : s = A ++ (B ++ d) ++ []) (hB : B = (List.replicate k d).flatten)
    (h : ∀ i < k, IsEigen l (front d d) (A.length + i * d.length) (1 : R))
    (f : FT.of s ⟶ FT.of []) :
    l (put (front d B) A [] hs ht ≫ f) = l f := by
  induction k generalizing A B f with
  | zero =>
    obtain rfl : B = [] := hB
    rw [front_nil d (List.append_nil d), put_of_eq (List.append_nil d), eqToHom_refl,
      Category.id_comp]
  | succ k ih =>
    obtain ⟨B, rfl⟩ : ∃ B', B = d ++ B' := ⟨(List.replicate k d).flatten, by
      rw [hB, List.replicate_succ, List.flatten_cons]⟩
    have hB' : B = (List.replicate k d).flatten := by
      rw [List.replicate_succ, List.flatten_cons] at hB
      exact List.append_cancel_left hB
    have h₁ : put (front d (d ++ B)) A [] hs ht =
        put (front d d) A (B ++ []) (by simp [hs]) (by simp [hs] : s = _) ≫
          put (front d B) (A ++ d) [] (by simp [hs]) (by simp [ht]) :=
      put_front_right_append d d B rfl rfl rfl
    rw [h₁, Category.assoc, h 0 (by omega) A _ (by simp [hs]) (by simp), one_smul]
    refine ih _ _ hB' (fun i hi => ?_) f
    have h₂ := h (i + 1) (by omega)
    rwa [Nat.add_mul, one_mul, Nat.add_comm (i * _), ← Nat.add_assoc, ← List.length_append] at h₂

/-- A place to the left of the ends of an arc. -/
theorem IsEigen.arc_left (h : IsEigen l g i μ) (k : FT.of (d ++ e) ⟶ FT.of [])
    (hs : s = b₁ ++ d ++ b₂ ++ e) (ht : t = b₁ ++ b₂) (hi : i + w.length ≤ b₁.length) :
    IsEigen (fun f => l (arc k b₁ b₂ hs ht ≫ f)) g i μ := by
  intro a b hab ha f
  obtain ⟨c, rfl, rfl⟩ := exists_append_left (ht.symm.trans hab) (by omega)
  have h₁ : put g a (c ++ d ++ b₂ ++ e) (by simp [hs]) (by simp [hs]) ≫
      arc k (a ++ w ++ c) b₂ hs ht = arc k (a ++ w ++ c) b₂ hs ht ≫ put g a (c ++ b₂) hab hab :=
    put_arc_left k g a c rfl rfl rfl rfl
  change l (_ ≫ _ ≫ f) = μ • l (_ ≫ f)
  rw [← Category.assoc, ← h₁, Category.assoc]
  exact h a _ _ ha _

/-- A place between the ends of an arc. -/
theorem IsEigen.arc_right (h : IsEigen l g (i + d.length) μ) (k : FT.of (d ++ e) ⟶ FT.of [])
    (hs : s = b₁ ++ d ++ b₂ ++ e) (ht : t = b₁ ++ b₂) (hi : b₁.length ≤ i) :
    IsEigen (fun f => l (arc k b₁ b₂ hs ht ≫ f)) g i μ := by
  intro a b hab ha f
  obtain ⟨c, rfl, rfl⟩ := exists_append_right (ht.symm.trans hab) (by omega)
  have h₁ : put g (b₁ ++ d ++ c) (b ++ e) (by simp [hs]) (by simp [hs]) ≫
      arc k b₁ (c ++ w ++ b) hs ht =
        arc k b₁ (c ++ w ++ b) hs ht ≫ put g (b₁ ++ c) b hab hab :=
    put_arc_right k g c b rfl rfl rfl rfl rfl
  change l (_ ≫ _ ≫ f) = μ • l (_ ≫ f)
  rw [← Category.assoc, ← h₁, Category.assoc]
  exact h _ _ _ (by simp [← ha]; omega) _

/-- The end of an arc moves to a neighbouring place. -/
theorem IsEigen.arc_move {z : Bool} (h : IsEigen l (front [z] [z]) i μ)
    (k : FT.of ([z] ++ e) ⟶ FT.of []) {b₁' b₂' : List Bool} (hs : s = b₁ ++ [z] ++ b₂ ++ e)
    (ht : t = b₁ ++ b₂) (hs' : s = b₁' ++ [z] ++ b₂' ++ e) (ht' : t = b₁' ++ b₂')
    (h₁ : b₁' = b₁ ++ [z]) (h₂ : b₂ = z :: b₂') (hi : b₁.length = i) (f : FT.of t ⟶ FT.of []) :
    l (arc k b₁ b₂ hs ht ≫ f) = μ • l (arc k b₁' b₂' hs' ht' ≫ f) := by
  have h₃ := put_front_arc k [z] (b' := b₂' ++ e) (hs := by simp [hs, h₂]) (hm := by simp [hs, h₂])
    (hm' := hs') (ht := ht') (hs' := hs) (ht' := ht) h₁ h₂ rfl
  rw [← h₃, Category.assoc]
  exact h _ _ _ hi _

end FurtherTheorems.SLnInjective
