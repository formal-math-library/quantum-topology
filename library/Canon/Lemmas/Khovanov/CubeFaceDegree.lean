/-
Degrees of the generators of a cube of circles that lie over a face, or carry one more circle.
-/
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Khovanov.CubeDegree

/-!
# Degrees of lifts over a face of a cube of circles

A sum over the circles of a smoothing is compared with the sum over the circles of another
smoothing which has the same circles, or the same circles and one more.  For a face of a cube of
circles (`KhovanovB.CubeFace.IsFace`) this computes the degrees of a generator of the large cube
lying over a generator of the small one (`KhovanovB.CubeFace.Lift`).

## Main results

* `KhovanovB.CubeFace.sum_label_of_same`: two surjections with the same fibres give the same sums.
* `KhovanovB.CubeFace.sum_label_of_spectator`: if the second surjection has the fibres of the
  first, seen on the points outside a set `W`, and one more fibre, the set `W`, then the sums
  differ by the term of this fibre.
* `KhovanovB.CubeFace.Lift.sum_label_spectator`: the sum of the weights of the labels of a lift
  is the sum for the generator below plus the weight of the label of the spectator circle, if
  there is one.
* `KhovanovB.CubeFace.Lift.height`: the number of crossings smoothed by `1` of a lift is the
  number for the generator below plus the number of such crossings outside the face.
* `KhovanovB.CubeFace.Lift.qDegree`: the degree of a lift.
* `KhovanovB.CubeFace.IsFace.card_off`: the number of crossings outside the face that a state of
  the face smooths by `1` is the same for all states of the face.
* `KhovanovB.CubeFace.qDegree_unitLift`, `KhovanovB.CubeFace.qDegree_counitLift`: at a bigon
  (`ReidemeisterII.IsBigon`), adding the small circle with the label `false`, or splitting it off
  with the label `true`, does not change the degree.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes

section Sums

variable {X A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M]

/-- A sum over a finite type, computed along an injective family that misses exactly one
point: it is the sum over the family plus the term of the missing point. -/
theorem sum_eq_sum_add_of_injective {g : A → B} (hg : Injective g) {b₀ : B}
    (hb₀ : ∀ a, g a ≠ b₀) (hcov : ∀ b, b ≠ b₀ → ∃ a, g a = b) (F : A → M) (G : B → M)
    (hFG : ∀ a, G (g a) = F a) : ∑ b, G b = ∑ a, F a + G b₀ := by
  classical
  have himg : Finset.univ.image g = Finset.univ.erase b₀ := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨a, rfl⟩
      exact hb₀ a
    · exact hcov b
  rw [← Finset.add_sum_erase Finset.univ G (Finset.mem_univ b₀), ← himg,
    Finset.sum_image (fun a _ a' _ h => hg h), add_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => hFG a

/-- **Sums over the same circles.**  If two surjections `φ₁`, `φ₂` identify the same pairs of
points, and two functions on their targets agree through them, then the two functions have the
same sum. -/
theorem sum_label_of_same {φ₁ : X → A} {φ₂ : X → B} (h₁ : Surjective φ₁) (h₂ : Surjective φ₂)
    (hsame : ∀ x y, φ₂ x = φ₂ y ↔ φ₁ x = φ₁ y) (F : A → M) (G : B → M)
    (hFG : ∀ x, G (φ₂ x) = F (φ₁ x)) : ∑ C, G C = ∑ C, F C := by
  have hg : ∀ a, φ₁ (surjInv h₁ a) = a := surjInv_eq h₁
  symm
  refine Fintype.sum_bijective (fun a => φ₂ (surjInv h₁ a)) ⟨?_, ?_⟩ F G fun a => ?_
  · intro a a' h
    have := (hsame _ _).1 h
    rwa [hg, hg] at this
  · intro b
    obtain ⟨x, rfl⟩ := h₂ b
    exact ⟨φ₁ x, (hsame _ _).2 (hg _)⟩
  · rw [hFG, hg]

/-- **Sums over the circles of a smoothing with one more circle.**  The surjection `φ₂` has the
fibres of the surjection `φ₁`, seen on the points outside the set `W`, and one more fibre, made
of the points of `W`.  If two functions on the targets agree through the points outside `W`, then
the sum of the second is the sum of the first plus its value on the fibre `W`. -/
theorem sum_label_of_spectator {φ₁ : X → A} {φ₂ : X → B} (h₁ : Surjective φ₁)
    (h₂ : Surjective φ₂) {W : Set X} {w₀ : X} (hw₀ : w₀ ∈ W)
    (hsmall : ∀ w ∈ W, ∀ y, φ₂ w = φ₂ y ↔ y ∈ W)
    (hsame : ∀ x, x ∉ W → ∀ y, y ∉ W → (φ₂ x = φ₂ y ↔ φ₁ x = φ₁ y))
    (hcov : ∀ x, ∃ y, y ∉ W ∧ φ₁ y = φ₁ x) (F : A → M) (G : B → M)
    (hFG : ∀ x, x ∉ W → G (φ₂ x) = F (φ₁ x)) : ∑ C, G C = ∑ C, F C + G (φ₂ w₀) := by
  have hex : ∀ a : A, ∃ y, y ∉ W ∧ φ₁ y = a := fun a => by
    obtain ⟨x, rfl⟩ := h₁ a
    exact hcov x
  choose g hgW hga using hex
  refine sum_eq_sum_add_of_injective (g := fun a => φ₂ (g a)) ?_ ?_ ?_ F G fun a => ?_
  · intro a a' h
    have := (hsame _ (hgW a) _ (hgW a')).1 h
    rwa [hga, hga] at this
  · intro a h
    exact hgW a ((hsmall w₀ hw₀ (g a)).1 h.symm)
  · intro b hb
    obtain ⟨x, rfl⟩ := h₂ b
    have hx : x ∉ W := fun hx => hb ((hsmall w₀ hw₀ x).2 hx).symm
    exact ⟨φ₁ x, (hsame _ (hgW _) _ hx).2 (hga _)⟩
  · rw [hFG _ (hgW a), hga]

end Sums

section Face

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {ext : (ι → Bool) → ι' → Bool} {φ : X → X'} {O : Set X'}

/-- **Sums over the circles of a lift.**  For a generator `x'` of the large cube lying over the
generator `x` of the small cube, with the spectator circle labelled `ℓ`, the sum of the weights
of the labels of `x'` is the sum of the weights of the labels of `x`, plus the weight of `ℓ` if
there is a spectator circle. -/
theorem Lift.sum_label_spectator [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)] {M : Type*}
    [AddCommMonoid M] (hF : IsFace circ p q circ' p' q' j ext φ O) (w : Bool → M) {ℓ : Bool}
    {x : Gen Circ} {x' : Gen Circ'} (hx : Lift circ circ' ext φ O ℓ x x')
    [Decidable O.Nonempty] :
    ∑ C : Circ' x'.1, w (x'.2 C) = ∑ C : Circ x.1, w (x.2 C) + if O.Nonempty then w ℓ else 0 := by
  obtain ⟨s, l⟩ := x
  obtain ⟨s', L⟩ := x'
  obtain ⟨h1, h2, h3⟩ := hx
  dsimp only at h1 h2 h3
  subst h1
  show ∑ C : Circ' (ext s), w (L C) = ∑ C : Circ s, w (l C) + if O.Nonempty then w ℓ else 0
  have hg : ∀ C, circ s (surjInv (hF.surj s) C) = C := surjInv_eq (hF.surj s)
  have hinj : Injective fun C : Circ s => circ' (ext s) (φ (surjInv (hF.surj s) C)) := by
    intro C C' h
    have := (hF.iff s _ _).1 h
    rwa [hg, hg] at this
  have hval : ∀ C : Circ s, w (L (circ' (ext s) (φ (surjInv (hF.surj s) C)))) = w (l C) := by
    intro C
    rw [h2, hg]
  have hcov : ∀ x' : X', x' ∉ O →
      ∃ C : Circ s, circ' (ext s) (φ (surjInv (hF.surj s) C)) = circ' (ext s) x' := by
    intro x' hx'
    obtain ⟨z, hz⟩ := hF.cover s x' hx'
    exact ⟨circ s z, ((hF.iff s _ _).2 (hg _)).trans hz.symm⟩
  by_cases hO : O.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hO
    rw [if_pos ⟨w₀, hw₀⟩, ← h3 w₀ hw₀]
    refine sum_eq_sum_add_of_injective hinj (fun C h => hF.circ_ne s hw₀ _ h.symm) ?_
      (fun C => w (l C)) (fun C => w (L C)) hval
    intro b hb
    obtain ⟨x', rfl⟩ := hF.surj' s b
    exact hcov x' fun hx' => hb ((hF.spect s w₀ hw₀ x').2 hx').symm
  · rw [if_neg hO, add_zero]
    symm
    refine Fintype.sum_bijective _ ⟨hinj, fun b => ?_⟩ (fun C => w (l C)) (fun C => w (L C))
      fun C => (hval C).symm
    obtain ⟨x', rfl⟩ := hF.surj' s b
    exact hcov x' fun hx' => hO ⟨x', hx'⟩

end Face

section Degree

variable {n n' : ℕ} {X X' : Type*} {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {j : Fin n → Fin n'} {ext : (Fin n → Bool) → Fin n' → Bool} {φ : X → X'} {O : Set X'}

/-- The number of crossings outside a face that a state of the face smooths by `1` is the same
for all states of the face. -/
theorem IsFace.card_off (hF : IsFace circ p q circ' p' q' j ext φ O) (s t : Fin n → Bool) :
    (Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext s c' = true).card =
      (Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext t c' = true).card := by
  congr 1
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, by rw [hF.ext_off t s c' h]; exact h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, by rw [hF.ext_off s t c' h]; exact h'⟩

/-- **The height of a lift.**  A generator of the large cube lying over a generator `x` of the
small cube smooths by `1` the crossings of the face that `x` smooths by `1`, and the crossings
outside the face that the face smooths by `1`. -/
theorem Lift.height (hF : IsFace circ p q circ' p' q' j ext φ O) {ℓ : Bool} {x : Gen Circ}
    {x' : Gen Circ'} (hx : Lift circ circ' ext φ O ℓ x x') :
    CubeDegree.height x' = CubeDegree.height x +
      ((Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext x.1 c' = true).card : ℤ) := by
  obtain ⟨s, l⟩ := x
  obtain ⟨s', L⟩ := x'
  have h1 : s' = ext s := hx.1
  subst h1
  unfold CubeDegree.height
  have hsplit : (Finset.univ.filter fun c' => ext s c' = true) =
      (Finset.univ.filter fun c => s c = true).image j ∪
        Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext s c' = true := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      by_cases hc' : ∃ c, j c = c'
      · obtain ⟨c, rfl⟩ := hc'
        exact Or.inl ⟨c, by rwa [hF.ext_apply] at h, rfl⟩
      · exact Or.inr ⟨fun c hc => hc' ⟨c, hc⟩, h⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨-, h⟩)
      · rwa [hF.ext_apply]
      · exact h
  have hdisj : Disjoint ((Finset.univ.filter fun c => s c = true).image j)
      (Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext s c' = true) := by
    rw [Finset.disjoint_left]
    intro c' h1 h2
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h1
    exact (Finset.mem_filter.1 h2).2.1 c rfl
  show ((Finset.univ.filter fun c' => ext s c' = true).card : ℤ) = _
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hF.inj]
  push_cast
  rfl

variable [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]

/-- **The sum of the weights of a lift.**  The sum of the weights of the labels of a generator
of the large cube lying over a generator `x` of the small cube is the sum for `x`, plus the
weight of the label of the spectator circle if there is one. -/
theorem Lift.labelSum (hF : IsFace circ p q circ' p' q' j ext φ O) (w : Bool → ℤ) {ℓ : Bool}
    {x : Gen Circ} {x' : Gen Circ'} (hx : Lift circ circ' ext φ O ℓ x x')
    [Decidable O.Nonempty] :
    CubeDegree.labelSum w x' = CubeDegree.labelSum w x + if O.Nonempty then w ℓ else 0 :=
  hx.sum_label_spectator hF w

/-- **The degree of a lift.**  The degree of a generator of the large cube lying over a
generator `x` of the small cube is the degree of `x`, plus `1` or `-1` for a spectator circle
labelled `false` or `true`, plus the number of crossings outside the face that the face smooths
by `1`. -/
theorem Lift.qDegree (hF : IsFace circ p q circ' p' q' j ext φ O) {ℓ : Bool} {x : Gen Circ}
    {x' : Gen Circ'} (hx : Lift circ circ' ext φ O ℓ x x') [Decidable O.Nonempty] :
    CubeDegree.qDegree x' = CubeDegree.qDegree x +
      (if O.Nonempty then (if ℓ then -1 else 1) else 0) +
      ((Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext x.1 c' = true).card : ℤ) := by
  unfold CubeDegree.qDegree
  rw [hx.labelSum hF, hx.height hF]
  ring

end Degree

section Bigon

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*} [∀ s, Fintype (Circ s)]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {a b : ι} {W : Set X} {A B : X}

/-- **Sums over the circles of a unit lift.**  At a bigon, the generator `S` obtained from `T` by
adding the small circle with the label `false` has the sum of weights of `T` plus the weight of
`false`. -/
theorem sum_label_unitLift {M : Type*} [AddCommMonoid M] (hB : IsBigon circ p q a b W A B)
    (w : Bool → M) {T S : Gen Circ} (h : UnitLift circ a b W T S) :
    ∑ C : Circ S.1, w (S.2 C) = ∑ C : Circ T.1, w (T.2 C) + w false := by
  obtain ⟨s, L⟩ := S
  obtain ⟨t, l⟩ := T
  obtain ⟨ha, hb, ht, hW, hN⟩ := h
  dsimp only at ha hb ht hW hN
  subst ht
  obtain ⟨w₀, hw₀⟩ := hB.nonempty
  rw [← hW w₀ hw₀]
  refine sum_label_of_spectator (hB.surj _) (hB.surj s) hw₀ (hB.small s ha hb)
    (fun x hx y hy => (hB.same_b s ha hb x hx y hy).symm) (fun x => ?_) (fun C => w (l C))
    (fun C => w (L C)) (fun x hx => by rw [hN x hx])
  by_cases hx : x ∈ W
  · exact ⟨B, hB.B_notMem, (hB.absorb_b s ha hb x hx).symm⟩
  · exact ⟨x, hx, rfl⟩

/-- **Sums over the circles of a counit lift.**  At a bigon, the generator `S` obtained from `T`
by splitting off the small circle with the label `true` has the sum of weights of `T` plus the
weight of `true`. -/
theorem sum_label_counitLift {M : Type*} [AddCommMonoid M] (hB : IsBigon circ p q a b W A B)
    (w : Bool → M) {T S : Gen Circ} (h : CounitLift circ a b W T S) :
    ∑ C : Circ S.1, w (S.2 C) = ∑ C : Circ T.1, w (T.2 C) + w true := by
  obtain ⟨s, L⟩ := S
  obtain ⟨t, l⟩ := T
  obtain ⟨ha, hb, ht, hW, hN⟩ := h
  dsimp only at ha hb ht hW hN
  subst ht
  obtain ⟨w₀, hw₀⟩ := hB.nonempty
  rw [← hW w₀ hw₀]
  refine sum_label_of_spectator (hB.surj _) (hB.surj s) hw₀ (hB.small s ha hb)
    (fun x hx y hy => (hB.same_a s ha hb x hx y hy).symm) (fun x => ?_) (fun C => w (l C))
    (fun C => w (L C)) (fun x hx => by rw [hN x hx])
  by_cases hx : x ∈ W
  · exact ⟨A, hB.A_notMem, (hB.absorb_a s ha hb x hx).symm⟩
  · exact ⟨x, hx, rfl⟩

end Bigon

section BigonDegree

variable {n : ℕ} {X : Type*} {Circ : (Fin n → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {a b : Fin n} {W : Set X} {A B : X}

/-- A unit lift `S` of `T` smooths one crossing less by `1` than `T`. -/
theorem height_unitLift {T S : Gen Circ} (h : UnitLift circ a b W T S) :
    CubeDegree.height T = CubeDegree.height S + 1 :=
  CubeDegree.height_of_update h.2.1 h.2.2.1

/-- A counit lift `S` of `T` smooths one crossing more by `1` than `T`. -/
theorem height_counitLift {T S : Gen Circ} (h : CounitLift circ a b W T S) :
    CubeDegree.height S = CubeDegree.height T + 1 := by
  obtain ⟨ha, -, ht, -, -⟩ := h
  refine CubeDegree.height_of_update (c := a) ?_ ?_
  · rw [ht, update_self]
  · rw [ht, update_idem, update_eq_self_iff.2 ha.symm]

variable [∀ s, Fintype (Circ s)]

/-- **The degree of a unit lift.**  At a bigon, adding the small circle with the label `false`
does not change the degree: one more circle labelled `false`, one crossing less smoothed by
`1`. -/
theorem qDegree_unitLift (hB : IsBigon circ p q a b W A B) {T S : Gen Circ}
    (h : UnitLift circ a b W T S) : CubeDegree.qDegree S = CubeDegree.qDegree T := by
  have h1 := sum_label_unitLift hB (fun b : Bool => if b then (-1 : ℤ) else 1) h
  have h2 := height_unitLift h
  simp only [Bool.false_eq_true, if_false] at h1
  unfold CubeDegree.qDegree CubeDegree.labelSum
  beta_reduce
  rw [h1, h2]
  ring

/-- **The degree of a counit lift.**  At a bigon, splitting off the small circle with the label
`true` does not change the degree: one more circle labelled `true`, one crossing more smoothed
by `1`. -/
theorem qDegree_counitLift (hB : IsBigon circ p q a b W A B) {T S : Gen Circ}
    (h : CounitLift circ a b W T S) : CubeDegree.qDegree S = CubeDegree.qDegree T := by
  have h1 := sum_label_counitLift hB (fun b : Bool => if b then (-1 : ℤ) else 1) h
  have h2 := height_counitLift h
  simp only [if_true] at h1
  unfold CubeDegree.qDegree CubeDegree.labelSum
  beta_reduce
  rw [h1, h2]
  ring

end BigonDegree

end CubeFace

end KhovanovB
