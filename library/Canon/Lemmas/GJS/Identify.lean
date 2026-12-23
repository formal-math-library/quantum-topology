/-
The tower of the levels of boxes and the identification of its relative commutants.
-/
import Canon.Lemmas.GJS.Factor
import Canon.Lemmas.GJS.Tower
import Canon.Lemmas.Subfactor.TowerOfTracialData
import Canon.PlanarAlgebra.Trace
import Canon.Subfactor.RelativeCommutant

/-!
# The tower of the levels of boxes

For a loop parameter `δ > 1`, the von Neumann algebras of the levels of boxes of a spherical
C*-planar algebra form the Jones tower of a subfactor of index `δ ^ 2`, and the relative
commutant of level `0` in level `i` is identified with the `i`-th level of the planar algebra:
the image of a combination of tangles on `i` strings corresponds to its value in the planar
algebra.  The identification is compatible with the inclusions and the traces and carries the
Jones projections to the tangles `E i` divided by `δ`.

## Main definitions

* `PlanarAlgebraB.GJS.IsRep.tow`: the levels of the tower.
* `PlanarAlgebraB.GJS.IsRep.IsIdent`: a family of algebra isomorphisms of the relative
  commutants onto the levels of the planar algebra that sends the image of a combination of
  tangles to its value.
* `PlanarAlgebraB.GJS.capLeftL`, `PlanarAlgebraB.GJS.closeRightL`: the two closures on
  combinations of lists of slices.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace ENNReal

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

/-- A combination of tangles with the first string closed around the left behind a new first
string. -/
noncomputable def capLeftL (a : V L) : V L :=
  WordCalc.wd [Slice.cap 1] * shiftL 2 a * WordCalc.wd [Slice.cup 1]

/-- A combination of tangles on `k + 1` strings with the last string closed around the
right. -/
noncomputable def closeRightL (k : ℕ) (a : V L) : V L :=
  WordCalc.wd [Slice.cap k] * a * WordCalc.wd [Slice.cup k]

omit [∀ k, InvolutiveStar (L k)] in
/-- A cap with one string on its left leads from `k + 1` points to `k + 3` points. -/
theorem valid_cap_one (k : ℕ) : Valid (L := L) false (k + 1) [Slice.cap 1] (k + 3) := by
  refine ⟨Nat.le_add_left 1 k, ?_⟩
  show k + 1 - 0 + 2 = k + 3
  omega

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup with one string on its left leads from `k + 3` points to `k + 1` points. -/
theorem valid_cup_one (k : ℕ) : Valid (L := L) false (k + 3) [Slice.cup 1] (k + 1) := by
  refine ⟨by show 1 + 2 ≤ k + 3; omega, ?_⟩
  show k + 3 - 2 + 0 = k + 1
  omega

omit [∀ k, InvolutiveStar (L k)] in
/-- A cap on the right of `k` strings leads from `k` points to `k + 2` points. -/
theorem valid_cap_last (k : ℕ) : Valid (L := L) false k [Slice.cap k] (k + 2) := by
  refine ⟨Nat.le_refl k, ?_⟩
  show k - 0 + 2 = k + 2
  omega

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the right of `k` strings leads from `k + 2` points to `k` points. -/
theorem valid_cup_last (k : ℕ) : Valid (L := L) false (k + 2) [Slice.cup k] k := by
  refine ⟨Nat.le_refl (k + 2), ?_⟩
  show k + 2 - 2 + 0 = k
  omega

omit [∀ k, InvolutiveStar (L k)] in
/-- The closure of the first string around the left is additive. -/
theorem capLeftL_add (a b : V L) : capLeftL (a + b) = capLeftL a + capLeftL b := by
  rw [capLeftL, capLeftL, capLeftL, map_add, mul_add, add_mul]

omit [∀ k, InvolutiveStar (L k)] in
/-- The closure of the first string around the left commutes with differences. -/
theorem capLeftL_sub (a b : V L) : capLeftL (a - b) = capLeftL a - capLeftL b := by
  rw [capLeftL, capLeftL, capLeftL, map_sub, mul_sub, sub_mul]

omit [∀ k, InvolutiveStar (L k)] in
/-- The closure of the first string around the left is homogeneous. -/
theorem capLeftL_smul (c : ℂ) (a : V L) : capLeftL (c • a) = c • capLeftL a := by
  rw [capLeftL, capLeftL, map_smul, mul_smul_comm, smul_mul_assoc]

omit [∀ k, InvolutiveStar (L k)] in
/-- The closure of the first string around the left, on a single list of slices. -/
theorem capLeftL_wd (w : List (Slice L)) :
    capLeftL (WordCalc.wd w : V L) =
      WordCalc.wd (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) := by
  rw [capLeftL, shiftL_wd, ← WordCalc.wd_append, ← WordCalc.wd_append]
  rfl

omit [∀ k, InvolutiveStar (L k)] in
/-- The closure of the last string around the right is additive. -/
theorem closeRightL_add (k : ℕ) (a b : V L) :
    closeRightL k (a + b) = closeRightL k a + closeRightL k b := by
  rw [closeRightL, closeRightL, closeRightL, mul_add, add_mul]

omit [∀ k, InvolutiveStar (L k)] in
/-- The closure of the last string around the right commutes with differences. -/
theorem closeRightL_sub (k : ℕ) (a b : V L) :
    closeRightL k (a - b) = closeRightL k a - closeRightL k b := by
  rw [closeRightL, closeRightL, closeRightL, mul_sub, sub_mul]

omit [∀ k, InvolutiveStar (L k)] in
/-- The closure of the last string around the right is homogeneous. -/
theorem closeRightL_smul (k : ℕ) (c : ℂ) (a : V L) :
    closeRightL k (c • a) = c • closeRightL k a := by
  rw [closeRightL, closeRightL, mul_smul_comm, smul_mul_assoc]

omit [∀ k, InvolutiveStar (L k)] in
/-- The closure of the last string around the right, on a single list of slices. -/
theorem closeRightL_wd (k : ℕ) (w : List (Slice L)) :
    closeRightL k (WordCalc.wd w : V L) = WordCalc.wd (Slice.cap k :: (w ++ [Slice.cup k])) := by
  rw [closeRightL, ← WordCalc.wd_append, ← WordCalc.wd_append]
  rfl

omit [∀ k, InvolutiveStar (L k)] in
/-- Closing the first string behind a new first string keeps the number of strings. -/
theorem capLeftL_mem_hom {k : ℕ} {a : V L} (ha : a ∈ Hom (k + 1) (k + 1)) :
    capLeftL a ∈ Hom (k + 1) (k + 1) := by
  have h2 : shiftL 2 a ∈ Hom (k + 3) (k + 3) := by
    have := shiftL_mem_hom (d := 2) even_two ha
    rwa [show 2 + (k + 1) = k + 3 by omega] at this
  exact mul_mem_hom (mul_mem_hom (wd_mem_hom (valid_cap_one k)) h2) (wd_mem_hom (valid_cup_one k))

omit [∀ k, InvolutiveStar (L k)] in
/-- Closing the last string lowers the number of strings by one. -/
theorem closeRightL_mem_hom {k : ℕ} {a : V L} (ha : a ∈ Hom (k + 1) (k + 1)) :
    closeRightL k a ∈ Hom k k :=
  mul_mem_hom (mul_mem_hom (wd_mem_hom (valid_cap_last k)) (hom_le_succ (k + 1) (k + 1) ha))
    (wd_mem_hom (valid_cup_last k))

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The image of a combination of tangles is the image of a combination of lists of slices,
and so is the image of the combination with the first string closed around the left. -/
theorem exists_evL_eq_toFun_capLeft (Φ : Presentation ℂ L P incl) {k : ℕ}
    (y : MonoidAlgebra ℂ (TangleB L false (k + 1) (k + 1))) :
    ∃ b ∈ Hom (L := L) (k + 1) (k + 1), evL Φ (k + 1) b = Φ.toFun (k + 1) y ∧
      evL Φ (k + 1) (capLeftL b) =
        Φ.toFun (k + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    refine ⟨0, zero_mem _, by rw [map_zero, map_zero], ?_⟩
    rw [MonoidAlgebra.mapDomain_zero, map_zero, ← sub_self (0 : V L), capLeftL_sub, sub_self,
      map_zero]
  | add f g hf hg =>
    obtain ⟨b, hb, e1, e2⟩ := hf
    obtain ⟨b', hb', e1', e2'⟩ := hg
    exact ⟨b + b', add_mem hb hb', by rw [map_add, map_add, e1, e1'], by
      rw [capLeftL_add, map_add, e2, e2', MonoidAlgebra.mapDomain_add, map_add]⟩
  | single T c =>
    obtain ⟨⟨w, hw⟩, hT⟩ := Quot.exists_rep T
    obtain rfl : T = TangleB.ofWord w hw := hT.symm
    have hs : ∀ T' : TangleB L false (k + 1) (k + 1),
        Φ.toFun (k + 1) (MonoidAlgebra.single T' c) =
          c • Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ T') := fun T' => by
      rw [← map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    refine ⟨c • WordCalc.wd w, Submodule.smul_mem _ c (wd_mem_hom hw), ?_, ?_⟩
    · rw [map_smul, evL_wd, ev_of_valid Φ hw, hs]
    · have hv : Valid false (k + 1) (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1]))
          (k + 1) :=
        ⟨Nat.le_add_left 1 k, (valid_shift_two hw).append ⟨Nat.le_add_left 3 k, rfl⟩⟩
      rw [capLeftL_smul, map_smul, capLeftL_wd, evL_wd, MonoidAlgebra.mapDomain_single, hs,
        ev_of_valid Φ hv]
      rfl

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The image of a combination of tangles is the image of a combination of lists of slices,
and so is the image of the combination with the last string closed around the right. -/
theorem exists_evL_eq_toFun_closeRight (Φ : Presentation ℂ L P incl) {k : ℕ}
    (y : MonoidAlgebra ℂ (TangleB L false (k + 1) (k + 1))) :
    ∃ b ∈ Hom (L := L) (k + 1) (k + 1), evL Φ (k + 1) b = Φ.toFun (k + 1) y ∧
      evL Φ k (closeRightL k b) =
        Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    refine ⟨0, zero_mem _, by rw [map_zero, map_zero], ?_⟩
    rw [MonoidAlgebra.mapDomain_zero, map_zero, ← sub_self (0 : V L), closeRightL_sub, sub_self,
      map_zero]
  | add f g hf hg =>
    obtain ⟨b, hb, e1, e2⟩ := hf
    obtain ⟨b', hb', e1', e2'⟩ := hg
    exact ⟨b + b', add_mem hb hb', by rw [map_add, map_add, e1, e1'], by
      rw [closeRightL_add, map_add, e2, e2', MonoidAlgebra.mapDomain_add, map_add]⟩
  | single T c =>
    obtain ⟨⟨w, hw⟩, hT⟩ := Quot.exists_rep T
    obtain rfl : T = TangleB.ofWord w hw := hT.symm
    have hs : ∀ (j : ℕ) (T' : TangleB L false j j),
        Φ.toFun j (MonoidAlgebra.single T' c) = c • Φ.toFun j (MonoidAlgebra.of ℂ _ T') :=
      fun j T' => by
        rw [← map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    refine ⟨c • WordCalc.wd w, Submodule.smul_mem _ c (wd_mem_hom hw), ?_, ?_⟩
    · rw [map_smul, evL_wd, ev_of_valid Φ hw, hs]
    · have hv : Valid false k (Slice.cap k :: (w ++ [Slice.cup k])) k :=
        ⟨Nat.le_refl k, (hw.add_right 1).append ⟨Nat.le_refl (k + 2), rfl⟩⟩
      rw [closeRightL_smul, map_smul, closeRightL_wd, evL_wd, MonoidAlgebra.mapDomain_single, hs,
        ev_of_valid Φ hv]
      rfl

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The value of a combination of tangles with the first string closed around the left, in
terms of any combination of lists of slices with the same value. -/
theorem toFun_mapDomain_capLeft (Φ : Presentation ℂ L P incl) {k : ℕ}
    (y : MonoidAlgebra ℂ (TangleB L false (k + 1) (k + 1))) {a : V L}
    (ha : a ∈ Hom (k + 1) (k + 1)) (hy : Φ.toFun (k + 1) y = evL Φ (k + 1) a) :
    Φ.toFun (k + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y) = evL Φ (k + 1) (capLeftL a) := by
  obtain ⟨b, hb, e1, e2⟩ := exists_evL_eq_toFun_capLeft Φ y
  have hz : evL Φ (k + 1) (a - b) = 0 := by rw [map_sub, ← hy, e1, sub_self]
  have h0 : evL Φ (k + 1) (capLeftL (a - b)) = 0 :=
    evL_context Φ (valid_cap_one k) (by omega) rfl (valid_cup_one k) (sub_mem ha hb) hz
  rw [capLeftL_sub, map_sub, sub_eq_zero] at h0
  rw [h0, e2]

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The value of a combination of tangles with the last string closed around the right, in
terms of any combination of lists of slices with the same value. -/
theorem toFun_mapDomain_closeRight (Φ : Presentation ℂ L P incl) {k : ℕ}
    (y : MonoidAlgebra ℂ (TangleB L false (k + 1) (k + 1))) {a : V L}
    (ha : a ∈ Hom (k + 1) (k + 1)) (hy : Φ.toFun (k + 1) y = evL Φ (k + 1) a) :
    Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight y) = evL Φ k (closeRightL k a) := by
  obtain ⟨b, hb, e1, e2⟩ := exists_evL_eq_toFun_closeRight Φ y
  have hz : evL Φ (k + 1) (a - b) = 0 := by rw [map_sub, ← hy, e1, sub_self]
  have h0 : evL Φ k (WordCalc.wd [Slice.cap k] * shiftL 0 (a - b) * WordCalc.wd [Slice.cup k]) =
      0 :=
    evL_context Φ (valid_cap_last k) (by omega) rfl (valid_cup_last k) (sub_mem ha hb) hz
  rw [shiftL_zero] at h0
  have h1 : evL Φ k (closeRightL k (a - b)) = 0 := h0
  rw [closeRightL_sub, map_sub, sub_eq_zero] at h1
  rw [h1, e2]

/-- A star-subalgebra `S` whose elements are the values `ρ a` of the elements `a` of a space `H`
of combinations, on which `ρ` is additive, homogeneous, multiplicative and unital, is isomorphic
to an algebra `B` onto which a linear map `e`, multiplicative and unital on `H`, maps `H`, as soon
as `ρ a = ρ b` exactly when `e a = e b`: the isomorphism sends `ρ a` to `e a`. -/
theorem exists_algEquiv_of_values {A B W : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [Ring B] [Algebra ℂ B] [Ring W] [Algebra ℂ W] (S : StarSubalgebra ℂ A)
    (H : Submodule ℂ W) (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (h1 : (1 : W) ∈ H) (ρ : W → A)
    (e : W →ₗ[ℂ] B) (ρ_add : ∀ a ∈ H, ∀ b ∈ H, ρ (a + b) = ρ a + ρ b)
    (ρ_smul : ∀ (c : ℂ), ∀ a ∈ H, ρ (c • a) = c • ρ a)
    (ρ_mul : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (ρ_one : ρ 1 = 1)
    (e_mul : ∀ a ∈ H, ∀ b ∈ H, e (a * b) = e a * e b) (e_one : e 1 = 1)
    (hS : ∀ x : S, ∃ a ∈ H, (x : A) = ρ a) (hρ : ∀ a ∈ H, ρ a ∈ S)
    (hinj : ∀ a ∈ H, ∀ b ∈ H, (ρ a = ρ b ↔ e a = e b)) (hsurj : ∀ y : B, ∃ a ∈ H, e a = y) :
    ∃ Ω : S ≃ₐ[ℂ] B, ∀ a ∈ H, ∀ x : S, (x : A) = ρ a → Ω x = e a := by
  choose f hf hfx using hS
  have hval : ∀ a ∈ H, ∀ x : S, (x : A) = ρ a → e (f x) = e a := fun a ha x hx =>
    (hinj _ (hf x) a ha).1 ((hfx x).symm.trans hx)
  let F₀ : S →ₗ[ℂ] B :=
    { toFun := fun x => e (f x)
      map_add' := fun x y => by
        rw [← map_add]
        refine hval _ (add_mem (hf x) (hf y)) _ ?_
        rw [ρ_add _ (hf x) _ (hf y), ← hfx x, ← hfx y, AddMemClass.coe_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        refine hval _ (Submodule.smul_mem _ c (hf x)) _ ?_
        rw [ρ_smul c _ (hf x), ← hfx x]
        rfl }
  have hF₀ : ∀ x, F₀ x = e (f x) := fun _ => rfl
  have hone : F₀ 1 = 1 := by
    rw [hF₀, hval 1 h1 1 (by rw [ρ_one, OneMemClass.coe_one]), e_one]
  have hmul' : ∀ x y, F₀ (x * y) = F₀ x * F₀ y := fun x y => by
    rw [hF₀, hF₀, hF₀, ← e_mul _ (hf x) _ (hf y)]
    refine hval _ (hmul _ (hf x) _ (hf y)) _ ?_
    rw [ρ_mul _ (hf x) _ (hf y), ← hfx x, ← hfx y, MulMemClass.coe_mul]
  refine ⟨AlgEquiv.ofBijective (AlgHom.ofLinearMap F₀ hone hmul')
    ⟨fun x y hxy => ?_, fun y => ?_⟩, fun a ha x hx => hval a ha x hx⟩
  · have e' : e (f x) = e (f y) := hxy
    refine Subtype.ext ?_
    rw [hfx x, hfx y, (hinj _ (hf x) _ (hf y)).2 e']
  · obtain ⟨a, ha, rfl⟩ := hsurj y
    exact ⟨⟨_, hρ a ha⟩, hval a ha _ rfl⟩

namespace IsRep

/-- The levels of the tower: the von Neumann algebras of the boxes of level `i`, as
star-subalgebras of the bounded operators. -/
noncomputable abbrev tow (R : IsRep Φ vec π) (h : Std Φ δ) (i : ℕ) :
    StarSubalgebra ℂ ((R.data h).Space →L[ℂ] (R.data h).Space) :=
  (R.data h).level (R.lev h) i

/-- A family of algebra isomorphisms of the relative commutants of level `0` in the levels of
the tower onto the levels of the planar algebra identifies them when it sends the image of a
combination of tangles on `i` strings to the value of the combination. -/
def IsIdent (R : IsRep Φ vec π) (h : Std Φ δ)
    (Ω : ∀ i, Subfactor.relativeCommutant (R.tow h 0) (R.tow h i) ≃ₐ[ℂ] P i) : Prop :=
  ∀ (i : ℕ) (a : V L), a ∈ Hom i i →
    ∀ x : Subfactor.relativeCommutant (R.tow h 0) (R.tow h i),
      (x : (R.data h).Space →L[ℂ] (R.data h).Space) = (R.data h).rep (R.elt h a) →
        Ω i x = evL Φ i a

/-- **The Jones tower of the levels of boxes.** -/
theorem isJonesTower (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) :
    Subfactor.IsJonesTower ((R.data h).subAlg (R.lev h 0)) ((R.data h).subAlg (R.lev h 1))
      (R.tow h) ((R.data h).jonesProj (R.jones h)) (R.data h).vecTr :=
  TracialData.isJonesTower_subAlg (t := δ⁻¹ ^ 2) (pow_pos (inv_pos.2 h.pos) 2) (R.lev_mono h)
    (R.jones_mem h) (R.isStarProjection_jones h) (R.jones_comm h) (R.jones_exp h)
    (R.jones_markov h) (R.jones_pull h) (R.isFactor_lev h hδ)
    (R.not_finiteDimensional_lev_zero h)

/-- The index of the subfactor of the first two levels is the square of the loop parameter. -/
theorem jonesIndex_eq (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) :
    VonNeumannAlgebra.jonesIndex ((R.data h).subAlg (R.lev h 0))
      ((R.data h).subAlg (R.lev h 1)) = ENNReal.ofReal (δ ^ 2) := by
  rw [TracialData.jonesIndex_subAlg_eq_inv (t := δ⁻¹ ^ 2) (pow_pos (inv_pos.2 h.pos) 2)
    (R.lev_mono h) (R.jones_mem h) (R.isStarProjection_jones h) (R.jones_comm h) (R.jones_exp h)
    (R.jones_markov h) (R.jones_pull h) (R.isFactor_lev h hδ), inv_pow, inv_inv]

/-- Every element of the relative commutant of level `0` in level `i` is the image of a
combination of tangles on `i` strings. -/
theorem exists_eq_rep (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) {i : ℕ}
    (x : Subfactor.relativeCommutant (R.tow h 0) (R.tow h i)) :
    ∃ a ∈ Hom (L := L) i i,
      (x : (R.data h).Space →L[ℂ] (R.data h).Space) = (R.data h).rep (R.elt h a) :=
  (R.mem_relativeCommutant_iff h hδ i x).1 x.2

/-- The image of a combination of tangles on `i` strings lies in the relative commutant of
level `0` in level `i`. -/
theorem rep_elt_mem (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) {i : ℕ} {a : V L}
    (ha : a ∈ Hom i i) :
    (R.data h).rep (R.elt h a) ∈ Subfactor.relativeCommutant (R.tow h 0) (R.tow h i) :=
  (R.mem_relativeCommutant_iff h hδ i _).2 ⟨a, ha, rfl⟩

/-- The element of a difference of combinations of tangles on `k` strings is the difference
of the elements. -/
theorem elt_sub (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {a b : V L} (ha : a ∈ Hom k k)
    (hb : b ∈ Hom k k) : R.elt h (a - b) = R.elt h a - R.elt h b := by
  have ha' : a ∈ boxes k := hom_le_boxes (le_refl k) ha
  have hb' : b ∈ boxes k := hom_le_boxes (le_refl k) hb
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b, R.elt_add h ha' (Submodule.smul_mem _ _ hb'),
    R.elt_smul h _ hb', neg_one_smul, ← sub_eq_add_neg]

/-- Two combinations of tangles on `k` strings have the same element exactly when they have
the same image in the planar algebra. -/
theorem elt_eq_iff (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {a b : V L} (ha : a ∈ Hom k k)
    (hb : b ∈ Hom k k) : R.elt h a = R.elt h b ↔ evL Φ k a = evL Φ k b := by
  rw [← sub_eq_zero, ← R.elt_sub h ha hb, R.elt_eq_zero_iff h (sub_mem ha hb), map_sub,
    sub_eq_zero]

/-- Two combinations of tangles on `k` strings with the same operator in the representation of
the tracial data have the same image in the planar algebra. -/
theorem evL_eq_of_rep_elt_eq (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {a b : V L}
    (ha : a ∈ Hom k k) (hb : b ∈ Hom k k)
    (hab : (R.data h).rep (R.elt h a) = (R.data h).rep (R.elt h b)) :
    evL Φ k a = evL Φ k b :=
  (R.elt_eq_iff h ha hb).1 (R.rep_injective h hab)

/-- **The identification of the relative commutants exists.** -/
theorem exists_isIdent (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) :
    ∃ Ω : ∀ i, Subfactor.relativeCommutant (R.tow h 0) (R.tow h i) ≃ₐ[ℂ] P i,
      R.IsIdent h Ω := by
  have key : ∀ i, ∃ Ω : Subfactor.relativeCommutant (R.tow h 0) (R.tow h i) ≃ₐ[ℂ] P i,
      ∀ a ∈ Hom (L := L) i i, ∀ x : Subfactor.relativeCommutant (R.tow h 0) (R.tow h i),
        (x : (R.data h).Space →L[ℂ] (R.data h).Space) = (R.data h).rep (R.elt h a) →
          Ω x = evL Φ i a := fun i =>
    exists_algEquiv_of_values (Subfactor.relativeCommutant (R.tow h 0) (R.tow h i)) (Hom i i)
      (fun a ha b hb => mul_mem_hom ha hb) (one_mem_hom i)
      (fun a => (R.data h).rep (R.elt h a)) (evL Φ i)
      (fun a ha b hb => by
        rw [R.elt_add h (hom_le_boxes le_rfl ha) (hom_le_boxes le_rfl hb), TracialData.rep_add])
      (fun c a ha => by rw [R.elt_smul h c (hom_le_boxes le_rfl ha), TracialData.rep_smul])
      (fun a ha b hb => by rw [R.elt_mul h ha hb, TracialData.rep_mul])
      (by rw [R.elt_one h, TracialData.rep_one])
      (fun a ha b hb => evL_mul Φ ha hb)
      (by rw [← WordCalc.wd_nil, evL_wd, ev_nil])
      (fun x => R.exists_eq_rep h hδ x) (fun a ha => R.rep_elt_mem h hδ ha)
      (fun a ha b hb => ⟨fun hab => R.evL_eq_of_rep_elt_eq h ha hb hab,
        fun hab => by rw [(R.elt_eq_iff h ha hb).2 hab]⟩)
      (fun y => exists_mem_hom_evL_eq Φ i y)
  choose Ω hΩ using key
  exact ⟨Ω, fun i a ha x hx => hΩ i a ha x hx⟩

variable {R : IsRep Φ vec π} {h : Std Φ δ}
  {Ω : ∀ i, Subfactor.relativeCommutant (R.tow h 0) (R.tow h i) ≃ₐ[ℂ] P i}

/-- The identification is compatible with the inclusions. -/
theorem IsIdent.map_incl (hΩ : R.IsIdent h Ω) (hδ : 1 < δ) :
    ∀ (i : ℕ) (x : Subfactor.relativeCommutant (R.tow h 0) (R.tow h i))
      (x' : Subfactor.relativeCommutant (R.tow h 0) (R.tow h (i + 1))),
      (x' : (R.data h).Space →L[ℂ] (R.data h).Space) = x → Ω (i + 1) x' = incl i (Ω i x) := by
  intro i x x' hx'
  obtain ⟨a, ha, hx⟩ := R.exists_eq_rep h hδ x
  rw [hΩ i a ha x hx, hΩ (i + 1) a (hom_le_succ i i ha) x' (hx'.trans hx), evL_succ Φ ha]

/-- The identification carries the vector trace to the normalised trace of the planar
algebra. -/
theorem IsIdent.trace_eq (hΩ : R.IsIdent h Ω) (hδ : 1 < δ) :
    ∀ (i : ℕ) (x : Subfactor.relativeCommutant (R.tow h 0) (R.tow h i)),
      Φ.trace i (Ω i x) = (R.data h).vecTr x := by
  intro i x
  obtain ⟨a, ha, hx⟩ := R.exists_eq_rep h hδ x
  rw [hΩ i a ha x hx, hx, ← R.tr_elt h ha]
  exact ((R.data h).inner_Ω_rep _).symm

/-- The identification carries the Jones projections to the tangles `E i` divided by the loop
parameter. -/
theorem IsIdent.jones_eq (hΩ : R.IsIdent h Ω) (hδ : 1 < δ) :
    ∀ i : ℕ, 1 ≤ i → ∃ x : Subfactor.relativeCommutant (R.tow h 0) (R.tow h (i + 1)),
      (x : (R.data h).Space →L[ℂ] (R.data h).Space) = (R.data h).jonesProj (R.jones h) i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i)) := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hv : Valid (L := L) false (j + 1 + 1) [Slice.cup j, Slice.cap j] (j + 1 + 1) :=
    valid_cup_cap false (by omega)
  have hw : (WordCalc.wd [Slice.cup j, Slice.cap j] : V L) ∈ Hom (j + 1 + 1) (j + 1 + 1) :=
    wd_mem_hom hv
  have ha : (δ : ℂ)⁻¹ • (WordCalc.wd [Slice.cup j, Slice.cap j] : V L) ∈
      Hom (j + 1 + 1) (j + 1 + 1) := Submodule.smul_mem _ _ hw
  have hrep : (R.data h).jonesProj (R.jones h) (j + 1) =
      (R.data h).rep (R.elt h ((δ : ℂ)⁻¹ • WordCalc.wd [Slice.cup j, Slice.cap j])) := by
    rw [R.elt_smul h _ (hom_le_boxes (le_refl _) hw)]
    rfl
  refine ⟨⟨_, R.rep_elt_mem h hδ ha⟩, hrep.symm, ?_⟩
  rw [hΩ (j + 1 + 1) _ ha _ rfl, map_smul, evL_wd, ev_of_valid Φ hv, TangleB.jonesE,
    dif_pos ⟨by omega, by omega⟩]
  rfl

end IsRep

end PlanarAlgebraB.GJS
