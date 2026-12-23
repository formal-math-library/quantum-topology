/-
Bending the words of the 2-category of Khovanov and Lauda: the lowest degree of the 2-morphisms
between two words, from that of the 2-morphisms from a closed-up word to an identity.
-/
import Canon.Lemmas.Bicategory.GradedLowest
import Canon.Lemmas.KacMoody.Spanning.Adjunction

/-!
# Bending words in the 2-category of Khovanov and Lauda

In the 2-category `U` of Khovanov and Lauda every letter is right adjoint to the letter of the
opposite sign, by an adjunction whose counit and unit are homogeneous of opposite degrees
(`KacMoody.U.exists_adjunction_letter_deg`).  Bending the letters of a word `y` one at a time
identifies the 2-morphisms from a word `x` to `y` with the 2-morphisms from a closed-up word
to an identity 1-morphism, with a shift of the degrees by `KacMoody.bendDeg C h y`:

* `KacMoody.U.isLowest_bend_left`: to the left, the closed-up word is `flipWord y ++ x`;
* `KacMoody.U.isLowest_bend_right`: to the right, it is `x ++ flipWord y`.

Here `KacMoody.flipWord y` is the word `y` read backwards with the signs of its letters
changed.  Both statements are about the lowest degree `Grading.IsLowest` of these graded
spaces.  Everything here is a helper for proofs; no notion of the library is defined in this
file.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

/-- The word `y` read backwards, with the signs of its letters changed: the word of the
adjoint of the 1-morphism of `y`. -/
def flipWord (y : List (Letter I)) : List (Letter I) :=
  (y.map fun l => (-l.1, l.2)).reverse

/-- The flipped word of the empty word is empty. -/
@[simp]
theorem flipWord_nil : flipWord ([] : List (Letter I)) = [] :=
  rfl

/-- The flipped word of a word with a first letter ends with the flipped letter. -/
theorem flipWord_cons (l : Letter I) (y : List (Letter I)) :
    flipWord (l :: y) = flipWord y ++ [(-l.1, l.2)] := by
  simp [flipWord]

/-- The flipped word of a product of two words is the product of the flipped words in the
other order. -/
theorem flipWord_append (y y' : List (Letter I)) :
    flipWord (y ++ y') = flipWord y' ++ flipWord y := by
  simp [flipWord]

/-- The flipped word of a power of a letter is the power of the flipped letter. -/
theorem flipWord_replicate (n : ℕ) (l : Letter I) :
    flipWord (List.replicate n l) = List.replicate n (-l.1, l.2) := by
  simp [flipWord]

/-- The shift of the degrees in the bending of a word `y` with the weight `lam` on its right:
the letter `(s, i)` of `y` contributes `d_i (1 + s ⟨h_i, μ⟩)`, where `μ` is the weight on the
right of the letter. -/
def bendDeg (C : QuantumGroup.CartanDatum I) (α : I → X) (h : I → X →+ ℤ) :
    List (Letter I) → X → ℤ
  | [], _ => 0
  | l :: y, lam => (C.d l.2 : ℤ) * (1 + ((l.1 : ℤˣ) : ℤ) * h l.2 (wordAct (act α) y lam)) +
      bendDeg C α h y lam

/-- The empty word is bent without a shift of the degrees. -/
@[simp]
theorem bendDeg_nil (C : QuantumGroup.CartanDatum I) (lam : X) : bendDeg C α h [] lam = 0 :=
  rfl

/-- The shift of the degrees in the bending of a word with a first letter: the contribution
of the letter is added to the shift of the rest. -/
theorem bendDeg_cons (C : QuantumGroup.CartanDatum I) (l : Letter I) (y : List (Letter I))
    (lam : X) :
    bendDeg C α h (l :: y) lam =
      (C.d l.2 : ℤ) * (1 + ((l.1 : ℤˣ) : ℤ) * h l.2 (wordAct (act α) y lam)) +
        bendDeg C α h y lam :=
  rfl

/-- The shift of the degrees in the bending of a product of two words is the sum of the shifts
of the two words, the first with the weight that the second gives on its right. -/
theorem bendDeg_append (C : QuantumGroup.CartanDatum I) (y y' : List (Letter I)) (lam : X) :
    bendDeg C α h (y ++ y') lam =
      bendDeg C α h y (wordAct (act α) y' lam) + bendDeg C α h y' lam := by
  induction y with
  | nil => simp
  | cons l y ih =>
    rw [List.cons_append, bendDeg_cons, bendDeg_cons, ih, wordAct_append]
    ring

section Letter

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- Every one-letter 1-morphism of `U`, with the letter `(s, i)` and the weight `μ` on its
right, has the letter `(-s, i)` as a left adjoint, with a counit of degree
`d_i (1 + s ⟨h_i, μ⟩)` and a unit of the opposite degree: `F_i` for the letter `E_i`, by the
second duality, and `E_i` for the letter `F_i`, by the first one. -/
theorem U.exists_adjunction_letter_deg {m b : U k α h Q c} (r : m ⟶ b) (l : Letter I)
    (hr : r.1 = [l]) (ll : b ⟶ m) (hll : ll.1 = [(-l.1, l.2)]) :
    ∃ adj : ll ⊣ r,
      adj.unit ∈ (U.grading k α h Q c C hα hQ0 hQ).deg (𝟙 b) (ll ≫ r)
        (-((C.d l.2 : ℤ) * (1 + ((l.1 : ℤˣ) : ℤ) * h l.2 m.as))) ∧
      adj.counit ∈ (U.grading k α h Q c C hα hQ0 hQ).deg (r ≫ ll) (𝟙 m)
        ((C.d l.2 : ℤ) * (1 + ((l.1 : ℤˣ) : ℤ) * h l.2 m.as)) := by
  obtain ⟨llw, hllw⟩ := ll
  obtain ⟨rw, hl⟩ := r
  obtain rfl : rw = [l] := hr
  obtain ⟨s, i⟩ := l
  obtain ⟨lam, hlam⟩ := m
  obtain ⟨mu, hmu⟩ := b
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain rfl : llw = [(-1, i)] := hll
    have hmu' : mu = lam + α i := by simpa [wordAct] using hl.symm
    subst hmu'
    have hη : gen k α (lam + α i) [] (Gen.lunit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (lam + α i) [] ([(1, i)] ++ [(-1, i)]) :=
      gen_lunit_mem_cells (lam + α i) [] i []
    have hε : gen k α lam [] (Gen.lcounit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) lam ([(-1, i)] ++ [(1, i)]) [] :=
      gen_lcounit_mem_cells lam [] i []
    have h1 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (a := lam + α i) (x := [(-1, i)]) (y := [(-1, i)])
      (ρ := gen k α (lam + α i) [(-1, i)] (Gen.lunit i) [] *
        gen k α (lam + α i) [] (Gen.lcounit i) [(-1, i)] - 1)
      (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
      (extendedRel_subset_cells h c _ _ _ (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h2 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (a := lam) (x := [(1, i)]) (y := [(1, i)])
      (ρ := gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1)
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
      (extendedRel_subset_cells h c _ _ _ (Or.inl ⟨i, rfl, rfl, rfl⟩))
    refine ⟨adjunctionOfCells _ _ (gen k α (lam + α i) [] (Gen.lunit i) [])
        (gen k α lam [] (Gen.lcounit i) []) hη hε ?_ ?_, ?_, ?_⟩
    · simpa [gen, wordAct, homMk] using h1
    · simpa [gen, wordAct, homMk] using h2
    · refine (mem_grading_deg_iff (Gen.deg C h (leftDeg C h)) _).2
        ⟨_, hη, mem_homogeneousPart_of_eq
          (gen_lunit_mem_homogeneousPart (lam + α i) [] i []) ?_, rfl⟩
      simp only [wordAct, List.foldr_nil, map_add, hα, C.cartan_diag, Units.val_one]
      ring
    · refine (mem_grading_deg_iff (Gen.deg C h (leftDeg C h)) _).2
        ⟨_, hε, mem_homogeneousPart_of_eq (gen_lcounit_mem_homogeneousPart lam [] i []) ?_, rfl⟩
      simp only [wordAct, List.foldr_nil, Units.val_one]
      ring
  · obtain rfl : llw = [(1, i)] := hll.trans (by rw [neg_neg])
    have hlam' : lam = mu + α i := by
      have h0 : lam - α i = mu := by simpa [wordAct] using hl
      rw [← h0, sub_add_cancel]
    subst hlam'
    have hη : gen k α mu [] (Gen.unit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) mu [] ([(-1, i)] ++ [(1, i)]) :=
      gen_unit_mem_cells mu [] i []
    have hε : gen k α (mu + α i) [] (Gen.counit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (mu + α i) ([(1, i)] ++ [(-1, i)]) [] :=
      gen_counit_mem_cells (mu + α i) [] i []
    have h1 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
      (a := mu) (x := [(1, i)]) (y := [(1, i)])
      (ρ := gen k α mu [(1, i)] (Gen.unit i) [] * gen k α mu [] (Gen.counit i) [(1, i)] - 1)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))
      (coreRel_subset_cells Q _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))
    have h2 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
      (a := mu + α i) (x := [(-1, i)]) (y := [(-1, i)])
      (ρ := gen k α (mu + α i) [] (Gen.unit i) [(-1, i)] *
        gen k α (mu + α i) [(-1, i)] (Gen.counit i) [] - 1)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨i, rfl, rfl, rfl⟩)))))))))
      (coreRel_subset_cells Q _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨i, rfl, rfl, rfl⟩)))))))))
    refine ⟨adjunctionOfCells _ _ (gen k α mu [] (Gen.unit i) [])
        (gen k α (mu + α i) [] (Gen.counit i) []) hη hε ?_ ?_, ?_, ?_⟩
    · simpa [gen, wordAct, homMk] using h1
    · simpa [gen, wordAct, homMk] using h2
    · refine (mem_grading_deg_iff (Gen.deg C h (leftDeg C h)) _).2
        ⟨_, hη, mem_homogeneousPart_of_eq
          (gen_unit_mem_homogeneousPart C h (leftDeg C h) mu [] i []) ?_, rfl⟩
      simp only [wordAct, List.foldr_nil, PresentedBicategory.as, map_add, hα, C.cartan_diag,
        Units.val_neg, Units.val_one]
      ring
    · refine (mem_grading_deg_iff (Gen.deg C h (leftDeg C h)) _).2
        ⟨_, hε, mem_homogeneousPart_of_eq
          (gen_counit_mem_homogeneousPart C h (leftDeg C h) (mu + α i) [] i []) ?_, rfl⟩
      simp only [wordAct, List.foldr_nil, PresentedBicategory.as, Units.val_neg, Units.val_one]
      ring

end Letter

section Bend

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The 2-category `U` is linear over its ring of scalars. -/
instance U.bicategoryLinear : BicategoryLinear k (U k α h Q c) where
  whiskerLeft_add := LocallyPreadditive.whiskerLeft_add
  whiskerLeft_smul := U.whiskerLeft_smul
  add_whiskerRight := LocallyPreadditive.add_whiskerRight
  smul_whiskerRight := U.smul_whiskerRight

/-- The lowest degree `Grading.IsLowest` of the 2-morphisms between two 1-morphisms of `U`, with
its scalars, for the grading `U.grading`. -/
abbrev U.IsLowest {a b : U k α h Q c} (f g : a ⟶ b) (N : ℤ) : Prop :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  Grading.IsLowest k f g N

/-- The vanishing `Grading.VanishBelow` of the 2-morphisms between two 1-morphisms of `U` in
the degrees below `N`, for the grading `U.grading`. -/
abbrev U.VanishBelow {a b : U k α h Q c} (f g : a ⟶ b) (N : ℤ) : Prop :=
  @Grading.VanishBelow _ _ _ (U.grading k α h Q c C hα hQ0 hQ) _ _ f g N

/-- A letter followed by the letter of the opposite sign does not change the weight. -/
theorem act_neg_act (l : Letter I) (lam : X) : act α (-l.1, l.2) (act α l lam) = lam := by
  simp [act]

/-- Bending to the left: the 2-morphisms from the word `x` to the word `y` have the lowest
degree `N` exactly when the 2-morphisms from the closed-up word `flipWord y ++ x` to the
identity have the lowest degree `N + bendDeg C α h y a`. -/
theorem U.isLowest_bend_left {a : U k α h Q c} (y : List (Letter I)) :
    ∀ {b : U k α h Q c} (x : List (Letter I)) (hx : wordAct (act α) x a.as = b.as)
      (hy : wordAct (act α) y a.as = b.as)
      (hyx : wordAct (act α) (flipWord y ++ x) a.as = a.as) (N : ℤ),
      U.IsLowest C hα hQ0 hQ (homMk (flipWord y ++ x) hyx : a ⟶ a) (𝟙 a)
          (N + bendDeg C α h y a.as) ↔
        U.IsLowest C hα hQ0 hQ (homMk x hx : a ⟶ b) (homMk y hy) N := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  induction y with
  | nil =>
    intro b x hx hy hyx N
    obtain rfl : a = b := Subtype.ext hy
    rw [bendDeg_nil, add_zero]
    exact Iff.rfl
  | cons l y ih =>
    intro b x hx hy hyx N
    let cc : U k α h Q c := PresentedBicategory.mk (wordAct (act α) y a.as)
    let r : cc ⟶ b := homMk [l] hy
    have hll : wordAct (act α) [(-l.1, l.2)] b.as = cc.as := by
      rw [← hy]
      exact act_neg_act l _
    obtain ⟨adj, hu, he⟩ := U.exists_adjunction_letter_deg C hα hQ0 hQ r l rfl
      (homMk [(-l.1, l.2)] hll) rfl
    have hw : flipWord (l :: y) ++ x = flipWord y ++ (-l.1, l.2) :: x := by
      simp [flipWord_cons]
    have hyx' : wordAct (act α) (flipWord y ++ (-l.1, l.2) :: x) a.as = a.as := hw ▸ hyx
    have e2 : (homMk (flipWord (l :: y) ++ x) hyx : a ⟶ a) =
        homMk (flipWord y ++ (-l.1, l.2) :: x) hyx' :=
      Subtype.ext hw
    have key : U.IsLowest C hα hQ0 hQ
          ((homMk x hx : a ⟶ b) ≫ (homMk [(-l.1, l.2)] hll : b ⟶ cc)) (homMk y rfl : a ⟶ cc)
          (N + (C.d l.2 : ℤ) * (1 + ((l.1 : ℤˣ) : ℤ) * h l.2 cc.as)) ↔
        U.IsLowest C hα hQ0 hQ (homMk x hx : a ⟶ b) ((homMk y rfl : a ⟶ cc) ≫ r) N :=
      Grading.isLowest_homEquiv₂_iff adj hu he
    rw [e2, bendDeg_cons, ← add_assoc]
    exact (ih ((-l.1, l.2) :: x) (wordAct_append_of_eq hx hll) rfl hyx' _).trans key

/-- Bending to the right: the 2-morphisms from the word `x` to the word `y` have the lowest
degree `N` exactly when the 2-morphisms from the closed-up word `x ++ flipWord y` to the
identity have the lowest degree `N - bendDeg C α h y a`. -/
theorem U.isLowest_bend_right {b : U k α h Q c} (y : List (Letter I)) :
    ∀ {a : U k α h Q c} (x : List (Letter I)) (hx : wordAct (act α) x a.as = b.as)
      (hy : wordAct (act α) y a.as = b.as)
      (hxy : wordAct (act α) (x ++ flipWord y) b.as = b.as) (N : ℤ),
      U.IsLowest C hα hQ0 hQ (homMk (x ++ flipWord y) hxy : b ⟶ b) (𝟙 b)
          (N - bendDeg C α h y a.as) ↔
        U.IsLowest C hα hQ0 hQ (homMk x hx : a ⟶ b) (homMk y hy) N := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  induction y using List.reverseRecOn with
  | nil =>
    intro a x hx hy hxy N
    obtain rfl : a = b := Subtype.ext hy
    have e2 : (homMk (x ++ flipWord []) hxy : a ⟶ a) = homMk x hx := Subtype.ext (by simp)
    rw [e2, bendDeg_nil, sub_zero]
    exact Iff.rfl
  | append_singleton y l ih =>
    intro a x hx hy hxy N
    let cc : U k α h Q c := PresentedBicategory.mk (act α l a.as)
    let lm : a ⟶ cc := homMk [l] rfl
    have hy' : wordAct (act α) y cc.as = b.as := by
      rw [← hy, wordAct_append]
      rfl
    have hr : wordAct (act α) [(-l.1, l.2)] cc.as = a.as := act_neg_act l a.as
    obtain ⟨adj, hu, he⟩ := U.exists_adjunction_letter_deg C hα hQ0 hQ
      (homMk [(-l.1, l.2)] hr : cc ⟶ a) (-l.1, l.2) rfl lm
      (show [l] = [(-(-l.1), l.2)] by rw [neg_neg])
    have hx' : wordAct (act α) (x ++ [(-l.1, l.2)]) cc.as = b.as := by
      rw [wordAct_append, hr, hx]
    have hw : x ++ flipWord (y ++ [l]) = (x ++ [(-l.1, l.2)]) ++ flipWord y := by
      simp [flipWord_append, flipWord_cons]
    have hxy' : wordAct (act α) ((x ++ [(-l.1, l.2)]) ++ flipWord y) b.as = b.as := hw ▸ hxy
    have e2 : (homMk (x ++ flipWord (y ++ [l])) hxy : b ⟶ b) =
        homMk ((x ++ [(-l.1, l.2)]) ++ flipWord y) hxy' :=
      Subtype.ext hw
    have hs : ((l.1 : ℤˣ) : ℤ) * ((l.1 : ℤˣ) : ℤ) = 1 := by
      rcases Int.units_eq_one_or l.1 with h1 | h1 <;> simp [h1]
    have hcc : h l.2 (act α l a.as) = h l.2 a.as + ((l.1 : ℤˣ) : ℤ) * 2 := by
      rw [act, map_add, map_zsmul, hα, C.cartan_diag, smul_eq_mul]
    have e3 : N - bendDeg C α h (y ++ [l]) a.as =
        N + (C.d l.2 : ℤ) * (1 + (((-l.1 : ℤˣ) : ℤˣ) : ℤ) * h l.2 cc.as) -
          bendDeg C α h y cc.as := by
      rw [bendDeg_append, bendDeg_cons, bendDeg_nil]
      change N - (bendDeg C α h y (act α l a.as) +
          ((C.d l.2 : ℤ) * (1 + ((l.1 : ℤˣ) : ℤ) * h l.2 a.as) + 0)) =
        N + (C.d l.2 : ℤ) * (1 + (((-l.1 : ℤˣ) : ℤˣ) : ℤ) * h l.2 (act α l a.as)) -
          bendDeg C α h y (act α l a.as)
      rw [hcc, Units.val_neg]
      linear_combination (2 * (C.d l.2 : ℤ)) * hs
    have key : U.IsLowest C hα hQ0 hQ
          ((homMk [(-l.1, l.2)] hr : cc ⟶ a) ≫ (homMk x hx : a ⟶ b)) (homMk y hy' : cc ⟶ b)
          (N + (C.d l.2 : ℤ) * (1 + (((-l.1 : ℤˣ) : ℤˣ) : ℤ) * h l.2 cc.as)) ↔
        U.IsLowest C hα hQ0 hQ (homMk x hx : a ⟶ b) (lm ≫ (homMk y hy' : cc ⟶ b)) N :=
      Grading.isLowest_homEquiv₁_iff adj hu he
    rw [e2, e3]
    exact (ih (x ++ [(-l.1, l.2)]) hx' hy' hxy' _).trans key

end Bend

end KacMoody
