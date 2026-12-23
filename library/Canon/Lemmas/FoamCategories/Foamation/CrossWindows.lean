/-
The labels around the crossing of two strands `E` and its foam there.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.SheetedCrossings
import Canon.Lemmas.FoamCategories.Foamation.RelationsMixedTwo

/-!
# The uprights a crossing touches

* `FoamCat.CrossWindow`: labels between which the crossing of `E_x` and `E_y` is one foam on two
  rungs with sheets around it.
* `FoamCat.nonempty_crossWindow`: any two colours have such labels when both orders go through
  bounded weights.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {x y : Fin (m - 1)}

variable (k n) in
/-- A stretch `P` of the labels at the weight with the four rungs of the two orders of `E_x` and
`E_y` inside, and a foam `σ` on them that is the crossing between any outer labels. -/
structure CrossWindow (x y : Fin (m - 1)) (lam : Fin m → ℤ) where
  /-- The labels to the left. -/
  L : List ℕ
  /-- The labels the crossing touches. -/
  P : List ℕ
  /-- The labels to the right. -/
  R : List ℕ
  /-- Left of the later rung of the source. -/
  A₁ : List ℕ
  /-- Right of the later rung of the source. -/
  B₁ : List ℕ
  /-- Left of the earlier rung of the source. -/
  A₂ : List ℕ
  /-- Right of the earlier rung of the source. -/
  B₂ : List ℕ
  /-- Left of the later rung of the target. -/
  A₃ : List ℕ
  /-- Right of the later rung of the target. -/
  B₃ : List ℕ
  /-- Left of the earlier rung of the target. -/
  A₄ : List ℕ
  /-- Right of the earlier rung of the target. -/
  B₄ : List ℕ
  /-- The upright the later rung of the source fills. -/
  a₁ : ℕ
  /-- The upright the later rung of the source empties. -/
  b₁ : ℕ
  /-- The upright the earlier rung of the source fills. -/
  a₂ : ℕ
  /-- The upright the earlier rung of the source empties. -/
  b₂ : ℕ
  /-- The upright the later rung of the target fills. -/
  a₃ : ℕ
  /-- The upright the later rung of the target empties. -/
  b₃ : ℕ
  /-- The upright the earlier rung of the target fills. -/
  a₄ : ℕ
  /-- The upright the earlier rung of the target empties. -/
  b₄ : ℕ
  /-- The crossing without outer labels. -/
  σ : FoamCell k
  labels_eq : labels lam = L ++ P ++ R
  le_left : min (x : ℕ) y ≤ L.length
  right_le : L.length + P.length ≤ max (x : ℕ) y + 2
  length₁ : (L ++ A₁).length = x
  length₂ : (L ++ A₂).length = y
  length₃ : (L ++ A₃).length = y
  length₄ : (L ++ A₄).length = x
  source : P = A₂ ++ [a₂, b₂ + 1] ++ B₂
  between_source : A₂ ++ [a₂ + 1, b₂] ++ B₂ = A₁ ++ [a₁, b₁ + 1] ++ B₁
  target : P = A₄ ++ [a₄, b₄ + 1] ++ B₄
  between_target : A₄ ++ [a₄ + 1, b₄] ++ B₄ = A₃ ++ [a₃, b₃ + 1] ++ B₃
  top : A₁ ++ [a₁ + 1, b₁] ++ B₁ = A₃ ++ [a₃ + 1, b₃] ++ B₃
  le₁ : a₁ + 1 ≤ n
  le₂ : a₂ + 1 ≤ n
  le₃ : a₃ + 1 ≤ n
  le₄ : a₄ + 1 ≤ n
  mem : σ ∈ foamCells k n (some (eraseZeros P)) (eRung A₁ a₁ b₁ 1 ++ eRung A₂ a₂ b₂ 1)
    (eRung A₃ a₃ b₃ 1 ++ eRung A₄ a₄ b₄ 1)
  image : ∀ {L' R' : List ℕ} {mu : Fin m → ℤ}, L'.length = L.length →
    labels mu = L' ++ P ++ R' →
      generatorFoam k (Gen.cross x y mu) = sheeted k (eraseZeros L') (eraseZeros R') σ

/-- The labels around two rungs of one colour. -/
theorem nonempty_crossWindow_same (h : WordBounded n [((1 : ℤˣ), x), (1, x)] lam) :
    Nonempty (CrossWindow n k x x lam) := by
  obtain ⟨h₀, h₁, h₂⟩ := wordBounded_two_iff.1 h
  obtain ⟨L, a, b, R, hd, hL, ha, hb⟩ := exists_cut x h₀ h₁
  obtain ⟨-, d₁⟩ := rungWord_of_cut hL hd h₀ h₁
  obtain ⟨ha', hb'⟩ := (isBounded_E_iff hL d₁ h₁).1 h₂
  obtain ⟨f, rfl⟩ : ∃ f, b = f + 1 := ⟨b - 1, by omega⟩
  exact ⟨{
    L := L, P := [a, f + 2], R := R, A₁ := [], B₁ := [], A₂ := [], B₂ := [], A₃ := [], B₃ := []
    A₄ := [], B₄ := [], a₁ := a + 1, b₁ := f, a₂ := a, b₂ := f + 1, a₃ := a + 1, b₃ := f
    a₄ := a, b₄ := f + 1, σ := crossSameFoam k [] a f []
    labels_eq := hd.trans (by simp)
    le_left := by omega
    right_le := by simp; omega
    length₁ := by simp [hL]
    length₂ := by simp [hL]
    length₃ := by simp [hL]
    length₄ := by simp [hL]
    source := by simp
    between_source := by simp
    target := by simp
    between_target := by simp
    top := rfl
    le₁ := ha'
    le₂ := ha
    le₃ := ha'
    le₄ := ha
    mem := by
      simpa [eeWeb, Nat.add_comm 1 f] using
        crossSameFoam_mem (k := k) (n := n) [] a f [] (show a + 2 ≤ n by omega)
    image := fun {L' R' mu} hL' hmu => by
      rw [sheeted_crossSameFoam,
        crossFoam_same_of_cut k (a := a) (b := f) (R := R') (hL'.trans hL) (hmu.trans (by simp)),
        List.append_nil, List.nil_append] }⟩

/-- The labels around two rungs of neighbouring colours, in both orders. -/
theorem nonempty_crossWindow_adjacent (hxy : (y : ℕ) = x + 1)
    (h : WordBounded n [((1 : ℤˣ), x), (1, y)] lam)
    (h' : WordBounded n [((1 : ℤˣ), y), (1, x)] lam) :
    Nonempty (CrossWindow n k x y lam) ∧ Nonempty (CrossWindow n k y x lam) := by
  obtain ⟨L, a, b, c, R, hd, hL, ha, hb⟩ := exists_pair_cut hxy h h'
  refine ⟨⟨{
    L := L, P := [a, b + 1, c + 1], R := R, A₁ := [], B₁ := [c], A₂ := [a], B₂ := []
    A₃ := [a + 1], B₃ := [], A₄ := [], B₄ := [c + 1]
    a₁ := a, b₁ := b + 1, a₂ := b + 1, b₂ := c, a₃ := b, b₃ := c, a₄ := a, b₄ := b
    σ := crossUpFoam k [] a b c []
    labels_eq := hd.trans (by simp)
    le_left := by omega
    right_le := by simp; omega
    length₁ := by simp [hL]
    length₂ := by simp [hL, hxy]
    length₃ := by simp [hL, hxy]
    length₄ := by simp [hL]
    source := by simp
    between_source := by simp
    target := by simp
    between_target := by simp
    top := by simp
    le₁ := ha
    le₂ := hb
    le₃ := by omega
    le₄ := ha
    mem := by
      simpa [upWeb, downWeb] using crossUpFoam_mem (k := k) (n := n) [] a b c [] ha hb
    image := fun {L' R' mu} hL' hmu => by
      rw [sheeted_crossUpFoam, (crossFoam_adjacent_of_cut k hxy (hL'.trans hL)
        (a := a) (b := b) (c := c) (R := R') (hmu.trans (by simp))).1, List.append_nil,
        List.nil_append] }⟩, ⟨{
    L := L, P := [a, b + 1, c + 1], R := R, A₁ := [a + 1], B₁ := [], A₂ := [], B₂ := [c + 1]
    A₃ := [], B₃ := [c], A₄ := [a], B₄ := []
    a₁ := b, b₁ := c, a₂ := a, b₂ := b, a₃ := a, b₃ := b + 1, a₄ := b + 1, b₄ := c
    σ := crossDownFoam k [] a b c []
    labels_eq := hd.trans (by simp)
    le_left := by omega
    right_le := by simp; omega
    length₁ := by simp [hL, hxy]
    length₂ := by simp [hL]
    length₃ := by simp [hL]
    length₄ := by simp [hL, hxy]
    source := by simp
    between_source := by simp
    target := by simp
    between_target := by simp
    top := by simp
    le₁ := by omega
    le₂ := ha
    le₃ := ha
    le₄ := hb
    mem := by
      simpa [upWeb, downWeb] using crossDownFoam_mem (k := k) (n := n) [] a b c [] ha hb
    image := fun {L' R' mu} hL' hmu => by
      rw [sheeted_crossDownFoam, (crossFoam_adjacent_of_cut k hxy (hL'.trans hL)
        (a := a) (b := b) (c := c) (R := R') (hmu.trans (by simp))).2, List.append_nil,
        List.nil_append] }⟩⟩

/-- The labels around two rungs of distant colours, in both orders. -/
theorem nonempty_crossWindow_far (hxy : (x : ℕ) + 1 < y)
    (h : WordBounded n [((1 : ℤˣ), x), (1, y)] lam) :
    Nonempty (CrossWindow n k x y lam) ∧ Nonempty (CrossWindow n k y x lam) := by
  obtain ⟨h₀, hy, -⟩ := wordBounded_two_iff.1 h
  obtain ⟨-, hx, -⟩ := wordBounded_two_iff.1 (wordBounded_far (.inl hxy) h)
  obtain ⟨L, a, b, K, c, d, R, hd, hL, hKy, ha, hc⟩ := exists_far_cut hxy h₀ hx hy
  have hK : L.length + K.length + 2 = (y : ℕ) := by
    simp only [List.length_append, List.length_cons] at hKy
    omega
  refine ⟨⟨{
    L := L, P := [a, b + 1] ++ K ++ [c, d + 1], R := R
    A₁ := [], B₁ := K ++ [c + 1, d], A₂ := [a, b + 1] ++ K, B₂ := []
    A₃ := [a + 1, b] ++ K, B₃ := [], A₄ := [], B₄ := K ++ [c, d + 1]
    a₁ := a, b₁ := b, a₂ := c, b₂ := d, a₃ := c, b₃ := d, a₄ := a, b₄ := b
    σ := crossFarFoam k [] a b c d [] K
    labels_eq := hd.trans (by simp)
    le_left := by omega
    right_le := by simp; omega
    length₁ := by simp [hL]
    length₂ := by simp; omega
    length₃ := by simp; omega
    length₄ := by simp [hL]
    source := by simp
    between_source := by simp
    target := by simp
    between_target := by simp
    top := by simp
    le₁ := ha
    le₂ := hc
    le₃ := hc
    le₄ := ha
    mem := by
      simpa [farWeb, farWeb'] using (crossFar_mem (k := k) (n := n) [] a b c d K [] ha hc).1
    image := fun {L' R' mu} hL' hmu => by
      rw [(sheeted_crossFarFoam [] a b c d [] L' R' K).1,
        crossFoam_far_of_cut k (a := a) (b := b) (c := c) (d := d)
        (K := K) (R := R') (hL'.trans hL) (by simp; omega) (hmu.trans (by simp)),
        List.append_nil, List.nil_append] }⟩, ⟨{
    L := L, P := [a, b + 1] ++ K ++ [c, d + 1], R := R
    A₁ := [a + 1, b] ++ K, B₁ := [], A₂ := [], B₂ := K ++ [c, d + 1]
    A₃ := [], B₃ := K ++ [c + 1, d], A₄ := [a, b + 1] ++ K, B₄ := []
    a₁ := c, b₁ := d, a₂ := a, b₂ := b, a₃ := a, b₃ := b, a₄ := c, b₄ := d
    σ := crossFarInvFoam k [] a b c d [] K
    labels_eq := hd.trans (by simp)
    le_left := by omega
    right_le := by simp; omega
    length₁ := by simp; omega
    length₂ := by simp [hL]
    length₃ := by simp [hL]
    length₄ := by simp; omega
    source := by simp
    between_source := by simp
    target := by simp
    between_target := by simp
    top := by simp
    le₁ := hc
    le₂ := ha
    le₃ := ha
    le₄ := hc
    mem := by
      simpa [farWeb, farWeb'] using (crossFar_mem (k := k) (n := n) [] a b c d K [] ha hc).2
    image := fun {L' R' mu} hL' hmu => by
      rw [(sheeted_crossFarFoam [] a b c d [] L' R' K).2,
        crossFoam_farInv_of_cut k (a := a) (b := b) (c := c) (d := d)
        (K := K) (R := R') (hL'.trans hL) (by simp; omega) (hmu.trans (by simp)),
        List.append_nil, List.nil_append] }⟩⟩

/-- Any two colours have labels around their crossing when both orders go through bounded
weights. -/
theorem nonempty_crossWindow (h : WordBounded n [((1 : ℤˣ), x), (1, y)] lam)
    (h' : WordBounded n [((1 : ℤˣ), y), (1, x)] lam) : Nonempty (CrossWindow n k x y lam) := by
  by_cases he : x = y
  · subst he
    exact nonempty_crossWindow_same h
  have hne : (x : ℕ) ≠ y := fun e => he (Fin.ext e)
  by_cases hup : (y : ℕ) = x + 1
  · exact (nonempty_crossWindow_adjacent hup h h').1
  by_cases hdown : (x : ℕ) = y + 1
  · exact (nonempty_crossWindow_adjacent hdown h' h).2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (nonempty_crossWindow_far (show (x : ℕ) + 1 < y by omega) h).1
  · exact (nonempty_crossWindow_far (show (y : ℕ) + 1 < x by omega) h').2

end FoamCat
