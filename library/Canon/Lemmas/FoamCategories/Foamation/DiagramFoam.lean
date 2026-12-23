/-
The foams of combinations of diagrams of the categorified quantum group.
-/
import Canon.Lemmas.FoamCategories.Foamation.Matrices
import Canon.Lemmas.FoamCategories.Foamation.Rungs
import Canon.Lemmas.FoamCategories.Foamation.NodeCuts
import Canon.Lemmas.FoamCategories.FoamCalculus.Congruence
import Canon.Lemmas.FoamCategories.PresentedFunctor.Translate

/-!
# The foam of a diagram

A layer goes to the foam of its generator between the ladders of the words beside it, if all
weights at which its generator stands and below it are bounded, and to zero otherwise.

* `FoamCat.WordBounded`: all weights met by a word are bounded.
* `FoamCat.genFoam`: the foam of a combination of diagrams in any further generators with given
  foams, seen from a weight; `FoamCat.diagramFoam`: that for the foams of a foamation.
* `FoamCat.genFoam_mem`, `FoamCat.diagramFoam_mem`: it goes between the ladders of its words.
* `FoamCat.genFoam_whisk`, `FoamCat.diagramFoam_whisk`: it commutes with writing words on both
  sides.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m : ℕ} (n : ℕ)

/-- The sequence of a weight with its zeros erased, or the zero object. -/
abbrev weightLabels (lam : Fin m → ℤ) : Option (List ℕ) :=
  if IsBounded n lam then some (eraseZeros (labels lam)) else none

/-- All the weights met by a word from `lam` are bounded. -/
abbrev WordBounded (w : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) : Prop :=
  Translation.Good (act := act (glRoot m)) (IsBounded n) w lam

variable {n} {w : List (Letter (Fin (m - 1)))} {lam : Fin m → ℤ}

/-- A ladder through bounded weights leads to the sequence of its last weight. -/
theorem wordAct_rungWord_of_bounded : ∀ {w : List (Letter (Fin (m - 1)))},
    WordBounded n w lam → wordAct (webAct n) (rungWord n w lam) (weightLabels n lam) =
      weightLabels n (wordAct (act (glRoot m)) w lam)
  | [], _ => rfl
  | l :: w, h => by
    rw [rungWord, wordAct_append, wordAct_rungWord_of_bounded h.1, weightLabels, weightLabels,
      wordAct_rungLetter, if_pos ⟨h.1.target, h.2⟩, wordAct_cons, if_pos h.2]

/-- A ladder through an unbounded weight leads to the zero object. -/
theorem wordAct_rungWord_of_not : ∀ {w : List (Letter (Fin (m - 1)))},
    ¬ WordBounded n w lam → wordAct (webAct n) (rungWord n w lam) (weightLabels n lam) = none
  | [], h => if_neg h
  | l :: w, h => by
    rw [rungWord, wordAct_append]
    by_cases hw : WordBounded n w lam
    · rw [wordAct_rungWord_of_bounded hw, weightLabels, wordAct_rungLetter,
        if_neg fun hc => h ⟨hw, hc.2⟩]
    · rw [wordAct_rungWord_of_not hw, wordAct_webAct_none]

/-- A generator keeps the change of weight. -/
theorem wordAct_dom_eq_cod (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (lam : Fin m → ℤ) :
    wordAct (act (glRoot m)) (g.dom leftDom) lam =
      wordAct (act (glRoot m)) (g.cod leftCod) lam := by
  rcases g with _ | _ | _ | _ | _ | _ <;>
    (simp [Gen.dom, Gen.cod, leftDom, leftCod, act, wordAct_cons, wordAct_nil]; try abel)

variable (n) (k : Type u) [CommRing k] {G : Type*} (dom cod : G → List (Letter (Fin (m - 1))))
  (img : G → FoamCell k)

open scoped Classical in
/-- The foam of a combination of diagrams in generators with the foams `img`, seen from the
weight `lam`. -/
def genFoam (lam : Fin m → ℤ) : PreCell k (Letter (Fin (m - 1))) G →ₐ[k] FoamCell k :=
  FreeAlgebra.lift k fun l =>
    if WordBounded n (dom l.2.1 ++ l.2.2) lam ∧ WordBounded n (cod l.2.1 ++ l.2.2) lam then
      whisk k (rungWord n l.1 (wordAct (act (glRoot m)) (dom l.2.1 ++ l.2.2) lam))
        (rungWord n l.2.2 lam) (img l.2.1)
    else 0

/-- The foam of a combination of diagrams seen from the weight `lam`. -/
abbrev diagramFoam (lam : Fin m → ℤ) : GlCell k m →ₐ[k] FoamCell k :=
  genFoam n k (Gen.dom leftDom) (Gen.cod leftCod) (generatorFoam k) lam

variable {n k dom cod img}

open scoped Classical in
/-- The foam of a layer. -/
theorem genFoam_ι (lam : Fin m → ℤ) (l : Layer (Letter (Fin (m - 1))) G) :
    genFoam n k dom cod img lam (FreeAlgebra.ι k l) =
      if WordBounded n (dom l.2.1 ++ l.2.2) lam ∧ WordBounded n (cod l.2.1 ++ l.2.2) lam then
        whisk k (rungWord n l.1 (wordAct (act (glRoot m)) (dom l.2.1 ++ l.2.2) lam))
          (rungWord n l.2.2 lam) (img l.2.1)
      else 0 :=
  FreeAlgebra.lift_ι_apply _ l

open scoped Classical in
/-- The foam of a layer of diagrams of the categorified quantum group. -/
theorem diagramFoam_ι (lam : Fin m → ℤ)
    (l : Layer (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))) :
    diagramFoam n k lam (FreeAlgebra.ι k l) =
      if WordBounded n (l.2.1.dom leftDom ++ l.2.2) lam ∧
          WordBounded n (l.2.1.cod leftCod ++ l.2.2) lam then
        whisk k (rungWord n l.1 (wordAct (act (glRoot m)) (l.2.1.dom leftDom ++ l.2.2) lam))
          (rungWord n l.2.2 lam) (generatorFoam k l.2.1)
      else 0 :=
  genFoam_ι lam l

/-- Every foam through the zero object is zero. -/
theorem FoamEq.of_wordAct_none {o : Option (List ℕ)} {x y : List WebStep} {p p' : FoamCell k}
    (hx : wordAct (webAct n) x o = none) (hp : p ∈ foamCells k n o x y)
    (hp' : p' ∈ foamCells k n o x y) : FoamEq k n o x y p p' := by
  have h₁ : FoamEq k n o x x 1 0 := of_rel (by simp [foamRel, hx]) (one_mem_cells _ _)
  have e := (h₁.mul_right hp).trans (.of_eq (zero_mul p))
  have e' := (h₁.mul_right hp').trans (.of_eq (zero_mul p'))
  rw [one_mul] at e e'
  exact e.trans e'.symm

/-- The two orders of two rungs of colours `i < j` and the foams of their crossings. -/
theorem crossImage_mem_of_lt {i j : Fin (m - 1)} (hlt : (i : ℕ) < j) (h₀ : IsBounded n lam)
    (hi : IsBounded n (act (glRoot m) (1, i) lam)) (hj : IsBounded n (act (glRoot m) (1, j) lam))
    (hji : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (1, j) lam)))
    (hij : IsBounded n (act (glRoot m) (1, j) (act (glRoot m) (1, i) lam))) :
    generatorFoam k (Gen.cross i j lam) ∈ foamCells k n (weightLabels n lam)
        (rungWord n ([(1, i)] ++ [(1, j)]) lam) (rungWord n ([(1, j)] ++ [(1, i)]) lam) ∧
      generatorFoam k (Gen.cross j i lam) ∈ foamCells k n (weightLabels n lam)
        (rungWord n ([(1, j)] ++ [(1, i)]) lam) (rungWord n ([(1, i)] ++ [(1, j)]) lam) := by
  simp only [rungWord_append, wordAct_cons, wordAct_nil, weightLabels, if_pos h₀]
  obtain ⟨L, a, b, R, hcut, hL, ha, hb⟩ := exists_cut i h₀ hi
  by_cases hadj : (j : ℕ) = i + 1
  · obtain ⟨L', a', c, R', hcut', hL', ha', hc'⟩ := exists_cut j h₀ hj
    obtain ⟨rfl, rfl, rfl⟩ : L' = L ++ [a] ∧ a' = b + 1 ∧ R = (c + 1) :: R' := by
      have e := hcut.symm.trans hcut'
      rw [show L ++ a :: (b + 1) :: R = L ++ [a] ++ (b + 1) :: R by simp] at e
      obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp; omega)
      simp_all
    obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hcut h₀ hi
    obtain ⟨w₂, d₂⟩ := rungWord_of_cut hL' hcut' h₀ hj
    obtain ⟨w₃, -⟩ := rungWord_of_cut (a := a) (b := b + 1) (R := c :: R') hL
      (d₂.trans (by simp)) hj hji
    obtain ⟨w₄, -⟩ := rungWord_of_cut (L := L ++ [a + 1]) (a := b) (b := c) (R := R')
      (by simp; omega) (d₁.trans (by simp)) hi hij
    rw [w₁, w₂, w₃, w₄, (crossFoam_adjacent_of_cut k hadj hL hcut).1,
      (crossFoam_adjacent_of_cut k hadj hL hcut).2,
      show eraseZeros (labels lam) = eraseZeros (L ++ [a, b + 1, c + 1] ++ R') by
        rw [hcut]; simp]
    exact ⟨crossUpFoam_mem _ _ _ _ _ ha (by omega), crossDownFoam_mem _ _ _ _ _ ha (by omega)⟩
  · obtain ⟨L', c, d, R', hcut', hL', hc₁, hd₁⟩ := exists_cut j h₀ hj
    obtain ⟨K, rfl, rfl⟩ :
        ∃ K, L' = L ++ a :: (b + 1) :: K ∧ R = K ++ c :: (d + 1) :: R' := by
      refine ⟨R.take (j - (i + 2)), ?_, ?_⟩
      · have e := congrArg (List.take j) (hcut.symm.trans hcut')
        simpa [List.take_append, hL, hL', List.take_of_length_le (show L.length ≤ j by omega),
          List.take_of_length_le (show L'.length ≤ j by omega),
          show (j : ℕ) - i = j - (i + 2) + 1 + 1 by omega] using e.symm
      · have e := congrArg (List.drop j) (hcut.symm.trans hcut')
        simp [List.drop_append, hL, hL', List.drop_eq_nil_of_le (show L.length ≤ j by omega),
          show (j : ℕ) - i = j - (i + 2) + 1 + 1 by omega] at e
        rw [← e, List.take_append_drop]
    obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hcut h₀ hi
    obtain ⟨w₂, d₂⟩ := rungWord_of_cut hL' hcut' h₀ hj
    obtain ⟨w₃, -⟩ := rungWord_of_cut (a := a) (b := b) (R := K ++ (c + 1) :: d :: R') hL
      (d₂.trans (by simp)) hj hji
    obtain ⟨w₄, -⟩ := rungWord_of_cut (L := L ++ (a + 1) :: b :: K) (a := c) (b := d)
      (R := R') (by simp at hL' ⊢; omega) (d₁.trans (by simp)) hi hij
    rw [w₁, w₂, w₃, w₄, crossFoam_far_of_cut k hL hL' hcut,
      crossFoam_farInv_of_cut k hL hL' hcut,
      show eraseZeros (labels lam) =
        eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R') by rw [hcut]; simp]
    simpa [farWeb, farWeb'] using crossFar_mem (k := k) (n := n) L a b c d K R' ha hc₁

/-- The foam of a crossing goes between its ladders. -/
theorem crossImage_mem {i j : Fin (m - 1)} (hd : WordBounded n [(1, i), (1, j)] lam)
    (hc : WordBounded n [(1, j), (1, i)] lam) :
    generatorFoam k (Gen.cross i j lam) ∈ foamCells k n (weightLabels n lam)
      (rungWord n ([(1, i)] ++ [(1, j)]) lam) (rungWord n ([(1, j)] ++ [(1, i)]) lam) := by
  obtain ⟨⟨h₀, hj⟩, hji⟩ := hd
  obtain ⟨⟨-, hi⟩, hij⟩ := hc
  simp only [wordAct_cons, wordAct_nil] at hj hji hi hij
  change IsBounded n lam at h₀
  rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
  · exact (crossImage_mem_of_lt hlt h₀ hi hj hji hij).1
  · obtain rfl : i = j := Fin.ext heq
    obtain ⟨L, a, b, R, hcut, hL, ha, hb⟩ := exists_cut i h₀ hi
    obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hcut h₀ hi
    obtain ⟨L', a', b', R', hcut', hL', ha', hb'⟩ := exists_cut i hi hji
    obtain ⟨rfl, rfl, rfl, rfl⟩ : L' = L ∧ a' = a + 1 ∧ b = b' + 1 ∧ R' = R := by
      obtain ⟨e₁, e₂⟩ := List.append_inj (d₁.symm.trans hcut') (by omega)
      simp_all
    obtain ⟨w₂, -⟩ := rungWord_of_cut hL hcut' hi hji
    simp only [rungWord_append, wordAct_cons, wordAct_nil, weightLabels, if_pos h₀]
    rw [w₁, w₂, crossFoam_same_of_cut k hL hcut,
      show eraseZeros (labels lam) = eraseZeros (L' ++ [a, b' + 2] ++ R') by rw [hcut]; simp]
    simpa [eeWeb, Nat.add_comm 1 b'] using
      crossSameFoam_mem (k := k) (n := n) L' a b' R' (by omega)
  · exact (crossImage_mem_of_lt hgt h₀ hj hi hij hji).2

/-- The foam of a dot goes between its ladders. -/
theorem dotImage_mem {i : Fin (m - 1)} (h : WordBounded n [(1, i)] lam) :
    generatorFoam k (Gen.dot i lam) ∈ foamCells k n (weightLabels n lam) (rungWord n [(1, i)] lam)
      (rungWord n [(1, i)] lam) := by
  have h₀ : IsBounded n lam := h.1
  have h₁ : IsBounded n (act (glRoot m) (1, i) lam) := h.2
  obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut i h₀ h₁
  rw [dotImage_of_cut k hL hcut, (rungWord_of_cut hL hcut h₀ h₁).1, weightLabels, if_pos h₀,
    show eraseZeros (labels lam) = eraseZeros (L ++ [a, b + 1] ++ R) by rw [hcut]; simp]
  exact dotFoam_mem (n := n) L a b R

/-- The foams of the cup and cap at `F_i E_i` go between their ladders. -/
theorem cupFEImage_mem {i : Fin (m - 1)} (h : WordBounded n [(-1, i), (1, i)] lam) :
    generatorFoam k (Gen.unit i lam) ∈ foamCells k n (weightLabels n lam) []
        (rungWord n ([(-1, i)] ++ [(1, i)]) lam) ∧
      generatorFoam k (Gen.lcounit i lam) ∈ foamCells k n (weightLabels n lam)
        (rungWord n ([(-1, i)] ++ [(1, i)]) lam) [] := by
  have h₀ : IsBounded n lam := h.source
  have h₁ : IsBounded n (act (glRoot m) (1, i) lam) := h.1.2
  have h₂ : IsBounded n (act (glRoot m) (-1, i) (act (glRoot m) (1, i) lam)) := h.2
  obtain ⟨L, a, b, R, hcut, hL, ha, hb⟩ := exists_cut i h₀ h₁
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hcut h₀ h₁
  obtain ⟨w₂, -⟩ := rungWord_of_cut_neg hL d₁ h₁ h₂
  simp only [rungWord_append, wordAct_cons, wordAct_nil]
  rw [(cupFEImage_of_cut k hL hcut).1, (cupFEImage_of_cut k hL hcut).2, w₁, w₂, weightLabels,
    if_pos h₀, show eraseZeros (labels lam) = eraseZeros (L ++ [a, b + 1] ++ R) by rw [hcut]; simp]
  exact ⟨Submodule.smul_mem _ _ (cupFEFoam_mem _ _ _ _ ha hb),
    Submodule.smul_mem _ _ (capFEFoam_mem _ _ _ _ ha hb)⟩

/-- The foams of the cup and cap at `E_i F_i` go between their ladders. -/
theorem capEFImage_mem {i : Fin (m - 1)} (h : WordBounded n [(1, i), (-1, i)] lam) :
    generatorFoam k (Gen.lunit i lam) ∈ foamCells k n (weightLabels n lam) []
        (rungWord n ([(1, i)] ++ [(-1, i)]) lam) ∧
      generatorFoam k (Gen.counit i lam) ∈ foamCells k n (weightLabels n lam)
        (rungWord n ([(1, i)] ++ [(-1, i)]) lam) [] := by
  have h₀ : IsBounded n lam := h.source
  have h₁ : IsBounded n (act (glRoot m) (-1, i) lam) := h.1.2
  have h₂ : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, i) lam)) := h.2
  obtain ⟨L, a, b, R, hcut, hL, ha, hb⟩ := exists_cut_neg i h₀ h₁
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hL hcut h₀ h₁
  obtain ⟨w₂, -⟩ := rungWord_of_cut hL d₁ h₁ h₂
  simp only [rungWord_append, wordAct_cons, wordAct_nil]
  rw [(capEFImage_of_cut k hL hcut).1, (capEFImage_of_cut k hL hcut).2, w₁, w₂, weightLabels,
    if_pos h₀, show eraseZeros (labels lam) = eraseZeros (L ++ [a + 1, b] ++ R) by rw [hcut]; simp]
  exact ⟨Submodule.smul_mem _ _ (cupEFFoam_mem _ _ _ _ ha hb),
    Submodule.smul_mem _ _ (capEFFoam_mem _ _ _ _ ha hb)⟩

/-- The foam of a generator goes between its ladders. -/
theorem foamationImage_mem
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (hd : WordBounded n (g.dom leftDom) (g.reg leftReg))
    (hc : WordBounded n (g.cod leftCod) (g.reg leftReg)) :
    generatorFoam k g ∈ foamCells k n (weightLabels n (g.reg leftReg))
      (rungWord n (g.dom leftDom) (g.reg leftReg))
      (rungWord n (g.cod leftCod) (g.reg leftReg)) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact dotImage_mem hd
  · exact crossImage_mem hd hc
  · exact (cupFEImage_mem hc).1
  · exact (capEFImage_mem hd).2
  · exact (capEFImage_mem hc).1
  · exact (cupFEImage_mem hd).2

section Closure

variable {reg : G → Fin m → ℤ}

/-- **The foam of a combination of diagrams goes between the ladders of its words.** -/
theorem genFoam_mem
    (hw : ∀ g mu, wordAct (act (glRoot m)) (dom g) mu = wordAct (act (glRoot m)) (cod g) mu)
    (himg : ∀ g, WordBounded n (dom g) (reg g) → WordBounded n (cod g) (reg g) →
      img g ∈ foamCells k n (weightLabels n (reg g)) (rungWord n (dom g) (reg g))
        (rungWord n (cod g) (reg g)))
    {x y : List (Letter (Fin (m - 1)))} {γ : PreCell k (Letter (Fin (m - 1))) G}
    (hγ : γ ∈ cells k (act (glRoot m)) reg dom cod lam x y) :
    genFoam n k dom cod img lam γ ∈ foamCells k n (weightLabels n lam) (rungWord n x lam)
      (rungWord n y lam) := by
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨d, hd, rfl⟩ := hγ
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using one_mem_cells (k := k) (act := webAct n) (reg := FoamGen.reg)
        (dom := FoamGen.dom) (cod := FoamGen.cod) (weightLabels n lam) (rungWord n x lam)
    | cons l d ih =>
      obtain ⟨hr, -, rfl, hd⟩ := hd
      rw [List.map_cons, List.prod_cons, map_mul]
      refine mul_mem_cells ?_ (ih hd)
      rw [genFoam_ι]
      split_ifs with h
      swap
      · exact zero_mem _
      obtain ⟨hv, hd⟩ := (Translation.good_append _ _).1 h.1
      obtain ⟨-, hc⟩ := (Translation.good_append _ _).1 h.2
      rw [← hr] at hd hc
      refine whisk_mem _ _ (himg _ hd hc) ?_ ?_ ?_
      · rw [wordAct_rungWord_of_bounded hv, hr]
      · simp only [List.append_assoc, rungWord_append, wordAct_append, hr]
      · simp only [List.append_assoc, rungWord_append, wordAct_append, hr, hw]
  | zero => simp
  | add γ δ _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c γ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- Writing words on both sides, of which the lower one passes bounded weights, commutes with
taking foams. -/
theorem genFoam_whisk
    (hw : ∀ g mu, wordAct (act (glRoot m)) (dom g) mu = wordAct (act (glRoot m)) (cod g) mu)
    {x y p q : List (Letter (Fin (m - 1)))} {γ : PreCell k (Letter (Fin (m - 1))) G}
    (hq : WordBounded n q lam)
    (hγ : γ ∈ cells k (act (glRoot m)) reg dom cod (wordAct (act (glRoot m)) q lam) x y) :
    genFoam n k dom cod img lam (whisk k p q γ) =
      whisk k (rungWord n p (wordAct (act (glRoot m)) (x ++ q) lam)) (rungWord n q lam)
        (genFoam n k dom cod img (wordAct (act (glRoot m)) q lam) γ) := by
  classical
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨d, hd, rfl⟩ := hγ
    induction d generalizing x with
    | nil => simp
    | cons l d ih =>
      obtain ⟨hr, -, rfl, hd⟩ := hd
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, map_mul, map_mul, ih hd, whisk_ι,
        genFoam_ι, genFoam_ι]
      simp only [List.append_assoc, wordAct_append, hw]
      congr 1
      simp only [← List.append_assoc, WordBounded, Translation.good_append q, hq, true_and]
      split_ifs
      · simp only [whisk_whisk, rungWord_append]
      · exact (map_zero _).symm
  | zero => simp
  | add γ δ _ _ ih ih' => simp only [map_add, ih, ih']
  | smul c γ _ ih => simp only [map_smul, ih]

end Closure

/-- The foam of a combination of diagrams of the categorified quantum group goes between the
ladders of its words. -/
theorem diagramFoam_mem {x y : List (Letter (Fin (m - 1)))} {γ : GlCell k m}
    (hγ : γ ∈ glCells k lam x y) :
    diagramFoam n k lam γ ∈ foamCells k n (weightLabels n lam) (rungWord n x lam)
      (rungWord n y lam) :=
  genFoam_mem wordAct_dom_eq_cod foamationImage_mem hγ

/-- Writing words on both sides of a diagram of the categorified quantum group, of which the
lower one passes bounded weights, commutes with taking foams. -/
theorem diagramFoam_whisk {x y p q : List (Letter (Fin (m - 1)))} {γ : GlCell k m}
    (hq : WordBounded n q lam) (hγ : γ ∈ glCells k (wordAct (act (glRoot m)) q lam) x y) :
    diagramFoam n k lam (whisk k p q γ) =
      whisk k (rungWord n p (wordAct (act (glRoot m)) (x ++ q) lam)) (rungWord n q lam)
        (diagramFoam n k (wordAct (act (glRoot m)) q lam) γ) :=
  genFoam_whisk wordAct_dom_eq_cod hq hγ

/-- The foam of one layer of diagrams of the categorified quantum group goes between the ladders
of its words. -/
theorem diagramFoam_ι_mem (n : ℕ) (k : Type u) [CommRing k] (lam : Fin m → ℤ)
    (u v : List (Letter (Fin (m - 1))))
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (h : g.reg leftReg = wordAct (act (glRoot m)) v lam) :
    diagramFoam n k lam (FreeAlgebra.ι k (u, g, v)) ∈ foamCells k n (weightLabels n lam)
      (rungWord n (u ++ g.dom leftDom ++ v) lam) (rungWord n (u ++ g.cod leftCod ++ v) lam) :=
  diagramFoam_mem (ι_mem_cells ⟨h, (by simp only [wordAct_dom_eq_cod]), rfl, rfl⟩)

end FoamCat
