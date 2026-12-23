/-
Foams that come from diagrams of the categorified quantum group of gl_m.
-/
import Canon.Lemmas.FoamCategories.Foamation.GenFoamIdeal
import Canon.Lemmas.FoamCategories.Foamation.LeftAdjoint
import Canon.Lemmas.FoamCategories.Sideways.RungAdjoint

/-!
# Foams of diagrams

A foam between the ladders of two words comes from a diagram if it is congruent to the foam of a
diagram between the words.  This is kept by sums, composites and writing words on both sides, and
contains the units and counits of both adjunctions of the ladders of upward words.

* `FoamCat.FromDiagram`: the property.
* `FoamCat.FromDiagram.mul`, `FoamCat.FromDiagram.whisk`: its closure.
* `FoamCat.reverseWord`: the word back.
* `FoamCat.exists_adjunctions_fromDiagram`: the two adjunctions of an upward word.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

variable (k n) in
/-- The foam `ρ` between the ladders of the words `x` and `y` from `lam` is congruent to the foam
of a diagram between these words. -/
def FromDiagram (lam : Fin m → ℤ) (x y : List (Letter (Fin (m - 1)))) (ρ : FoamCell k) : Prop :=
  ∃ γ ∈ glCells k lam x y, FoamEq k n (weightLabels n lam) (rungWord n x lam) (rungWord n y lam)
    ρ (diagramFoam n k lam γ)

namespace FromDiagram

variable {lam : Fin m → ℤ} {x y z : List (Letter (Fin (m - 1)))} {ρ σ : FoamCell k}

/-- The foam of a diagram comes from it. -/
theorem of_mem {γ : GlCell k m} (h : γ ∈ glCells k lam x y) :
    FromDiagram k n lam x y (diagramFoam n k lam γ) :=
  ⟨γ, h, .refl _⟩

/-- Congruent foams come from the same diagrams. -/
theorem congr (h : FromDiagram k n lam x y ρ) (e : FoamEq k n (weightLabels n lam)
    (rungWord n x lam) (rungWord n y lam) σ ρ) : FromDiagram k n lam x y σ :=
  let ⟨γ, hγ, e'⟩ := h
  ⟨γ, hγ, e.trans e'⟩

/-- The identity. -/
theorem one : FromDiagram k n lam x x 1 :=
  ⟨1, one_mem_cells _ _, by rw [map_one]⟩

/-- Sums. -/
theorem add (h : FromDiagram k n lam x y ρ) (h' : FromDiagram k n lam x y σ) :
    FromDiagram k n lam x y (ρ + σ) :=
  let ⟨γ, hγ, e⟩ := h
  let ⟨δ, hδ, e'⟩ := h'
  ⟨γ + δ, add_mem hγ hδ, by rw [map_add]; exact e.add e'⟩

/-- Multiples. -/
theorem smul (r : k) (h : FromDiagram k n lam x y ρ) : FromDiagram k n lam x y (r • ρ) :=
  let ⟨γ, hγ, e⟩ := h
  ⟨r • γ, Submodule.smul_mem _ r hγ, by rw [map_smul]; exact e.smul r⟩

/-- Zero. -/
theorem zero : FromDiagram k n lam x y (0 : FoamCell k) :=
  ⟨0, zero_mem _, by rw [map_zero]⟩

/-- Vertical composites. -/
theorem mul (h : FromDiagram k n lam x y ρ) (h' : FromDiagram k n lam y z σ) :
    FromDiagram k n lam x z (ρ * σ) :=
  let ⟨γ, hγ, e⟩ := h
  let ⟨δ, hδ, e'⟩ := h'
  ⟨γ * δ, mul_mem_cells hγ hδ, by
    rw [map_mul]
    exact e.mul (e.symm.mem_cells (diagramFoam_mem hγ)) e'
      (e'.symm.mem_cells (diagramFoam_mem hδ))⟩

/-- Powers of an endomorphism. -/
theorem pow (h : FromDiagram k n lam x x ρ) : ∀ j : ℕ, FromDiagram k n lam x x (ρ ^ j)
  | 0 => by rw [pow_zero]; exact one
  | j + 1 => by rw [pow_succ]; exact (h.pow j).mul h

/-- Words on both sides, the lower one through bounded weights. -/
theorem whisk (p q : List (Letter (Fin (m - 1)))) (hq : WordBounded n q lam)
    (hxy : wordAct (act (glRoot m)) x (wordAct (act (glRoot m)) q lam) =
      wordAct (act (glRoot m)) y (wordAct (act (glRoot m)) q lam))
    (h : FromDiagram k n (wordAct (act (glRoot m)) q lam) x y ρ) :
    FromDiagram k n lam (p ++ x ++ q) (p ++ y ++ q)
      (PresentedBicategory.whisk k (rungWord n p (wordAct (act (glRoot m)) (x ++ q) lam))
        (rungWord n q lam) ρ) := by
  obtain ⟨γ, hγ, e⟩ := h
  refine ⟨PresentedBicategory.whisk k p q γ, PresentedBicategory.whisk_mem_cells p q hγ, ?_⟩
  rw [diagramFoam_whisk hq hγ]
  refine e.whisk _ _ (wordAct_rungWord_of_bounded hq) ?_ ?_
  · simp [rungWord_append, wordAct_append]
  · simp [rungWord_append, wordAct_append, hxy]

end FromDiagram

/-- The word back along `x`. -/
def reverseWord (x : List (Letter (Fin (m - 1)))) : List (Letter (Fin (m - 1))) :=
  (x.map fun l => (-l.1, l.2)).reverse

/-- The word back of a word with one more letter. -/
theorem reverseWord_cons (l : Letter (Fin (m - 1))) (x : List (Letter (Fin (m - 1)))) :
    reverseWord (l :: x) = reverseWord x ++ [(-l.1, l.2)] := by
  simp [reverseWord]

/-- The word back returns. -/
theorem wordAct_reverseWord : ∀ (x : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ),
    wordAct (act (glRoot m)) (reverseWord x) (wordAct (act (glRoot m)) x lam) = lam
  | [], _ => rfl
  | l :: x, lam => by
    rw [reverseWord_cons, wordAct_append, wordAct_cons, wordAct_nil, wordAct_cons]
    convert wordAct_reverseWord x lam using 2
    simp [act]

/-- The two adjunctions of a rung of `E` with units and counits that come from diagrams. -/
theorem exists_adjunctions_rung (i : Fin (m - 1)) {lam : Fin m → ℤ} (h : IsBounded n lam)
    (h' : IsBounded n (act (glRoot m) (1, i) lam)) :
    ∃ L a b R, labels lam = L ++ a :: (b + 1) :: R ∧ L.length = (i : ℕ) ∧
      IsWebAdjoint k n (weightLabels n lam) (weightLabels n (act (glRoot m) (1, i) lam))
        (rungWord n [(1, i)] lam) (rungWord n [(-1, i)] (act (glRoot m) (1, i) lam))
        (cupFEFoam k L a b R) (capEFFoam k L a b R) ∧
      IsWebAdjoint k n (weightLabels n (act (glRoot m) (1, i) lam)) (weightLabels n lam)
        (rungWord n [(-1, i)] (act (glRoot m) (1, i) lam)) (rungWord n [(1, i)] lam)
        (cupEFFoam k L a b R) (capFEFoam k L a b R) ∧
      FromDiagram k n lam [] [(-1, i), (1, i)] (cupFEFoam k L a b R) ∧
      FromDiagram k n (act (glRoot m) (1, i) lam) [(1, i), (-1, i)] [] (capEFFoam k L a b R) ∧
      FromDiagram k n (act (glRoot m) (1, i) lam) [] [(1, i), (-1, i)] (cupEFFoam k L a b R) ∧
      FromDiagram k n lam [(-1, i), (1, i)] [] (capFEFoam k L a b R) := by
  obtain ⟨L, a, b, R, hd, hi, ha, hb⟩ := exists_cut i h h'
  obtain ⟨w, hl⟩ := rungWord_of_cut hi hd h h'
  have back : act (glRoot m) ((-1 : ℤˣ), i) (act (glRoot m) (1, i) lam) = lam := by simp [act]
  obtain ⟨w', -⟩ := rungWord_of_cut_neg (n := n) hi hl h' (by rw [back]; exact h)
  have o₁ : weightLabels n lam = some (eraseZeros (L ++ [a, b + 1] ++ R)) := by
    rw [weightLabels, if_pos h, hd]; simp
  have o₂ : weightLabels n (act (glRoot m) (1, i) lam) =
      some (eraseZeros (L ++ [a + 1, b] ++ R)) := by
    rw [weightLabels, if_pos h', hl]; simp
  refine ⟨L, a, b, R, hd, hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o₁, o₂, w, w']
    exact isWebAdjoint_rung L a b R ha hb
  · rw [o₁, o₂, w, w']
    exact isWebAdjoint_rung_left L a b R ha hb
  · have e := cupFEImage_of_cut (k := k) hi hd
    refine ((FromDiagram.of_mem (n := n) (KacMoody.gen_unit_mem_cells (k := k)
      (α := glRoot m) lam [] i [])).smul ((-1 : k) ^ b)).congr ?_
    rw [gen, diagramFoam_ι, wordAct_nil, if_pos ⟨by simp [Gen.unit, Gen.dom]; exact h,
      by simpa [Gen.unit, Gen.cod, Translation.Good, back] using And.intro (And.intro h h') h⟩,
      e.1]
    simp [rungWord, smul_smul, ← mul_pow, FoamEq.refl]
  · have e := capEFImage_of_cut (k := k) hi hl
    refine ((FromDiagram.of_mem (n := n) (KacMoody.gen_counit_mem_cells (k := k)
      (α := glRoot m) (act (glRoot m) (1, i) lam) [] i [])).smul ((-1 : k) ^ b)).congr ?_
    rw [gen, diagramFoam_ι, wordAct_nil, if_pos ⟨by
      simpa [Gen.counit, Gen.dom, Translation.Good, back] using And.intro (And.intro h' h) h',
      by
        simp only [Gen.counit, Gen.cod, List.append_nil]; exact h'⟩, e.1]
    simp [rungWord, smul_smul, ← mul_pow, FoamEq.refl]
  · have e := capEFImage_of_cut (k := k) hi hl
    refine ((FromDiagram.of_mem (n := n) (KacMoody.gen_lunit_mem_cells (k := k)
      (α := glRoot m) (act (glRoot m) (1, i) lam) [] i [])).smul
        (((glBubble k m (act (glRoot m) (1, i) lam) i)⁻¹ : kˣ) : k)).congr ?_
    rw [gen, diagramFoam_ι, wordAct_nil, if_pos ⟨by
      simp only [Gen.lunit, Gen.extra, leftDom, Gen.dom, List.append_nil]
      exact h', by
      simpa [Gen.lunit, Gen.extra, leftCod, Gen.cod, Translation.Good, back]
        using And.intro (And.intro h' h) h'⟩, e.2]
    simp [rungWord, smul_smul, FoamEq.refl]
  · have e := cupFEImage_of_cut (k := k) hi hd
    refine ((FromDiagram.of_mem (n := n) (KacMoody.gen_lcounit_mem_cells (k := k)
      (α := glRoot m) lam [] i [])).smul (((glBubble k m lam i)⁻¹ : kˣ) : k)).congr ?_
    rw [gen, diagramFoam_ι, wordAct_nil, if_pos ⟨by
      simpa [Gen.lcounit, Gen.extra, leftDom, Gen.dom, Translation.Good, back]
        using And.intro (And.intro h h') h,
      by simp [Gen.lcounit, Gen.extra, leftCod, Gen.cod]; exact h⟩, e.2]
    simp [rungWord, smul_smul, FoamEq.refl]

/-- The ladder back along an upward word through bounded weights is adjoint to it on both sides
by units and counits that come from diagrams, the first of them homogeneous. -/
theorem exists_adjunctions_fromDiagram : ∀ {x : List (Letter (Fin (m - 1)))} {lam : Fin m → ℤ},
    (∀ l ∈ x, l.1 = 1) → WordBounded n x lam →
    WordBounded n (reverseWord x) (wordAct (act (glRoot m)) x lam) ∧
      ∃ η ε η' ε' : FoamCell k,
        IsWebAdjoint k n (weightLabels n lam) (weightLabels n (wordAct (act (glRoot m)) x lam))
          (rungWord n x lam) (rungWord n (reverseWord x) (wordAct (act (glRoot m)) x lam)) η ε ∧
        IsWebAdjoint k n (weightLabels n (wordAct (act (glRoot m)) x lam)) (weightLabels n lam)
          (rungWord n (reverseWord x) (wordAct (act (glRoot m)) x lam)) (rungWord n x lam) η' ε' ∧
        FromDiagram k n lam [] (reverseWord x ++ x) η ∧
        FromDiagram k n (wordAct (act (glRoot m)) x lam) (x ++ reverseWord x) [] ε ∧
        FromDiagram k n (wordAct (act (glRoot m)) x lam) [] (x ++ reverseWord x) η' ∧
        FromDiagram k n lam (reverseWord x ++ x) [] ε' ∧ ∃ d, FoamHomogeneous.IsDeg η d
  | [], lam, _, h => by
    have hI : IsWebAdjoint k n (weightLabels n lam) (weightLabels n lam) [] [] 1 1 :=
      ⟨rfl, rfl, one_mem_cells _ _, one_mem_cells _ _, by simp [FoamEq], by simp [FoamEq]⟩
    exact ⟨h, 1, 1, 1, 1, hI, hI, .one, .one, .one, .one, 0, FoamHomogeneous.isDeg_one⟩
  | (e, i) :: x, lam, hx, h => by
    obtain rfl : e = 1 := hx _ (List.mem_cons_self ..)
    obtain ⟨hb, η, ε, η', ε', hA, hA', hη, hε, hη', hε', d, hd⟩ :=
      exists_adjunctions_fromDiagram (fun l hl => hx l (List.mem_cons_of_mem _ hl)) h.1
    set mu := wordAct (act (glRoot m)) x lam with hmu
    set nu := act (glRoot m) (1, i) mu with hnu
    have hn : wordAct (act (glRoot m)) ((1, i) :: x) lam = nu := by rw [wordAct_cons]
    have back : act (glRoot m) ((-1 : ℤˣ), i) nu = mu := by simp [hnu, act]
    obtain ⟨L, a, b, R, -, -, r₁, r₂, g₁, g₂, g₃, g₄⟩ :=
      exists_adjunctions_rung (k := k) i hb.source h.2
    have hm : WordBounded n [((-1 : ℤˣ), i)] nu := ⟨h.2, by rw [wordAct_nil, back]; exact hb.source⟩
    have hr : rungWord n (reverseWord ((1, i) :: x)) nu =
        rungWord n (reverseWord x) mu ++ rungWord n [(-1, i)] nu := by
      rw [reverseWord_cons, rungWord_append, wordAct_cons, wordAct_nil, back]
    have hw : rungWord n ((1, i) :: x) lam = rungWord n [(1, i)] mu ++ rungWord n x lam :=
      rungWord_append_of_eq n (v := [(1, i)]) (w := x) hmu.symm
    have hxmu : wordAct (act (glRoot m)) (reverseWord x) mu = lam := wordAct_reverseWord x lam
    rw [hn]
    refine ⟨?_, η * whisk k (rungWord n (reverseWord x) mu) (rungWord n x lam)
        (cupFEFoam k L a b R),
      whisk k (rungWord n [(1, i)] mu) (rungWord n [(-1, i)] nu) ε * capEFFoam k L a b R,
      cupEFFoam k L a b R *
        whisk k (rungWord n [(1, i)] mu) (rungWord n [(-1, i)] nu) η',
      whisk k (rungWord n (reverseWord x) mu) (rungWord n x lam) (capFEFoam k L a b R) * ε',
      ?_, ?_, ?_, ?_, ?_, ?_, _, FoamHomogeneous.isDeg_mul hd
        (FoamHomogeneous.isDeg_whisk _ _ (isDeg_cupsCaps ..).2.2.1)⟩
    · rw [reverseWord_cons, WordBounded, Translation.good_append]
      exact ⟨hm, by rw [wordAct_cons, wordAct_nil, back]; exact hb⟩
    · rw [hw, hr]; exact hA.comp r₁
    · rw [hw, hr]; exact r₂.comp hA'
    · refine hη.mul ?_
      have e := g₁.whisk (reverseWord x) x h.1
        (by rw [← hmu]; simp only [wordAct_cons, wordAct_nil, ← hnu, back])
      simpa [reverseWord_cons, ← hmu, wordAct_append] using e
    · refine FromDiagram.mul ?_ g₂
      have e := FromDiagram.whisk (x := x ++ reverseWord x) (y := []) [(1, i)] [(-1, i)] hm
        (by simp [wordAct_append, wordAct_reverseWord, back, hmu])
        (by rw [wordAct_cons, wordAct_nil, back]; exact hε)
      simpa [reverseWord_cons, wordAct_append, back, hxmu, ← hmu] using e
    · refine g₃.mul ?_
      show FromDiagram k n nu _ _ _
      have e := FromDiagram.whisk (x := []) (y := x ++ reverseWord x) [(1, i)] [(-1, i)] hm
        (by simp [wordAct_append, wordAct_reverseWord, back, hmu])
        (by rw [wordAct_cons, wordAct_nil, back]; exact hη')
      simpa [reverseWord_cons, wordAct_append, back, hxmu, ← hmu] using e
    · refine FromDiagram.mul ?_ hε'
      have e := g₄.whisk (reverseWord x) x h.1
        (by rw [← hmu]; simp only [wordAct_cons, wordAct_nil, ← hnu, back])
      simpa [reverseWord_cons, ← hmu, wordAct_append, back] using e

end FoamCat
