/-
The foams on the sheets of a sequence are their decorations.
-/
import Canon.Lemmas.FurtherTheory.Foam.SchurSheets
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.ThinDots
import Canon.Lemmas.FurtherTheory.FoamCategories.SchurBlisters
import Canon.Lemmas.FoamCategories.BulletClosed.Scalars

/-!
# The foams on the sheets of a sequence

* `FurtherTheory.facetDecor_mem_schurSpan`: the Schur functions span the decorations of a sheet.
* `FurtherTheory.decoratedSheets`: the combinations of products of decorations of single sheets.
* `FurtherTheory.exists_decoratedSheets`: every foam from the identity web of a sequence to itself
  equals one of these.
* `FurtherTheory.exists_decoration`: every foam from a strand to itself equals a decoration of the
  sheet on it.
-/

universe u

open PresentedBicategory KacMoody MvPolynomial TensorProduct

noncomputable section

namespace FurtherTheory

open FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

variable (k n) in
/-- The combinations of foams on an `a`-sheet that are, modulo the relations, combinations of Schur
functions on it. -/
def schurSpan (L : List ℕ) (a : ℕ) (R : List ℕ) : Submodule k (FoamCell k) :=
  Submodule.span k {m | ∃ l : List ℕ, l.Pairwise (· > ·) ∧ l.length = a ∧ m = schurSheet k L l R} ⊔
    ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
      (some (eraseZeros (L ++ [a] ++ R))) [] []

variable {L R : List ℕ} {a : ℕ} {m m' : FoamCell k}

/-- A foam equal to a combination of Schur functions. -/
theorem mem_schurSpan_of_foamEq (h : FoamEq k n (some (eraseZeros (L ++ [a] ++ R))) [] [] m m')
    (hm : m' ∈ schurSpan k n L a R) : m ∈ schurSpan k n L a R := by
  have e := add_mem (Submodule.mem_sup_right h) hm
  rwa [sub_add_cancel] at e

/-- A sheet with a Schur function. -/
theorem schurSheet_mem_schurSpan {l : List ℕ} (h : l.Pairwise (· > ·)) :
    schurSheet k L l R ∈ schurSpan k n L l.length R :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨l, h, rfl, rfl⟩)

/-- Blisters with dots on their front edge and a combination of Schur functions at the back. -/
theorem dotBlister_mem_schurSpan (h : a + 1 ≤ n) (d : ℕ) (hm : m ∈ schurSpan k n L a (1 :: R)) :
    blisterFoam L a 1 R (pieceCell k (L ++ [a]) (.dot 1 0) R ^ d * m) ∈
      schurSpan k n L (a + 1) R := by
  have hD : pieceCell k (L ++ [a]) (.dot 1 0) R ^ d ∈
      foamCells k n (some (eraseZeros (L ++ [a, 1] ++ R))) [] [] := by
    simpa using pow_mem_cells (pieceCell_dot_mem (k := k) (n := n) (L ++ [a]) 1 0 R) d
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hm
  have hadd : ∀ X Y : FoamCell k, blisterFoam L a 1 R (X + Y) =
      blisterFoam L a 1 R X + blisterFoam L a 1 R Y := fun X Y => by
    simp [blisterFoam, mul_add, add_mul]
  rw [mul_add, hadd]
  refine add_mem ?_ (Submodule.mem_sup_right ?_)
  · clear hm hy y
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl, rfl⟩ := hx
      obtain ⟨h₀, h₁⟩ := dotBlister_insert (k := k) (n := n) L d hl R h
      by_cases hd : d ∈ l
      · exact mem_schurSpan_of_foamEq (h₀ hd) (zero_mem _)
      · obtain ⟨l', hl', hlen, -, ε, -, e⟩ := h₁ hd
        exact mem_schurSpan_of_foamEq e
          (Submodule.smul_mem _ _ (hlen ▸ schurSheet_mem_schurSpan hl'))
    | zero => simp [blisterFoam_zero]
    | add x y _ _ hx hy => rw [mul_add, hadd]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm, blisterFoam_smul]; exact Submodule.smul_mem _ _ hx
  · have hy' : FoamEq k n (some (eraseZeros (L ++ [a, 1] ++ R))) [] [] y 0 := by
      simpa [FoamEq] using hy
    have e := FoamEq.blisterFoam (L := L) (R := R) (a := a) (b := 1) h (FoamEq.mul_left hD hy')
    simpa [FoamEq, blisterFoam_zero] using e

/-- **The Schur functions span the decorations** of a sheet. -/
theorem facetDecor_mem_schurSpan : ∀ (a : ℕ) (L R : List ℕ) (P : MvPolynomial (Fin a) k), a ≤ n →
    facetDecor k L a R P ∈ schurSpan k n L a R
  | 0, L, R, P, _ => by
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) P
    have h : schurSheet k L [] R = 1 :=
      (congrArg _ (columnSchur_of_isEmpty ..)).trans (facetDecor_one ..)
    have e := Submodule.smul_mem _ c (schurSheet_mem_schurSpan (k := k) (n := n) (L := L) (R := R)
      (l := []) (by simp))
    rw [h] at e
    have e' : facetDecor k L 0 R (C c) = c • 1 := by
      simpa using facetDecor_monomial (k := k) L 0 R 0 c
    rw [e']
    exact e
  | a + 1, L, R, P, h => by
    have hD : ∀ d, pieceCell k (L ++ [a]) (.dot 1 0) R ^ d ∈
        foamCells k n (some (eraseZeros (L ++ [a, 1] ++ R))) [] [] := fun d => by
      simpa using pow_mem_cells (pieceCell_dot_mem (k := k) (n := n) (L ++ [a]) 1 0 R) d
    have hP := facetDecor_mem (k := k) (n := n) L (a + 1) R P
    have e₁ := (blisterFoam_top_front (k := k) L a R h).symm.mul_right hP
    have e₂ := blisterFoam_mul_out h (hD a) hP (foamEq_dot_migration a L R 1 P)
    rw [one_mul] at e₁
    refine mem_schurSpan_of_foamEq (e₁.trans e₂.symm) ?_
    have hadd : ∀ X Y : FoamCell k, blisterFoam L a 1 R (X + Y) =
        blisterFoam L a 1 R X + blisterFoam L a 1 R Y := fun X Y => by
      simp [blisterFoam, mul_add, add_mul]
    generalize splitSymmetric k a 1 P = s
    induction s using TensorProduct.induction_on with
    | zero => simp [blisterFoam_zero]
    | add s t hs ht => rw [map_add, mul_add, hadd]; exact add_mem hs ht
    | tmul f g =>
      induction g using MvPolynomial.induction_on' with
      | add g g' hg hg' => rw [tmul_add, map_add, mul_add, hadd]; exact add_mem hg hg'
      | monomial e c =>
        have hf := facetDecor_mem_schurSpan a L (1 :: R) f (by omega)
        have hf' : facetDecor k L a (1 :: R) f ∈
            foamCells k n (some (eraseZeros (L ++ [a, 1] ++ R))) [] [] := by
          simpa using facetDecor_mem (k := k) (n := n) L a (1 :: R) f
        have key := dotBlister_mem_schurSpan (R := R) h (a + e 0) hf
        have e₃ : pairDecor L R a 1 (f ⊗ₜ monomial e c) =
            c • (facetDecor k L a (1 :: R) f * pieceCell k (L ++ [a]) (.dot 1 0) R ^ e 0) := by
          simp [pairDecor, facetDecor_one_strand_monomial]
        rw [e₃, mul_smul_comm, blisterFoam_smul]
        refine Submodule.smul_mem _ _ (mem_schurSpan_of_foamEq ?_ key)
        rw [pow_add, mul_assoc]
        exact FoamEq.blisterFoam h (FoamEq.mul_left (hD a) (FoamEq.comm_of_endo hf' (hD (e 0))))

/-- The exponents of the empty partition. -/
theorem schurSheet_range (L R : List ℕ) (a : ℕ) :
    (List.range a).reverse.Pairwise (· > ·) ∧ schurSheet k L (List.range a).reverse R = 1 := by
  have hp : (List.range a).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.2 (List.pairwise_lt_range (n := a))
  refine ⟨hp, ?_⟩
  have h0 : ∀ i, expPart (List.range a).reverse i = 0 := fun i => by
    simp [expPart]
  rw [schurSheet, columnSchur_colLengths_congr (w := 0) _ (expPart_le hp) (fun i => (h0 i).le),
    columnSchur_of_isEmpty, facetDecor_one]

/-- A blister with dots on its front edge is a decoration. -/
theorem exists_blister_front (L : List ℕ) (R : List ℕ) {a : ℕ} (h : a + 1 ≤ n) (d : ℕ) :
    ∃ P : MvPolynomial (Fin (a + 1)) k, FoamEq k n (some (eraseZeros (L ++ [a + 1] ++ R))) [] []
      (blisterFoam L a 1 R (pieceCell k (L ++ [a]) (.dot 1 0) R ^ d))
      (facetDecor k L (a + 1) R P) := by
  obtain ⟨hp, h1⟩ := schurSheet_range (k := k) L (1 :: R) a
  obtain ⟨h₀, h₁⟩ := dotBlister_insert (k := k) (n := n) L d hp R (by simpa using h)
  simp only [dotBlister, h1, List.length_reverse, List.length_range, mul_one] at h₀ h₁
  by_cases hd : d ∈ (List.range a).reverse
  · exact ⟨0, by simpa [facetDecor] using h₀ hd⟩
  · obtain ⟨l', hl', hlen, -, ε, -, e⟩ := h₁ hd
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin (a + 1)) k,
        schurSheet k L l' R = facetDecor k L (a + 1) R P := by rw [← hlen]; exact ⟨_, rfl⟩
    exact ⟨ε • P, e.trans (FoamEq.of_eq (by rw [hP, facetDecor_smul]))⟩

/-- A blister with dots on its back edge is a decoration. -/
theorem exists_blister_back (L : List ℕ) (R : List ℕ) {b : ℕ} (h : b + 1 ≤ n) (d : ℕ) :
    ∃ P : MvPolynomial (Fin (b + 1)) k, FoamEq k n (some (eraseZeros (L ++ [b + 1] ++ R))) [] []
      (blisterFoam L 1 b R (pieceCell k L (.dot 1 0) (b :: R) ^ d))
      (facetDecor k L (b + 1) R P) := by
  obtain ⟨P, e⟩ := exists_blister_front (k := k) L R h d
  have e₀ := blisterFoam_back_eq_front (k := k) (n := n) L b R d (by omega)
  rw [Nat.add_comm 1 b] at e₀
  exact ⟨(-1 : k) ^ b • P, e₀.trans ((e.smul _).trans (FoamEq.of_eq (facetDecor_smul ..).symm))⟩

/-- The bubble of a rung on the uprights `a + 1`, `0` is a blister. -/
theorem bubble_eq_blister (L R : List ℕ) (a j : ℕ) :
    cupEFFoam k L a 0 R * whisk k [] (fRung L a 0 1) (dotFoam k L a 0 R) ^ j *
        capEFFoam k L a 0 R =
      blisterFoam L a 1 (0 :: R) (pieceCell k (L ++ [a]) (.dot 1 0) (0 :: R) ^ j) := by
  have h₁ : pieceCell k (L ++ [a]) (.zip 1 0) R = 1 := by simp [pieceCell, FoamPiece.labels]
  have h₂ : pieceCell k (L ++ [a]) (.unzip 1 0) R = 1 := by simp [pieceCell, FoamPiece.labels]
  simp [cupEFFoam, capEFFoam, dotFoam, fRung, placed, blisterFoam, whisk_whisk, map_pow, h₁, h₂,
    splitWord_eq_nil, mergeWord_eq_nil]

/-- The bubble of a rung on the uprights `0`, `b + 1` is a blister. -/
theorem bubble_eq_blister_back (L R : List ℕ) (b j : ℕ) :
    cupFEFoam k L 0 b R * whisk k (fRung L 0 b 1) [] (dotFoam k L 0 b R) ^ j *
        capFEFoam k L 0 b R =
      blisterFoam (L ++ [0]) 1 b R (pieceCell k (L ++ [0]) (.dot 1 0) (b :: R) ^ j) := by
  have h₁ : pieceCell k L (.zip 0 1) (b :: R) = 1 := by simp [pieceCell, FoamPiece.labels]
  have h₂ : pieceCell k L (.unzip 0 1) (b :: R) = 1 := by simp [pieceCell, FoamPiece.labels]
  simp [cupFEFoam, capFEFoam, dotFoam, fRung, placed, blisterFoam, whisk_whisk, map_pow, h₁, h₂,
    splitWord_eq_nil, mergeWord_eq_nil]

/-- Erased labels do not matter for the decorations of a sheet. -/
theorem facetDecor_congr_labels {L L' R R' : List ℕ} (hL : eraseZeros L = eraseZeros L')
    (hR : eraseZeros R = eraseZeros R') (a : ℕ) (P : MvPolynomial (Fin a) k) :
    facetDecor k L a R P = facetDecor k L' a R' P := by
  simp [facetDecor, pieceCell, hL, hR]

variable (k) in
/-- The combinations of products of decorations of single sheets, over the labels `l`. -/
def decoratedSheets (l : List ℕ) : Subalgebra k (FoamCell k) :=
  Algebra.adjoin k {m | ∃ L a R, ∃ P : MvPolynomial (Fin a) k,
    l = L ++ [a] ++ R ∧ m = facetDecor k L a R P}

/-- Decorated sheets are foams. -/
theorem mem_cells_of_mem_decoratedSheets {l : List ℕ} (h : m ∈ decoratedSheets k l) :
    m ∈ foamCells k n (some (eraseZeros l)) [] [] := by
  induction h using Algebra.adjoin_induction with
  | mem m hm =>
    obtain ⟨L, a, R, P, rfl, rfl⟩ := hm
    exact facetDecor_mem L a R P
  | algebraMap r => exact algebraMap_mem_cells _ _ r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem_cells hx hy

variable (k n) in
/-- The closed foams on the sheets `l` that equal a combination of decorated sheets. -/
def IsDecorated (l : List ℕ) (m : FoamCell k) : Prop :=
  ∃ σ ∈ decoratedSheets k (eraseZeros l), FoamEq k n (some (eraseZeros l)) [] [] m σ

namespace IsDecorated

variable {l : List ℕ} {x y : FoamCell k}

/-- A decoration of one sheet. -/
theorem of_facetDecor {P : MvPolynomial (Fin a) k} (ha : a ≠ 0)
    (h : FoamEq k n (some (eraseZeros (L ++ [a] ++ R))) [] [] m (facetDecor k L a R P)) :
    IsDecorated k n (L ++ [a] ++ R) m := by
  refine ⟨facetDecor k L a R P, Algebra.subset_adjoin ⟨eraseZeros L, a, eraseZeros R, P, ?_, ?_⟩, h⟩
  · simp [eraseZeros, ha]
  · exact facetDecor_congr_labels (eraseZeros_eraseZeros L).symm (eraseZeros_eraseZeros R).symm a P

/-- Equal foams. -/
theorem congr (e : FoamEq k n (some (eraseZeros l)) [] [] x y) (h : IsDecorated k n l y) :
    IsDecorated k n l x :=
  let ⟨σ, hσ, e'⟩ := h
  ⟨σ, hσ, e.trans e'⟩

/-- The identity. -/
theorem one : IsDecorated k n l 1 :=
  ⟨1, one_mem _, .refl _⟩

/-- Zero. -/
theorem zero : IsDecorated k n l (0 : FoamCell k) :=
  ⟨0, zero_mem _, .refl _⟩

/-- Sums. -/
theorem add (h : IsDecorated k n l x) (h' : IsDecorated k n l y) : IsDecorated k n l (x + y) :=
  let ⟨σ, hσ, e⟩ := h
  let ⟨τ, hτ, e'⟩ := h'
  ⟨σ + τ, add_mem hσ hτ, e.add e'⟩

/-- Multiples. -/
theorem smul (r : k) (h : IsDecorated k n l x) : IsDecorated k n l (r • x) :=
  let ⟨σ, hσ, e⟩ := h
  ⟨r • σ, Subalgebra.smul_mem _ hσ r, e.smul r⟩

/-- Composites. -/
theorem mul (hx : x ∈ foamCells k n (some (eraseZeros l)) [] [])
    (hy : y ∈ foamCells k n (some (eraseZeros l)) [] []) (h : IsDecorated k n l x)
    (h' : IsDecorated k n l y) : IsDecorated k n l (x * y) :=
  let ⟨σ, hσ, e⟩ := h
  let ⟨τ, hτ, e'⟩ := h'
  ⟨σ * τ, mul_mem hσ hτ, e.mul hx e' hy⟩

end IsDecorated

/-- The foams of the bubbles at a node with an empty upright are decorations of the sheet on the
other one. -/
theorem isDecorated_bubble {m : ℕ} {lam : Fin m → ℤ} (hB : IsBounded n lam) (i : Fin (m - 1))
    (h0 : lam (leftUpright i) = 0 ∨ lam (rightUpright i) = 0) (j : ℕ) :
    IsDecorated k n (labels lam) (diagramFoam n k lam (bubbleCW k (glRoot m) lam i j)) ∧
      IsDecorated k n (labels lam) (diagramFoam n k lam (bubbleCCW k (glRoot m) lam i j)) := by
  refine ⟨?_, ?_⟩
  · by_cases hb : WordBounded n [(1, i), (-1, i)] lam
    · obtain ⟨L, a, b, R, hcut, hL, han, -⟩ := exists_cut_neg i hb.1.1 hb.1.2
      obtain ⟨-, e₁, e₂, -⟩ := toNat_of_cut hL hcut
      obtain rfl : b = 0 := by omega
      obtain ⟨hw, hlab⟩ := rungWord_of_cut_neg hL hcut hb.1.1 hb.1.2
      obtain ⟨hc, hu⟩ := capEFImage_of_cut k hL hcut
      have hd := dotImage_of_cut k hL hlab
      have e₀ : diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.lunit i) []) =
          (glBubble k m lam i : k) • cupEFFoam k L a 0 R := by
        rw [gen, diagramFoam_ι, if_pos ⟨hB, hb⟩, wordAct_nil, hu]
        exact whisk_nil ..
      have e₁ : diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.counit i) []) =
          capEFFoam k L a 0 R := by
        rw [gen, diagramFoam_ι, if_pos ⟨hb, hB⟩, wordAct_nil, hc, pow_zero, one_smul]
        exact whisk_nil ..
      have e₂ : diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)]) =
          whisk k [] (fRung L a 0 1) (dotFoam k L a 0 R) := by
        rw [diagramFoam_gen_dot, if_pos hb, dotLayer, hw]
        exact congrArg _ hd
      rw [bubbleCW, map_mul, map_mul, map_pow, e₀, e₁, e₂, smul_mul_assoc, smul_mul_assoc,
        bubble_eq_blister, hcut, List.append_cons]
      obtain ⟨P, hP⟩ := exists_blister_front (k := k) (n := n) L (0 :: R) han j
      exact .smul _ (.of_facetDecor a.succ_ne_zero hP)
    · refine .congr (.of_eq ?_) .zero
      rw [bubbleCW, map_mul, map_mul, gen, diagramFoam_ι, if_neg (fun hc => hb (by
        simpa [Gen.lunit, Gen.extra, leftCod, Gen.cod] using hc.2)), zero_mul, zero_mul]
  · by_cases hb : WordBounded n [(-1, i), (1, i)] lam
    · obtain ⟨L, a, b, R, hcut, hL, -, hbn⟩ := exists_cut i hb.1.1 hb.1.2
      obtain ⟨-, e₁, e₂, -⟩ := toNat_of_cut hL hcut
      obtain rfl : a = 0 := by omega
      have e₀ : diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.lcounit i) []) =
          (glBubble k m lam i : k) • capFEFoam k L 0 b R := by
        rw [gen, diagramFoam_ι, if_pos ⟨hb, hB⟩, wordAct_nil, (cupFEImage_of_cut k hL hcut).2]
        exact whisk_nil ..
      have e₁ := dottedCupFoam_of_cut (k := k) hL hcut hb j
      rw [dottedCupFoam] at e₁
      rw [bubbleCCW, map_mul, e₁, e₀, smul_mul_assoc, mul_smul_comm, bubble_eq_blister_back, hcut]
      obtain ⟨P, hP⟩ := exists_blister_back (k := k) (n := n) (L ++ [0]) R hbn j
      have e := (IsDecorated.of_facetDecor b.succ_ne_zero hP).smul (glBubble k m lam i : k)
      simpa using e.smul ((-1 : k) ^ b)
    · refine .congr (.of_eq ?_) .zero
      rw [bubbleCCW, map_mul, map_mul, gen, diagramFoam_ι, if_neg (fun hc => hb (by
        simpa [Gen.unit, Gen.cod] using hc.2)), zero_mul, zero_mul]

/-- The foams of closed diagrams at a weight in which no two neighbouring entries are non-zero are
combinations of decorated sheets. -/
theorem isDecorated_diagramFoam [IsDomain k] {m : ℕ} {lam : Fin m → ℤ} (hB : IsBounded n lam)
    (h0 : ∀ i : Fin (m - 1), lam (leftUpright i) = 0 ∨ lam (rightUpright i) = 0) {γ : GlCell k m}
    (hγ : γ ∈ glCells k lam [] []) : IsDecorated k n (labels lam) (diagramFoam n k lam γ) := by
  have ho : weightLabels n lam = some (eraseZeros (labels lam)) := by rw [weightLabels, if_pos hB]
  let R : (Fin m → ℤ) → List (Letter (Fin (m - 1))) → List (Letter (Fin (m - 1))) →
      Set (GlCell k m) := fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪ extendedRel k
        (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y
  let P : Hom₂ k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
      [] [] → Prop := fun ξ => ∃ δ, ∃ hδ : δ ∈ glCells k lam [] [], ξ = Hom₂.mk R δ hδ ∧
    IsDecorated k n (labels lam) (diagramFoam n k lam δ)
  suffices hP : P (Hom₂.mk R γ hγ) by
    obtain ⟨δ, hδ, e, hs⟩ := hP
    have e' := foamEq_diagramFoam_of_mem_ideal (n := n) (Hom₂.mk_eq_mk_iff.1 e)
    rw [ho] at e'
    exact hs.congr e'
  refine endId_induction_U (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
    (Q := glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k) (a := lam)
    P ?_ ?_ ?_ ?_ ?_ ?_ (Hom₂.mk R γ hγ)
  · exact ⟨1, one_mem_cells _ _, rfl, by simpa using IsDecorated.one⟩
  · rintro _ _ ⟨δ, hδ, rfl, hs⟩ ⟨δ', hδ', rfl, hs'⟩
    exact ⟨δ + δ', add_mem hδ hδ', (Hom₂.mk_add hδ hδ').symm, by
      rw [map_add]; exact hs.add hs'⟩
  · rintro r _ ⟨δ, hδ, rfl, hs⟩
    exact ⟨r • δ, Submodule.smul_mem _ r hδ, (Hom₂.mk_smul r hδ).symm, by
      rw [map_smul]; exact hs.smul r⟩
  · rintro _ _ ⟨δ, hδ, rfl, hs⟩ ⟨δ', hδ', rfl, hs'⟩
    have hf : ∀ {δ}, δ ∈ glCells k lam [] [] → diagramFoam n k lam δ ∈
        foamCells k n (some (eraseZeros (labels lam))) [] [] := fun hδ => by
      have hg := diagramFoam_mem (k := k) (n := n) hδ
      rw [ho] at hg
      simpa only [rungWord] using hg
    refine ⟨δ * δ', mul_mem_cells hδ hδ', Hom₂.comp_mk (R := R) hδ hδ', ?_⟩
    rw [map_mul]
    exact hs.mul (hf hδ) (hf hδ') hs'
  · exact fun i j => ⟨_, _, rfl, (isDecorated_bubble hB i (h0 i) j).1⟩
  · exact fun i j => ⟨_, _, rfl, (isDecorated_bubble hB i (h0 i) j).2⟩

/-- In the slots of non-zero labels no two neighbours are non-zero. -/
theorem spreadSlots_eq_zero_or : ∀ {l : List ℕ}, (∀ a ∈ l, 0 < a) → ∀ i : ℕ,
    (spreadSlots l).getD i 0 = 0 ∨ (spreadSlots l).getD (i + 1) 0 = 0
  | [], _, i => by simp [spreadSlots]
  | a :: l, h, i => by
    have ha := h a (List.mem_cons_self ..)
    have hlen : (a :: List.replicate (2 * a - 1) 0).length = 2 * a := by simp; omega
    rw [spreadSlots_cons, ← List.cons_append]
    simp only [List.getD_eq_getElem?_getD]
    rcases lt_or_ge i (2 * a) with hi | hi
    · rcases i with _ | i
      · right
        rw [List.getElem?_append_left (by omega)]
        simp only [List.getElem?_cons_succ, List.getElem?_replicate]
        split_ifs <;> rfl
      · left
        rw [List.getElem?_append_left (by omega)]
        simp only [List.getElem?_cons_succ, List.getElem?_replicate]
        split_ifs <;> rfl
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen,
        Nat.sub_add_comm hi, ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
      exact spreadSlots_eq_zero_or (fun b hb => h b (List.mem_cons_of_mem _ hb)) (i - 2 * a)

/-- **Every foam from an identity web to itself is a combination of decorated sheets.** -/
theorem exists_decoratedSheets [IsDomain k] {l : List ℕ} (hl : ∀ a ∈ l, 0 < a ∧ a ≤ n)
    {ρ : FoamCell k} (hρ : ρ ∈ foamCells k n (some l) [] []) :
    ∃ σ ∈ decoratedSheets k l, FoamEq k n (some l) [] [] ρ σ := by
  have hf : FitLabels n (2 * l.sum) l := ⟨hl, rfl⟩
  obtain ⟨γ, hγ, e⟩ := (translatableCell_of_mem hf (x := []) (y := []) rfl rfl hρ).trans
  have ho := hf.weightLabels_eq
  have h := isDecorated_diagramFoam hf.isBounded (fun i => by
    have := spreadSlots_eq_zero_or (fun a ha => (hl a ha).1) i
    simpa [spreadWeight, leftUpright, rightUpright] using this) (γ := γ)
    (by simpa only [webLift] using hγ)
  rw [IsDecorated, hf.labels_eq, eraseZeros_spreadSlots, hf.eraseZeros_eq] at h
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨σ, hσ, FoamEq.trans ?_ h⟩
  rw [← ho]
  simpa only [webLift, rungWord, one_mul, mul_one] using e

/-- **Every closed foam on a sheet is a decoration of it.** -/
theorem exists_decoration [IsDomain k] {a : ℕ} (ha : 0 < a) (han : a ≤ n) {ρ : FoamCell k}
    (hρ : ρ ∈ foamCells k n (some [a]) [] []) :
    ∃ P : MvPolynomial (Fin a) k, FoamEq k n (some [a]) [] [] ρ (facetDecor k [] a [] P) := by
  obtain ⟨σ, hσ, e⟩ := exists_decoratedSheets (by simpa using ⟨ha, han⟩) hρ
  have h0 : eraseZeros [a] = [a] := by simp [eraseZeros, ha.ne']
  suffices ∃ P : MvPolynomial (Fin a) k, FoamEq k n (some [a]) [] [] σ (facetDecor k [] a [] P) from
    this.imp fun _ h => e.trans h
  clear e hρ
  have hm {x : FoamCell k} (hx : x ∈ decoratedSheets k [a]) :
      x ∈ foamCells k n (some [a]) [] [] := by
    simpa only [h0] using mem_cells_of_mem_decoratedSheets (n := n) hx
  induction hσ using Algebra.adjoin_induction with
  | mem m hm =>
    obtain ⟨L, b, R, P, hl, rfl⟩ := hm
    obtain ⟨rfl, rfl, rfl⟩ : L = [] ∧ a = b ∧ R = [] := by
      rcases L with _ | ⟨c, L⟩
      · simpa using hl
      · simp at hl
    exact ⟨P, .refl _⟩
  | algebraMap r =>
    exact ⟨r • 1, .of_eq (by rw [facetDecor_smul, facetDecor_one, Algebra.algebraMap_eq_smul_one])⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, e⟩ := hx
    obtain ⟨Q, e'⟩ := hy
    exact ⟨P + Q, (e.add e').trans (.of_eq (facetDecor_add ..).symm)⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨P, e⟩ := ihx
    obtain ⟨Q, e'⟩ := ihy
    have e₂ := (facetDecor_mul (k := k) (n := n) [] a [] P Q).symm
    rw [List.nil_append, List.append_nil, h0] at e₂
    exact ⟨P * Q, (e.mul (hm hx) e' (hm hy)).trans e₂⟩

end FurtherTheory
