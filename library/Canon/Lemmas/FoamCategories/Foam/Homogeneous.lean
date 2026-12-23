/-
The relations of sl_n foams are homogeneous for the degree of foams.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.Bicategory.PresentedGraded
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The relations of `sl_n` foams are homogeneous

Every member of `FoamCat.foamRel` and of `FoamCat.bulletFoamRel` is homogeneous for
`FoamCat.FoamGen.degree`, so that the foam 2-categories are graded.
-/

universe u

open PresentedBicategory MvPolynomial

namespace FoamCat.FoamHomogeneous

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The weight `2 (j + 1)` of the variable that stands for `e_{j+1}`. -/
def weight (a : ℕ) (j : Fin a) : ℤ := 2 * ((j : ℕ) + 1)

/-- `m` is homogeneous of degree `d`. -/
structure IsDeg (m : FoamCell k) (d : ℤ) : Prop where
  /-- Membership in the homogeneous part. -/
  mem : m ∈ PreCell.homogeneousPart k FoamGen.degree d

/-- A degree may be replaced by an equal one. -/
theorem of_eq {m : FoamCell k} {p q : ℤ} (hm : IsDeg m p) (h : p = q) : IsDeg m q := h ▸ hm

/-- The empty foam has degree `0`. -/
theorem isDeg_one : IsDeg (1 : FoamCell k) 0 := ⟨one_mem_homogeneousPart⟩

/-- Zero is homogeneous of every degree. -/
theorem isDeg_zero (d : ℤ) : IsDeg (0 : FoamCell k) d := ⟨Submodule.zero_mem _⟩

/-- Differences of combinations of one degree have that degree. -/
theorem isDeg_sub {m m' : FoamCell k} {d : ℤ} (hm : IsDeg m d) (hm' : IsDeg m' d) :
    IsDeg (m - m') d := ⟨Submodule.sub_mem _ hm.mem hm'.mem⟩

/-- Multiples keep the degree. -/
theorem isDeg_smul (c : k) {m : FoamCell k} {d : ℤ} (hm : IsDeg m d) : IsDeg (c • m) d :=
  ⟨Submodule.smul_mem _ c hm.mem⟩

/-- Sums of combinations of one degree have that degree. -/
theorem isDeg_sum {ι : Type*} (t : Finset ι) {f : ι → FoamCell k} {d : ℤ}
    (h : ∀ i ∈ t, IsDeg (f i) d) : IsDeg (∑ i ∈ t, f i) d :=
  ⟨Submodule.sum_mem _ fun i hi => (h i hi).mem⟩

/-- Powers multiply the degree. -/
theorem isDeg_pow {m : FoamCell k} {p : ℤ} (hm : IsDeg m p) (j : ℕ) : IsDeg (m ^ j) (j * p) :=
  ⟨pow_mem_homogeneousPart hm.mem j⟩

/-- Whiskering keeps the degree. -/
theorem isDeg_whisk (u v : List WebStep) {m : FoamCell k} {p : ℤ} (hm : IsDeg m p) :
    IsDeg (whisk k u v m) p := ⟨whisk_mem_homogeneousPart u v hm.mem⟩

/-- Composites add the degrees. -/
theorem isDeg_mul {m m' : FoamCell k} {p q : ℤ} (hm : IsDeg m p) (hm' : IsDeg m' q) :
    IsDeg (m * m') (p + q) :=
  ⟨mul_mem_homogeneousPart hm.mem hm'.mem⟩

/-- A generator has its degree. -/
theorem isDeg_ι (u v : List WebStep) (g : FoamGen) :
    IsDeg (FreeAlgebra.ι k (u, g, v)) g.degree :=
  ⟨ι_mem_homogeneousPart (gdeg := FoamGen.degree) (u, g, v)⟩

/-- A piece has the degree of its generator, also where a label vanishes. -/
theorem isDeg_pieceCell (L : List ℕ) (π : FoamPiece) (R : List ℕ) :
    IsDeg (pieceCell k L π R) (FoamGen.degree ⟨[], π, []⟩) := by
  rw [pieceCell]
  split_ifs with h
  · refine of_eq isDeg_one ?_
    cases π with
    | dot a j =>
      simp only [FoamPiece.labels, List.mem_singleton] at h
      exact absurd j.2 (by omega)
    | cup a b => rcases (by simpa [FoamPiece.labels] using h : 0 = a ∨ 0 = b) with
        rfl | rfl <;> simp [FoamGen.degree]
    | cap a b => rcases (by simpa [FoamPiece.labels] using h : 0 = a ∨ 0 = b) with
        rfl | rfl <;> simp [FoamGen.degree]
    | zip a b => rcases (by simpa [FoamPiece.labels] using h : 0 = a ∨ 0 = b) with
        rfl | rfl <;> simp [FoamGen.degree]
    | unzip a b => rcases (by simpa [FoamPiece.labels] using h : 0 = a ∨ 0 = b) with
        rfl | rfl <;> simp [FoamGen.degree]
    | _ => rfl
  · exact of_eq (isDeg_ι _ _ _) rfl

/-- A piece placed among webs has the degree of its generator. -/
theorem isDeg_placed (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ)
    (v : List WebStep) : IsDeg (placed k u L π R v) (FoamGen.degree ⟨[], π, []⟩) :=
  isDeg_whisk u v (isDeg_pieceCell L π R)

/-- A product over a list has the sum of the degrees. -/
theorem isDeg_list_prod {ι : Type*} (l : List ι) (f : ι → FoamCell k) (d : ι → ℤ)
    (h : ∀ i ∈ l, IsDeg (f i) (d i)) : IsDeg (l.map f).prod (l.map d).sum := by
  induction l with
  | nil => simpa using isDeg_one (k := k)
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact isDeg_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- A decoration is homogeneous when its polynomial is. -/
theorem isDeg_facetDecor (L : List ℕ) (a : ℕ) (R : List ℕ) {P : MvPolynomial (Fin a) k} {p : ℤ}
    (hP : IsWeightedHomogeneous (weight a) P p) : IsDeg (facetDecor k L a R P) p := by
  unfold facetDecor
  refine isDeg_sum _ fun d hd => isDeg_smul _ ?_
  refine of_eq (isDeg_list_prod _ _ (fun j => (d j : ℤ) * weight a j) fun j _ =>
    isDeg_pow (of_eq (isDeg_pieceCell L _ R) rfl) _) ?_
  have := hP (mem_support_iff.1 hd)
  rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fin.sum_univ_def]
  simp

/-- `e_z` is homogeneous of degree `2z`. -/
theorem isWeightedHomogeneous_elemSymm (a : ℕ) (z : ℤ) :
    IsWeightedHomogeneous (weight a) (elemSymm k a z) (2 * z) := by
  rw [elemSymm]
  split_ifs with h h'
  · subst h
    simpa using isWeightedHomogeneous_one k (weight a)
  · have := isWeightedHomogeneous_X (R := k) (weight a) ⟨z.toNat - 1, by omega⟩
    convert this using 1
    simp only [weight]
    omega
  · exact isWeightedHomogeneous_zero _ _ _

/-- A Schur function is homogeneous of twice the number of boxes. -/
theorem isWeightedHomogeneous_columnSchur (a : ℕ) {r : ℕ} (c : Fin r → ℕ) :
    IsWeightedHomogeneous (weight a) (columnSchur k a c) (2 * ∑ i, (c i : ℤ)) := by
  rw [columnSchur, Matrix.det_apply]
  refine (weightedHomogeneousSubmodule k (weight a) _).sum_mem fun σ _ => ?_
  have h := IsWeightedHomogeneous.prod (R := k) (w := weight a) Finset.univ
    (fun i => elemSymm k a ((c (σ i) : ℤ) - ((σ i : Fin r) : ℕ) + (i : ℕ))) _
    fun i _ => isWeightedHomogeneous_elemSymm a _
  have hs : ∑ i : Fin r, 2 * ((c (σ i) : ℤ) - ((σ i : Fin r) : ℕ) + (i : ℕ)) =
      2 * ∑ i, (c i : ℤ) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp σ fun i => (c i : ℤ), Equiv.sum_comp σ fun i : Fin r => ((i : ℕ) : ℤ)]
    simp
  rw [hs] at h
  rw [mem_weightedHomogeneousSubmodule]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · simpa [Matrix.of_apply] using h
  · rw [Units.neg_smul, one_smul, ← mem_weightedHomogeneousSubmodule]
    exact neg_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (by simpa [Matrix.of_apply] using h))

/-- The column lengths of rows at most `w` add up to the number of boxes. -/
theorem sum_colLengths {r w : ℕ} (α : Fin r → ℕ) (h : ∀ i, α i ≤ w) :
    ∑ j, (colLengths α w j : ℤ) = ∑ i, (α i : ℤ) := by
  have e : ∑ j, colLengths α w j = ∑ i, α i := by
    simp only [colLengths, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    refine (Fin.card_filter_val_lt).trans ?_
    simpa using h i
  exact_mod_cast e

/-- The sum over a box is homogeneous. -/
theorem isDeg_boxSum (a b : ℕ)
    {f : MvPolynomial (Fin a) k → MvPolynomial (Fin b) k → FoamCell k} {D : ℤ}
    (hf : ∀ P Q p q, IsWeightedHomogeneous (weight a) P p →
      IsWeightedHomogeneous (weight b) Q q → IsDeg (f P Q) (p + q + D)) :
    IsDeg (boxSum k a b f) (2 * (a * b : ℕ) + D) := by
  refine isDeg_sum _ fun α _ => isDeg_smul _ ?_
  refine of_eq (hf _ _ _ _ (isWeightedHomogeneous_columnSchur a _)
    (isWeightedHomogeneous_columnSchur b _)) ?_
  have hα : ∀ i, (α i : ℕ) ≤ b := fun i => by have := (α i).2; omega
  rw [sum_colLengths _ hα]
  have e : ∑ i : Fin a, ((b - (α i.rev : ℕ) : ℕ) : ℤ) = a * b - ∑ i, ((α i : ℕ) : ℤ) := by
    simp only [Nat.cast_sub (hα _), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact congrArg _ (Equiv.sum_comp Fin.revPerm fun i : Fin a => ((α i : ℕ) : ℤ))
  rw [e]
  push_cast
  ring

/-- The seam crossing of merges has degree `0`. -/
theorem isDeg_mergeAssoc (L : List ℕ) (a b c : ℕ) (R : List ℕ) :
    IsDeg (mergeAssoc k L a b c R) 0 :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_placed ..))
    (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_placed ..))
    (by simp [FoamGen.degree]; ring)

/-- The seam crossing of merges read backwards has degree `0`. -/
theorem isDeg_mergeCoassoc (L : List ℕ) (a b c : ℕ) (R : List ℕ) :
    IsDeg (mergeCoassoc k L a b c R) 0 :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_placed ..))
    (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_placed ..))
    (by simp [FoamGen.degree]; ring)

/-- The other writing of the seam crossing of merges has degree `0`. -/
theorem isDeg_mergeAssocAlt (L : List ℕ) (a b c : ℕ) (R : List ℕ) :
    IsDeg (mergeAssocAlt k L a b c R) 0 :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_placed ..))
    (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_placed ..))
    (by simp [FoamGen.degree]; ring)

/-- The other writing of the seam crossing read backwards has degree `0`. -/
theorem isDeg_mergeCoassocAlt (L : List ℕ) (a b c : ℕ) (R : List ℕ) :
    IsDeg (mergeCoassocAlt k L a b c R) 0 :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_placed ..))
    (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_placed ..))
    (by simp [FoamGen.degree]; ring)

/-- The foam from the square `I` to the square `N` has degree `a * c`. -/
theorem isDeg_squareToN (L : List ℕ) (a c e : ℕ) (R : List ℕ) :
    IsDeg (squareToN k L a c e R) (a * c) :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..)
    (isDeg_whisk _ _ (isDeg_mergeCoassoc ..))) (isDeg_placed ..))
    (by simp [FoamGen.degree]; ring)

/-- The foam from the square `N` to the square `I` has degree `a * c`. -/
theorem isDeg_squareToI (L : List ℕ) (a c e : ℕ) (R : List ℕ) :
    IsDeg (squareToI k L a c e R) (a * c) :=
  of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..)
    (isDeg_whisk _ _ (isDeg_mergeAssoc ..))) (isDeg_placed ..))
    (by simp [FoamGen.degree]; ring)

/-- Sliding a vertex on the left past a word has degree `0`. -/
theorem isDeg_slideLeftVertex (L : List ℕ) (w : Vertex) (M R : List ℕ) (z : List WebStep)
    (s : List ℕ) : IsDeg (slideLeftVertex k n L w M R z s) 0 := by
  induction z with
  | nil => exact isDeg_one
  | cons l rest ih =>
    exact of_eq (isDeg_mul (isDeg_ι _ _ _) (isDeg_whisk _ _ ih))
      (by simp [FoamGen.degree])

/-- Sliding a vertex on the right past a word has degree `0`. -/
theorem isDeg_slideRightVertex (L M : List ℕ) (w : Vertex) (R : List ℕ) (z : List WebStep)
    (s : List ℕ) : IsDeg (slideRightVertex k n L M w R z s) 0 := by
  induction z with
  | nil => exact isDeg_one
  | cons l rest ih =>
    exact of_eq (isDeg_mul (isDeg_ι _ _ _) (isDeg_whisk _ _ ih))
      (by simp [FoamGen.degree])

/-- The sum over a box in the square relation has degree `2 * a * c`. -/
theorem isDeg_squareSum (L : List ℕ) (a b c d : ℕ) (R : List ℕ) (W : List WebStep) :
    IsDeg (squareSum k L a b c d R W) (2 * (a * c : ℕ)) := by
  refine of_eq (isDeg_boxSum a c (D := 0) fun P Q p q hP hQ => of_eq
    (isDeg_mul (isDeg_whisk W [] (isDeg_facetDecor (L ++ [b]) a R hP))
      (isDeg_whisk [] W (isDeg_facetDecor L c (d :: R) hQ))) (by ring)) (add_zero _)

/-- The first term of the first triple relation has degree `0`. -/
theorem isDeg_tripleFirstA (L : List ℕ) (e : ℕ) (R : List ℕ) :
    IsDeg (tripleFirstA k n L e R) 0 := by
  rw [tripleFirstA]
  split_ifs
  · exact of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul
      (isDeg_whisk _ _ (isDeg_squareToI ..)) (isDeg_placed ..)) (isDeg_placed ..))
      (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_whisk _ _ (isDeg_squareToN ..)))
      (by simp [FoamGen.degree])
  · exact isDeg_zero _

/-- The second term of the first triple relation has degree `0`. -/
theorem isDeg_tripleSecondA (L : List ℕ) (e : ℕ) (R : List ℕ) :
    IsDeg (tripleSecondA k L e R) 0 := by
  cases e with
  | zero => exact isDeg_zero _
  | succ f =>
    exact of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul
      (isDeg_whisk _ _ (isDeg_squareToN ..)) (isDeg_placed ..)) (isDeg_placed ..))
      (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_placed ..))
      (isDeg_whisk _ _ (isDeg_squareToI ..)))
      (by simp [FoamGen.degree])

/-- The first term of the second triple relation has degree `0`. -/
theorem isDeg_tripleFirstB (L : List ℕ) (e : ℕ) (R : List ℕ) :
    IsDeg (tripleFirstB k n L e R) 0 := by
  rw [tripleFirstB]
  split_ifs
  · exact of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul
      (isDeg_whisk _ _ (isDeg_squareToI ..))
      (isDeg_whisk _ _ (isDeg_mergeCoassoc ..))) (isDeg_placed ..))
      (isDeg_placed ..)) (isDeg_whisk _ _ (isDeg_mergeAssoc ..)))
      (isDeg_whisk _ _ (isDeg_squareToN ..)))
      (by simp [FoamGen.degree])
  · exact isDeg_zero _

/-- The second term of the second triple relation has degree `0`. -/
theorem isDeg_tripleSecondB (L : List ℕ) (e : ℕ) (R : List ℕ) :
    IsDeg (tripleSecondB k L e R) 0 := by
  cases e with
  | zero => exact isDeg_zero _
  | succ f =>
    exact of_eq (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul (isDeg_mul
      (isDeg_whisk _ _ (isDeg_squareToN ..))
      (isDeg_whisk _ _ (isDeg_mergeCoassoc ..))) (isDeg_placed ..))
      (isDeg_placed ..)) (isDeg_placed ..)) (isDeg_placed ..))
      (isDeg_whisk _ _ (isDeg_mergeAssoc ..)))
      (isDeg_whisk _ _ (isDeg_squareToI ..)))
      (by simp [FoamGen.degree])

/-- The isotopy relations are homogeneous. -/
theorem isotopyRel_homogeneous {o : Option (List ℕ)} {x y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ isotopyRel k n o x y) : ∃ d, IsDeg ρ d := by
  simp only [isotopyRel, Set.mem_ofPred_eq] at h
  rcases h with ⟨L, a, b, R, -, -, -, rfl | rfl⟩ | ⟨L, a, b, R, -, -, -, rfl | rfl⟩ |
    ⟨L, u, M, v, R, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ | ⟨L, w, M, π, R, -, -, -, rfl⟩ |
    ⟨L, π, M, w, R, -, -, -, rfl⟩ |
    ⟨L, a, b, c, R, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
  iterate 4 exact ⟨0, isDeg_sub (of_eq (isDeg_mul (isDeg_placed ..) (isDeg_placed ..))
    (by simp [FoamGen.degree])) isDeg_one⟩
  iterate 2 exact ⟨0, isDeg_sub (of_eq (isDeg_mul (isDeg_ι ..) (isDeg_ι ..))
    (by simp [FoamGen.degree])) isDeg_one⟩
  · exact ⟨FoamGen.degree ⟨[], π, []⟩, isDeg_sub
      (of_eq (isDeg_mul (isDeg_ι ..) (isDeg_slideLeftVertex ..)) (by simp [FoamGen.degree]))
      (of_eq (isDeg_mul (isDeg_slideLeftVertex ..) (isDeg_ι ..)) (by simp [FoamGen.degree]))⟩
  · exact ⟨FoamGen.degree ⟨[], π, []⟩, isDeg_sub
      (of_eq (isDeg_mul (isDeg_ι ..) (isDeg_slideRightVertex ..)) (by simp [FoamGen.degree]))
      (of_eq (isDeg_mul (isDeg_slideRightVertex ..) (isDeg_ι ..)) (by simp [FoamGen.degree]))⟩
  · exact ⟨0, isDeg_sub (isDeg_mergeAssoc ..) (isDeg_mergeAssocAlt ..)⟩
  · exact ⟨0, isDeg_sub (isDeg_mergeCoassoc ..) (isDeg_mergeCoassocAlt ..)⟩

/-- The relations of seams are homogeneous. -/
theorem seamRel_homogeneous {o : Option (List ℕ)} {x y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ seamRel k o x y) : ∃ d, IsDeg ρ d := by
  simp only [seamRel, Set.mem_ofPred_eq] at h
  rcases h with ⟨L, a, b, c, R, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
  · exact ⟨0, isDeg_sub (of_eq (isDeg_mul (isDeg_mergeAssoc ..)
      (isDeg_mergeCoassoc ..)) (add_zero 0)) isDeg_one⟩
  · exact ⟨0, isDeg_sub (of_eq (isDeg_mul (isDeg_mergeCoassoc ..)
      (isDeg_mergeAssoc ..)) (add_zero 0)) isDeg_one⟩

/-- The relations of decorations are homogeneous. -/
theorem decorationRel_homogeneous {o : Option (List ℕ)} {x y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ decorationRel k o x y) : ∃ d, IsDeg ρ d := by
  simp only [decorationRel, Set.mem_ofPred_eq] at h
  rcases h with ⟨L, a, b, R, j, -, -, -, rfl⟩ | ⟨L, b, R, α, hα, -, -, -, rfl⟩ |
    ⟨L, a, b, R, f, g, ⟨d, rfl⟩, ⟨d', rfl⟩, -, -, -, rfl⟩
  · refine ⟨weight (a + b) j, isDeg_sub
      (isDeg_whisk _ _ (isDeg_facetDecor _ _ _ (isWeightedHomogeneous_X _ _ _)))
      (isDeg_sum _ fun i _ => isDeg_whisk _ _ (of_eq (isDeg_mul
        (isDeg_facetDecor _ _ _ (isWeightedHomogeneous_elemSymm _ _))
        (isDeg_facetDecor _ _ _ (isWeightedHomogeneous_elemSymm _ _))) ?_))⟩
    simp [weight]
    ring
  · have hle : ∀ i, α i ≤ α 0 := fun i => hα (Fin.zero_le i)
    have h1 := isWeightedHomogeneous_columnSchur (k := k) (b + 1) (colLengths α (α 0))
    have h2 := isWeightedHomogeneous_columnSchur (k := k) b (colLengths (Fin.tail α) (α 0))
    rw [sum_colLengths _ hle] at h1
    rw [sum_colLengths (Fin.tail α) fun i => hle i.succ] at h2
    have h3 : IsWeightedHomogeneous (weight 1) (X 0 ^ (b + α 0) : MvPolynomial (Fin 1) k)
        ((b + α 0) • weight 1 0) := (isWeightedHomogeneous_X k (weight 1) 0).pow _
    refine ⟨2 * ∑ i, (α i : ℤ), isDeg_sub (isDeg_facetDecor _ _ _ h1)
      (of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_whisk _ _
        (isDeg_mul (isDeg_facetDecor _ _ _ h3) (isDeg_facetDecor _ _ _ h2))))
        (isDeg_placed ..)) ?_)⟩
    rw [Fin.sum_univ_succ (fun i => (α i : ℤ))]
    simp [FoamGen.degree, weight, Fin.tail]
    ring
  · have hf := isWeightedHomogeneous_monomial (R := k) (weight a) d 1 rfl
    have hg := isWeightedHomogeneous_monomial (R := k) (weight b) d' 1 rfl
    exact ⟨Finsupp.weight (weight a) d + Finsupp.weight (weight b) d' - 2 * (a * b : ℕ),
      isDeg_sub
      (of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..) (isDeg_whisk _ _
        (isDeg_mul (isDeg_facetDecor _ _ _ hg) (isDeg_facetDecor _ _ _ hf))))
        (isDeg_placed ..)) (by simp [FoamGen.degree]; ring))
      (isDeg_smul _ (of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..)
        (isDeg_whisk _ _
          (isDeg_mul (isDeg_facetDecor _ _ _ hf) (isDeg_facetDecor _ _ _ hg))))
        (isDeg_placed ..)) (by simp [FoamGen.degree]; ring)))⟩

/-- The thick nilHecke relations are homogeneous. -/
theorem nilHeckeFoamRel_homogeneous {o : Option (List ℕ)} {x y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ nilHeckeFoamRel k o x y) : ∃ d, IsDeg ρ d := by
  simp only [nilHeckeFoamRel, Set.mem_ofPred_eq] at h
  rcases h with ⟨L, a, b, R, -, -, -, rfl⟩ | ⟨L, a, b, c, d, R, -, -, -, rfl⟩
  · refine ⟨0, isDeg_sub isDeg_one (of_eq (isDeg_boxSum b a
      (D := -(2 * (b * a : ℕ))) fun P Q p q hP hQ => of_eq (isDeg_mul (isDeg_mul (isDeg_mul
        (isDeg_whisk _ _ (isDeg_facetDecor _ _ _ hP)) (isDeg_placed ..))
        (isDeg_placed ..)) (isDeg_whisk _ _ (isDeg_facetDecor _ _ _ hQ))) ?_)
      (by ring))⟩
    simp [FoamGen.degree]
    ring
  · exact ⟨0, isDeg_sub
      (of_eq (isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_mergeAssoc ..))
        (isDeg_placed ..)) (isDeg_whisk _ _ (isDeg_mergeAssoc ..)))
        (by simp [FoamGen.degree]))
      (of_eq (isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_mergeAssoc ..))
        (isDeg_whisk _ _ (isDeg_mergeAssoc ..)))
        (isDeg_whisk _ _ (isDeg_mergeAssoc ..))) (by simp))⟩

/-- The relations from the KLR relations are homogeneous. -/
theorem klrFoamRel_homogeneous {o : Option (List ℕ)} {x y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ klrFoamRel k n o x y) : ∃ d, IsDeg ρ d := by
  simp only [klrFoamRel, Set.mem_ofPred_eq] at h
  rcases h.2 with ⟨L, a, c, e, R, -, -, -, -, -, rfl⟩ | ⟨L, a, b, c, d, R, -, -, -, -, -, -, rfl⟩ |
    ⟨L, a, c, e, R, -, -, -, -, -, rfl⟩ | ⟨L, e, R, -, -, -, rfl⟩ | ⟨L, e, R, -, -, -, rfl⟩
  · exact ⟨_, isDeg_sub (of_eq (isDeg_mul (isDeg_squareToN ..) (isDeg_squareToI ..))
      (by push_cast; ring)) (isDeg_squareSum ..)⟩
  · exact ⟨_, isDeg_squareSum ..⟩
  · refine ⟨_, isDeg_sub ?_ (isDeg_squareSum ..)⟩
    split_ifs
    · exact of_eq (isDeg_mul (isDeg_squareToI ..) (isDeg_squareToN ..)) (by push_cast; ring)
    · exact isDeg_zero _
  · exact ⟨0, isDeg_sub (isDeg_sub (isDeg_tripleFirstA ..)
      (isDeg_tripleSecondA ..)) isDeg_one⟩
  · exact ⟨0, isDeg_sub (isDeg_sub (isDeg_tripleFirstB ..)
      (isDeg_tripleSecondB ..)) isDeg_one⟩

/-- The pitchfork relations are homogeneous. -/
theorem pitchforkRel_homogeneous {o : Option (List ℕ)} {x y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ pitchforkRel k o x y) : ∃ d, IsDeg ρ d := by
  simp only [pitchforkRel, Set.mem_ofPred_eq] at h
  rcases h with ⟨L, a, b, d, e, R, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ |
    ⟨L, a, b, e, d, R, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
  · exact ⟨((a + b) * d : ℕ), isDeg_sub
      (of_eq (isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_mergeAssoc ..))
        (isDeg_whisk _ _ (isDeg_squareToI ..)))
        (isDeg_whisk _ _ (isDeg_squareToI ..))) (by push_cast; ring))
      (of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..)
        (isDeg_whisk _ _ (isDeg_squareToI ..)))
        (isDeg_whisk _ _ (isDeg_mergeAssoc ..))) (by simp [FoamGen.degree]))⟩
  · exact ⟨((a + b) * d : ℕ), isDeg_sub
      (of_eq (isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_squareToN ..))
        (isDeg_whisk _ _ (isDeg_squareToN ..)))
        (isDeg_whisk _ _ (isDeg_mergeCoassoc ..))) (by push_cast; ring))
      (of_eq (isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_mergeCoassoc ..))
        (isDeg_whisk _ _ (isDeg_squareToN ..)))
        (isDeg_placed ..)) (by simp [FoamGen.degree]))⟩
  · exact ⟨(d * (a + b) : ℕ), isDeg_sub
      (of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..)
        (isDeg_whisk _ _ (isDeg_squareToI ..)))
        (isDeg_whisk _ _ (isDeg_squareToI ..)))
        (by simp [FoamGen.degree]; ring))
      (of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..)
        (isDeg_whisk _ _ (isDeg_squareToI ..))) (isDeg_placed ..))
        (by simp [FoamGen.degree]))⟩
  · exact ⟨(d * (a + b) : ℕ), isDeg_sub
      (of_eq (isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_squareToN ..))
        (isDeg_whisk _ _ (isDeg_squareToN ..))) (isDeg_placed ..))
        (by simp [FoamGen.degree]; ring))
      (of_eq (isDeg_mul (isDeg_mul (isDeg_placed ..)
        (isDeg_whisk _ _ (isDeg_squareToN ..))) (isDeg_placed ..))
        (by simp [FoamGen.degree]))⟩

/-- Every relation of the foam 2-category is homogeneous. -/
theorem foamRel_homogeneous (o : Option (List ℕ)) (x y : List WebStep) (ρ : FoamCell k)
    (h : ρ ∈ foamRel k n o x y) : ∃ d, IsDeg ρ d := by
  simp only [foamRel, Set.mem_union, Set.mem_ofPred_eq] at h
  rcases h with ((((⟨-, -, rfl⟩ | h) | h) | (h | h)) | h) | h
  exacts [⟨0, isDeg_one⟩, isotopyRel_homogeneous h, seamRel_homogeneous h,
    decorationRel_homogeneous h, nilHeckeFoamRel_homogeneous h, klrFoamRel_homogeneous h,
    pitchforkRel_homogeneous h]

/-- Every relation of the dotted quotient used for link homology is homogeneous. -/
theorem bulletFoamRel_homogeneous (o : Option (List ℕ)) (x y : List WebStep) (ρ : FoamCell k)
    (h : ρ ∈ bulletFoamRel k n o x y) : ∃ d, IsDeg ρ d := by
  simp only [bulletFoamRel, Set.mem_union, Set.mem_ofPred_eq] at h
  rcases h with h | ⟨L, R, -, -, -, rfl⟩
  · exact foamRel_homogeneous o x y ρ h
  · exact ⟨_, isDeg_pow (isDeg_pieceCell ..) n⟩

end FoamCat.FoamHomogeneous
