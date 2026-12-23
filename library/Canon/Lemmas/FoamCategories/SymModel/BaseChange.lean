/-
Relations between foams under a change of scalars.
-/
import Canon.FoamCategories.Foam.Relations
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Change of scalars of foams

Along an algebra map `φ` from the foams over `k` to those over a `k`-algebra `K` that keeps the
layers, every relation of `sl_n` foams over `k` goes to one over `K`.

* `FoamCat.BaseChange.map_mem_foamRel`: the relations.
* `FoamCat.BaseChange.map_mem_ideal`: their consequences.
-/

namespace FoamCat.BaseChange

open PresentedBicategory MvPolynomial

variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K] {n : ℕ}
  {φ : FoamCell k →ₐ[k] FoamCell K}
  (hφ : ∀ l, φ (FreeAlgebra.ι k l) = FreeAlgebra.ι K l)
include hφ

/-- A change of scalars commutes with whiskering. -/
theorem map_whisk (u v : List WebStep) (m : FoamCell k) :
    φ (whisk k u v m) = whisk K u v (φ m) := by
  induction m using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply k K (FoamCell K), AlgHom.commutes]
  | grade1 l => simp [whisk, hφ]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- A change of scalars keeps pieces. -/
theorem map_pieceCell (L : List ℕ) (π : FoamPiece) (R : List ℕ) :
    φ (pieceCell k L π R) = pieceCell K L π R := by
  rw [pieceCell, pieceCell]
  split_ifs
  · exact map_one φ
  · exact hφ _

/-- A change of scalars keeps placed pieces. -/
theorem map_placed (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ)
    (v : List WebStep) : φ (placed k u L π R v) = placed K u L π R v := by
  rw [placed, placed, map_whisk hφ, map_pieceCell hφ]

/-- A change of scalars keeps the slide of a vertex from the left. -/
theorem map_slideLeftVertex (L : List ℕ) (w : Vertex) (M R : List ℕ) :
    ∀ (z : List WebStep) (s : List ℕ),
      φ (slideLeftVertex k n L w M R z s) = slideLeftVertex K n L w M R z s
  | [], _ => map_one φ
  | _ :: rest, s => by
    simp only [slideLeftVertex, map_mul, hφ, map_whisk hφ, map_slideLeftVertex L w M R rest s]

/-- A change of scalars keeps the slide of a vertex from the right. -/
theorem map_slideRightVertex (L M : List ℕ) (w : Vertex) (R : List ℕ) :
    ∀ (z : List WebStep) (s : List ℕ),
      φ (slideRightVertex k n L M w R z s) = slideRightVertex K n L M w R z s
  | [], _ => map_one φ
  | _ :: rest, s => by
    simp only [slideRightVertex, map_mul, hφ, map_whisk hφ, map_slideRightVertex L M w R rest s]

/-- A change of scalars keeps the seam crossing of merges. -/
theorem map_mergeAssoc (L : List ℕ) (a b c : ℕ) (R : List ℕ) :
    φ (mergeAssoc k L a b c R) = mergeAssoc K L a b c R := by
  simp only [mergeAssoc, map_mul, map_placed hφ]

/-- A change of scalars keeps the reverse seam crossing of merges. -/
theorem map_mergeCoassoc (L : List ℕ) (a b c : ℕ) (R : List ℕ) :
    φ (mergeCoassoc k L a b c R) = mergeCoassoc K L a b c R := by
  simp only [mergeCoassoc, map_mul, map_placed hφ]

/-- A change of scalars keeps the other mate of the seam crossing. -/
theorem map_mergeAssocAlt (L : List ℕ) (a b c : ℕ) (R : List ℕ) :
    φ (mergeAssocAlt k L a b c R) = mergeAssocAlt K L a b c R := by
  simp only [mergeAssocAlt, map_mul, map_placed hφ]

/-- A change of scalars keeps the other mate of the reverse seam crossing. -/
theorem map_mergeCoassocAlt (L : List ℕ) (a b c : ℕ) (R : List ℕ) :
    φ (mergeCoassocAlt k L a b c R) = mergeCoassocAlt K L a b c R := by
  simp only [mergeCoassocAlt, map_mul, map_placed hφ]

/-- A change of scalars keeps the foam between the squares. -/
theorem map_squareToN (L : List ℕ) (a c e : ℕ) (R : List ℕ) :
    φ (squareToN k L a c e R) = squareToN K L a c e R := by
  simp only [squareToN, map_mul, map_placed hφ, map_whisk hφ, map_mergeCoassoc hφ]

/-- A change of scalars keeps the reverse foam between the squares. -/
theorem map_squareToI (L : List ℕ) (a c e : ℕ) (R : List ℕ) :
    φ (squareToI k L a c e R) = squareToI K L a c e R := by
  simp only [squareToI, map_mul, map_placed hφ, map_whisk hφ, map_mergeAssoc hφ]

/-- A change of scalars maps the coefficients of a decoration. -/
theorem map_facetDecor (L : List ℕ) (a : ℕ) (R : List ℕ) (P : MvPolynomial (Fin a) k) :
    φ (facetDecor k L a R P) = facetDecor K L a R (MvPolynomial.map (algebraMap k K) P) := by
  rw [facetDecor, facetDecor, map_sum,
    Finset.sum_subset (support_map_subset (algebraMap k K) P)
      fun d _ hd => by rw [notMem_support_iff.1 hd, zero_smul]]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_list_prod, List.map_map, coeff_map, algebraMap_smul]
  simp only [Function.comp_def, map_pow, map_pieceCell hφ]

omit hφ in
/-- The elementary symmetric functions under a change of scalars. -/
theorem map_elemSymm (a : ℕ) (z : ℤ) :
    MvPolynomial.map (algebraMap k K) (elemSymm k a z) = elemSymm K a z := by
  unfold elemSymm
  split_ifs <;> simp

omit hφ in
/-- The Schur functions under a change of scalars. -/
theorem map_columnSchur (a : ℕ) {r : ℕ} (c : Fin r → ℕ) :
    MvPolynomial.map (algebraMap k K) (columnSchur k a c) = columnSchur K a c := by
  rw [columnSchur, columnSchur, RingHom.map_det]
  congr 1
  ext i j
  simp [map_elemSymm]

omit hφ in
/-- A change of scalars goes into a box sum. -/
theorem map_boxSum {a b : ℕ} {f : MvPolynomial (Fin a) k → MvPolynomial (Fin b) k → FoamCell k}
    {g : MvPolynomial (Fin a) K → MvPolynomial (Fin b) K → FoamCell K}
    (h : ∀ P Q, φ (f P Q) =
      g (MvPolynomial.map (algebraMap k K) P) (MvPolynomial.map (algebraMap k K) Q)) :
    φ (boxSum k a b f) = boxSum K a b g := by
  rw [boxSum, boxSum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, h, map_columnSchur, map_columnSchur, ← algebraMap_smul K, map_pow, map_neg,
    map_one]

/-- A change of scalars keeps the sum on the right of the relations of squares. -/
theorem map_squareSum (L : List ℕ) (a b c d : ℕ) (R : List ℕ) (W : List WebStep) :
    φ (squareSum k L a b c d R W) = squareSum K L a b c d R W :=
  map_boxSum fun P Q => by simp only [map_mul, map_whisk hφ, map_facetDecor hφ]

/-- A change of scalars keeps the first term of the first triple relation. -/
theorem map_tripleFirstA (L : List ℕ) (e : ℕ) (R : List ℕ) :
    φ (tripleFirstA k n L e R) = tripleFirstA K n L e R := by
  unfold tripleFirstA
  split_ifs
  · simp only [map_mul, map_placed hφ, map_whisk hφ, map_squareToI hφ, map_squareToN hφ]
  · exact map_zero φ

/-- A change of scalars keeps the second term of the first triple relation. -/
theorem map_tripleSecondA (L : List ℕ) (e : ℕ) (R : List ℕ) :
    φ (tripleSecondA k L e R) = tripleSecondA K L e R := by
  cases e <;>
    simp only [tripleSecondA, map_zero, map_mul, map_placed hφ, map_whisk hφ, map_squareToI hφ,
      map_squareToN hφ]

/-- A change of scalars keeps the first term of the second triple relation. -/
theorem map_tripleFirstB (L : List ℕ) (e : ℕ) (R : List ℕ) :
    φ (tripleFirstB k n L e R) = tripleFirstB K n L e R := by
  unfold tripleFirstB
  split_ifs
  · simp only [map_mul, map_placed hφ, map_whisk hφ, map_squareToI hφ, map_squareToN hφ,
      map_mergeAssoc hφ, map_mergeCoassoc hφ]
  · exact map_zero φ

/-- A change of scalars keeps the second term of the second triple relation. -/
theorem map_tripleSecondB (L : List ℕ) (e : ℕ) (R : List ℕ) :
    φ (tripleSecondB k L e R) = tripleSecondB K L e R := by
  cases e <;>
    simp only [tripleSecondB, map_zero, map_mul, map_placed hφ, map_whisk hφ, map_squareToI hφ,
      map_squareToN hφ, map_mergeAssoc hφ, map_mergeCoassoc hφ]

variable {o : Option (List ℕ)} {x y : List WebStep}

/-- The isotopies go to isotopies. -/
theorem map_mem_isotopyRel {ρ : FoamCell k} (hρ : ρ ∈ isotopyRel k n o x y) :
    φ ρ ∈ isotopyRel K n o x y := by
  rcases hρ with ⟨L, a, b, R, ho, hx, hy, h⟩ | ⟨L, a, b, R, ho, hx, hy, h⟩ |
    ⟨L, u, M, v, R, ho, h⟩ | ⟨L, w, M, π, R, ho, hx, hy, h⟩ | ⟨L, π, M, w, R, ho, hx, hy, h⟩ |
    ⟨L, a, b, c, R, ho, h⟩
  · refine Or.inl ⟨L, a, b, R, ho, hx, hy, ?_⟩
    rcases h with rfl | rfl <;> simp [map_placed hφ]
  · refine Or.inr (Or.inl ⟨L, a, b, R, ho, hx, hy, ?_⟩)
    rcases h with rfl | rfl <;> simp [map_placed hφ]
  · refine Or.inr (Or.inr (Or.inl ⟨L, u, M, v, R, ho, ?_⟩))
    rcases h with ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩
    · exact Or.inl ⟨hx, hy, by simp [hφ]⟩
    · exact Or.inr ⟨hx, hy, by simp [hφ]⟩
  · subst h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L, w, M, π, R, ho, hx, hy,
      by simp only [map_sub, map_mul, hφ, map_slideLeftVertex hφ]⟩)))
  · subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨L, π, M, w, R, ho, hx, hy,
      by simp only [map_sub, map_mul, hφ, map_slideRightVertex hφ]⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨L, a, b, c, R, ho, ?_⟩))))
    rcases h with ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩
    · exact Or.inl ⟨hx, hy, by simp only [map_sub, map_mergeAssoc hφ, map_mergeAssocAlt hφ]⟩
    · exact Or.inr ⟨hx, hy, by simp only [map_sub, map_mergeCoassoc hφ, map_mergeCoassocAlt hφ]⟩

/-- The relations of seam crossings go to relations of seam crossings. -/
theorem map_mem_seamRel {ρ : FoamCell k} (hρ : ρ ∈ seamRel k o x y) :
    φ ρ ∈ seamRel K o x y := by
  obtain ⟨L, a, b, c, R, ho, h⟩ := hρ
  refine ⟨L, a, b, c, R, ho, ?_⟩
  rcases h with ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩
  · exact Or.inl ⟨hx, hy, by simp [map_mergeAssoc hφ, map_mergeCoassoc hφ]⟩
  · exact Or.inr ⟨hx, hy, by simp [map_mergeAssoc hφ, map_mergeCoassoc hφ]⟩

/-- The relations of decorations go to relations of decorations. -/
theorem map_mem_decorationRel {ρ : FoamCell k} (hρ : ρ ∈ decorationRel k o x y) :
    φ ρ ∈ decorationRel K o x y := by
  rcases hρ with ⟨L, a, b, R, j, ho, hx, hy, h⟩ | ⟨L, b, R, α, hα, ho, hx, hy, h⟩ |
    ⟨L, a, b, R, f, g, ⟨d, rfl⟩, ⟨e, rfl⟩, ho, hx, hy, h⟩
  all_goals subst h
  · exact Or.inl ⟨L, a, b, R, j, ho, hx, hy, by
      simp only [map_sub, map_sum, map_mul, map_whisk hφ, map_facetDecor hφ, map_X,
        map_elemSymm]⟩
  · exact Or.inr (Or.inl ⟨L, b, R, α, hα, ho, hx, hy, by
      simp only [map_sub, map_mul, map_whisk hφ, map_placed hφ, map_facetDecor hφ, map_pow, map_X,
        map_columnSchur]⟩)
  · exact Or.inr (Or.inr ⟨L, a, b, R, _, _, ⟨d, rfl⟩, ⟨e, rfl⟩, ho, hx, hy, by
      rw [map_sub, map_smul, ← algebraMap_smul K, map_pow, map_neg, map_one (algebraMap k K)]
      simp only [map_mul, map_whisk hφ, map_placed hφ, map_facetDecor hφ, map_monomial,
        map_one (algebraMap k K)]⟩)

/-- The thick nilHecke relations go to thick nilHecke relations. -/
theorem map_mem_nilHeckeFoamRel {ρ : FoamCell k} (hρ : ρ ∈ nilHeckeFoamRel k o x y) :
    φ ρ ∈ nilHeckeFoamRel K o x y := by
  rcases hρ with ⟨L, a, b, R, ho, hx, hy, h⟩ | ⟨L, a, b, c, d, R, ho, hx, hy, h⟩
  all_goals subst h
  · exact Or.inl ⟨L, a, b, R, ho, hx, hy, by
      rw [map_sub, map_one]
      exact congrArg _ (map_boxSum fun P Q => by
        simp only [map_mul, map_whisk hφ, map_placed hφ, map_facetDecor hφ])⟩
  · exact Or.inr ⟨L, a, b, c, d, R, ho, hx, hy,
      by simp only [map_sub, map_mul, map_whisk hφ, map_placed hφ, map_mergeAssoc hφ]⟩

/-- The KLR relations go to KLR relations. -/
theorem map_mem_klrFoamRel {ρ : FoamCell k} (hρ : ρ ∈ klrFoamRel k n o x y) :
    φ ρ ∈ klrFoamRel K n o x y := by
  obtain ⟨h₀, h⟩ := hρ
  refine ⟨h₀, ?_⟩
  rcases h with ⟨L, a, c, e, R, ha, hc, ho, hx, hy, h⟩ |
    ⟨L, a, b, c, d, R, ha, hb, hab, ho, hx, hy, h⟩ | ⟨L, a, c, e, R, ha, hc, ho, hx, hy, h⟩ |
    ⟨L, e, R, ho, hx, hy, h⟩ | ⟨L, e, R, ho, hx, hy, h⟩
  all_goals subst h
  · exact Or.inl ⟨L, a, c, e, R, ha, hc, ho, hx, hy, by
      simp only [map_sub, map_mul, map_squareToI hφ, map_squareToN hφ, map_squareSum hφ]⟩
  · exact Or.inr (Or.inl ⟨L, a, b, c, d, R, ha, hb, hab, ho, hx, hy, map_squareSum hφ ..⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨L, a, c, e, R, ha, hc, ho, hx, hy, by
      rw [map_sub, map_squareSum hφ]
      split_ifs
      · rw [map_mul, map_squareToI hφ, map_squareToN hφ]
      · rw [map_zero]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L, e, R, ho, hx, hy, by
      simp only [map_sub, map_one, map_tripleFirstA hφ, map_tripleSecondA hφ]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨L, e, R, ho, hx, hy, by
      simp only [map_sub, map_one, map_tripleFirstB hφ, map_tripleSecondB hφ]⟩)))

/-- The pitchfork relations go to pitchfork relations. -/
theorem map_mem_pitchforkRel {ρ : FoamCell k} (hρ : ρ ∈ pitchforkRel k o x y) :
    φ ρ ∈ pitchforkRel K o x y := by
  rcases hρ with ⟨L, a, b, d, e, R, ho, h⟩ | ⟨L, a, b, e, d, R, ho, h⟩
  · refine Or.inl ⟨L, a, b, d, e, R, ho, ?_⟩
    rcases h with ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩
    · exact Or.inl ⟨hx, hy, by simp only [map_sub, map_mul, map_whisk hφ, map_placed hφ,
        map_squareToI hφ, map_mergeAssoc hφ]⟩
    · exact Or.inr ⟨hx, hy, by simp only [map_sub, map_mul, map_whisk hφ, map_placed hφ,
        map_squareToN hφ, map_mergeCoassoc hφ]⟩
  · refine Or.inr ⟨L, a, b, e, d, R, ho, ?_⟩
    rcases h with ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩
    · exact Or.inl ⟨hx, hy, by simp only [map_sub, map_mul, map_whisk hφ, map_placed hφ,
        map_squareToI hφ]⟩
    · exact Or.inr ⟨hx, hy, by simp only [map_sub, map_mul, map_whisk hφ, map_placed hφ,
        map_squareToN hφ]⟩

/-- **The relations over `k` go to relations over `K`.** -/
theorem map_mem_foamRel {ρ : FoamCell k} (hρ : ρ ∈ foamRel k n o x y) :
    φ ρ ∈ foamRel K n o x y := by
  rcases hρ with ((((⟨h, hxy, rfl⟩ | h) | h) | (h | h)) | h) | h
  · exact .inl (.inl (.inl (.inl (.inl ⟨h, hxy, map_one φ⟩))))
  · exact .inl (.inl (.inl (.inl (.inr (map_mem_isotopyRel hφ h)))))
  · exact .inl (.inl (.inl (.inr (map_mem_seamRel hφ h))))
  · exact .inl (.inl (.inr (.inl (map_mem_decorationRel hφ h))))
  · exact .inl (.inl (.inr (.inr (map_mem_nilHeckeFoamRel hφ h))))
  · exact .inl (.inr (map_mem_klrFoamRel hφ h))
  · exact .inr (map_mem_pitchforkRel hφ h)

/-- A change of scalars sends combinations of diagrams to combinations of diagrams. -/
theorem map_mem_cells {m : FoamCell k}
    (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o x y) :
    φ m ∈ cells K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    refine Submodule.subset_span ⟨d, hd, ?_⟩
    rw [map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun l _ => hφ l)
  | zero => simp
  | add m m' _ _ ih ih' => simpa using add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul, ← algebraMap_smul K]
    exact Submodule.smul_mem _ _ ih

/-- **The consequences of the relations over `k` go to those over `K`.** -/
theorem map_mem_ideal {m : FoamCell k}
    (hm : m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n) o x y) :
    φ m ∈ ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel K n) o x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    refine Submodule.subset_span ⟨u, v, x', y', φ ρ, φ α, φ β, ?_, map_mem_cells hφ hρ,
      map_mem_cells hφ hα, map_mem_cells hφ hβ, by rw [map_mul, map_mul, map_whisk hφ]⟩
    rcases hρR with h | ⟨p, g, q, g', r, h₁, h₂, rfl⟩
    · exact Or.inl (map_mem_foamRel hφ h)
    · exact Or.inr ⟨p, g, q, g', r, h₁, h₂, by simp [hφ]⟩
  | zero => simp
  | add m m' _ _ ih ih' => simpa using add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul, ← algebraMap_smul K]
    exact Submodule.smul_mem _ _ ih

end FoamCat.BaseChange
