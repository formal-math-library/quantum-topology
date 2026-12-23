import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Links2.SingularHomology.CrossProduct
import Canon.Lemmas.Links2.SingularHomology.IntegralChains
import Canon.Published2.SingularHomology.AffineSimplex

/-!
# The difference of two chains of Euclidean space

The cross product of two chains of `ℝⁿ` is mapped to `ℝⁿ` by `(x, y) ↦ x - y`.

## Main results

* `Published2.SingularHomology.bd_crossTo_mem`: the boundary of a cross product lies over the
  boundaries of the factors.
* `Published2.SingularHomology.differenceChain_mem_relativeCycles`: if neither chain meets the
  boundary of the other, the boundary of the difference chain misses the origin.
* `Published2.SingularHomology.differenceChain_affineSimplex`: the difference chain of two affine
  simplices.
-/

noncomputable section

universe v u

namespace Published2.SingularHomology

open CategoryTheory Opposite Simplicial AlgebraicTopology Finset
open ChainFactorization.EilenbergZilber

section CrossProduct

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {p q n : ℕ}

/-- The Leibniz rule for points and chains of positive dimension. -/
theorem bd_crossTo_zero_left (h : 0 + (q + 1) = n + 1)
    (a : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ →₀ R)
    (b : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q + 1⦌ →₀ R) :
    bd R (X × Y) n (crossTo R X Y h a b) =
      crossTo R X Y (show 0 + q = n by omega) a (bd R Y q b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | single σ r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | single τ s =>
      have e1 : bd R (X × Y) n (readProduct R σ τ (n + 1) (Shuffle.cross h id id)) =
          readProduct R σ τ n (Shuffle.boundary n (Shuffle.cross h id id)) := d_readProduct R σ τ _
      have e2 : bd R Y q (Finsupp.single τ s) = ∑ m : Fin (q + 2),
          Finsupp.single ((TopCat.toSSet.obj (TopCat.of Y)).δ m τ) ((-1 : R) ^ (m : ℕ) * s) :=
        d_single R τ s
      have e3 : Shuffle.boundary n (Shuffle.cross h (id : Fin (0 + 1) → _) (id : Fin (q + 2) → _)) =
          ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
            Shuffle.cross (show 0 + q = n by omega) id j.succAbove := by
        rw [Shuffle.boundary_cross_eq, EZ.shuffle_boundary n (fun f f' g g' hf hg => by
          rw [Shuffle.cell_congr n _ _ hf hg]) h, if_pos rfl, if_neg (Nat.succ_ne_zero q),
          sum_range]
        simp only [zero_add, pow_zero, one_smul,
          Shuffle.sum_face_right (show 0 + q = n by omega) (id : Fin (0 + 1) → _) id]
        rfl
      rw [crossTo_single, map_smul, e1, e3, e2, map_sum, map_sum, smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [crossTo_single, readProduct_δ_right, map_smul, ← Int.cast_smul_eq_zsmul R, smul_smul]
      congr 1
      push_cast
      ring

/-- The Leibniz rule for chains of positive dimension and points. -/
theorem bd_crossTo_zero_right (h : p + 1 + 0 = n + 1)
    (a : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌ →₀ R)
    (b : (TopCat.toSSet.obj (TopCat.of Y)) _⦋0⦌ →₀ R) :
    bd R (X × Y) n (crossTo R X Y h a b) =
      crossTo R X Y (show p + 0 = n by omega) (bd R X p a) b := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | single σ r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | single τ s =>
      have e1 : bd R (X × Y) n (readProduct R σ τ (n + 1) (Shuffle.cross h id id)) =
          readProduct R σ τ n (Shuffle.boundary n (Shuffle.cross h id id)) := d_readProduct R σ τ _
      have e2 : bd R X p (Finsupp.single σ r) = ∑ m : Fin (p + 2),
          Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ m σ) ((-1 : R) ^ (m : ℕ) * r) :=
        d_single R σ r
      have e3 : Shuffle.boundary n (Shuffle.cross h (id : Fin (p + 2) → _) (id : Fin (0 + 1) → _)) =
          ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
            Shuffle.cross (show p + 0 = n by omega) j.succAbove id := by
        rw [Shuffle.boundary_cross_eq, EZ.shuffle_boundary n (fun f f' g g' hf hg => by
          rw [Shuffle.cell_congr n _ _ hf hg]) h, if_pos rfl, if_neg (Nat.succ_ne_zero p),
          sum_range]
        simp only [add_zero, smul_zero, Nat.add_sub_cancel,
          Shuffle.sum_face_left (show p + 0 = n by omega) id (id : Fin (0 + 1) → _)]
        rfl
      rw [crossTo_single, map_smul, e1, e3, e2, map_sum, map_sum, smul_sum, LinearMap.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [crossTo_single, readProduct_δ_left, map_smul, ← Int.cast_smul_eq_zsmul R, smul_smul]
      congr 1
      push_cast
      ring

/-- Induced maps commute with boundaries. -/
theorem bd_push (f : C(X, Y)) (n : ℕ) (a : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ R) :
    bd R Y n (push R f (n + 1) a) = push R f n (bd R X n a) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).comm (n + 1) n)) a

end CrossProduct

section Carried

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}

/-- The cross product of a chain of `A` and a chain of `B` is a chain of `A × B`. -/
theorem crossTo_mem {A : Set X} {B : Set Y} (h : p + q = n) {a : singularChain X p}
    {b : singularChain Y q} (ha : a ∈ singularChainsIn X A p) (hb : b ∈ singularChainsIn Y B q) :
    crossTo ℤ X Y h a b ∈ singularChainsIn (X × Y) (A ×ˢ B) n := by
  rw [mem_singularChainsIn_iff] at ha hb
  rw [← Finsupp.sum_single a, ← Finsupp.sum_single b, Finsupp.sum, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [crossTo_single]
  refine Submodule.smul_mem _ _ ?_
  rw [readProduct, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  exact single_mem_singularChainsIn_of_forall_mem _
    (fun z => Set.mk_mem_prod (ha σ hσ _) (hb τ hτ _)) 1

/-- The boundary of the cross product of `a` and `b` consists of simplices over the boundary of `a`
and of simplices over the boundary of `b`. -/
theorem bd_crossTo_mem {A A' : Set X} {B B' : Set Y} (h : p + q = n + 1) {a : singularChain X p}
    {b : singularChain Y q} (ha : a ∈ singularChainsIn X A p) (ha' : a ∈ relativeCycles ℤ A' p)
    (hb : b ∈ singularChainsIn Y B q) (hb' : b ∈ relativeCycles ℤ B' q) :
    bd ℤ (X × Y) n (crossTo ℤ X Y h a b) ∈
      singularChainsIn (X × Y) (A' ×ˢ B ∪ A ×ˢ B') n := by
  have h1 := singularChainsIn_mono (Set.subset_union_left (s := A' ×ˢ B) (t := A ×ˢ B')) n
  have h2 := singularChainsIn_mono (Set.subset_union_right (s := A' ×ˢ B) (t := A ×ˢ B')) n
  rcases p with _ | p
  · obtain rfl : q = n + 1 := by omega
    rw [bd_crossTo_zero_left]
    exact h2 (crossTo_mem _ ha hb')
  rcases q with _ | q
  · obtain rfl : p = n := by omega
    rw [bd_crossTo_zero_right]
    exact h1 (crossTo_mem _ ha' hb)
  rw [bd_crossTo]
  exact Submodule.add_mem _ (h1 (crossTo_mem _ ha' hb))
    (Submodule.smul_mem _ _ (h2 (crossTo_mem _ ha hb')))

/-- A map that sends `A` to `B` sends chains of `A` to chains of `B`. -/
theorem push_mem (f : C(X, Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B)
    {a : singularChain X n} (ha : a ∈ singularChainsIn X A n) :
    push ℤ f n a ∈ singularChainsIn Y B n := by
  rw [mem_singularChainsIn_iff] at ha
  rw [← Finsupp.sum_single a, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact single_mem_singularChainsIn_of_forall_mem _ (fun z => h (ha σ hσ z)) _

end Carried

section Difference

variable {n p q : ℕ}

/-- The image of the cross product of two chains of `ℝⁿ` under the map `(x, y) ↦ x - y`. -/
def differenceChain (c : ((TopCat.singularChainComplexOver ℤ).obj
      (TopCat.of (EuclideanSpace ℝ (Fin n)))).X p)
    (d : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin n)))).X q) :
    ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin n)))).X (p + q) :=
  (((TopCat.singularChainComplexOver ℤ).map (TopCat.ofHom (ContinuousMap.fst - ContinuousMap.snd :
    C(EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), _)))).f (p + q)).hom
    (crossProduct ℤ p q c d)

/-- If no difference of a point of one chain and a point of the boundary of the other is `a`, then
the boundary of the difference chain misses `a`. -/
theorem differenceChain_mem_relativeCycles {A A' B B' : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)}
    {c : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin n)))).X p}
    {d : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin n)))).X q}
    (hc : c ∈ subspaceChains ℤ A p) (hc' : c ∈ relativeCycles ℤ A' p)
    (hd : d ∈ subspaceChains ℤ B q) (hd' : d ∈ relativeCycles ℤ B' q)
    (h1 : ∀ x ∈ A', ∀ y ∈ B, x - y ≠ a) (h2 : ∀ x ∈ A, ∀ y ∈ B', x - y ≠ a) :
    differenceChain c d ∈ relativeCycles ℤ {a}ᶜ (p + q) := by
  suffices h : ∀ (k : ℕ) (hk : p + q = k),
      push ℤ (ContinuousMap.fst - ContinuousMap.snd : C(EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))) k (crossTo ℤ _ _ hk c d) ∈
          relativeCycles ℤ {a}ᶜ k from h _ rfl
  intro k hk
  cases k with
  | zero => exact mem_relativeCycles_int.2 (Submodule.zero_mem _)
  | succ k =>
    change bd ℤ _ k (push ℤ _ (k + 1) (crossTo ℤ _ _ hk c d)) ∈ singularChainsIn _ {a}ᶜ k
    rw [bd_push]
    refine push_mem _ ?_ (bd_crossTo_mem hk hc hc' hd hd')
    rintro ⟨x, y⟩ (h | h)
    · exact h1 x h.1 y h.2
    · exact h2 x h.1 y h.2

/-- The difference of two affine simplices over a simplex of the product. -/
theorem map_productFace_affineSimplex {m : ℕ} (v : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (w : Fin (q + 1) → EuclideanSpace ℝ (Fin n)) (t : Fin (m + 1) → Fin (p + 1) × Fin (q + 1)) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst - ContinuousMap.snd :
      C(EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), _)))).app (op ⦋m⦌)
        (productFace (affineSimplex v) (affineSimplex w) t) =
      affineSimplex fun j => v (t j).1 - w (t j).2 := by
  refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun z => ?_)
  change SingularSimplex.affine v (stdSimplex.map (Prod.fst ∘ t) z) -
    SingularSimplex.affine w (stdSimplex.map (Prod.snd ∘ t) z) =
      SingularSimplex.affine (fun j => v (t j).1 - w (t j).2) z
  rw [SingularSimplex.affine_map, SingularSimplex.affine_map]
  simp only [SingularSimplex.affine_apply, smul_sub, sum_sub_distrib, Function.comp_apply]

/-- The difference chain of two affine simplices consists of one affine simplex for each shuffle. -/
theorem differenceChain_affineSimplex (v : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (w : Fin (q + 1) → EuclideanSpace ℝ (Fin n)) :
    differenceChain (Finsupp.single (affineSimplex v) (1 : ℤ))
        (Finsupp.single (affineSimplex w) (1 : ℤ)) =
      ∑ s : Shuffle p q,
        Finsupp.single (affineSimplex fun j => v (s.1 j).1 - w (s.1 j).2) s.sign := by
  have h : crossProduct ℤ p q (Finsupp.single (affineSimplex v) (1 : ℤ))
      (Finsupp.single (affineSimplex w) (1 : ℤ)) = ∑ s : Shuffle p q,
        Finsupp.single (productFace (affineSimplex v) (affineSimplex w) s.1) s.sign := by
    rw [crossProduct_single, mul_one, one_smul, Shuffle.crossProduct, map_sum]
    exact sum_congr rfl fun s _ => readProduct_single ℤ _ _ _ _
  refine (congrArg (push ℤ _ (p + q)) h).trans ?_
  refine (map_sum (push ℤ _ (p + q)) _ _).trans (sum_congr rfl fun s _ => ?_)
  rw [push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_productFace_affineSimplex]

end Difference

end Published2.SingularHomology

end
