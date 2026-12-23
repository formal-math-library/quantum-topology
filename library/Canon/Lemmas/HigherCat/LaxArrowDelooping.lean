import Canon.Lemmas.HigherCat.LaxArrowOrdered
import Canon.Lemmas.HigherCat.OrderedDelooping

/-!
# Lax arrows in the delooping of an ordered group

Let `φ`, `ψ` be homomorphisms to an abelian group `M` with a submonoid `Q`, such that `φ a - ψ a`
lies in `Q` for every arrow `a` of the source. Then there is a symmetric monoidal functor to the
lax arrows of the delooping of `M` whose ends are `φ` and `ψ`: the square of `a` is filled by the
2-morphism from `ψ a` to `φ a`.

## Main definitions

* `HigherCat.BasedComplex.weights P Q B`: functions on the 1-cells of a complex, the functors from
  its 2-category to the delooping.
* `HigherCat.orderedDelooping.toLaxArrow h`: the functor to the lax arrows.

## Main results

* `HigherCat.orderedDelooping.toLaxArrow_end`: its ends are `φ` and `ψ`.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat.NUpleSimplicialSpace

namespace HigherCat

variable {M N : Type u} [AddCommGroup M] [AddCommGroup N]

namespace BasedComplex

/-- The functions on the 1-cells of a complex with values in `P` whose value at the boundary of
every 2-cell lies in `Q`. -/
def weights (P Q : AddSubmonoid M) (B : BasedComplex) : AddSubmonoid (B.cell → M) where
  carrier := {W | (∀ p, B.dim p ≠ 1 → W p = 0) ∧ (∀ p, W p ∈ P) ∧
    ∀ q, B.dim q = 2 → ∑ p, B.bdry q p • W p ∈ Q}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => P.zero_mem, fun q _ => by simp⟩
  add_mem' {V W} hV hW := ⟨fun p hp => by
      rw [Pi.add_apply, hV.1 p hp, hW.1 p hp, add_zero],
    fun p => P.add_mem (hV.2.1 p) (hW.2.1 p), fun q hq => by
      simpa [Finset.sum_add_distrib] using Q.add_mem (hV.2.2 q hq) (hW.2.2 q hq)⟩

namespace weights

variable {P Q : AddSubmonoid M} {R : AddSubmonoid N}

/-- The pull-back along a map of complexes. -/
def pull {A B : BasedComplex} (f : A ⟶ B) : weights P Q B →+ weights P Q A where
  toFun W := ⟨fun a => ∑ b, f.mat a b • W.1 b,
    fun a ha => Finset.sum_eq_zero fun b _ => by
      by_cases h : f.mat a b = 0
      · rw [h, zero_smul]
      · rw [W.2.1 b ((f.dim_eq a b h).trans_ne ha), smul_zero],
    fun a => sum_mem fun b _ => zsmul_mem_of_nonneg P (f.nonneg a b) (W.2.2.1 b),
    fun a ha => by
      have h : ∑ a', A.bdry a a' • ∑ b, f.mat a' b • W.1 b =
          ∑ b, f.mat a b • ∑ b', B.bdry b b' • W.1 b' := by
        simp only [Finset.smul_sum, smul_smul]
        refine Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm)
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [← Finset.sum_smul, ← Finset.sum_smul]
        exact congrArg (· • W.1 b') (congrFun (congrFun f.bdry_comm a) b').symm
      rw [h]
      refine sum_mem fun b _ => ?_
      by_cases hb : f.mat a b = 0
      · rw [hb, zero_smul]
        exact Q.zero_mem
      · exact zsmul_mem_of_nonneg Q (f.nonneg a b) (W.2.2.2 b ((f.dim_eq a b hb).trans ha))⟩
  map_zero' := by
    ext a
    simp
  map_add' V W := by
    ext a
    simp [smul_add, Finset.sum_add_distrib]

/-- Pulling back along a composite is pulling back twice. -/
theorem pull_comp {A B C : BasedComplex} (f : A ⟶ B) (g : B ⟶ C) (W : weights P Q C) :
    pull (f ≫ g) W = pull f (pull g W) := by
  refine Subtype.ext (funext fun a => ?_)
  change ∑ c, (f.mat * g.mat) a c • W.1 c = ∑ b, f.mat a b • ∑ c, g.mat b c • W.1 c
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-! ### Functions on a grid -/

/-- The value of a function at the boundary of a suspended cell of a row. -/
theorem sum_bdry_row {k : ℕ} {A : BasedComplex} (W : (row k A).cell → M) (e : Fin k) (a : A.cell) :
    ∑ p, (row k A).bdry (Sum.inr (e, a)) p • W p =
      (if A.dim a = 0 then W (Sum.inl e.succ) - W (Sum.inl e.castSucc) else 0) +
        ∑ b, A.bdry a b • W (Sum.inr (e, b)) := by
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)
  · change ∑ v : Fin (k + 1), rowEnds k A (e, a) v • W (Sum.inl v) = _
    simp only [rowEnds, Matrix.of_apply]
    split_ifs
    · simp [sub_smul, ite_smul]
    · simp
  · refine (Fintype.sum_prod_type _).trans ((Finset.sum_eq_single e (fun e' _ he => ?_)
      fun h => absurd (Finset.mem_univ e) h).trans ?_)
    · refine Finset.sum_eq_zero fun b _ => ?_
      change ((1 : Matrix (Fin k) (Fin k) ℤ) e e' * A.bdry a b) • _ = (0 : M)
      rw [Matrix.one_apply_ne he.symm, zero_mul, zero_smul]
    · refine Finset.sum_congr rfl fun b _ => ?_
      change ((1 : Matrix (Fin k) (Fin k) ℤ) e e * A.bdry a b) • _ = A.bdry a b • _
      rw [Matrix.one_apply_eq, one_mul]

/-- The value of a function at the boundary of a 2-cell of a grid. -/
theorem sum_bdry_pasting {K : Fin 3 → SimplexCategory} (W : ((pasting 3).obj K).cell → M)
    (e : Fin (K 0).len) (e' : Fin (K 1).len) (v : Fin ((K 2).len + 1)) :
    ∑ p, ((pasting 3).obj K).bdry (Sum.inr (e, Sum.inr (e', Sum.inl v))) p • W p =
      W (Sum.inr (e, Sum.inl e'.succ)) - W (Sum.inr (e, Sum.inl e'.castSucc)) := by
  refine (sum_bdry_row (A := (pasting 2).obj fun i => K i.succ) W e _).trans ?_
  refine (congrArg (· + _) (if_neg (Nat.succ_ne_zero _))).trans ((zero_add _).trans ?_)
  refine (sum_bdry_row (A := (pasting 1).obj fun i => K i.succ.succ)
    (fun b => W (Sum.inr (e, b))) e' _).trans ?_
  refine (congrArg₂ (· + ·) (if_pos rfl) (Finset.sum_eq_zero fun p _ => ?_)).trans (add_zero _)
  rcases p with w | q <;> exact zero_smul ℤ _

/-- The cell of the delooping on which a function on a grid takes its values. -/
def string {K : Fin 3 → SimplexCategory} :
    weights P Q ((pasting 3).obj K) →+ orderedDelooping.cells P Q ((initFunctor 2).obj K) where
  toFun W := ⟨fun (e : Fin (K 0).len) (j : Fin ((K 1).len + 1)) => W.1 (Sum.inr (e, Sum.inl j)),
    fun e => ⟨fun j => W.2.2.1 _, fun i j hij => by
      have htrans : IsTrans M fun a b => b - a ∈ Q :=
        ⟨fun a b c h₁ h₂ => by simpa using Q.add_mem h₂ h₁⟩
      rcases hij.eq_or_lt with rfl | h
      · rw [sub_self]
        exact Q.zero_mem
      exact (Fin.liftFun_iff_succ (fun a b => b - a ∈ Q)
        (f := fun j : Fin ((K 1).len + 1) => W.1 (Sum.inr (e, Sum.inl j)))).2 (fun e' =>
          sum_bdry_pasting W.1 e e' 0 ▸ W.2.2.2 (Sum.inr (e, Sum.inr (e', Sum.inl 0))) rfl) h⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The cell of a function is natural in the grid. -/
theorem string_pull {K K' : Fin 3 → SimplexCategory} (g : K' ⟶ K)
    (W : weights P Q ((pasting 3).obj K)) : string (pull ((pasting 3).map g) W) =
      orderedDelooping.comap ((initFunctor 2).map g) (string W) := by
  refine Subtype.ext (funext fun e => funext fun j => ?_)
  change ∑ p, ((pasting 3).map g).mat (Sum.inr (e, Sum.inl j)) p • W.1 p =
    ∑ e', edgeCoeff (g 0).toOrderHom e e' • W.1 (Sum.inr (e', Sum.inl ((g 1).toOrderHom j)))
  refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun v _ => zero_smul ℤ _) ((Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun e' _ => ?_))).trans (zero_add _))
  refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·)
    ((Finset.sum_eq_single ((g 1).toOrderHom j) (fun v _ hv => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_)
    (Finset.sum_eq_zero fun p _ => ?_)).trans (add_zero _))
  · change (edgeCoeff (g 0).toOrderHom e e' * if (g 1).toOrderHom j = v then 1 else 0) • _ = (0 : M)
    rw [if_neg hv.symm, mul_zero, zero_smul]
  · change (edgeCoeff (g 0).toOrderHom e e' *
      if (g 1).toOrderHom j = (g 1).toOrderHom j then 1 else 0) • _ = _
    rw [if_pos rfl, mul_one]
  · change (edgeCoeff (g 0).toOrderHom e e' * 0) • _ = (0 : M)
    rw [mul_zero, zero_smul]

/-- The function on a grid with a given cell. -/
def ofString {K : Fin 3 → SimplexCategory} :
    orderedDelooping.cells P Q ((initFunctor 2).obj K) →+ weights P Q ((pasting 3).obj K) where
  toFun s := ⟨Sum.elim (fun _ => 0) fun p => Sum.elim (s.1 p.1) (fun _ => 0) p.2, by
    rintro (v | ⟨e, j | q⟩) h
    · rfl
    · exact absurd rfl h
    · rfl, by
    rintro (v | ⟨e, j | q⟩)
    · exact P.zero_mem
    · exact (s.2 e).1 j
    · exact P.zero_mem, by
    rintro (v | ⟨e, j | ⟨e', v | q⟩⟩) h
    · exact absurd h (show ¬ 0 = 2 by decide)
    · exact absurd h (show ¬ 1 = 2 by decide)
    · exact (congrArg (· ∈ Q) (sum_bdry_pasting (M := M) _ e e' v)).mpr
        ((s.2 e).2 _ _ (Fin.castSucc_le_succ e'))
    · exact absurd (Nat.succ.inj (Nat.succ.inj h)) (Nat.succ_ne_zero _)⟩
  map_zero' := by
    refine Subtype.ext (funext ?_)
    rintro (v | ⟨e, j | q⟩) <;> rfl
  map_add' s t := by
    refine Subtype.ext (funext ?_)
    rintro (v | ⟨e, j | q⟩)
    exacts [(add_zero _).symm, rfl, (add_zero _).symm]

/-- A function on a grid is determined by its cell. -/
theorem string_injective {K : Fin 3 → SimplexCategory} :
    Function.Injective (string : weights P Q ((pasting 3).obj K) →+ _) := by
  intro V W h
  refine Subtype.ext (funext ?_)
  rintro (v | ⟨e, j | q⟩)
  · have hv : ((pasting 3).obj K).dim (Sum.inl v) ≠ 1 := Nat.zero_ne_one
    exact (V.2.1 _ hv).trans (W.2.1 _ hv).symm
  · exact congrFun (congrFun (congrArg Subtype.val h) e) j
  · have hq : ((pasting 3).obj K).dim (Sum.inr (e, Sum.inr q)) ≠ 1 :=
      fun h => Nat.succ_ne_zero _ (Nat.succ.inj h)
    exact (V.2.1 _ hq).trans (W.2.1 _ hq).symm

/-! ### Functions on the tensor product with an arrow -/

/-- The value at the boundary of a cell of a function that is given by one homomorphism for each
of the two ends of the arrow and for the arrow. -/
theorem sum_bdry_withArrow {B : BasedComplex} (c : Fin 3 → N →+ M) (V : B.cell → N) (q : B.cell)
    (i : Fin 3) : ∑ p, (withArrow.obj B).bdry (q, i) p • c p.2 (V p.1) =
      c i (∑ b, B.bdry q b • V b) + ∑ j, arrowBdry i j • c j ((-1 : ℤ) ^ B.dim q • V q) := by
  refine (Fintype.sum_prod_type _).trans ?_
  change ∑ b, ∑ j, (B.bdry q b * (1 : Matrix (Fin 3) (Fin 3) ℤ) i j +
    B.signs q b * arrowBdry i j) • c j (V b) = _
  simp only [add_smul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_))
  · simp [Matrix.one_apply, ite_smul, map_sum]
  · simp [signs, Matrix.diagonal_apply, ite_smul, mul_comm, mul_smul]

/-- The function that is given by `φ` at the end `0`, by `ψ` at the end `1` and zero on the arrows
over the vertices. -/
def lax {φ ψ : N →+ M} (h : ∀ a ∈ R, φ a - ψ a ∈ Q) (B : BasedComplex) :
    weights R ⊥ B →+ weights ⊤ Q (withArrow.obj B) where
  toFun V := ⟨fun p => (![φ, ψ, 0] : Fin 3 → N →+ M) p.2 (V.1 p.1), by
    rintro ⟨b, i⟩ hb
    by_cases hi : i = 2
    · subst hi
      rfl
    · have : B.dim b ≠ 1 := fun e => hb (congrArg₂ (· + ·) e (if_neg hi))
      change (![φ, ψ, 0] : Fin 3 → N →+ M) i (V.1 b) = 0
      rw [V.2.1 b this, map_zero], fun _ => trivial, by
    rintro ⟨q, i⟩ hq
    refine (congrArg (· ∈ Q) (sum_bdry_withArrow ![φ, ψ, 0] V.1 q i)).mpr ?_
    change B.dim q + (if i = 2 then 1 else 0) = 2 at hq
    fin_cases i
    · have hV : ∑ b, B.bdry q b • V.1 b = 0 := V.2.2.2 q hq
      simp [hV, arrowBdry, Fin.sum_univ_three]
    · have hV : ∑ b, B.bdry q b • V.1 b = 0 := V.2.2.2 q hq
      simp [hV, arrowBdry, Fin.sum_univ_three]
    · have hq : B.dim q = 1 := Nat.succ.inj hq
      simpa [arrowBdry, hq, Fin.sum_univ_three, neg_add_eq_sub] using h _ (V.2.2.1 q)⟩
  map_zero' := Subtype.ext (funext fun p => map_zero ((![φ, ψ, 0] : Fin 3 → N →+ M) p.2))
  map_add' _ _ := Subtype.ext (funext fun p =>
    map_add ((![φ, ψ, 0] : Fin 3 → N →+ M) p.2) _ _)

/-- This function is natural in the complex. -/
theorem pull_lax {φ ψ : N →+ M} (h : ∀ a ∈ R, φ a - ψ a ∈ Q) {A B : BasedComplex} (f : A ⟶ B)
    (V : weights R ⊥ B) : pull (withArrow.map f) (lax h B V) = lax h A (pull f V) := by
  refine Subtype.ext (funext fun ⟨a, i⟩ => ?_)
  refine (Fintype.sum_prod_type _).trans ?_
  change ∑ b, ∑ j, (f.mat a b * (1 : Matrix (Fin 3) (Fin 3) ℤ) i j) •
    (![φ, ψ, 0] : Fin 3 → N →+ M) j (V.1 b) =
      (![φ, ψ, 0] : Fin 3 → N →+ M) i (∑ b, f.mat a b • V.1 b)
  simp [Matrix.one_apply, ite_smul, map_sum]

/-- At the ends of the arrow it is given by `φ` and `ψ`. -/
theorem pull_endInclusion_lax {φ ψ : N →+ M} (h : ∀ a ∈ R, φ a - ψ a ∈ Q) (ε : Fin 2)
    {B : BasedComplex} (V : weights R ⊥ B) (b : B.cell) :
    (pull ((endInclusion ε).app B) (lax h B V)).1 b = (if ε = 0 then φ else ψ) (V.1 b) := by
  refine (Fintype.sum_prod_type _).trans ?_
  change ∑ b', ∑ j, (if j = ε.castSucc then (1 : Matrix B.cell B.cell ℤ) b b' else 0) •
    (![φ, ψ, 0] : Fin 3 → N →+ M) j (V.1 b') = _
  fin_cases ε <;> simp [Matrix.one_apply, ite_smul]

end weights

end BasedComplex

open BasedComplex

namespace orderedDelooping

variable {Q : AddSubmonoid M} {R : AddSubmonoid N} {φ ψ : N →+ M}

/-- A cell of the source as a function on its grid tensored with an arrow. -/
def laxWeight (h : ∀ a ∈ R, φ a - ψ a ∈ Q) (l : Fin 2 → SimplexCategory) :
    cells R ⊥ l →+ weights ⊤ Q (withArrow.obj ((pasting 3).obj ((appendZero 2).obj l))) :=
  ((weights.lax h _).comp weights.ofString).comp (comap ((appendZeroInit 2).app l))

/-- These functions are natural in the multi-index. -/
theorem pull_laxWeight (h : ∀ a ∈ R, φ a - ψ a ∈ Q) {l l' : Fin 2 → SimplexCategory} (g : l' ⟶ l)
    (s : cells R ⊥ l) :
    weights.pull (withArrow.map ((pasting 3).map ((appendZero 2).map g))) (laxWeight h l s) =
      laxWeight h l' (comap g s) := by
  refine (weights.pull_lax h _ _).trans (congrArg (weights.lax h _) (weights.string_injective ?_))
  refine (weights.string_pull _ _).trans ?_
  exact (comap_comp _ _ _).symm.trans ((congrArg (comap · s)
    ((appendZeroInit 2).naturality g)).trans (comap_comp _ _ _))

/-- At the ends of the arrow these functions are the images of the cell under `φ` and `ψ`. -/
theorem string_laxWeight_end (h : ∀ a ∈ R, φ a - ψ a ∈ Q) (ε : Fin 2)
    {K : Fin 3 → SimplexCategory} {l : Fin 2 → SimplexCategory} (g : K ⟶ (appendZero 2).obj l)
    (s : cells R ⊥ l) :
    weights.string (weights.pull ((pasting 3).map g ≫ (endInclusion ε).app _) (laxWeight h l s)) =
      comap ((initFunctor 2).map g ≫ (appendZeroInit 2).app l)
        (mapCells R Q (if ε = 0 then φ else ψ) l s) := by
  refine (congrArg weights.string (weights.pull_comp _ _ _)).trans ((weights.string_pull _ _).trans
    (Eq.trans (congrArg _ ?_) (comap_comp _ _ _).symm))
  refine Eq.trans ?_ (comap_mapCells _ _ _).symm
  exact Subtype.ext (funext fun e => funext fun j => weights.pull_endInclusion_lax h ε _ _)

/-- A tuple of cells of the source as a map from the nerve of its grid tensored with an arrow. -/
def laxGrid (h : ∀ a ∈ R, φ a - ψ a ∈ Q) (l : Fin 2 → SimplexCategory) {m : SegalGamma}
    (a : Fin m → cells R ⊥ l) :
    (arrowGrid.{u} 2).obj l ⟶ ((orderedDelooping ⊤ Q).obj m).extension where
  app K :=
    { app := fun _ => ↾fun f i => weights.string (weights.pull f.down (laxWeight h l (a i)))
      naturality := fun _ _ _ => rfl }
  naturality K K' g := by
    ext L f
    exact funext fun i => (congrArg weights.string (weights.pull_comp _ _ _)).trans
      (weights.string_pull _ _)

/-- The functor to the lax arrows whose squares are filled by the 2-morphisms from `ψ a` to
`φ a`. -/
def toLaxArrow (h : ∀ a ∈ R, φ a - ψ a ∈ Q) :
    orderedDelooping R ⊥ ⟶ laxArrow (orderedDelooping ⊤ Q) where
  app m :=
    { app := fun l => coherentNat.ofDiscrete fun a : Fin m → cells R ⊥ l.unop =>
        laxGrid h l.unop a
      naturality := fun l l' g => by
        ext q a
        refine Subtype.ext (funext fun r => funext fun σ => ?_)
        ext s ⟨x, t, y⟩
        exact funext fun i => congrArg weights.string ((congrArg (weights.pull _)
          (pull_laxWeight h g.unop (a i)).symm).trans ((weights.pull_comp _ _ _).symm.trans
            (congrArg (weights.pull · _) (Category.assoc _ _ _)))) }
  naturality m m' f := by
    ext l q a
    refine Subtype.ext (funext fun r => funext fun σ => ?_)
    ext s ⟨x, t, y⟩
    exact gammaPush_map ((weights.string.comp (weights.pull
      ((pasting 3).map σ.hom.unop ≫ x.down))).comp (laxWeight h l.unop)) f.hom.toFun a

/-- The ends of this functor are given by `φ` and `ψ`. -/
theorem toLaxArrow_end (h : ∀ a ∈ R, φ a - ψ a ∈ Q) (ε : Fin 2) :
    toLaxArrow h ≫ laxArrowEnd ε (orderedDelooping ⊤ Q) =
      ofHom R Q (if ε = 0 then φ else ψ) ≫ toLaxArrowEndsModel (orderedDelooping ⊤ Q) := by
  ext m l q a
  refine Subtype.ext (funext fun r => funext fun σ => ?_)
  ext s ⟨x, t, y⟩
  refine Eq.trans ?_ (section_app_apply ((orderedDelooping ⊤ Q).obj m) l
    (((((ofHom R Q (if ε = 0 then φ else ψ)).app m).app l).app q) a) r σ x t y).symm
  refine funext fun i => ?_
  refine Eq.trans ?_ (string_laxWeight_end h ε (σ.hom.unop ≫ x.down) (a i))
  exact congrArg (fun g => weights.string (weights.pull g (laxWeight h l.unop (a i))))
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((pasting 3).map_comp σ.hom.unop x.down).symm))

end orderedDelooping

end HigherCat
