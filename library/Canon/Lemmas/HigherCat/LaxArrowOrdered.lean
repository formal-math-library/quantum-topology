import Canon.HigherCat.LaxArrow
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# Lax arrows in a preordered commutative monoid

For elements `c₀ ≤ c₁` of a preordered commutative monoid `M` there is, naturally in a tuple of
natural numbers, a lax arrow of `orderedGamma M` from the powers of `c₀` to those of `c₁`: on the
grid of a multi-index tensored with an arrow, a vertex at the end `0` goes to the power of `c₀`
and one at the end `1` to the power of `c₁`.

## Main definitions

* `HigherCat.BasedComplex.endWeight f x`: how much of the image of a cell lies at the vertices
  of the end `1`.
* `HigherCat.orderedGamma.powArrow hc`: the lax arrows between powers.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Kronecker
open HigherCat.NUpleSimplicialSpace

namespace HigherCat

namespace BasedComplex

variable {A A' B B' : BasedComplex}

/-- The indicator of the vertices at the end `1` of a complex tensored with an arrow. -/
def endOne (B : BasedComplex) (p : B.cell × Fin 3) : ℤ :=
  if B.dim p.1 = 0 ∧ p.2 = 1 then 1 else 0

/-- How much of the image of a cell lies at the vertices of the end `1`. -/
def endWeight (f : A ⟶ withArrow.obj B) (x : A.cell) : ℤ :=
  ∑ p : B.cell × Fin 3, f.mat x p * endOne B p

/-- The end weight is at least `0`. -/
theorem endWeight_nonneg (f : A ⟶ withArrow.obj B) (x : A.cell) : 0 ≤ endWeight f x := by
  refine Finset.sum_nonneg fun p _ => mul_nonneg (f.nonneg x p) ?_
  unfold endOne
  split_ifs <;> simp

/-- The end weight of a vertex is at most `1`. -/
theorem endWeight_le_one (f : A ⟶ withArrow.obj B) {x : A.cell} (hx : A.dim x = 0) :
    endWeight f x ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (f.sum_eq_one x hx).le
  refine mul_le_of_le_one_right (f.nonneg x p) ?_
  unfold endOne
  split_ifs <;> simp

/-- Cells of positive dimension have no weight. -/
theorem endWeight_eq_zero (f : A ⟶ withArrow.obj B) {x : A.cell} (hx : A.dim x ≠ 0) :
    endWeight f x = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hf : f.mat x p = 0
  · simp [hf]
  · rw [endOne, if_neg, mul_zero]
    rintro ⟨h₁, h₂⟩
    have h := f.dim_eq x p hf
    change B.dim p.1 + (if p.2 = 2 then 1 else 0) = A.dim x at h
    rw [h₁, h₂] at h
    exact hx h.symm

/-- The weight along a composite is the sum of the weights. -/
theorem endWeight_comp (g : A ⟶ A') (f : A' ⟶ withArrow.obj B) (x : A.cell) :
    endWeight (g ≫ f) x = ∑ y, g.mat x y * endWeight f y := by
  simp only [endWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (∑ y, g.mat x y * f.mat y p) * endOne B p = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

/-- The weight is unchanged by a map of the complex that is tensored with the arrow. -/
theorem endWeight_comp_withArrow (f : A ⟶ withArrow.obj B) (g : B ⟶ B') (x : A.cell) :
    endWeight (f ≫ withArrow.map g) x = endWeight f x := by
  have h : ∀ p : B.cell × Fin 3,
      ∑ q : B'.cell × Fin 3, (g.mat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)) p q * endOne B' q =
        endOne B p := by
    rintro ⟨b, j⟩
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hb : B.dim b = 0
    · have hg : ∀ c, g.mat b c * endOne B' (c, j) = g.mat b c * if j = 1 then 1 else 0 := by
        intro c
        by_cases hc : g.mat b c = 0
        · simp [hc]
        · simp [endOne, (g.dim_eq b c hc).trans hb]
      rw [Finset.sum_congr rfl fun c _ => hg c, ← Finset.sum_mul, g.sum_eq_one b hb]
      simp [endOne, hb]
    · refine (Finset.sum_eq_zero fun c _ => ?_).trans (by simp [endOne, hb])
      by_cases hc : g.mat b c = 0
      · simp [hc]
      · simp [endOne, (g.dim_eq b c hc).trans_ne hb]
  unfold endWeight
  change ∑ q : B'.cell × Fin 3, (∑ p : B.cell × Fin 3,
    f.mat x p * (g.mat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)) p q) * endOne B' q = _
  simp only [Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => ?_)
  simp only [mul_assoc, ← Finset.mul_sum]
  exact congrArg (f.mat x p * ·) (h p)

/-- The weight at the end `ε` is `ε`, on vertices. -/
theorem endWeight_endInclusion (g : A ⟶ B) (ε : Fin 2) {x : A.cell} (hx : A.dim x = 0) :
    endWeight (g ≫ (endInclusion ε).app B) x = (ε : ℕ) := by
  change ∑ p : B.cell × Fin 3, (g.mat * endMat B ε) x p * endOne B p = _
  have h : ∀ b, g.mat x b * (if B.dim b = 0 then (1 : ℤ) else 0) = g.mat x b := by
    intro b
    by_cases hb : g.mat x b = 0
    · simp [hb]
    · simp [(g.dim_eq x b hb).trans hx]
  have h' : (∑ b, if B.dim b = 0 then g.mat x b else 0) = 1 := by
    rw [← g.sum_eq_one x hx]
    exact Finset.sum_congr rfl fun b _ => by rw [← mul_boole]; exact h b
  fin_cases ε <;>
    simp [endMat, endOne, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_and, h']

/-- In a grid the boundary of a cell of dimension `1` is the difference of two vertices. -/
theorem sum_bdry_pasting : ∀ (n : ℕ) (k : Fin n → SimplexCategory)
    (a : ((pasting n).obj k).cell), ((pasting n).obj k).dim a = 1 →
      ∑ v, (if ((pasting n).obj k).dim v = 0 then ((pasting n).obj k).bdry a v else 0) = 0
  | 0, _, _, h => absurd h Nat.zero_ne_one
  | n + 1, k, x, h => by
    change Fin ((k 0).len + 1) ⊕ Fin (k 0).len × _ at x
    rcases x with v | ⟨e, a⟩
    · exact absurd h Nat.zero_ne_one
    · change ((pasting n).obj fun i => k i.succ).dim a + 1 = 1 at h
      refine (Fintype.sum_sum_type _).trans ?_
      have ha : ((pasting n).obj fun i => k i.succ).dim a = 0 := Nat.succ.inj h
      refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => if_pos rfl)
        (Finset.sum_eq_zero fun p _ => if_neg (Nat.succ_ne_zero _))).trans ((add_zero _).trans ?_)
      change ∑ v : Fin ((k 0).len + 1), rowEnds (k 0).len _ (e, a) v = 0
      simp only [rowEnds, Matrix.of_apply]
      refine (Finset.sum_congr rfl fun v _ => if_pos ha).trans ?_
      simp [Finset.sum_sub_distrib]

/-- A vertex of every grid. -/
def baseVertex : ∀ (n : ℕ) (k : Fin n → SimplexCategory),
    {v : ((pasting n).obj k).cell // ((pasting n).obj k).dim v = 0}
  | 0, _ => ⟨(), rfl⟩
  | _ + 1, _ => ⟨Sum.inl 0, rfl⟩

/-- The boundary of a cell of a complex tensored with an arrow has nonnegative weight at the end
`1`, when the edges of the complex have augmentation `0`. -/
theorem sum_bdry_endOne (hB : ∀ a, B.dim a = 1 → ∑ v, (if B.dim v = 0 then B.bdry a v else 0) = 0)
    (p : B.cell × Fin 3) (hp : B.dim p.1 + (if p.2 = 2 then 1 else 0) = 1) :
    0 ≤ ∑ q : B.cell × Fin 3, (B.bdry ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) +
      B.signs ⊗ₖ arrowBdry) p q * endOne B q := by
  obtain ⟨b, j⟩ := p
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, endOne, Matrix.add_apply,
    Matrix.kroneckerMap_apply]
  fin_cases j
  · simp [arrowBdry, Matrix.one_apply]
  · simp only [Fin.isValue] at hp
    simp [arrowBdry, Matrix.one_apply, hB b hp]
  · simp at hp
    simp [arrowBdry, Matrix.one_apply, signs, Matrix.diagonal, hp]
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs <;> simp

variable {n : ℕ}

/-- The weight grows along the edges of a grid. -/
theorem monotone_endWeight (k : Fin (n + 1) → SimplexCategory)
    (f : (pasting (n + 1)).obj k ⟶ withArrow.obj B)
    (hB : ∀ a, B.dim a = 1 → ∑ v, (if B.dim v = 0 then B.bdry a v else 0) = 0) :
    Monotone fun i : Fin ((k 0).len + 1) => endWeight f (Sum.inl i) := by
  refine Fin.monotone_iff_le_succ.2 fun e => ?_
  let A := (pasting n).obj fun i : Fin n => k i.succ
  let a := baseVertex n fun i : Fin n => k i.succ
  have hx : ((pasting (n + 1)).obj k).dim (Sum.inr (e, a.1)) = 1 := congrArg (· + 1) a.2
  have h1 : ∑ y, ((pasting (n + 1)).obj k).bdry (Sum.inr (e, a.1)) y * endWeight f y =
      endWeight f (Sum.inl e.succ) - endWeight f (Sum.inl e.castSucc) := by
    have hr : ∀ z : Fin (k 0).len × A.cell,
        ((pasting (n + 1)).obj k).bdry (Sum.inr (e, a.1)) (Sum.inr z) * endWeight f (Sum.inr z) =
          0 := fun z => mul_eq_zero_of_right _ (endWeight_eq_zero f (Nat.succ_ne_zero _))
    refine (Fintype.sum_sum_type _).trans ((congrArg (_ + ·)
      (Finset.sum_eq_zero fun z _ => hr z)).trans ((add_zero _).trans ?_))
    change ∑ v : Fin ((k 0).len + 1), rowEnds (k 0).len A (e, a.1) v * endWeight f (Sum.inl v) = _
    simp [rowEnds, a.2, A, sub_mul, Finset.sum_sub_distrib]
  have h2 : ∑ y, ((pasting (n + 1)).obj k).bdry (Sum.inr (e, a.1)) y * endWeight f y =
      ∑ p : B.cell × Fin 3, f.mat (Sum.inr (e, a.1)) p *
        ∑ q, (B.bdry ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) + B.signs ⊗ₖ arrowBdry) p q *
          endOne B q := by
    simp only [endWeight, Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm)
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    exact congrArg (· * endOne B q) (congrFun (congrFun f.bdry_comm (Sum.inr (e, a.1))) q).symm
  have h3 : 0 ≤ endWeight f (Sum.inl e.succ) - endWeight f (Sum.inl e.castSucc) := by
    rw [← h1, h2]
    refine Finset.sum_nonneg fun p _ => ?_
    by_cases hp : f.mat (Sum.inr (e, a.1)) p = 0
    · simp [hp]
    · exact mul_nonneg (f.nonneg _ _) (sum_bdry_endOne hB p ((f.dim_eq _ p hp).trans hx))
  exact sub_nonneg.1 h3

/-- The weight at a vertex of the composite with a map of rows is the weight at its image. -/
theorem endWeight_rowMap {N L : ℕ} (θ : Fin (N + 1) →o Fin (L + 1)) (g : A ⟶ A')
    (f : row L A' ⟶ withArrow.obj B) (i : Fin (N + 1)) :
    endWeight (rowMap θ g ≫ f) (Sum.inl i) = endWeight f (Sum.inl (θ i)) := by
  refine (endWeight_comp _ _ _).trans ((Fintype.sum_sum_type _).trans ?_)
  change ∑ v : Fin (L + 1), (if θ i = v then (1 : ℤ) else 0) * endWeight f (Sum.inl v) +
    ∑ p : Fin L × A'.cell, (0 : ℤ) * endWeight f (Sum.inr p) = _
  simp

end BasedComplex

/-- The map from a discrete space to coherent transformations given by natural
transformations. -/
def coherentNat.ofDiscrete {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} {S : Type u}
    (β : S → (F ⟶ G)) : discrete.obj S ⟶ coherentNat F G where
  app q := ↾fun a => ⟨CoherentFamily.ofNatTrans (β a) _,
    CoherentFamily.ofNatTrans_isCoherent _ _⟩
  naturality q q' g := by
    refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (funext fun m => funext fun σ => ?_)
    ext r x
    rfl

section Ordered

variable {M : Type u} [CommMonoid M]

/-- The chain whose steps are the entries of a tuple. -/
def MonoidChain.ofTuple {m : ℕ} (a : Fin m → M) : MonoidChain M m :=
  ⟨fun i j => ∏ t : Fin m, if i < t.succ ∧ t.succ ≤ j then a t else 1,
    fun i j hji => Finset.prod_eq_one fun t _ =>
      if_neg fun h => absurd (h.1.trans_le h.2) (not_lt.2 hji),
    fun i j l hij hjl => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases h1 : i < t.succ
      · by_cases h2 : t.succ ≤ j
        · rw [if_pos ⟨h1, h2⟩, if_neg (fun h => absurd h2 (not_le.2 h.1)), mul_one,
            if_pos ⟨h1, h2.trans hjl⟩]
        · rw [if_neg (fun h => h2 h.2), one_mul]
          by_cases h3 : t.succ ≤ l
          · rw [if_pos ⟨not_le.1 h2, h3⟩, if_pos ⟨h1, h3⟩]
          · rw [if_neg (fun h => h3 h.2), if_neg (fun h => h3 h.2)]
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 (hij.trans_lt h.1)),
          if_neg (fun h => h1 h.1), one_mul]⟩

/-- The steps of the chain of a tuple are its entries. -/
theorem MonoidChain.ofTuple_step {m : ℕ} (a : Fin m → M) (t : Fin m) :
    (MonoidChain.ofTuple a).1 t.castSucc t.succ = a t := by
  change ∏ s : Fin m, (if t.castSucc < s.succ ∧ s.succ ≤ t.succ then a s else 1) = a t
  rw [Finset.prod_eq_single t]
  · rw [if_pos ⟨Fin.castSucc_lt_succ, le_rfl⟩]
  · intro s _ hs
    refine if_neg fun h => hs (Fin.ext ?_)
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h
    omega
  · exact fun h => absurd (Finset.mem_univ t) h

/-- The chain of the powers of `c` by a tuple of natural numbers. -/
def MonoidChain.powTuple (c : M) {m : ℕ} (a : Fin m → ℕ) : MonoidChain M m :=
  MonoidChain.ofTuple fun t => c ^ a t

/-- The powers of `c` commute with maps of pointed sets. -/
theorem MonoidChain.push_powTuple (c : M) {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1))
    (a : Fin m → ℕ) :
    MonoidChain.push φ (MonoidChain.powTuple c a) = MonoidChain.powTuple c (gammaPush φ a) := by
  refine MonoidChain.ext_steps fun t => ?_
  simp only [MonoidChain.push_step, MonoidChain.powTuple, MonoidChain.ofTuple_step, gammaPush,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp

variable [Preorder M] [MulLeftMono M]

/-- Larger bases have larger powers. -/
theorem MonoidChain.powTuple_le {c c' : M} (h : c ≤ c') {m : ℕ} (a : Fin m → ℕ) :
    MonoidChain.powTuple c a ≤ MonoidChain.powTuple c' a := fun i j => by
  change (∏ t : Fin m, if i < t.succ ∧ t.succ ≤ j then c ^ a t else 1) ≤
    ∏ t : Fin m, if i < t.succ ∧ t.succ ≤ j then c' ^ a t else 1
  refine Finset.prod_le_prod' fun t _ => ?_
  split_ifs
  · exact pow_le_pow_left' h _
  · exact le_rfl

namespace orderedGamma

/-- The map from the natural numbers, with only identities, given by the powers of `c`. -/
def powTrans (c : M) : (gammaConst 1).obj (AddCommMonCat.of (ULift.{u} ℕ)) ⟶ orderedGamma M where
  app m :=
    { app := fun K =>
        { app := fun _ => ↾fun a : Fin m → ULift.{u} ℕ =>
            (OrderHom.const (Fin ((K.unop 0).len + 1)))
              (MonoidChain.powTuple c fun t => (a t).down)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality m m' φ := by
    ext K L a
    refine OrderHom.ext _ _ (funext fun _ => ?_)
    refine Eq.trans ?_ (MonoidChain.push_powTuple c φ.hom.toFun fun t => (a t).down).symm
    refine congrArg (MonoidChain.powTuple c) (funext fun t => ?_)
    refine (map_sum (⟨⟨ULift.down, rfl⟩, fun _ _ => rfl⟩ : ULift.{u} ℕ →+ ℕ) _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs <;> rfl

variable {c₀ c₁ : M}

/-- On a grid tensored with an arrow: the powers of `c₀` at the end `0`, of `c₁` at the end
`1`. -/
def powGrid (hc : c₀ ≤ c₁) (l : Fin 1 → SimplexCategory) {m : SegalGamma}
    (a : Fin m → ULift.{u} ℕ) : (arrowGrid.{u} 1).obj l ⟶ ((orderedGamma M).obj m).extension where
  app K :=
    { app := fun _ => ↾fun f =>
        (⟨fun i : Fin ((K.unop 0).len + 1) =>
            if BasedComplex.endWeight f.down (Sum.inl i) = 0 then
              MonoidChain.powTuple c₀ fun t => (a t).down
            else MonoidChain.powTuple c₁ fun t => (a t).down,
          fun i j hij => by
            have h := BasedComplex.monotone_endWeight K.unop f.down
              (BasedComplex.sum_bdry_pasting _ _) hij
            dsimp only at h ⊢
            split_ifs with hi hj hj
            · exact le_rfl
            · exact MonoidChain.powTuple_le hc _
            · exact absurd (le_antisymm (h.trans_eq hj) (BasedComplex.endWeight_nonneg _ _)) hi
            · exact le_rfl⟩ : Fin ((K.unop 0).len + 1) →o MonoidChain M m)
      naturality := fun _ _ _ => rfl }
  naturality K K' g := by
    ext L f
    refine OrderHom.ext _ _ (funext fun i => ?_)
    change (if BasedComplex.endWeight ((BasedComplex.pasting 2).map g.unop ≫ f.down) (Sum.inl i) = 0
      then _ else _) = if BasedComplex.endWeight f.down (Sum.inl ((g.unop 0).toOrderHom i)) = 0
      then _ else _
    exact if_congr (Eq.to_iff (congrArg (· = 0)
      (BasedComplex.endWeight_rowMap _ _ f.down i))) rfl rfl

/-- The lax arrows from the powers of `c₀` to those of `c₁`, for `c₀ ≤ c₁`. -/
def powArrow (hc : c₀ ≤ c₁) :
    (gammaConst 1).obj (AddCommMonCat.of (ULift.{u} ℕ)) ⟶ laxArrow (orderedGamma M) where
  app m :=
    { app := fun l => coherentNat.ofDiscrete fun a : Fin m → ULift.{u} ℕ => powGrid hc l.unop a
      naturality := fun l l' g => by
        ext q a
        refine Subtype.ext (funext fun r => funext fun σ => ?_)
        ext s ⟨x, t, y⟩
        refine OrderHom.ext _ _ (funext fun i => ?_)
        refine (congrFun (congrArg DFunLike.coe ?_) i)
        refine OrderHom.ext _ _ (funext fun j => ?_)
        refine if_congr (Eq.to_iff (congrArg (· = 0) ?_)) rfl rfl
        change BasedComplex.endWeight ((BasedComplex.pasting 2).map σ.hom.unop ≫ x.down) _ =
          BasedComplex.endWeight ((BasedComplex.pasting 2).map σ.hom.unop ≫ x.down ≫
            BasedComplex.withArrow.map ((BasedComplex.pasting 2).map ((appendZero 1).map g.unop))) _
        exact ((congrArg (BasedComplex.endWeight · _) (Category.assoc _ _ _).symm).trans
          (BasedComplex.endWeight_comp_withArrow _ _ _)).symm }
  naturality m m' φ := by
    ext l q a
    refine Subtype.ext (funext fun r => funext fun σ => ?_)
    ext s ⟨x, t, y⟩
    refine OrderHom.ext _ _ (funext fun i => ?_)
    change (if _ then _ else _) = MonoidChain.push φ.hom.toFun (if _ then _ else _)
    rw [apply_ite (MonoidChain.push φ.hom.toFun), MonoidChain.push_powTuple,
      MonoidChain.push_powTuple]
    have h : (fun t => ((gammaPush φ.hom.toFun a : Fin m' → ULift.{u} ℕ) t).down) =
        gammaPush φ.hom.toFun fun t => ((a : Fin m → ULift.{u} ℕ) t).down := funext fun t =>
      (map_sum (⟨⟨ULift.down, rfl⟩, fun _ _ => rfl⟩ : ULift.{u} ℕ →+ ℕ) _ _).trans
        (Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl)
    rw [← h]
    rfl

/-- At the end `ε` of a grid the lax arrows between powers are the powers of `c₀` or `c₁`. -/
theorem powGrid_end (hc : c₀ ≤ c₁) (ε : Fin 2) (l : Fin 1 → SimplexCategory) {m : SegalGamma}
    (a : Fin m → ULift.{u} ℕ) (K : (Fin 2 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (f : (((representedZero.{u} 1).obj l).obj K).obj L) :
    ((powGrid hc l a).app K).app L ((((arrowGridEnd 1 ε).app l).app K).app L f) =
      OrderHom.const (Fin ((K.unop 0).len + 1))
        (MonoidChain.powTuple (if ε = 0 then c₀ else c₁) fun t => (a t).down) := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  have h := BasedComplex.endWeight_endInclusion ((BasedComplex.pasting 2).map f.down) ε
    (x := Sum.inl i) rfl
  refine (if_congr (Eq.to_iff (congrArg (· = 0) h)) rfl rfl).trans ?_
  match ε with
  | 0 => exact if_pos rfl
  | 1 => exact if_neg (show ((1 : ℕ) : ℤ) ≠ 0 by simp)

/-- The lax arrows between powers run from the powers of `c₀` to those of `c₁`. -/
theorem powArrow_end (hc : c₀ ≤ c₁) (ε : Fin 2) :
    powArrow hc ≫ laxArrowEnd ε (orderedGamma M) =
      powTrans (if ε = 0 then c₀ else c₁) ≫ toLaxArrowEndsModel (orderedGamma M) := by
  ext m l q a
  refine Subtype.ext (funext fun r => funext fun σ => ?_)
  ext s ⟨x, t, y⟩
  refine Eq.trans ?_ (section_app_apply ((orderedGamma M).obj m) l
    (((((powTrans (M := M) (if ε = 0 then c₀ else c₁)).app m).app l).app q) a) r σ x t y).symm
  have hn := congrArg (fun g => g.app s x) (((arrowGridEnd 1 ε).app l.unop).naturality σ.hom)
  refine (congrArg ((powGrid hc l.unop a).app σ.right |>.app s) hn.symm).trans ?_
  refine (powGrid_end hc ε l.unop a σ.right s _).trans ?_
  refine OrderHom.ext _ _ (funext fun i => ?_)
  rfl

end orderedGamma

/-- The composite of the object of a natural transformation with a natural transformation is
the object of the composite. -/
theorem symmMonoidalFun.postcompObj_ofNatTrans {n : ℕ}
    {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) (g : B ⟶ B') :
    symmMonoidalFun.postcompObj g (symmMonoidalFun.ofNatTrans F) =
      symmMonoidalFun.ofNatTrans (F ≫ g) := by
  refine Subtype.ext (funext fun r => funext fun σ => ?_)
  ext s x
  rfl

end Ordered

end HigherCat
