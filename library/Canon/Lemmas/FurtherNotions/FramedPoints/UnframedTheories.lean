import Canon.Lemmas.Bordism.Higher.BoxReparam
import Canon.Lemmas.Bordism.Higher.GammaSegal
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.FurtherNotions.FramedPoints.BendProduct

/-!
# Theories of unframed bordisms with values in the integers

Without framings two copies of a bordism bound a bordism, its product with the bend.  So a symmetric
monoidal functor from the bordisms without framings to the group of integers takes the value zero
everywhere, while the framed bordisms have one for every integer.

## Main definitions and results

* `HigherBord.PBordGamma.integer f K q`: the integer that such a functor gives to a bordism.
* `HigherBord.PBordGamma.subsingleton_hom_integers`: there is one such functor.
-/

open CategoryTheory Simplicial Opposite HigherCat Set

noncomputable section

namespace HigherBord.PBordGamma

variable {n d : ℕ}

/-- The integer that a symmetric monoidal functor to the group of integers gives to a bordism. -/
def integer (f : PBordGamma n d ⟶ (gammaConst d).obj (AddCommMonCat.of ℤ))
    (K : (Fin d → SimplexCategory)ᵒᵖ) (q : ((PBord n d).obj K) _⦋0⦌) : ℤ :=
  (((f.app (1 : ℕ)).app K).app (op ⦋0⦌) ((single K).app (op ⦋0⦌) q) : Fin 1 → ℤ) 0

variable (f : PBordGamma n d ⟶ (gammaConst d).obj (AddCommMonCat.of ℤ))

/-- Bordisms joined by a path get the same integer. -/
theorem integer_congr {K : (Fin d → SimplexCategory)ᵒᵖ} {q q' : ((PBord n d).obj K) _⦋0⦌}
    (h : SSet.π₀.mk q = SSet.π₀.mk q') : integer f K q = integer f K q' :=
  congrFun (congrArg (discreteHomEquiv (single K ≫ (f.app (1 : ℕ)).app K)) h :) 0

/-- Selecting intervals does not change the integer. -/
theorem integer_map {K K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (q : ((PBord n d).obj K) _⦋0⦌) :
    integer f K' (((PBord n d).map g).app (op ⦋0⦌) q) = integer f K q :=
  congrFun (congrArg (fun t => t.app (op ⦋0⦌) ((single K).app (op ⦋0⦌) q))
    ((f.app (1 : ℕ)).naturality g) :) 0

/-- The value at a tuple consists of the integers of its entries. -/
theorem app_eq_integer {m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K) _⦋0⦌) (β : Fin m) :
    (((f.app m).app K).app (op ⦋0⦌) p : Fin m → ℤ) β =
      integer f K ((entry β K).app (op ⦋0⦌) p) := by
  have h₁ := congrArg (fun t => (t.app K).app (op ⦋0⦌) p)
    (f.naturality (SegalGamma.segalMorphism m β))
  refine (congrFun (Eq.trans ?_ (h₁.trans (gammaConst_map_segalMorphism m β
    (((f.app m).app K).app (op ⦋0⦌) p) K _))) 0).symm
  exact congrArg (fun t => ((f.app (1 : ℕ)).app K).app (op ⦋0⦌) (t.app (op ⦋0⦌) p))
    (map_segalMorphism_app β K).symm

/-- An empty bordism gets the integer zero. -/
theorem integer_eq_zero {K : (Fin d → SimplexCategory)ᵒᵖ} {q : ((PBord n d).obj K) _⦋0⦌}
    (h : PBord.total q = ∅) : integer f K q = 0 := by
  have h₁ := congrArg (fun t => (t.app K).app (op ⦋0⦌) ((single K).app _ q))
    (f.naturality SegalGamma.collapse)
  refine congrFun (Eq.trans ?_ (h₁.trans (gammaConst_map_collapse
    (((f.app (1 : ℕ)).app K).app (op ⦋0⦌) ((single K).app _ q)) K _))) 0
  refine congrArg (((f.app (1 : ℕ)).app K).app (op ⦋0⦌)) (Subtype.ext (Prod.ext rfl (funext fun _ =>
    h.trans (eq_empty_iff_forall_notMem.2 fun x hx => ?_).symm)))
  obtain ⟨β, hx⟩ := mem_iUnion.1 hx
  obtain ⟨-, hx⟩ := mem_iUnion.1 hx
  exact notMem_empty x (h ▸ hx)

/-- The multi-index of two intervals in the first direction and one in the others. -/
abbrev firstIndex (d : ℕ) : (Fin (d + 1) → SimplexCategory)ᵒᵖ :=
  op fun i => ⦋(Fin.cons 1 fun _ => 0 : Fin (d + 1) → ℕ) i⦌

/-- The selection of an interval in the first direction. -/
abbrev firstInterval (d : ℕ) (j : Fin 2) : firstIndex d ⟶ op (zeroIndex (d + 1)) :=
  Quiver.Hom.op (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) fun _ => 𝟙 _)

/-- A bordism with one interval in each direction gets the integer zero. -/
theorem integer_zeroIndex (f : PBordGamma (d + 1) (d + 1) ⟶
    (gammaConst (d + 1)).obj (AddCommMonCat.of ℤ))
    (q : ((PBord (d + 1) (d + 1)).obj (op (zeroIndex (d + 1)))) _⦋0⦌) : integer f _ q = 0 := by
  -- intervals of the first direction
  obtain ⟨q', hI, hq⟩ := PBord.exists_π₀_eq_of_intervals (K := op (zeroIndex (d + 1)))
    (fun _ => rfl) q (Fin.cases (IntSimplex.const 0 0 (-1) 1 (by norm_num))
      fun _ => IntSimplex.const 0 0 0 1 one_pos)
  rw [← integer_congr f hq]
  obtain ⟨r, σ, hσ, hM⟩ := q'.2
  have ha : (σ.I 0).a 0 = fun _ => -1 := congrArg (fun J => J.a 0) (congrFun (hσ.trans hI) 0)
  have hb : (σ.I 0).b 0 = fun _ => 1 := congrArg (fun J => J.b 0) (congrFun (hσ.trans hI) 0)
  obtain ⟨τ, hτI, hτM⟩ := σ.exists_bendProduct ha hb
  obtain ⟨ρ, hρI, hρM⟩ := σ.exists_cases (J := IntSimplex.constPair 0 (-1) 1 0 1 (by norm_num)
    one_pos (by norm_num) le_rfl) ha.symm hb.symm
  let w : ((PBord (d + 1) (d + 1)).obj (firstIndex d)) _⦋0⦌ :=
    ⟨(τ.I, Total.toInf '' τ.M), r + 1, τ, rfl, rfl⟩
  let e : ((PBord (d + 1) (d + 1)).obj (firstIndex d)) _⦋0⦌ :=
    ⟨(ρ.I, Total.toInf '' ρ.M), r, ρ, rfl, rfl⟩
  let q₁ := ((PBord (d + 1) (d + 1)).map (firstInterval d 1)).app (op ⦋0⦌) e
  have he : ((PBord (d + 1) (d + 1)).map (firstInterval d 0)).app (op ⦋0⦌) e = q' := by
    have hJ : (fun i => (ρ.I i).reindex ((firstInterval d 0).unop i).toOrderHom) = σ.I := by
      rw [hρI]
      refine funext (Fin.cases (IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_))
        fun i => rfl)
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
        exact ha.symm
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
        exact hb.symm
    refine PBord.ext (hJ.trans hσ) (Eq.trans ?_ hM)
    show Total.toInf '' ρ.M ∩ {x | x.2 ∈ boxFamily fun i =>
      (ρ.I i).reindex ((firstInterval d 0).unop i).toOrderHom} = _
    rw [hJ, hρM]
    refine inter_eq_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact σ.subset_box x hx
  -- over the first interval the product with the bend is empty
  have h0 : integer f _ (((PBord (d + 1) (d + 1)).map (firstInterval d 0)).app (op ⦋0⦌) w) = 0 := by
    refine integer_eq_zero f (eq_empty_iff_forall_notMem.2 ?_)
    rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    have h1 : x.2.1 0 < (τ.I 0).b 0 x.2.2 := (hx' 0).2
    rw [hτI] at h1
    rw [hτM] at hx
    have h2 : x.2.1 0 < -1 / 2 := h1
    have h3 : (2 * x.1 0 - 1) ^ 2 - bendProfile (x.2.1 0) = 0 := hx.2
    linarith [bendProfile_neg h2.le, sq_nonneg (2 * x.1 0 - 1)]
  -- over the last one it is two copies of the bordism
  let x := spreadTuple (fun i => q₁.1.1 i) (fun _ : Fin 2 => q₁) fun _ => rfl
  have hx : (((PBordGamma (d + 1) (d + 1)).map SegalGamma.fold).app (op (zeroIndex (d + 1)))).app
      (op ⦋0⦌) x = (single _).app (op ⦋0⦌)
        (((PBord (d + 1) (d + 1)).map (firstInterval d 1)).app (op ⦋0⦌) w) := by
    have hJ : (fun i => (ρ.I i).reindex ((firstInterval d 1).unop i).toOrderHom) =
        fun i => (τ.I i).reindex ((firstInterval d 1).unop i).toOrderHom := by
      rw [hρI, hτI]
      exact funext (Fin.cases rfl fun i => rfl)
    have hfold : ∀ β : Fin 2, ∀ j : Fin 1, SegalGamma.fold.hom.toFun β.succ = j.succ := by decide
    refine Subtype.ext (Prod.ext hJ (funext fun j => Set.ext fun y => ?_))
    constructor
    · intro hy
      obtain ⟨β, hy⟩ := mem_iUnion.1 hy
      obtain ⟨-, hy⟩ := mem_iUnion.1 hy
      obtain ⟨_, ⟨⟨z, hz, rfl⟩, hz'⟩, rfl⟩ := (shiftSet_one (β : ℕ) q₁.1.2).subset hy
      have h1 : (ρ.I 0).a 1 z.2.2 < z.2.1 0 := (hz' 0).1
      rw [hρI] at h1
      refine ⟨⟨(Fin.cons ((β : ℕ) : ℝ) z.1, z.2), hτM.superset ⟨hρM.subset hz, ?_⟩,
        Prod.ext (extendZero_eq_shiftInf _ rfl) rfl⟩, hJ ▸ hz'⟩
      show (2 * ((β : ℕ) : ℝ) - 1) ^ 2 - bendProfile (z.2.1 0) = 0
      rw [bendProfile_of_nonneg (le_of_lt h1)]
      fin_cases β <;> norm_num
    · rintro ⟨⟨x, hx, rfl⟩, hx'⟩
      have h1 : (τ.I 0).a 1 x.2.2 < x.2.1 0 := (hx' 0).1
      rw [hτI] at h1
      rw [hτM] at hx
      have h2 : (2 * x.1 0 - 1) ^ 2 - bendProfile (x.2.1 0) = 0 := hx.2
      rw [bendProfile_of_nonneg (le_of_lt h1)] at h2
      obtain ⟨β, hβ⟩ : ∃ β : Fin 2, x.1 0 = (β : ℕ) := by
        obtain h | h := mul_eq_zero.1 (by linarith : x.1 0 * (x.1 0 - 1) = 0)
        · exact ⟨0, by simpa using h⟩
        · exact ⟨1, by simpa using sub_eq_zero.1 h⟩
      refine mem_iUnion.2 ⟨β, mem_iUnion.2 ⟨hfold β j, (shiftSet_one (β : ℕ) q₁.1.2).superset
        ⟨x.tail.toInf, ⟨⟨x.tail, hρM.superset hx.1, rfl⟩, hJ.symm ▸ hx'⟩,
          Prod.ext (extendZero_eq_shiftInf x.1 hβ).symm rfl⟩⟩⟩
  have hentry : ∀ β : Fin 2, (((f.app (2 : ℕ)).app (op (zeroIndex (d + 1)))).app (op ⦋0⦌) x :
      Fin 2 → ℤ) β = integer f _ q₁ := fun β => by
    refine (app_eq_integer f x β).trans (integer_congr f ?_)
    rw [← PBord.π₀_mk_shiftEnd _ (β : ℕ) q₁]
    exact congrArg SSet.π₀.mk (PBord.ext rfl (PBord.total_shiftEnd _ _ q₁).symm)
  have hfold := congrArg (fun t => (t.app (op (zeroIndex (d + 1)))).app (op ⦋0⦌) x)
    (f.naturality SegalGamma.fold)
  have hsum := congrFun (hfold.trans (gammaConst_map_fold (((f.app (2 : ℕ)).app _).app _ x) _ _)) 0
  have hleft : integer f _ (((PBord (d + 1) (d + 1)).map (firstInterval d 1)).app (op ⦋0⦌) w) =
      integer f _ q₁ + integer f _ q₁ :=
    (congrFun (congrArg (((f.app (1 : ℕ)).app _).app _) hx.symm) 0).trans
      (hsum.trans (congrArg₂ (· + ·) (hentry 0) (hentry 1)))
  rw [integer_map] at h0 hleft
  rw [← he, integer_map, ← integer_map f (firstInterval d 1)]
  show integer f _ q₁ = 0
  linarith

/-- **Without framings there is one symmetric monoidal functor to the group of integers.** -/
theorem subsingleton_hom_integers (d : ℕ) : Subsingleton
    (PBordGamma (d + 1) (d + 1) ⟶ (gammaConst (d + 1)).obj (AddCommMonCat.of ℤ)) := by
  have h : ∀ (f : PBordGamma (d + 1) (d + 1) ⟶ (gammaConst (d + 1)).obj (AddCommMonCat.of ℤ))
      {m : ℕ} {K} (p : (((PBordGamma (d + 1) (d + 1)).obj m).obj K) _⦋0⦌),
      ((f.app m).app K).app (op ⦋0⦌) p = (0 : Fin m → ℤ) := fun f m K p => funext fun β => by
    let v : K ⟶ op (zeroIndex (d + 1)) :=
      Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (K.unop i) 0
    exact (app_eq_integer f p β).trans ((integer_map f v _).symm.trans (integer_zeroIndex f _))
  refine ⟨fun f g => NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))⟩
  exact discrete_hom_ext fun p => (h f p).trans (h g p).symm

end HigherBord.PBordGamma
