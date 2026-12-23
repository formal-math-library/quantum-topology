/-
Families of homeomorphisms that move only the heights.
-/
import Canon.Lemmas.StatementNotions.CoherentAction
import Canon.Lemmas.StatementNotions.OneBall.Contraction
import Canon.Lemmas.StatementNotions.PLCollar.Height
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses

/-!
# Families of homeomorphisms that move only the heights

The height of a point of a polyhedron is its first coordinate.  The homeomorphisms that move only
the heights, and keep their order, contract to the identity, if the polyhedron contains with two
points over the same point all points between them.  So families of such homeomorphisms act on a
complex trivially up to homotopy, as soon as the identity acts as the identity.

## Main results

* `FurtherProofs.BlobGluing.nonempty_homotopy_trivialAction_of_movesHeights`.
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial
open ChainFactorization PLBlob StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

section Nearest

/-- The number nearest to `b` at distance at most `l` from `a`. -/
def nearest (l a b : ℝ) : ℝ := max (a - l) (min b (a + l))

variable {l a b : ℝ}

/-- The nearest number lies between the two given ones. -/
theorem nearest_mem_uIcc (hl : 0 ≤ l) : nearest l a b ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    exact ⟨le_max_of_le_right (le_min h (le_add_of_nonneg_right hl)),
      max_le ((sub_le_self a hl).trans h) (min_le_left _ _)⟩
  · rw [uIcc_of_ge h]
    exact ⟨le_max_of_le_right (le_min le_rfl (h.trans (le_add_of_nonneg_right hl))),
      max_le (sub_le_self a hl) ((min_le_left _ _).trans h)⟩

/-- A number is the nearest one to itself. -/
theorem nearest_self (hl : 0 ≤ l) : nearest l a a = a := by
  rw [nearest, min_eq_left (le_add_of_nonneg_right hl), max_eq_right (sub_le_self a hl)]

/-- The nearest number at distance `0`. -/
theorem nearest_zero : nearest 0 a b = a := by
  rw [nearest, sub_zero, add_zero, max_eq_left (min_le_right _ _)]

/-- If the distance of the numbers is allowed, then the second one is the nearest. -/
theorem nearest_of_le (h : a - l ≤ b) (h' : b ≤ a + l) : nearest l a b = b := by
  rw [nearest, min_eq_left h', max_eq_right h]

/-- Let an increasing map send `a` to `b` and `c` to the nearest number `s`.  Then `a` is the number
nearest to `c` at distance at most `l` from `s`. -/
theorem nearest_nearest (hl : 0 ≤ l) {c : ℝ} (h : nearest l a b < b → c < a)
    (h' : b < nearest l a b → a < c) (h'' : nearest l a b = b → c = a) :
    nearest l (nearest l a b) c = a := by
  rcases lt_or_ge b (a - l) with hb | hb
  · have hs : nearest l a b = a - l := by
      rw [nearest, min_eq_left (hb.le.trans (by linarith)), max_eq_left hb.le]
    have hc := h' (hs ▸ hb)
    rw [hs, nearest, sub_add_cancel, min_eq_right hc.le, max_eq_right (by linarith)]
  rcases lt_or_ge (a + l) b with hb' | hb'
  · have hs : nearest l a b = a + l := by
      rw [nearest, min_eq_right hb'.le, max_eq_right (by linarith)]
    have hc := h (hs ▸ hb')
    rw [hs, nearest, add_sub_cancel_right, min_eq_left (by linarith), max_eq_left hc.le]
  · have hs := nearest_of_le hb hb'
    rw [h'' hs, hs, nearest_of_le (by linarith) (by linarith)]

/-- The nearest numbers of piecewise-linear functions are a piecewise-linear function. -/
theorem isPL_nearest {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set V}
    {l a b : Q → (univ : Set ℝ)} (hl : IsPL l) (ha : IsPL a) (hb : IsPL b) :
    IsPL fun x => (⟨nearest (l x) (a x) (b x), trivial⟩ : (univ : Set ℝ)) := by
  have hadd : IsPL fun x => (⟨(a x : ℝ) + l x, trivial⟩ : (univ : Set ℝ)) :=
    (isPL_of_affine (P := univ ×ˢ univ) (Q := univ) (f := fun z => ⟨z.1.1 + z.1.2, trivial⟩)
      (by fun_prop) (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap fun _ => rfl).comp
        (ha.prodMk hl)
  have hsub : IsPL fun x => (⟨(a x : ℝ) - l x, trivial⟩ : (univ : Set ℝ)) :=
    (isPL_of_affine (P := univ ×ˢ univ) (Q := univ) (f := fun z => ⟨z.1.1 - z.1.2, trivial⟩)
      (by fun_prop) (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap fun _ => rfl).comp
        (ha.prodMk hl)
  have hmin : IsPL fun x => (⟨min (b x : ℝ) (a x + l x), trivial⟩ : (univ : Set ℝ)) :=
    .of_eq_or hb hadd ((hb.continuous.subtype_val.min hadd.continuous.subtype_val).subtype_mk _)
      fun _ => min_choice _ _
  exact .of_eq_or hsub hmin ((hsub.continuous.subtype_val.max
    hmin.continuous.subtype_val).subtype_mk _) fun _ => max_choice _ _

end Nearest

variable {N : ℕ} {P : Set (Fin (N + 1) → ℝ)}

/-- The map `f` moves only the heights of the points of `P` and keeps the order of the points over
the same point. -/
structure MovesHeights (f : P → P) : Prop where
  tail_eq (x : P) : Fin.tail (f x).1 = Fin.tail x.1
  lt {x y : P} : Fin.tail x.1 = Fin.tail y.1 → x.1 0 < y.1 0 → (f x).1 0 < (f y).1 0

/-- The set `P` contains with two points over the same point all points between them. -/
def IsVerticallyConvex (P : Set (Fin (N + 1) → ℝ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Fin.tail x = Fin.tail y → ∀ r ∈ Icc (x 0) (y 0), Fin.cons r (Fin.tail x) ∈ P

/-- Two points over the same point and of the same height agree. -/
theorem eq_of_tail_eq {x y : P} (h : Fin.tail x.1 = Fin.tail y.1) (h0 : x.1 0 = y.1 0) : x = y :=
  Subtype.ext (funext (Fin.cases h0 (congrFun h)))

/-- The inverse of a homeomorphism that moves only the heights. -/
theorem MovesHeights.symm {f : P ≃ₜ P} (hf : MovesHeights f) : MovesHeights f.symm where
  tail_eq x := (hf.tail_eq (f.symm x)).symm.trans (by rw [f.apply_symm_apply])
  lt {x y} h h0 := by
    have ht (x : P) : Fin.tail (f.symm x).1 = Fin.tail x.1 :=
      (hf.tail_eq (f.symm x)).symm.trans (by rw [f.apply_symm_apply])
    have h1 := (ht x).trans (h.trans (ht y).symm)
    rcases lt_trichotomy ((f.symm x).1 0) ((f.symm y).1 0) with h2 | h2 | h2
    · exact h2
    · rw [f.symm.injective (eq_of_tail_eq h1 h2)] at h0
      exact (lt_irrefl _ h0).elim
    · have := hf.lt h1.symm h2
      rw [f.apply_symm_apply, f.apply_symm_apply] at this
      exact (this.not_gt h0).elim

/-- An injective continuous map that moves only the heights keeps the order of two points over the
same point, if it does so for two points below and above them. -/
theorem lt_of_le_of_le (hP : IsVerticallyConvex P) {f : P → P} (hf : Continuous f)
    (hi : Function.Injective f) (ht : ∀ x, Fin.tail (f x).1 = Fin.tail x.1) {p q x y : P}
    (hpq : Fin.tail p.1 = Fin.tail q.1) (hpx : Fin.tail p.1 = Fin.tail x.1)
    (hpy : Fin.tail p.1 = Fin.tail y.1) (hx : p.1 0 ≤ x.1 0) (hxy : x.1 0 < y.1 0)
    (hy : y.1 0 ≤ q.1 0) (h : (f p).1 0 ≤ (f q).1 0) : (f x).1 0 < (f y).1 0 := by
  let γ (r : Icc (p.1 0) (q.1 0)) : P := ⟨Fin.cons r.1 (Fin.tail p.1), hP _ p.2 _ q.2 hpq _ r.2⟩
  have hγ : Continuous γ := .subtype_mk (continuous_pi (Fin.cases continuous_subtype_val
    fun _ => continuous_const)) _
  have hγ' {z : P} (hz : Fin.tail p.1 = Fin.tail z.1) (h : z.1 0 ∈ Icc (p.1 0) (q.1 0)) :
      γ ⟨z.1 0, h⟩ = z := eq_of_tail_eq hz rfl
  have hle := hx.trans (hxy.le.trans hy)
  have : Fact (p.1 0 ≤ q.1 0) := ⟨hle⟩
  have key : StrictMono fun r => (f (γ r)).1 0 :=
    Continuous.strictMono_of_inj_boundedOrder
      ((continuous_apply 0).comp (continuous_subtype_val.comp (hf.comp hγ)))
      (by
        change (f (γ ⟨p.1 0, left_mem_Icc.2 hle⟩)).1 0 ≤ (f (γ ⟨q.1 0, right_mem_Icc.2 hle⟩)).1 0
        rwa [hγ' rfl, hγ' hpq])
      fun r r' hr => Subtype.ext (congrArg (fun z : P => z.1 0)
        (hi (eq_of_tail_eq ((ht (γ r)).trans (ht (γ r')).symm) hr)))
  have hx' : x.1 0 ∈ Icc (p.1 0) (q.1 0) := ⟨hx, hxy.le.trans hy⟩
  have hy' : y.1 0 ∈ Icc (p.1 0) (q.1 0) := ⟨hx.trans hxy.le, hy⟩
  have h' : (f (γ ⟨_, hx'⟩)).1 0 < (f (γ ⟨_, hy'⟩)).1 0 := key hxy
  rwa [hγ' hpx hx', hγ' hpy hy'] at h'

/-- The point over `x` whose height is the nearest one to that of `f x` at distance at most `l` from
that of `x`. -/
def slow (hP : IsVerticallyConvex P) {f : P → P} (hf : MovesHeights f) (l : Icc (0 : ℝ) 1)
    (x : P) : P :=
  ⟨Fin.cons (nearest l (x.1 0) ((f x).1 0)) (Fin.tail x.1), by
    have h := nearest_mem_uIcc (a := x.1 0) (b := (f x).1 0) l.2.1
    rcases le_total (x.1 0) ((f x).1 0) with h' | h'
    · rw [uIcc_of_le h'] at h
      exact hP _ x.2 _ (f x).2 (hf.tail_eq x).symm _ h
    · rw [uIcc_of_ge h'] at h
      exact hf.tail_eq x ▸ hP _ (f x).2 _ x.2 (hf.tail_eq x) _ h⟩

/-- Slowing down is compatible with inverses. -/
theorem slow_symm_slow (hP : IsVerticallyConvex P) {f : P ≃ₜ P} (hf : MovesHeights f)
    (l : Icc (0 : ℝ) 1) (x : P) : slow hP hf.symm l (slow hP hf l x) = x := by
  have ht : Fin.tail (slow hP hf l x).1 = Fin.tail x.1 := rfl
  have ht' := (hf.symm.tail_eq (slow hP hf l x)).trans ht
  refine eq_of_tail_eq rfl (nearest_nearest l.2.1 (fun h => ?_) (fun h => ?_) fun h => ?_)
  · have := hf.symm.lt (x := slow hP hf l x) (y := f x) (hf.tail_eq x).symm h
    rwa [f.symm_apply_apply] at this
  · have := hf.symm.lt (x := f x) (y := slow hP hf l x) (hf.tail_eq x) h
    rwa [f.symm_apply_apply] at this
  · rw [eq_of_tail_eq (x := slow hP hf l x) (y := f x) (hf.tail_eq x).symm h, f.symm_apply_apply]

section Families

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : Set U}

/-- Slowing down piecewise-linear families. -/
theorem isPLFamily_slow (hP : IsVerticallyConvex P) {f : T → P → P} (hf : IsPLFamily f)
    (hf' : ∀ t, MovesHeights (f t)) {l : T → Icc (0 : ℝ) 1} (hl : IsPL l) :
    IsPLFamily fun t => slow hP (hf' t) (l t) := by
  have h0 : IsPL fun x : P => (⟨x.1 0, trivial⟩ : (univ : Set ℝ)) := isPL_apply_zero fun _ => rfl
  have ht : IsPL fun x : P => (⟨Fin.tail x.1, trivial⟩ : (univ : Set (Fin N → ℝ))) :=
    isPL_tail fun _ => rfl
  have hl' : IsPL fun t : T => (⟨(l t : ℝ), trivial⟩ : (univ : Set ℝ)) :=
    (isPL_iff_val fun _ => rfl).1 hl
  exact isPL_cons (isPL_nearest (hl'.comp isPL_prod_fst) (h0.comp isPL_prod_snd)
    (IsPL.comp h0 hf)) (ht.comp isPL_prod_snd) fun _ => rfl

end Families

section Homotopy

open homeoSimplices

variable {k : ℕ} (hP : IsVerticallyConvex P) (h01 : ∀ x ∈ P, x 0 ∈ Icc (0 : ℝ) 1)
  {hc : IsCompact P} {hl : ∀ x ∈ P, IsLocallyCube (k + 1) P x}

/-- A simplex of homeomorphisms that move only the heights, slowed down. -/
def slowSimplex {n : SimplexCategoryᵒᵖ}
    (σ : (homeoSimplices ⟨N + 1, P, hc, hl⟩ ⟨N + 1, P, hc, hl⟩ 1).obj n)
    (hσ : ∀ t, MovesHeights (eval σ t)) {l : stdSimplex ℝ (Fin (n.unop.len + 1)) → Icc (0 : ℝ) 1}
    (hl' : IsPL l) : (homeoSimplices ⟨N + 1, P, hc, hl⟩ ⟨N + 1, P, hc, hl⟩ 1).obj n :=
  mk (fun t => slow hP (hσ t) (l t)) (isPLFamily_slow hP (isPLFamily_eval σ) hσ hl')
    (fun t => Function.bijective_iff_has_inverse.2
      ⟨_, slow_symm_slow hP (f := toHomeomorph σ t) (hσ t) (l t),
        slow_symm_slow hP (f := (toHomeomorph σ t).symm) (MovesHeights.symm (hσ t)) (l t)⟩)
    fun t x => eq_of_tail_eq rfl <|
      (congrArg (fun z : P => nearest (l t) _ (z.1 0)) (eval_incl σ t x)).trans
        (nearest_self (l t).2.1)

theorem eval_slowSimplex {n : SimplexCategoryᵒᵖ}
    (σ : (homeoSimplices ⟨N + 1, P, hc, hl⟩ ⟨N + 1, P, hc, hl⟩ 1).obj n)
    (hσ : ∀ t, MovesHeights (eval σ t)) {l : stdSimplex ℝ (Fin (n.unop.len + 1)) → Icc (0 : ℝ) 1}
    (hl' : IsPL l) (t) (x : P) :
    eval (slowSimplex hP σ hσ hl') t x = slow hP (hσ t) (l t) x := rfl

variable {S : SSet.{w}}
  {j : S ⟶ SSet.uliftFunctor.obj (homeoSimplices ⟨N + 1, P, hc, hl⟩ ⟨N + 1, P, hc, hl⟩ 1)}
  (hj : ∀ n s t, MovesHeights (eval (j.app n s).down t))

/-- A simplicial set of homeomorphisms that move only the heights contracts to the identity. -/
def slowHomotopy :
    SSet.Homotopy (SSet.const (ULift.up (1 : (homeoMonoid ⟨N + 1, P, hc, hl⟩) _⦋0⦌))) j where
  h :=
    { app n := TypeCat.ofHom fun x => ULift.up (slowSimplex hP (j.app n x.1).down
        (hj n x.1) (isPL_height x.2))
      naturality m n θ := by
        ext x
        refine ULift.ext _ _ (homeoSimplices.ext (funext fun t => funext fun q => ?_))
        refine (eval_slowSimplex hP _ _ (isPL_height _) t q).trans (Eq.trans ?_
          (eval_slowSimplex hP (j.app m x.1).down (hj m x.1) (isPL_height x.2) _ q).symm)
        refine eq_of_tail_eq rfl
          (congrArg₂ (fun (l : ℝ) (r : P) => nearest l (q.1 0) (r.1 0))
            (congrArg Subtype.val (height_map θ x.2 t)) ?_)
        have h := congr(($(j.naturality θ) x.1).down)
        exact (congrArg (fun f => eval f t q) h).trans
          (congrFun (eval_map θ (j.app m x.1).down t) q) }
  h₀ := by
    ext n x
    refine ULift.ext _ _ (homeoSimplices.ext (funext fun t => funext fun q => ?_))
    refine (eval_slowSimplex hP _ _ (isPL_height _) t q).trans (eq_of_tail_eq rfl ?_)
    refine (congrArg (fun l : ℝ => nearest l (q.1 0) ((eval (j.app n x).down t q).1 0))
      (height_const 0 t)).trans ?_
    rw [Pi.single_eq_of_ne one_ne_zero, nearest_zero]
    rfl
  h₁ := by
    ext n x
    refine ULift.ext _ _ (homeoSimplices.ext (funext fun t => funext fun q => ?_))
    refine (eval_slowSimplex hP _ _ (isPL_height _) t q).trans
      (eq_of_tail_eq ((hj n x t).tail_eq q).symm ?_)
    refine (congrArg (fun l : ℝ => nearest l (q.1 0) ((eval (j.app n x).down t q).1 0))
      (height_const 1 t)).trans ?_
    have h := h01 q.1 q.2
    have h' := h01 _ (eval (j.app n x).down t q).2
    rw [Pi.single_eq_same]
    exact nearest_of_le (by linarith [h.2, h'.1]) (by linarith [h.1, h'.2])
  rel := by
    ext n x
    exact x.1.2.elim

include hP h01 hj in
/-- Families of homeomorphisms that move only the heights act trivially up to homotopy, if the
identity acts as the identity. -/
theorem nonempty_homotopy_trivialAction_of_movesHeights {K : Type w} [CommRing K]
    {B : ChainComplex (ModuleCat.{w} K) ℕ}
    {e : homeoChains K ⟨N + 1, P, hc, hl⟩ ⟨N + 1, P, hc, hl⟩ 1 ⊗ B ⟶ B}
    (he : unitHom (homeoChains.single K 1 fun _ => rfl) ▷ B ≫ e = (λ_ B).hom) :
    Nonempty (Homotopy (SSet.chainComplexMap j (ModuleCat.of K K) ▷ B ≫ e) (trivialAction B S)) :=
  ⟨((whiskerRightHomotopy ((constHomotopy K _).symm.trans
    ((slowHomotopy hP h01 hj).chainComplexMap (ModuleCat.of K K))) B).compRight e).symm.trans
      (Homotopy.ofEq ((congrArg (· ≫ e) (comp_whiskerRight _ _ B)).trans
        ((Category.assoc _ _ _).trans (congrArg _ he))))⟩

end Homotopy

end FurtherProofs.BlobGluing

end
