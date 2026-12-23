/-
Dual families pass through the switch relation of brick webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchEvaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesFillable
import Canon.Lemmas.LinkPoly.FoamEvaluation.UnimodularRelation

/-!
# The switch relation

A step of `m` units at a brick gives foams between two brick webs whose membrane is decorated by
powers of its variables and whose colour matrices are known on families.  With three such pairs of
foams the colour matrices of a switch have no kernel over any coefficients, so dual families and
integral splittings of the height and of the lowered square give those of the raised square.

* `GlFoam.Brick.IsStepFoams`: what is used of the foams of a step.
* `GlFoam.Brick.HasStepFoams`: every step of a brick has such foams.
* `GlFoam.Brick.hasDualFamilies_switch`, `GlFoam.Brick.hasIntegralSplitting_switch`: the switch
  relation on dual families and on integral splittings.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Brick

open FoamBetween
open LaurentPolynomial (T)

variable {N : ℕ}

/-- What is used of the foams, one for each power `t`, of a step of `m` units at the brick `p`:
their colourings join the families that differ by a step, the weight of a colouring does not
depend on `t` and has the square of the step, and their degrees are known from such colourings. -/
structure IsStepFoams (N : ℕ) {H H' : ℤ × ℤ →₀ ℤ} (p : ℤ × ℤ) (m : ℕ)
    (W : ℕ → FoamBetween (web H) (web H')) : Prop where
  /-- The decorations are homogeneous. -/
  isHomogeneous : ∀ t, (W t).toDecoratedFoam.IsHomogeneous
  /-- A step is a colouring. -/
  exists_colouring : ∀ (b : HeightFamily H N) (a : HeightFamily H' N),
    (IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) → ∃ c : Colouring N (W 0).toFoam,
      (W 0).bottomPigments c = familyColouring H b.1 ∧ (W 0).topPigments c = familyColouring H' a.1
  /-- Other families are not joined. -/
  colourMatrix_eq_zero : ∀ t (b : HeightFamily H N) (a : HeightFamily H' N),
    ¬ (IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) →
      colourMatrix N (W t) (familyColouring H b.1) (familyColouring H' a.1) = 0
  /-- The weights of a step. -/
  exists_weight : ∀ (b : HeightFamily H N) (a : HeightFamily H' N),
    (IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) → IsFillable (Γ := web H) (familyColouring H b.1) →
      IsFillable (Γ := web H') (familyColouring H' a.1) → ∃ w,
        (∀ t, colourMatrix N (W t) (familyColouring H b.1) (familyColouring H' a.1) =
          w * stepPower p b.1 a.1 t) ∧
        w ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) =
          stepSquare p b.1 a.1 * webSquare (Γ := web H') (familyColouring H' a.1)
  /-- The degrees. -/
  degree_eq : ∀ t (b : HeightFamily H N) (a : HeightFamily H' N),
    (IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) → IsFillable (Γ := web H) (familyColouring H b.1) →
      IsFillable (Γ := web H') (familyColouring H' a.1) →
        (W t).toDecoratedFoam.degree N =
          2 * ((m : ℤ) * t) - ∑ x ∈ pigmentPairs N, stepEuler p b.1 a.1 x.1 x.2

/-- Every step of a brick, upwards or downwards, has its foams. -/
def HasStepFoams (N : ℕ) : Prop :=
  ∀ (H H' : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (m : ℕ), 0 < m →
    (H' = H + Finsupp.single p (m : ℤ) ∨ H = H' + Finsupp.single p (m : ℤ)) →
      ∃ W : ℕ → FoamBetween (web H) (web H'), IsStepFoams N p m W

variable {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- A sum over the labellings of a brick web that lives on colourings is a sum over families. -/
theorem sum_labelling_eq_sum_families {M : Type*} [AddCommMonoid M]
    (a : (Fin (web H).numEdges → Finset (Fin N)) → M)
    (ha : ∀ γ, ¬ (web H).IsColouring γ → a γ = 0) :
    ∑ γ, a γ = ∑ h : HeightFamily H N, a (familyColouring H h.1) := by
  classical
  rw [sum_labelling_eq_sum_colourings a ha]
  refine (Fintype.sum_bijective (fun h : HeightFamily H N =>
    (⟨familyColouring H h.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2.isColouring⟩⟩ :
      {γ // γ ∈ (web H).colourings N})) ⟨fun _ _ e => familyColouring_injective
        (congrArg Subtype.val e), fun γ => ?_⟩ _ _ fun _ => rfl).symm
  obtain ⟨h, hh⟩ := exists_familyColouring_eq (Finset.mem_filter.1 γ.2).2
  exact ⟨h, Subtype.ext hh⟩

/-- A labelling function that lives on colourings and vanishes on families is zero. -/
theorem eq_zero_of_families {M : Type*} [Zero M]
    (x : (Fin (web H).numEdges → Finset (Fin N)) → M)
    (hx : ∀ γ, ¬ (web H).IsColouring γ → x γ = 0)
    (h : (fun h : HeightFamily H N => x (familyColouring H h.1)) = 0) : x = 0 := by
  funext γ
  by_cases hγ : (web H).IsColouring γ
  · obtain ⟨b, rfl⟩ := exists_familyColouring_eq hγ
    exact congrFun h b
  · exact hx γ hγ

/-- Where all colourings can be filled the webs' numbers do not vanish. -/
theorem webSquare_family_ne_zero {h : HeightFamily H N}
    (hh : IsFillable (Γ := web H) (familyColouring H h.1)) :
    webSquare (Γ := web H) (familyColouring H h.1) ≠ 0 :=
  (webSquare_ne_zero_iff (Γ := web H) _).2 hh

/-- A family of a height raised at `p` is no step below one of the height. -/
theorem isStep_of_or {m : ℕ} (hm : 0 < m) (e : H' = H + Finsupp.single p (m : ℤ))
    (b : HeightFamily H N) (a : HeightFamily H' N)
    (h : IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) : IsStep p b.1 a.1 := by
  refine h.resolve_right fun hs => ?_
  have := Finset.sum_le_sum (s := Finset.univ) (f := fun x => a.1 x p) (g := fun x => b.1 x p)
    fun x _ => by have := (hs x).2; omega
  rw [a.2.sum_apply, b.2.sum_apply, e, Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

namespace IsStepFoams

variable {m : ℕ} {W : ℕ → FoamBetween (web H) (web H')}

/-- A family reached by a step from one that can be filled can be filled, as the step goes back. -/
theorem isFillable (hW : IsStepFoams N p m W) {W' : ℕ → FoamBetween (web H') (web H)}
    (hW' : IsStepFoams N p m W') {b : HeightFamily H N} {a : HeightFamily H' N}
    (hs : IsStep p b.1 a.1 ∨ IsStep p a.1 b.1)
    (hb : IsFillable (Γ := web H) (familyColouring H b.1)) :
    IsFillable (Γ := web H') (familyColouring H' a.1) := by
  obtain ⟨c, hc₀, hc₁⟩ := hW.exists_colouring b a hs
  obtain ⟨c', hc₀', hc₁'⟩ := hW'.exists_colouring a b hs.symm
  have := IsFillable.of_foams (W 0) (W' 0) c c' (hc₁.trans hc₀'.symm) (by rwa [hc₀])
    (by rwa [hc₁'])
  rwa [hc₁] at this

/-- The weights of all steps at once, for webs whose colourings can all be filled. -/
theorem exists_weights (hW : IsStepFoams N p m W)
    (hb : ∀ b : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H b.1))
    (ha : ∀ a : HeightFamily H' N, IsFillable (Γ := web H') (familyColouring H' a.1)) :
    ∃ w : HeightFamily H N → HeightFamily H' N → FractionRing (MvPolynomial (Fin N) ℤ),
      (∀ t b a, colourMatrix N (W t) (familyColouring H b.1) (familyColouring H' a.1) =
        w b a * stepPower p b.1 a.1 t) ∧
      (∀ b a, (IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) →
        w b a ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) =
          stepSquare p b.1 a.1 * webSquare (Γ := web H') (familyColouring H' a.1)) ∧
      ∀ b a, ¬ (IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) → w b a = 0 := by
  classical
  choose w hw₁ hw₂ using fun b a hs => hW.exists_weight b a hs (hb b) (ha a)
  refine ⟨fun b a => if h : IsStep p b.1 a.1 ∨ IsStep p a.1 b.1 then w b a h else 0,
    fun t b a => ?_, fun b a hs => by simp only [dif_pos hs]; exact hw₂ b a hs,
    fun b a hs => dif_neg hs⟩
  by_cases hs : IsStep p b.1 a.1 ∨ IsStep p a.1 b.1
  · simp only [dif_pos hs]
    exact hw₁ b a hs t
  · simp only [dif_neg hs]
    rw [hW.colourMatrix_eq_zero t b a hs, zero_mul]

end IsStepFoams

/-- The power zero of the moved variables. -/
theorem stepPower_zero (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) : stepPower p b a 0 = 1 :=
  Finset.prod_eq_one fun _ _ => pow_zero _

/-- The quantum integer of a switch, the degrees in increasing order. -/
theorem switchWeight_eq (n : ℕ) :
    switchWeight n = ∑ t : Fin n, T (2 * (t : ℤ) + 1 - n) := by
  rw [switchWeight,
    Fin.sum_univ_eq_sum_range fun t => (T (2 * (t : ℤ) + 1 - n) : LaurentPolynomial ℤ),
    ← Finset.sum_range_reflect (fun t => (T (2 * (t : ℤ) + 1 - n) : LaurentPolynomial ℤ))]
  exact Finset.sum_congr rfl fun t ht => congrArg T (by
    have := Finset.mem_range.1 ht
    omega)

/-- A family raised from one that can be filled can be filled. -/
theorem HasStepFoams.isFillable (hS : HasStepFoams N) {m : ℕ} (hm : 0 < m)
    (e : H' = H + Finsupp.single p (m : ℤ)) {b : HeightFamily H N} {a : HeightFamily H' N}
    (hs : IsStep p b.1 a.1) (hb : IsFillable (Γ := web H) (familyColouring H b.1)) :
    IsFillable (Γ := web H') (familyColouring H' a.1) := by
  obtain ⟨W, hW⟩ := hS H H' p m hm (Or.inl e)
  obtain ⟨W', hW'⟩ := hS H' H p m hm (Or.inr e)
  exact hW.isFillable hW' (Or.inl hs) hb

/-- The foams of a step both ways and their weights, for webs whose colourings can all be filled:
read backwards the squares are those of the inverse numbers. -/
theorem HasStepFoams.exists_pair (hS : HasStepFoams N) {m : ℕ} (hm : 0 < m)
    (e : H' = H + Finsupp.single p (m : ℤ))
    (hb : ∀ b : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H b.1))
    (ha : ∀ a : HeightFamily H' N, IsFillable (Γ := web H') (familyColouring H' a.1)) :
    ∃ (W : ℕ → FoamBetween (web H) (web H')) (W' : ℕ → FoamBetween (web H') (web H))
      (w w' : HeightFamily H N → HeightFamily H' N → FractionRing (MvPolynomial (Fin N) ℤ)),
      (∀ t, (W t).toDecoratedFoam.IsHomogeneous ∧ (W' t).toDecoratedFoam.IsHomogeneous) ∧
      (∀ t (b : HeightFamily H N) (a : HeightFamily H' N), IsStep p b.1 a.1 →
        (W t).toDecoratedFoam.degree N =
            2 * ((m : ℤ) * t) - ∑ x ∈ pigmentPairs N, stepEuler p b.1 a.1 x.1 x.2 ∧
          (W' t).toDecoratedFoam.degree N =
            2 * ((m : ℤ) * t) - ∑ x ∈ pigmentPairs N, stepEuler p b.1 a.1 x.1 x.2) ∧
      (∀ t b a,
        colourMatrix N (W t) (familyColouring H b.1) (familyColouring H' a.1) =
            w b a * stepPower p b.1 a.1 t ∧
          colourMatrix N (W' t) (familyColouring H' a.1) (familyColouring H b.1) =
            w' b a * stepPower p b.1 a.1 t) ∧
      (∀ b a, ¬ IsStep p b.1 a.1 → w b a = 0 ∧ w' b a = 0) ∧
      ∀ b a, IsStep p b.1 a.1 →
        w b a ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) =
            stepSquare p b.1 a.1 * webSquare (Γ := web H') (familyColouring H' a.1) ∧
          w' b a ^ 2 * (webSquare (Γ := web H) (familyColouring H b.1))⁻¹ =
            stepSquare p b.1 a.1 *
              (webSquare (Γ := web H') (familyColouring H' a.1))⁻¹ := by
  obtain ⟨W, hW⟩ := hS H H' p m hm (Or.inl e)
  obtain ⟨W', hW'⟩ := hS H' H p m hm (Or.inr e)
  obtain ⟨w, hM, hsq, h0⟩ := hW.exists_weights hb ha
  obtain ⟨w', hM', hsq', h0'⟩ := hW'.exists_weights ha hb
  have hiff := isStep_of_or (N := N) hm e
  refine ⟨W, W', w, fun b a => w' a b, fun t => ⟨hW.isHomogeneous t, hW'.isHomogeneous t⟩,
    fun t b a hs => ⟨hW.degree_eq t b a (Or.inl hs) (hb b) (ha a), ?_⟩,
    fun t b a => ⟨hM t b a, by rw [hM', stepPower_comm p b.1 a.1]⟩,
    fun b a hs => ⟨h0 b a fun h => hs (hiff b a h), h0' a b fun h => hs (hiff b a h.symm)⟩,
    fun b a hs => ⟨hsq b a (Or.inl hs), ?_⟩⟩
  · rw [hW'.degree_eq t a b (Or.inr hs) (ha a) (hb b)]
    simp only [stepEuler_comm fun x q hq => (hs x).1 q hq]
  · have h := hsq' a b (Or.inr hs)
    rw [stepSquare_comm fun x q hq => (hs x).1 q hq] at h
    have := webSquare_family_ne_zero (hb b)
    have := webSquare_family_ne_zero (ha a)
    field_simp
    linear_combination h

/-- A sum against a matrix over the labellings of the upper web is a sum over families. -/
theorem sum_mul_of_families {L : Type*} [CommRing L]
    {x : (Fin (web H).numEdges → Finset (Fin N)) → L}
    (hx : ∀ γ, ¬ (web H).IsColouring γ → x γ = 0)
    (A : (Fin (web H).numEdges → Finset (Fin N)) → L) (B : HeightFamily H N → L)
    (hA : ∀ h : HeightFamily H N, A (familyColouring H h.1) = B h) :
    (∑ γ, A γ * x γ) = ∑ h, B h * x (familyColouring H h.1) ∧
      (∑ γ, x γ * A γ) = ∑ h, B h * x (familyColouring H h.1) := by
  constructor <;> rw [sum_labelling_eq_sum_families _ fun γ h => by simp [hx γ h]] <;>
    simp only [hA, mul_comm]

/-- A weight that the power zero reveals has a value, and so have its multiples. -/
theorem specialValue_weight {L : Type*} [Field L] {g : MvPolynomial (Fin N) ℤ →+* L}
    (hg : Function.Injective fun i : Fin N => g (MvPolynomial.X i)) {Γ Γ' : PlaneWeb}
    (W : ℕ → FoamBetween Γ Γ') {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {b a : Fin N → ℤ × ℤ →₀ ℤ} {w : RatFunInt N}
    (hM : ∀ t, colourMatrix N (W t) γ γ' = w * stepPower p b a t) :
    w ∈ specialisable g ∧ ∀ t, specialValue g (colourMatrix N (W t) γ γ') =
      specialValue g w * specialValue g (stepPower p b a t) := by
  have hw : w ∈ specialisable g := by
    have := colourMatrix_mem_specialisable hg (W 0) γ γ'
    rwa [hM, stepPower_zero, mul_one] at this
  exact ⟨hw, fun t => by
    rw [hM, specialValue_mul hw (stepPower_eq_algebraMap p b a t ▸
      algebraMap_mem_specialisable g _)]⟩

/-- The values of the weights of the foams of a step both ways. -/
theorem exists_pair_values {L : Type*} [Field L] {g : MvPolynomial (Fin N) ℤ →+* L}
    (hg : Function.Injective fun i : Fin N => g (MvPolynomial.X i))
    {W : ℕ → FoamBetween (web H) (web H')} {W' : ℕ → FoamBetween (web H') (web H)}
    {w w' : HeightFamily H N → HeightFamily H' N → RatFunInt N}
    (hb : ∀ b : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H b.1))
    (ha : ∀ a : HeightFamily H' N, IsFillable (Γ := web H') (familyColouring H' a.1))
    (hM : ∀ t b a, colourMatrix N (W t) (familyColouring H b.1) (familyColouring H' a.1) =
        w b a * stepPower p b.1 a.1 t ∧
      colourMatrix N (W' t) (familyColouring H' a.1) (familyColouring H b.1) =
        w' b a * stepPower p b.1 a.1 t)
    (h0 : ∀ b a, ¬ IsStep p b.1 a.1 → w b a = 0 ∧ w' b a = 0)
    (hsq : ∀ b a, IsStep p b.1 a.1 →
      w b a ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) =
          stepSquare p b.1 a.1 * webSquare (Γ := web H') (familyColouring H' a.1) ∧
        w' b a ^ 2 * (webSquare (Γ := web H) (familyColouring H b.1))⁻¹ =
          stepSquare p b.1 a.1 *
            (webSquare (Γ := web H') (familyColouring H' a.1))⁻¹) :
    ∃ v v' : HeightFamily H N → HeightFamily H' N → L,
      (∀ t b a, specialValue g (colourMatrix N (W t) (familyColouring H b.1)
          (familyColouring H' a.1)) = v b a * specialValue g (stepPower p b.1 a.1 t) ∧
        specialValue g (colourMatrix N (W' t) (familyColouring H' a.1)
          (familyColouring H b.1)) = v' b a * specialValue g (stepPower p b.1 a.1 t)) ∧
      (∀ b a, ¬ IsStep p b.1 a.1 → v b a = 0 ∧ v' b a = 0) ∧
      ∀ b a, IsStep p b.1 a.1 →
        v b a ^ 2 * specialValue g (webSquare (Γ := web H) (familyColouring H b.1)) =
            specialValue g (stepSquare p b.1 a.1) *
              specialValue g (webSquare (Γ := web H') (familyColouring H' a.1)) ∧
          v' b a ^ 2 *
              specialValue g (webSquare (Γ := web H) (familyColouring H b.1))⁻¹ =
            specialValue g (stepSquare p b.1 a.1) *
              specialValue g (webSquare (Γ := web H') (familyColouring H' a.1))⁻¹ := by
  have hv := fun b a => specialValue_weight hg W fun t => (hM t b a).1
  have hv' := fun b a => specialValue_weight hg W' fun t => (hM t b a).2
  have hz : specialValue g (0 : RatFunInt N) = 0 := (specialiseHom g).map_zero
  refine ⟨fun b a => specialValue g (w b a), fun b a => specialValue g (w' b a),
    fun t b a => ⟨(hv b a).2 t, (hv' b a).2 t⟩,
    fun b a hs => ⟨(congrArg _ (h0 b a hs).1).trans hz, (congrArg _ (h0 b a hs).2).trans hz⟩,
    fun b a hs => ⟨specialValue_sq (hv b a).1 (isSpecialUnit_webSquare hg (hb b))
      (isSpecialUnit_stepSquare hg _ _ _) (isSpecialUnit_webSquare hg (ha a)) (hsq b a hs).1,
      specialValue_sq (hv' b a).1 (isSpecialUnit_webSquare hg (hb b)).inv
        (isSpecialUnit_stepSquare hg _ _ _) (isSpecialUnit_webSquare hg (ha a)).inv
        (hsq b a hs).2⟩⟩

variable (hw : IsSwitchWindow N H p)

include hw

/-- A family with a right mover has it raised by a step. -/
theorem IsSwitchWindow.isStep_raised (γ : HeightFamily H N) (c : rightMovers p γ.1) :
    IsStep p γ.1 (hw.raised γ c).1 := fun x =>
  ⟨fun r hr => raise_apply_of_ne _ _ x hr, by
    simp only [IsSwitchWindow.raised, raise_apply_self, Pi.single_apply]; split_ifs <;> omega⟩

/-- A family with a left mover has it lowered by a step. -/
theorem IsSwitchWindow.isStep_lowered (hl : H (lowerRight p) < H p) (γ : HeightFamily H N)
    (q : leftMovers p γ.1) : IsStep p (hw.lowered hl γ q).1 γ.1 := fun x =>
  ⟨fun r hr => (raise_apply_of_ne _ _ x hr).symm, by
    simp only [IsSwitchWindow.lowered, raise_apply_self, Pi.single_apply]; split_ifs <;> omega⟩

/-- A family with movers of both kinds: the two squares are joined by a step. -/
theorem IsSwitchWindow.exists_pair_step (hb : IsBounded N H) (hl : H (lowerRight p) < H p)
    (hk : H (lowerLeft p) - H p < N) :
    ∃ (b : HeightFamily (H + Finsupp.single p (-1)) N)
      (a : HeightFamily (H + Finsupp.single p 1) N), IsStep p b.1 a.1 ∧
        ∑ x ∈ pigmentPairs N, stepEuler p b.1 a.1 x.1 x.2 = 0 := by
  obtain ⟨γ, ⟨c, hc⟩, q, hq⟩ : ∃ γ : HeightFamily H N,
      (rightMovers p γ.1).Nonempty ∧ (leftMovers p γ.1).Nonempty := by
    obtain ⟨γq, hγq⟩ := hw.exists_leftMover hb hl hk
    obtain ⟨γc, hγc⟩ := hw.exists_rightMover hb
    have h1 := hw.card_movers γq.2
    have h2 := hw.card_movers γc.2
    rw [← Finset.card_pos] at hγq hγc
    by_cases h : 0 < (rightMovers p γq.1).card
    · exact ⟨γq, Finset.card_pos.1 h, Finset.card_pos.1 hγq⟩
    · exact ⟨γc, Finset.card_pos.1 hγc, Finset.card_pos.1 (by omega)⟩
  refine ⟨hw.lowered hl γ ⟨q, hq⟩, hw.raised γ ⟨c, hc⟩, fun x => ⟨fun r hr => ?_, ?_⟩,
    hw.sum_stepEuler_movers γ.2 hc hq⟩
  · simp only [IsSwitchWindow.lowered, IsSwitchWindow.raised, raise_apply_of_ne _ _ x hr]
  · have hne : c ≠ q := fun e => Finset.disjoint_left.1 (disjoint_movers p γ.1) hc (e ▸ hq)
    simp only [IsSwitchWindow.lowered, IsSwitchWindow.raised, raise_apply_self, Pi.single_apply]
    split_ifs <;> omega

/-- The colourings of the raised square can be filled if those of the two others can. -/
theorem IsSwitchWindow.isFillable_raised (hS : HasStepFoams N)
    (fz : ∀ γ : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H γ.1))
    (fm : H (lowerRight p) < H p → H (lowerLeft p) - H p < N →
      ∀ b : HeightFamily (H + Finsupp.single p (-1)) N,
        IsFillable (Γ := web (H + Finsupp.single p (-1)))
          (familyColouring (H + Finsupp.single p (-1)) b.1))
    (a : HeightFamily (H + Finsupp.single p 1) N) :
    IsFillable (Γ := web (H + Finsupp.single p 1))
      (familyColouring (H + Finsupp.single p 1) a.1) := by
  obtain ⟨c, d, hcd, hc, hd⟩ := hw.exists_raised a.2
  by_cases hne : c = d
  · subst hne
    obtain ⟨hγ, hcm, hrec⟩ := hw.lower_raised_of_eq a.2 hcd hc
    refine hS.isFillable (p := p) one_pos (by simp) (b := ⟨_, hγ⟩) (fun x => ⟨fun q hq => ?_, ?_⟩)
      (fz _)
    · exact (raise_apply_of_ne _ _ x hq).symm
    · simp only [raise_apply_self, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> omega
  · obtain ⟨hl, hB⟩ := hw.lower_raised_of_ne a.2 hne hcd hd
    have hk : H (lowerLeft p) - H p < N := by
      by_contra hk
      exact (hw.no_lowered fun h => hk h.2).2 a ⟨c, fun he => by
        have := hcd c
        rw [if_pos rfl, if_neg hne] at this
        omega⟩
    refine hS.isFillable (p := p) two_pos (m := 2) ?_ (b := ⟨_, hB⟩) (fun x => ⟨fun q hq => ?_, ?_⟩)
      (fm hl hk _)
    · rw [add_assoc, ← Finsupp.single_add]
      norm_num
    · exact (raise_apply_of_ne _ _ x hq).symm
    · simp only [raise_apply_self, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> omega

/-- The relation of a switch whose lowered height is no square of upward strands. -/
theorem IsSwitchWindow.hasUnimodularRelation_empty (hS : HasStepFoams N) (hb : IsBounded N H)
    (fz : ∀ γ : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H γ.1))
    (hv : ¬ (H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N)) {n : ℕ}
    (hn : (n : ℤ) = (H (lowerLeft p) - H p) - (H p - H (lowerRight p))) :
    HasUnimodularRelation N (web (H + Finsupp.single p 1)) (fun _ : Fin n => web H)
      fun t => 2 * (t : ℤ) + 1 - n := by
  obtain ⟨hQe, hoff⟩ := hw.no_lowered hv
  have fp := hw.isFillable_raised hS fz fun hl hk => absurd ⟨hl, hk⟩ hv
  obtain ⟨W, W', w, w', hh, hdeg, hM, h0, hsq⟩ := hS.exists_pair (p := p) one_pos (by simp) fz fp
  obtain ⟨γc, c, hc⟩ := hw.exists_rightMover hb
  have hd := fun t => hdeg t γc _ (hw.isStep_raised γc ⟨c, hc⟩)
  simp only [IsSwitchWindow.raised, hw.sum_stepEuler_rightMover γc.2 hc, ← hn, Nat.cast_one,
    one_mul] at hd
  refine ⟨?_, fun t => W t, fun t => W' (n - 1 - t), fun t => (hh _).1, fun t => (hh _).2,
    fun t => ?_, fun t => ?_, fun k _ _ L _ φ hφ x hx => ?_⟩
  · rw [hw.moyEvaluation_switch_empty hv hn, switchWeight_eq, Finset.sum_mul]
  · rw [(hd _).1]
    ring
  · beta_reduce
    rw [(hd _).2]
    have := t.2
    omega
  have hX := injective_coefficientHom_X hφ
  obtain ⟨v, v', hM, h0, hsq⟩ := exists_pair_values hX fz fp hM h0 hsq
  have uz := fun γ => isSpecialUnit_webSquare hX (fz γ)
  have up := fun a => isSpecialUnit_webSquare hX (fp a)
  refine ⟨fun he => ?_, fun he => ?_⟩
  · refine eq_zero_of_families x hx (hw.eq_zero_of_single_weights φ hφ hn _ _
      (fun a => (up a).2) 0 v (fun _ _ => 1) (fun _ _ => one_ne_zero)
      (fun γ a h => (h0 γ a h).1) (fun γ a h => (hsq γ a h).1) (fun _ _ _ => rfl)
      (fun b a _ hne => absurd hne (hoff a)) (fun γ q => absurd q.2 (by simp [hQe γ])) _
      (fun b => by simp) fun t γ => ?_)
    rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
      (colourMatrix N (W t) (familyColouring H γ.1) γ')) _
      fun a => (hM t γ a).1).1]
    exact he t _ γ.2.isColouring
  · refine eq_zero_of_families x hx (hw.eq_zero_of_single_weights φ hφ hn _ _
      (fun a => (up a).inv.2) 0 v' (fun _ _ => 1)
      (fun _ _ => one_ne_zero)
      (fun γ a h => (h0 γ a h).2) (fun γ a h => (hsq γ a h).2) (fun _ _ _ => rfl)
      (fun b a _ hne => absurd hne (hoff a)) (fun γ q => absurd q.2 (by simp [hQe γ])) _
      (fun b => by simp) fun t γ => ?_)
    rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
        (colourMatrix N (W' t) γ'
      (familyColouring H γ.1))) _ fun a => (hM t γ a).2).2]
    have := t.2
    simpa [show n - 1 - (n - 1 - (t : ℕ)) = t by omega] using
      he ⟨n - 1 - t, by omega⟩ _ γ.2.isColouring

/-- The relation of a switch whose left strand is at least as thick as the right one. -/
theorem IsSwitchWindow.hasUnimodularRelation_raised (hS : HasStepFoams N) (hb : IsBounded N H)
    (fz : ∀ γ : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H γ.1))
    (fm : ∀ b : HeightFamily (H + Finsupp.single p (-1)) N,
      IsFillable (Γ := web (H + Finsupp.single p (-1)))
        (familyColouring (H + Finsupp.single p (-1)) b.1))
    (hl : H (lowerRight p) < H p) (hk : H (lowerLeft p) - H p < N) {n : ℕ}
    (hn : (n : ℤ) = (H (lowerLeft p) - H p) - (H p - H (lowerRight p))) :
    HasUnimodularRelation N (web (H + Finsupp.single p 1))
      (Sum.elim (fun _ : Unit => web (H + Finsupp.single p (-1))) fun _ : Fin n => web H)
      (Sum.elim (fun _ => 0) fun t => 2 * (t : ℤ) + 1 - n) := by
  have fp := hw.isFillable_raised hS fz fun _ _ => fm
  obtain ⟨W, W', w, w', hh, hdeg, hM, h0, hsq⟩ := hS.exists_pair (p := p) one_pos (by simp) fz fp
  obtain ⟨D, D', d, d', -, -, hMD, h0D, hsqD⟩ :=
    hS.exists_pair (H := H + Finsupp.single p (-1)) (H' := H) (p := p) one_pos (by simp) fm fz
  obtain ⟨B, B', b₁, b₁', hhB, hdegB, hMB, h0B, hsqB⟩ :=
    hS.exists_pair (H := H + Finsupp.single p (-1)) (H' := H + Finsupp.single p 1) (p := p)
      (m := 2) two_pos (by rw [add_assoc, ← Finsupp.single_add]; norm_num) fm fp
  obtain ⟨γc, c, hc⟩ := hw.exists_rightMover hb
  have hd := fun t => hdeg t γc _ (hw.isStep_raised γc ⟨c, hc⟩)
  simp only [IsSwitchWindow.raised, hw.sum_stepEuler_rightMover γc.2 hc, ← hn, Nat.cast_one,
    one_mul] at hd
  obtain ⟨bs, as, hs, hs0⟩ := hw.exists_pair_step hb hl hk
  have hd0 := hdegB 0 bs as hs
  simp only [hs0, Nat.cast_zero, mul_zero, sub_zero] at hd0
  refine ⟨?_, fun l => match l with | .inl _ => B 0 | .inr t => W t,
    fun l => match l with | .inl _ => B' 0 | .inr t => W' (n - 1 - t),
    fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun k _ _ L _ φ hφ x hx => ?_⟩
  · have key := hw.moyEvaluation_switch hl hk (n := n) (m := 0) (by simpa using hn) (Or.inr rfl)
    have h00 : switchWeight 0 = 0 := Finset.sum_empty
    rw [h00, zero_mul, add_zero] at key
    rw [key, switchWeight_eq, Fintype.sum_sum_type, Finset.sum_mul]
    simp
  · rcases l with u | t
    exacts [(hhB 0).1, (hh _).1]
  · rcases l with u | t
    exacts [(hhB 0).2, (hh _).2]
  · rcases l with u | t
    · exact hd0.1
    · simp only [Sum.elim_inr, (hd _).1]
      ring
  · rcases l with u | t
    · simp only [Sum.elim_inl, hd0.2, neg_zero]
    · simp only [Sum.elim_inr, (hd _).2]
      have := t.2
      omega
  have hX := injective_coefficientHom_X hφ
  obtain ⟨v, v', hM, h0, hsq⟩ := exists_pair_values hX fz fp hM h0 hsq
  obtain ⟨e, e', hMD, h0D, hsqD⟩ := exists_pair_values hX fm fz hMD h0D hsqD
  obtain ⟨u, u', hMB, h0B, hsqB⟩ := exists_pair_values hX fm fp hMB h0B hsqB
  have um := fun b => isSpecialUnit_webSquare hX (fm b)
  have uz := fun γ => isSpecialUnit_webSquare hX (fz γ)
  have up := fun a => isSpecialUnit_webSquare hX (fp a)
  have hone : ∀ b a : Fin N → ℤ × ℤ →₀ ℤ,
      specialValue (coefficientHom φ) (stepPower p b a 0) = 1 := fun b a => by
    simp [specialValue_stepPower]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · refine eq_zero_of_families x hx (hw.eq_zero_of_weights φ hφ hn _ _ _
      (fun b => (um b).2) (fun γ => (uz γ).2) (fun a => (up a).2) u v e (fun b a h => (h0B b a h).1)
      (fun γ a h => (h0 γ a h).1) (fun b a h => (hsqB b a h).1) (fun γ a h => (hsq γ a h).1)
      (fun b γ h => (hsqD b γ h).1) _ (fun b => ?_) fun t γ => ?_)
    · rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
      (colourMatrix N (B 0) (familyColouring (H + Finsupp.single p (-1)) b.1) γ')) _
      fun a =>
        ((hMB 0 b a).1.trans (by rw [hone, mul_one]))).1]
      exact he (Sum.inl ()) _ b.2.isColouring
    · rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
      (colourMatrix N (W t) (familyColouring H γ.1) γ')) _
      fun a => (hM t γ a).1).1]
      exact he (Sum.inr t) _ γ.2.isColouring
  · refine eq_zero_of_families x hx (hw.eq_zero_of_weights φ hφ hn _ _ _
      (fun b => (um b).inv.2) (fun γ => (uz γ).inv.2) (fun a => (up a).inv.2) u' v' e'
      (fun b a h => (h0B b a h).2) (fun γ a h => (h0 γ a h).2) (fun b a h => (hsqB b a h).2)
      (fun γ a h => (hsq γ a h).2) (fun b γ h => (hsqD b γ h).2) _ (fun b => ?_) fun t γ => ?_)
    · rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
        (colourMatrix N (B' 0) γ'
        (familyColouring (H + Finsupp.single p (-1)) b.1))) _ fun a =>
        ((hMB 0 b a).2.trans (by rw [hone, mul_one]))).2]
      exact he (Sum.inl ()) _ b.2.isColouring
    · rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
        (colourMatrix N (W' t) γ'
      (familyColouring H γ.1))) _ fun a => (hM t γ a).2).2]
      have := t.2
      simpa [show n - 1 - (n - 1 - (t : ℕ)) = t by omega] using
        he (Sum.inr ⟨n - 1 - t, by omega⟩) _ γ.2.isColouring

/-- The relation of a switch whose left strand is thinner than the right one. -/
theorem IsSwitchWindow.hasUnimodularRelation_lowered (hS : HasStepFoams N) (hb : IsBounded N H)
    (fz : ∀ γ : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H γ.1))
    (fm : ∀ b : HeightFamily (H + Finsupp.single p (-1)) N,
      IsFillable (Γ := web (H + Finsupp.single p (-1)))
        (familyColouring (H + Finsupp.single p (-1)) b.1))
    (hl : H (lowerRight p) < H p) (hk : H (lowerLeft p) - H p < N) {m : ℕ}
    (hm : (m : ℤ) = (H p - H (lowerRight p)) - (H (lowerLeft p) - H p)) :
    HasUnimodularRelation N (web (H + Finsupp.single p (-1)))
      (Sum.elim (fun _ : Unit => web (H + Finsupp.single p 1)) fun _ : Fin m => web H)
      (Sum.elim (fun _ => 0) fun t => 2 * (t : ℤ) + 1 - m) := by
  have fp := hw.isFillable_raised hS fz fun _ _ => fm
  obtain ⟨W, W', w, w', -, -, hM, h0, hsq⟩ := hS.exists_pair (p := p) one_pos (by simp) fz fp
  obtain ⟨D, D', d, d', hhD, hdegD, hMD, h0D, hsqD⟩ :=
    hS.exists_pair (H := H + Finsupp.single p (-1)) (H' := H) (p := p) one_pos (by simp) fm fz
  obtain ⟨B, B', b₁, b₁', hhB, hdegB, hMB, h0B, hsqB⟩ :=
    hS.exists_pair (H := H + Finsupp.single p (-1)) (H' := H + Finsupp.single p 1) (p := p)
      (m := 2) two_pos (by rw [add_assoc, ← Finsupp.single_add]; norm_num) fm fp
  obtain ⟨γq, q, hq⟩ := hw.exists_leftMover hb hl hk
  have hsum : ∑ x ∈ pigmentPairs N, stepEuler p (hw.lowered hl γq ⟨q, hq⟩).1 γq.1 x.1 x.2 =
      (m : ℤ) - 1 := by
    rw [hm]
    simp only [← stepEuler_comm fun x r hr => ((hw.isStep_lowered hl γq ⟨q, hq⟩) x).1 r hr]
    exact hw.sum_stepEuler_leftMover γq.2 hq
  have hd := fun t => hdegD t _ γq (hw.isStep_lowered hl γq ⟨q, hq⟩)
  simp only [hsum, Nat.cast_one, one_mul] at hd
  obtain ⟨bs, as, hs, hs0⟩ := hw.exists_pair_step hb hl hk
  have hd0 := hdegB 0 bs as hs
  simp only [hs0, Nat.cast_zero, mul_zero, sub_zero] at hd0
  refine ⟨?_, fun l => match l with | .inl _ => B' 0 | .inr t => D' t,
    fun l => match l with | .inl _ => B 0 | .inr t => D (m - 1 - t),
    fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun k _ _ L _ φ hφ x hx => ?_⟩
  · have key := hw.moyEvaluation_switch hl hk (n := 0) (m := m) (by simp only [hm]; ring)
      (Or.inl rfl)
    have h00 : switchWeight 0 = 0 := Finset.sum_empty
    rw [h00, zero_mul, add_zero] at key
    rw [← key, switchWeight_eq, Fintype.sum_sum_type, Finset.sum_mul]
    simp
  · rcases l with u | t
    exacts [(hhB 0).2, (hhD _).2]
  · rcases l with u | t
    exacts [(hhB 0).1, (hhD _).1]
  · rcases l with u | t
    · exact hd0.2
    · simp only [Sum.elim_inr, (hd _).2]
      ring
  · rcases l with u | t
    · simp only [Sum.elim_inl, hd0.1, neg_zero]
    · simp only [Sum.elim_inr, (hd _).1]
      have := t.2
      omega
  have hX := injective_coefficientHom_X hφ
  obtain ⟨v, v', hM, h0, hsq⟩ := exists_pair_values hX fz fp hM h0 hsq
  obtain ⟨e, e', hMD, h0D, hsqD⟩ := exists_pair_values hX fm fz hMD h0D hsqD
  obtain ⟨u, u', hMB, h0B, hsqB⟩ := exists_pair_values hX fm fp hMB h0B hsqB
  have um := fun b => isSpecialUnit_webSquare hX (fm b)
  have uz := fun γ => isSpecialUnit_webSquare hX (fz γ)
  have up := fun a => isSpecialUnit_webSquare hX (fp a)
  have hone : ∀ b a : Fin N → ℤ × ℤ →₀ ℤ,
      specialValue (coefficientHom φ) (stepPower p b a 0) = 1 := fun b a => by
    simp [specialValue_stepPower]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · refine eq_zero_of_families x hx (hw.eq_zero_of_weights_lowered hl hk φ hφ hm _ _ _
      (fun b => (um b).inv.2) (fun γ => (uz γ).inv.2) (fun a => (up a).inv.2) u' v' e'
      (fun b a h => (h0B b a h).2) (fun b γ h => (h0D b γ h).2) (fun b a h => (hsqB b a h).2)
      (fun γ a h => (hsq γ a h).2) (fun b γ h => (hsqD b γ h).2) _ (fun a => ?_) fun t γ => ?_)
    · rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
      (colourMatrix N (B' 0) (familyColouring (H + Finsupp.single p 1) a.1) γ')) _
      fun b =>
        ((hMB 0 b a).2.trans (by rw [hone, mul_one]))).1]
      exact he (Sum.inl ()) _ a.2.isColouring
    · rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
      (colourMatrix N (D' t) (familyColouring H γ.1) γ')) _
      fun b => (hMD t b γ).2).1]
      exact he (Sum.inr t) _ γ.2.isColouring
  · refine eq_zero_of_families x hx (hw.eq_zero_of_weights_lowered hl hk φ hφ hm _ _ _
      (fun b => (um b).2) (fun γ => (uz γ).2) (fun a => (up a).2) u v e
      (fun b a h => (h0B b a h).1) (fun b γ h => (h0D b γ h).1) (fun b a h => (hsqB b a h).1)
      (fun γ a h => (hsq γ a h).1) (fun b γ h => (hsqD b γ h).1) _ (fun a => ?_) fun t γ => ?_)
    · rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
        (colourMatrix N (B 0) γ'
        (familyColouring (H + Finsupp.single p 1) a.1))) _ fun b =>
        ((hMB 0 b a).1.trans (by rw [hone, mul_one]))).2]
      exact he (Sum.inl ()) _ a.2.isColouring
    · rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
        (colourMatrix N (D t) γ'
        (familyColouring H γ.1))) _ fun b => (hMD t b γ).1).2]
      have := t.2
      simpa [show m - 1 - (m - 1 - (t : ℕ)) = t by omega] using
        he (Sum.inr ⟨m - 1 - t, by omega⟩) _ γ.2.isColouring

omit hw in
/-- **The switch relation on dual families.**  Dual families of the height and, where that is a
square of upward strands, of the lowered square give dual families of the raised square. -/
theorem hasDualFamilies_switch (hS : HasStepFoams N) (hb : IsBounded N H)
    (hw : IsSwitchWindow N H p)
    (hlow : H (lowerRight p) < H p → H (lowerLeft p) - H p < N →
      HasDualFamilies N (web (H + Finsupp.single p (-1))))
    (hQ : HasDualFamilies N (web H)) :
    HasDualFamilies N (web (H + Finsupp.single p 1)) := by
  have fz : ∀ γ : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H γ.1) :=
    fun γ => hQ.isFillable γ.2.isColouring
  by_cases hv : H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N
  · obtain ⟨hl, hk⟩ := hv
    have fm : ∀ b : HeightFamily (H + Finsupp.single p (-1)) N,
        IsFillable (Γ := web (H + Finsupp.single p (-1)))
          (familyColouring (H + Finsupp.single p (-1)) b.1) :=
      fun b => (hlow hl hk).isFillable b.2.isColouring
    by_cases hle : H p - H (lowerRight p) ≤ H (lowerLeft p) - H p
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (show (0 : ℤ) ≤ (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) by omega)
      refine (hw.hasUnimodularRelation_raised hS hb fz fm hl hk hn.symm)
        |>.hasFoamRelation.hasDualFamilies fun l => ?_
      rcases l with u | t
      exacts [hlow hl hk, hQ]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
        (show (0 : ℤ) ≤ (H p - H (lowerRight p)) - (H (lowerLeft p) - H p) by omega)
      exact (hw.hasUnimodularRelation_lowered hS hb fz fm hl hk hm.symm)
        |>.hasFoamRelation.hasDualFamilies_summand
        (hlow hl hk) fun _ => hQ
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) by
        have := hw.pos
        have := hw.nonneg
        have := hw.lt
        omega)
    exact (hw.hasUnimodularRelation_empty hS hb fz hv hn.symm)
      |>.hasFoamRelation.hasDualFamilies fun _ => hQ

omit hw in
/-- **The switch relation on integral splittings.**  Splittings of the height and, where that is a
square of upward strands, of the lowered square give one of the raised square. -/
theorem hasIntegralSplitting_switch (hS : HasStepFoams N) (hb : IsBounded N H)
    (hw : IsSwitchWindow N H p)
    (hlow : H (lowerRight p) < H p → H (lowerLeft p) - H p < N →
      HasIntegralSplitting N (web (H + Finsupp.single p (-1))))
    (hQ : HasIntegralSplitting N (web H)) :
    HasIntegralSplitting N (web (H + Finsupp.single p 1)) := by
  have fz : ∀ γ : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H γ.1) :=
    fun γ => hQ.isFillable γ.2.isColouring
  by_cases hv : H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N
  · obtain ⟨hl, hk⟩ := hv
    have fm : ∀ b : HeightFamily (H + Finsupp.single p (-1)) N,
        IsFillable (Γ := web (H + Finsupp.single p (-1)))
          (familyColouring (H + Finsupp.single p (-1)) b.1) :=
      fun b => (hlow hl hk).isFillable b.2.isColouring
    by_cases hle : H p - H (lowerRight p) ≤ H (lowerLeft p) - H p
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (show (0 : ℤ) ≤ (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) by omega)
      refine (hw.hasUnimodularRelation_raised hS hb fz fm hl hk hn.symm).hasIntegralSplitting
        fun l => ?_
      rcases l with u | t
      exacts [hlow hl hk, hQ]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
        (show (0 : ℤ) ≤ (H p - H (lowerRight p)) - (H (lowerLeft p) - H p) by omega)
      exact (hw.hasUnimodularRelation_lowered hS hb fz fm hl hk hm.symm)
        |>.hasIntegralSplitting_summand
        (hlow hl hk) (Sum.inl ())
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) by
        have := hw.pos
        have := hw.nonneg
        have := hw.lt
        omega)
    exact (hw.hasUnimodularRelation_empty hS hb fz hv hn.symm).hasIntegralSplitting fun _ => hQ

end Brick

end GlFoam
