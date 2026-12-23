/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ExpWitness
import Canon.Lemmas.KTheory.FHT.NearLinear
import Canon.Lemmas.KTheory.FHT.UnitChart
import Canon.Lemmas.KTheory.FHT.Witness

/-!
# The embedding of the Pontryagin product near the unit

Restricted to small neighbourhoods of the unit in both factors, the open embedding of the
Pontryagin product is, in exponential coordinates, joined through equivariant open embeddings
near the unit to the exchange of the second copy of the Lie algebra with the matrices: first to
its derivative, then through invertible matrices to the exchange of the squeezed coordinates,
then to the exchange.

## Main definitions

* `KTheory.ConjugationTwisting.IsSmallIsotopy`: isotopies near the unit.

## Main results

* `KTheory.ConjugationTwisting.exists_ringIsotopy`: the three isotopies.
-/

open Filter Metric Topology Set NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (G : Subgroup (Matrix.unitaryGroup n ℂ)) (d : ℕ) in
/-- The source `((𝔤 × ℝ^d) × (𝔤 × ℝ^d)) × M` of the embedding near the unit. -/
abbrev RingSource : Type _ :=
  ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d)) × MatrixConj G

variable (G : Subgroup (Matrix.unitaryGroup n ℂ)) (d : ℕ) in
/-- The target `((𝔤 × ℝ^d) × M) × (𝔤 × ℝ^d)` of the embedding near the unit. -/
abbrev RingTarget : Type _ :=
  ((FixedPoint G × ThomSpace G d) × MatrixConj G) × ThomSpace G d

variable (G : Subgroup (Matrix.unitaryGroup n ℂ)) (d : ℕ) in
/-- The normed coordinates of the source. -/
abbrev SourceCoords : Type _ :=
  UnitChart.Source (lieSubmodule G) (EuclideanSpace ℝ (Fin d))

variable (G : Subgroup (Matrix.unitaryGroup n ℂ)) (d : ℕ) in
/-- The normed coordinates of the target. -/
abbrev TargetCoords : Type _ :=
  UnitChart.Target (lieSubmodule G) (EuclideanSpace ℝ (Fin d))

variable {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- The coordinates of a point of the source in normed spaces. -/
def toSource (q : RingSource G d) : SourceCoords G d :=
  (((liePoint q.1.1.2.1, WithTrivialAction.out q.1.1.2.2),
    (liePoint q.1.2.2.1, WithTrivialAction.out q.1.2.2.2)), q.2.out)

/-- The point of the target with given coordinates in normed spaces. -/
def ofTarget (y : TargetCoords G d) : RingTarget G d :=
  (((WithTrivialAction.mk PUnit.unit, (adjointPoint y.1.1.1, WithTrivialAction.mk y.1.1.2)),
    MatrixConj.mk y.1.2), (adjointPoint y.2.1, WithTrivialAction.mk y.2.2))

/-- The coordinates squeezed, but those in `ℝ^d`. -/
def squash (ε : ℝ) (x : SourceCoords G d) : SourceCoords G d :=
  (((squeeze ε x.1.1.1, x.1.1.2), (squeeze ε x.1.2.1, x.1.2.2)), squeeze ε x.2)

/-- The coordinates but those in `ℝ^d`. -/
def horizontal (x : SourceCoords G d) : SourceCoords G d :=
  (((x.1.1.1, 0), (x.1.2.1, 0)), x.2)

/-- The adjoint action on the normed Lie algebra. -/
def adjointLinear (g : G) : lieSubmodule G →ₗ[ℝ] lieSubmodule G where
  toFun X := liePoint (g • adjointPoint X)
  map_add' X Y := adjoint_smul_add g (adjointPoint X) (adjointPoint Y)
  map_smul' c X := (adjoint_smul_comm c g (adjointPoint X)).symm

/-- Conjugation on the normed space of matrices. -/
def conjMatrix (g : G) : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ where
  toFun A := (g • (MatrixConj.mk A : MatrixConj G)).out
  map_add' A B := (conjLinear g).map_add (MatrixConj.mk A) (MatrixConj.mk B)
  map_smul' c A := (conjLinear g).map_smul c (MatrixConj.mk A)

/-- The action on the coordinates of the source. -/
def actSource (g : G) (x : SourceCoords G d) : SourceCoords G d :=
  (((adjointLinear g x.1.1.1, x.1.1.2), (adjointLinear g x.1.2.1, x.1.2.2)), conjMatrix g x.2)

/-- The action on the coordinates of the target. -/
def actTarget (g : G) (y : TargetCoords G d) : TargetCoords G d :=
  (((adjointLinear g y.1.1.1, y.1.1.2), conjMatrix g y.1.2), (adjointLinear g y.2.1, y.2.2))

/-- The coordinates of the source are equivariant. -/
theorem toSource_smul (g : G) (q : RingSource G d) :
    toSource (g • q) = actSource g (toSource q) :=
  rfl

/-- The coordinates of the target are equivariant. -/
theorem ofTarget_act (g : G) (y : TargetCoords G d) :
    ofTarget (actTarget g y) = g • ofTarget y :=
  rfl

/-- Squeezing commutes with the actions. -/
theorem squash_act (ε : ℝ) (g : G) (x : SourceCoords G d) :
    squash ε (actSource g x) = actSource g (squash ε x) := by
  have hW : ∀ X : lieSubmodule G,
      squeeze ε (adjointLinear g X) = adjointLinear g (squeeze ε X) := fun X =>
    congrArg liePoint (adjointPoint_squeeze_smul ε g (adjointPoint X))
  have hM : ∀ A, squeeze ε (conjMatrix g A) = conjMatrix g (squeeze ε A) := fun A =>
    squeeze_smul ε g (MatrixConj.mk A)
  simp only [squash, actSource, hW, hM]

/-- Squeezing of the coordinates is injective. -/
theorem injective_squash {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (squash ε : SourceCoords G d → SourceCoords G d) := fun x y h => by
  simp only [squash, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Prod.ext (injective_squeeze hε h.1.1.1) h.1.1.2)
    (Prod.ext (injective_squeeze hε h.1.2.1) h.1.2.2)) (injective_squeeze hε h.2)

/-- Squeezed coordinates are small. -/
theorem norm_horizontal_squash_lt {ε : ℝ} (hε : 0 < ε) (x : SourceCoords G d) :
    ‖horizontal (squash ε x)‖ < ε := by
  simp only [horizontal, squash, Prod.norm_def, norm_zero, max_lt_iff]
  exact ⟨⟨⟨norm_squeeze_lt hε _, hε⟩, ⟨norm_squeeze_lt hε _, hε⟩⟩, norm_squeeze_lt hε _⟩

/-- The source coordinates are continuous. -/
theorem continuous_toSource : Continuous (toSource : RingSource G d → SourceCoords G d) :=
  ((((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))).prodMk
      (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))).prodMk
    ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))).prodMk
    continuous_snd

/-- The target coordinates are continuous. -/
theorem continuous_ofTarget : Continuous (ofTarget : TargetCoords G d → RingTarget G d) :=
  ((continuous_const.prodMk ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst)))).prodMk
    (continuous_snd.comp continuous_fst)).prodMk
    ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))

/-- Squeezing of the coordinates is continuous. -/
theorem continuous_squash (ε : ℝ) :
    Continuous (squash ε : SourceCoords G d → SourceCoords G d) :=
  (((continuous_squeeze.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
    ((continuous_squeeze.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk
    (continuous_squeeze.comp continuous_snd)

/-- The source coordinates are injective. -/
theorem injective_toSource : Function.Injective (toSource : RingSource G d → _) := fun x y h => by
  simp only [toSource, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext h.1.1.1 h.1.1.2))
    (Prod.ext (Subsingleton.elim _ _) (Prod.ext h.1.2.1 h.1.2.2))) h.2

/-- The target coordinates are injective. -/
theorem injective_ofTarget : Function.Injective (ofTarget : _ → RingTarget G d) := fun x y h => by
  simp only [ofTarget, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Prod.ext h.1.1.2.1 h.1.1.2.2) h.1.2) (Prod.ext h.2.1 h.2.2)

/-- An **isotopy near the unit**: a continuous family of injective equivariant maps whose values
in the first copy of the Lie algebra have norm less than `r`, for parameters from `0` to `1`. -/
structure IsSmallIsotopy (r : ℝ) (h : ℝ → RingSource G d → RingTarget G d) : Prop where
  continuous : Continuous fun q : RingSource G d × ℝ => h q.2 q.1
  injective : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (h t)
  smul : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (g : G) q, h t (g • q) = g • h t q
  norm_lt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, ‖liePoint (h t q).1.1.2.1‖ < r

/-- The coordinates but those in `ℝ^d` depend continuously on the coordinates. -/
theorem continuous_horizontal :
    Continuous (horizontal : SourceCoords G d → _) :=
  (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_const).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const)).prodMk
    continuous_snd

section chart

variable (ℓ : lieSubmodule G → lieSubmodule G → lieSubmodule G)
  (pr : Matrix n n ℂ →ₗ[ℝ] lieSubmodule G)

/-- The multiplication in exponential coordinates. -/
def chartMap (x : SourceCoords G d) :
    TargetCoords G d :=
  (((ℓ x.1.1.1 x.1.2.1, x.1.1.2),
      exp (x.1.1.1 : Matrix n n ℂ) * (1 + (x.2 - (pr x.2 : lieSubmodule G)))),
    (pr x.2, x.1.2.2))

variable (L : SourceCoords G d ≃L[ℝ]
  TargetCoords G d)

/-- The maps between the multiplication in exponential coordinates and its derivative. -/
def chartSegment (t : ℝ) (x : SourceCoords G d) :
    TargetCoords G d :=
  L x + t • (chartMap ℓ pr x - L x)

variable {ℓ pr L}

/-- The difference from the derivative does not involve the coordinates in `ℝ^d`. -/
theorem chartSegment_eq
    (hL : ∀ x, L x = ProductIsotopy.tripleMap (lieSubmodule G).subtype pr
      !![1, 1, 0; 0, 0, 1; 1, 0, 0] x) (t : ℝ)
    (x : SourceCoords G d) :
    chartSegment ℓ pr L t x =
      ((((chartSegment ℓ pr L t (horizontal x)).1.1.1, x.1.1.2),
          (chartSegment ℓ pr L t (horizontal x)).1.2),
        ((chartSegment ℓ pr L t (horizontal x)).2.1, x.1.2.2)) := by
  simp [chartSegment, chartMap, hL, ProductIsotopy.tripleMap_derivative, horizontal]

/-- Conjugation of exponentials of the Lie algebra. -/
theorem exp_adjointLinear [CompactSpace G] (g : G) (X : lieSubmodule G) :
    exp ((adjointLinear g X : lieSubmodule G) : Matrix n n ℂ) =
      toMatrix G g * exp (X : Matrix n n ℂ) * star (toMatrix G g) := by
  rw [← toMatrix_expGroup (adjointLinear g X), ← toMatrix_expGroup X]
  exact congrArg (fun u : Conjugation G => toMatrix G u.out) (mk_expGroup_smul g (adjointPoint X))

variable [CompactSpace G] {r : ℝ} (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r))

include hinj in
/-- Near the unit the logarithm of a product of exponentials is equivariant. -/
theorem log_mul_equivariant (g : G) {a b : lieSubmodule G}
    (h : exp (ℓ a b : Matrix n n ℂ) = exp (a : Matrix n n ℂ) * exp (b : Matrix n n ℂ))
    (hn : ‖ℓ a b‖ < r)
    (hg : exp (ℓ (adjointLinear g a) (adjointLinear g b) : Matrix n n ℂ) =
      exp (adjointLinear g a : Matrix n n ℂ) * exp (adjointLinear g b : Matrix n n ℂ))
    (hgn : ‖ℓ (adjointLinear g a) (adjointLinear g b)‖ < r) :
    ℓ (adjointLinear g a) (adjointLinear g b) = adjointLinear g (ℓ a b) := by
  refine hinj (mem_ball_zero_iff.2 hgn) (mem_ball_zero_iff.2 ?_) (injective_toMatrix ?_)
  · exact lt_of_eq_of_lt (norm_liePoint_smul g (adjointPoint _)) hn
  · rw [toMatrix_expGroup, toMatrix_expGroup, hg, exp_adjointLinear, exp_adjointLinear,
      exp_adjointLinear, h]
    simp only [mul_assoc]
    rw [← mul_assoc (star (toMatrix G g)) (toMatrix G g), star_toMatrix_mul, one_mul]

/-- The multiplication in exponential coordinates is equivariant where its logarithm is. -/
theorem chartMap_act (hpr : ∀ (g : G) A, pr (conjMatrix g A) = adjointLinear g (pr A)) (g : G)
    {x : SourceCoords G d}
    (he : ℓ (adjointLinear g x.1.1.1) (adjointLinear g x.1.2.1) =
      adjointLinear g (ℓ x.1.1.1 x.1.2.1)) :
    chartMap ℓ pr (actSource g x) = actTarget g (chartMap ℓ pr x) := by
  refine Prod.ext (Prod.ext (Prod.ext he rfl) ?_) (Prod.ext (hpr g x.2) rfl)
  change exp ((adjointLinear g x.1.1.1 : lieSubmodule G) : Matrix n n ℂ) *
    (1 + (conjMatrix g x.2 - (pr (conjMatrix g x.2) : lieSubmodule G))) =
      conjMatrix g (exp (x.1.1.1 : Matrix n n ℂ) * (1 + (x.2 - (pr x.2 : lieSubmodule G))))
  rw [hpr, exp_adjointLinear]
  change toMatrix G g * exp (x.1.1.1 : Matrix n n ℂ) * star (toMatrix G g) *
    (1 + (toMatrix G g * x.2 * star (toMatrix G g) -
      toMatrix G g * (pr x.2 : Matrix n n ℂ) * star (toMatrix G g))) =
    toMatrix G g * (exp (x.1.1.1 : Matrix n n ℂ) * (1 + (x.2 - (pr x.2 : lieSubmodule G)))) *
      star (toMatrix G g)
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_one, mul_assoc]
  simp only [← mul_assoc (star (toMatrix G g)) (toMatrix G g), star_toMatrix_mul, one_mul]

-- The products of normed spaces have long instance paths.
set_option maxHeartbeats 1000000 in
/-- The isotopy from the multiplication in exponential coordinates to its derivative. -/
theorem isSmallIsotopy_chart {ε ε₁ : ℝ} (hε : 0 < ε) (hεle : ε ≤ ε₁) {c : ℝ≥0}
    (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r))
    (hc : Subsingleton (SourceCoords G d) ∨
      c < ‖(L.symm : TargetCoords G d →L[ℝ]
        SourceCoords G d)‖₊⁻¹)
    (happrox : ApproximatesLinearOn (chartMap ℓ pr)
      (L : SourceCoords G d →L[ℝ]
        TargetCoords G d)
      (ball (0 : SourceCoords G d) ε₁) c)
    (hL : ∀ x, L x = ProductIsotopy.tripleMap (lieSubmodule G).subtype pr
      !![1, 1, 0; 0, 0, 1; 1, 0, 0] x)
    (hpr : ∀ (g : G) A, pr (conjMatrix g A) = adjointLinear g (pr A))
    (hgood : ∀ x : SourceCoords G d, ‖x‖ < ε →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖(chartSegment ℓ pr L t x).1.1.1‖ < r) ∧
      exp (ℓ x.1.1.1 x.1.2.1 : Matrix n n ℂ) =
        exp (x.1.1.1 : Matrix n n ℂ) * exp (x.1.2.1 : Matrix n n ℂ) ∧
      ‖ℓ x.1.1.1 x.1.2.1‖ < r) :
    IsSmallIsotopy (G := G) (d := d) r
      fun t q => ofTarget (chartSegment ℓ pr L t (squash ε (toSource q))) := by
  have hZc : Continuous fun q : RingSource G d => squash ε (toSource q) :=
    (continuous_squash ε).comp continuous_toSource
  have hb : ∀ q : RingSource G d, horizontal (squash ε (toSource q)) ∈
      ball (0 : SourceCoords G d) ε₁ := fun q =>
    mem_ball_zero_iff.2 ((norm_horizontal_squash_lt hε _).trans_le hεle)
  refine ⟨?_, fun t ht => ?_, fun t _ g q => ?_, fun t ht q => ?_⟩
  · have hh : Continuous fun q : RingSource G d × ℝ =>
        horizontal (squash ε (toSource q.1)) :=
      continuous_horizontal.comp (hZc.comp continuous_fst)
    have hS : Continuous fun q : RingSource G d × ℝ =>
        chartSegment ℓ pr L q.2 (horizontal (squash ε (toSource q.1))) :=
      (L.continuous.comp hh).add (continuous_snd.smul
        ((happrox.continuousOn.comp_continuous hh fun q => hb q.1).sub (L.continuous.comp hh)))
    have hx : Continuous fun q : RingSource G d × ℝ => squash ε (toSource q.1) :=
      hZc.comp continuous_fst
    refine continuous_ofTarget.comp (Continuous.congr ?_ fun q => (chartSegment_eq hL _ _).symm)
    exact (((continuous_fst.comp (continuous_fst.comp (continuous_fst.comp hS))).prodMk
      (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp hx)))).prodMk
        (continuous_snd.comp (continuous_fst.comp hS))).prodMk
      ((continuous_fst.comp (continuous_snd.comp hS)).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp hx))))
  · refine fun q q' h => ((injective_squash hε).comp injective_toSource) ?_
    have h' := injective_ofTarget h
    simp only [chartSegment_eq hL t (squash ε (toSource q)),
      chartSegment_eq hL t (squash ε (toSource q')), Prod.mk.injEq] at h'
    have hA := NearLinear.approximatesLinearOn_interpolate happrox 0
      (r := t) (by rw [abs_of_nonneg ht.1]; exact ht.2)
    have hs : ∀ x : SourceCoords G d,
        (chartSegment ℓ pr L t (horizontal x)).1.1.2 = 0 ∧
          (chartSegment ℓ pr L t (horizontal x)).2.2 = 0 := fun x => by
      simp [chartSegment, chartMap, hL, ProductIsotopy.tripleMap_derivative, horizontal]
    have h₃ : horizontal (squash ε (toSource q)) = horizontal (squash ε (toSource q')) :=
      hA.injOn hc (hb q) (hb q') (by
        simp only [zero_add, sub_zero]
        change chartSegment ℓ pr L t _ = chartSegment ℓ pr L t _
        exact Prod.ext (Prod.ext (Prod.ext h'.1.1.1 ((hs _).1.trans (hs _).1.symm)) h'.1.2)
          (Prod.ext h'.2.1 ((hs _).2.trans (hs _).2.symm)))
    simp only [horizontal, Prod.mk.injEq, and_true] at h₃
    exact Prod.ext (Prod.ext (Prod.ext h₃.1.1 h'.1.1.2) (Prod.ext h₃.1.2 h'.2.2)) h₃.2
  · rw [← ofTarget_act, toSource_smul, squash_act]
    refine congrArg ofTarget ?_
    have hq := (hgood _ (norm_horizontal_squash_lt hε (toSource q))).2
    have hg := (hgood _ (norm_horizontal_squash_lt hε (toSource (g • q)))).2
    rw [toSource_smul, squash_act] at hg
    have hLg : L (actSource g (squash ε (toSource q))) =
        actTarget g (L (squash ε (toSource q))) := by
      rw [hL, hL]
      exact ProductIsotopy.tripleMap_comm (ι := (lieSubmodule G).subtype) (pr := pr)
        (gW := adjointLinear g) (gM := conjMatrix g) id (fun _ => rfl) (hpr g) _ _
    simp only [horizontal, actSource] at hq hg
    simp only [chartSegment, hLg,
      chartMap_act hpr g (log_mul_equivariant hinj g hq.1 hq.2 hg.1 hg.2)]
    simp [actTarget, map_add, map_sub, map_smul]
  · have h := (hgood _ (norm_horizontal_squash_lt hε (toSource q))).1 t ht
    change ‖(chartSegment ℓ pr L t (squash ε (toSource q))).1.1.1‖ < r
    rwa [chartSegment_eq hL]

omit [CompactSpace G] in
-- The products of normed spaces have long instance paths.
set_option maxHeartbeats 1000000 in
/-- The isotopy of a path of invertible matrices. -/
theorem isSmallIsotopy_triple {ε : ℝ} (hε : 0 < ε) {p : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hpc : Continuous p) (hdet : ∀ t, (p t).det = 1)
    (hpr : ∀ (g : G) A, pr (conjMatrix g A) = adjointLinear g (pr A))
    (hpr₁ : ∀ a : lieSubmodule G, pr (a : Matrix n n ℂ) = a)
    (hgood : ∀ x : SourceCoords G d, ‖x‖ < ε →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(ProductIsotopy.tripleMap (lieSubmodule G).subtype pr (p t) x).1.1.1‖ < r) :
    IsSmallIsotopy (G := G) (d := d) r fun t q => ofTarget (ProductIsotopy.tripleMap
      (lieSubmodule G).subtype pr (p t) (squash ε (toSource q))) := by
  have hZc : Continuous fun q : RingSource G d => squash ε (toSource q) :=
    (continuous_squash ε).comp continuous_toSource
  refine ⟨?_, fun t _ => ?_, fun t _ g q => ?_, fun t ht q => ?_⟩
  · exact continuous_ofTarget.comp ((ProductIsotopy.continuous_tripleMap continuous_subtype_val
      pr.continuous_of_finiteDimensional hpc).comp
        ((hZc.comp continuous_fst).prodMk continuous_snd))
  · refine fun q q' h => ((injective_squash hε).comp injective_toSource) ?_
    have h' := congrArg (fun y => ProductIsotopy.regroup (ProductIsotopy.tripleMap
      (lieSubmodule G).subtype pr (p t)⁻¹ (ProductIsotopy.regroup y))) (injective_ofTarget h)
    simp only [ProductIsotopy.tripleMap_mul (ι := (lieSubmodule G).subtype) (pr := pr) hpr₁,
      Matrix.nonsing_inv_mul _ (show IsUnit (p t).det by rw [hdet]; exact isUnit_one),
      ProductIsotopy.tripleMap_one] at h'
    exact h'
  · rw [← ofTarget_act, toSource_smul, squash_act]
    exact congrArg ofTarget (ProductIsotopy.tripleMap_comm
      (ι := (lieSubmodule G).subtype) (pr := pr)
        (gW := adjointLinear g) (gM := conjMatrix g) id (fun _ => rfl) (hpr g) _ _)
  · exact hgood _ (norm_horizontal_squash_lt hε (toSource q)) t ht

/-- The maps from the exchange of the squeezed coordinates to the exchange that squeezes only
the first copy of the Lie algebra. -/
def releaseMap (ε t : ℝ) (q : RingSource G d) : RingTarget G d :=
  ofTarget ((((squash ε (toSource q)).1.1.1, (toSource q).1.1.2),
      (1 - t) • (squash ε (toSource q)).2 + t • (toSource q).2),
    ((1 - t) • (squash ε (toSource q)).1.2.1 + t • (toSource q).1.2.1, (toSource q).1.2.2))

omit [CompactSpace G] in
-- The products of normed spaces have long instance paths.
set_option maxHeartbeats 1000000 in
/-- The isotopy that releases the squeezed coordinates. -/
theorem isSmallIsotopy_release {ε : ℝ} (hε : 0 < ε) (hr : ε ≤ r) :
    IsSmallIsotopy (G := G) (d := d) r (releaseMap ε) := by
  have hinj : ∀ {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ},
      t ∈ Icc (0 : ℝ) 1 →
      Function.Injective fun v : F => (1 - t) • squeeze ε v + t • v := fun {F} _ _ {t} ht v w h =>
    injective_comb_squeeze hε (s := 1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
      (by simpa only [sub_sub_cancel, add_comm (t • v), add_comm (t • w)] using h)
  refine ⟨?_, fun t ht => ?_, fun t _ g q => ?_, fun t _ q => ?_⟩
  · have hz : Continuous fun q : RingSource G d × ℝ => squash ε (toSource q.1) :=
      ((continuous_squash ε).comp continuous_toSource).comp continuous_fst
    have hx : Continuous fun q : RingSource G d × ℝ => toSource q.1 :=
      continuous_toSource.comp continuous_fst
    refine continuous_ofTarget.comp ((((continuous_fst.comp (continuous_fst.comp
      (continuous_fst.comp hz))).prodMk (continuous_snd.comp (continuous_fst.comp
        (continuous_fst.comp hx)))).prodMk (((continuous_const.sub continuous_snd).smul
          (continuous_snd.comp hz)).add (continuous_snd.smul (continuous_snd.comp hx)))).prodMk
      ((((continuous_const.sub continuous_snd).smul (continuous_fst.comp (continuous_snd.comp
        (continuous_fst.comp hz)))).add (continuous_snd.smul (continuous_fst.comp
          (continuous_snd.comp (continuous_fst.comp hx))))).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp hx)))))
  · refine fun q q' h => injective_toSource ?_
    have h' := injective_ofTarget h
    simp only [squash, Prod.mk.injEq] at h'
    exact Prod.ext (Prod.ext (Prod.ext (injective_squeeze hε h'.1.1.1) h'.1.1.2)
      (Prod.ext (hinj ht h'.2.1) h'.2.2)) (hinj ht h'.1.2)
  · simp only [releaseMap]
    rw [← ofTarget_act, toSource_smul, squash_act]
    simp [actTarget, actSource, map_add, map_smul]
  · exact (norm_squeeze_lt hε _).trans_le hr

end chart

variable [CompactSpace G]

-- The products of normed spaces have long instance paths.
set_option maxHeartbeats 1000000 in
/-- **The three isotopies**: for all small radii `ε` the embedding of the Pontryagin product on
the product of the two exponential neighbourhoods of the unit is, in exponential coordinates,
joined to the exchange. -/
theorem exists_ringIsotopy {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ₁ : ∀ A : AdjointSpace G, π A.out = A) (hπ₂ : ∀ (g : G) A, π (g • A) = g • π A) {r : ℝ}
    (hr : 0 < r) (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ h₁ h₂ h₃ : ℝ → RingSource G d → RingTarget G d,
        IsSmallIsotopy r h₁ ∧ IsSmallIsotopy r h₂ ∧ IsSmallIsotopy r h₃ ∧
        (∀ q,
          (((Conjugation.mk (expGroup (liePoint (h₁ 1 q).1.1.2.1)), (h₁ 1 q).1.1.2.2),
            (h₁ 1 q).1.2), (h₁ 1 q).2) =
          tubeMap π (squeeze ε)
            (((Conjugation.mk (expGroup (squeeze ε (liePoint q.1.1.2.1))), q.1.1.2.2),
              (Conjugation.mk (expGroup (squeeze ε (liePoint q.1.2.2.1))), q.1.2.2.2)), q.2)) ∧
        (∀ q, h₁ 0 q = h₂ 1 q) ∧ (∀ q, h₂ 0 q = h₃ 0 q) ∧
        ∀ q, h₃ 1 q =
          (((q.1.1.1, (adjointPoint (squeeze ε (liePoint q.1.1.2.1)), q.1.1.2.2)), q.2),
            q.1.2.2) := by
  let pr : Matrix n n ℂ →ₗ[ℝ] lieSubmodule G :=
    { toFun := fun A => liePoint (π (MatrixConj.mk A))
      map_add' := fun A B => congrArg liePoint (π.map_add (MatrixConj.mk A) (MatrixConj.mk B))
      map_smul' := fun c A => congrArg liePoint (π.map_smul c (MatrixConj.mk A)) }
  have hpr : ∀ a : lieSubmodule G, pr (a : Matrix n n ℂ) = a := fun a => hπ₁ (adjointPoint a)
  have hprg : ∀ (g : G) A, pr (conjMatrix g A) = adjointLinear g (pr A) := fun g A =>
    congrArg liePoint (hπ₂ g (MatrixConj.mk A))
  obtain ⟨ℓ, L, hℓ, hℓ0, hL, hf⟩ := UnitChart.exists_chart
    (D := EuclideanSpace ℝ (Fin d)) isClosed_matrixSubmonoid
    exists_inv_matrixSubmonoid (lieSubmodule G) (fun _ => mem_lieSubmodule) pr hpr
  replace hf : HasStrictFDerivAt (chartMap ℓ pr)
      (L : SourceCoords G d →L[ℝ]
        TargetCoords G d) 0 := hf
  have happrox : ∃ ε > 0, ∃ c : ℝ≥0,
      (Subsingleton (SourceCoords G d) ∨
        c < ‖(L.symm : TargetCoords G d →L[ℝ]
          SourceCoords G d)‖₊⁻¹) ∧
        ApproximatesLinearOn (chartMap ℓ pr)
          (L : SourceCoords G d →L[ℝ]
            TargetCoords G d) (ball 0 ε) c := by
    rcases subsingleton_or_nontrivial
      (SourceCoords G d) with h | h
    · obtain ⟨s, hs, hfs⟩ := hf.approximates_deriv_on_nhds (c := 1) (Or.inr one_pos)
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
      exact ⟨ε, hε, 1, Or.inl h, hfs.mono_set hεs⟩
    · obtain ⟨ε, hε, c, hc, h⟩ := NearLinear.exists_approximatesLinearOn_ball hf
      exact ⟨ε, hε, c, Or.inr hc, h⟩
  obtain ⟨ε₁, hε₁, c, hc, happrox⟩ := happrox
  obtain ⟨p, hpc, hpdet, hp0, hp1⟩ := ProductIsotopy.exists_continuous_path
  have hprj : Continuous fun y : TargetCoords G d =>
      ‖y.1.1.1‖ :=
    continuous_norm.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have h0 : ∀ t, (chartSegment ℓ pr L t 0).1.1.1 = 0 := fun t => by
    simp [chartSegment, chartMap, hℓ0]
  have hsmall : ∀ᶠ x in 𝓝 (0 : SourceCoords G d),
      ∀ t ∈ Icc (0 : ℝ) 1, ‖(chartSegment ℓ pr L t x).1.1.1‖ < r ∧
        ‖(ProductIsotopy.tripleMap (lieSubmodule G).subtype pr (p t) x).1.1.1‖ < r := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => Eventually.and ?_ ?_
    · have hFc : ContinuousAt
          (fun q : SourceCoords G d × ℝ =>
            chartSegment ℓ pr L q.2 q.1) (0, t) :=
        (L.continuous.continuousAt.comp continuousAt_fst).add (continuousAt_snd.smul
          ((hf.continuousAt.comp_of_eq continuousAt_fst rfl).sub
            (L.continuous.continuousAt.comp continuousAt_fst)))
      exact (hprj.continuousAt.comp hFc).eventually_lt continuousAt_const
        (by simpa [h0] using hr)
    · exact (hprj.comp (ProductIsotopy.continuous_tripleMap continuous_subtype_val
        pr.continuous_of_finiteDimensional hpc)).continuousAt.eventually_lt continuousAt_const
          (by simpa [ProductIsotopy.tripleMap] using hr)
  have hpair : Tendsto (fun x : SourceCoords G d =>
      (x.1.1.1, x.1.2.1)) (𝓝 0) (𝓝 0) :=
    ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).tendsto' _ _ rfl
  have hℓn : ∀ᶠ x in 𝓝 (0 : SourceCoords G d),
      ‖(chartMap ℓ pr x).1.1.1‖ < r :=
    (hprj.continuousAt.comp hf.continuousAt).eventually_lt continuousAt_const
      (by simpa [chartMap, hℓ0] using hr)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.eventually_nhds_iff.1
    (hsmall.and ((hpair.eventually hℓ).and hℓn))
  refine ⟨min ε₁ (min ε₂ r), lt_min hε₁ (lt_min hε₂ hr), fun ε hε hεle => ?_⟩
  obtain ⟨hle₁, hle₂, hler⟩ : ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ r := by simpa using hεle
  have hgood : ∀ x : SourceCoords G d, ‖x‖ < ε →
      _ := fun x hx => hball (y := x) (by simpa [dist_eq_norm] using hx.trans_le hle₂)
  refine ⟨_, _, _, isSmallIsotopy_chart hε hle₁ hinj hc happrox hL hprg fun x hx =>
      ⟨fun t ht => ((hgood x hx).1 t ht).1, (hgood x hx).2⟩,
    isSmallIsotopy_triple hε hpc hpdet hprg hpr fun x hx t ht => ((hgood x hx).1 t ht).2,
    isSmallIsotopy_release hε hler, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have hq := (hgood _ (norm_horizontal_squash_lt hε (toSource q))).2.1
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) (Prod.ext ?_ ?_)
    · refine injective_toMatrix ?_
      change toMatrix G (expGroup (chartSegment ℓ pr L 1 (squash ε (toSource q))).1.1.1) =
        toMatrix G (expGroup (squeeze ε (liePoint q.1.1.2.1)) *
          expGroup (squeeze ε (liePoint q.1.2.2.1)))
      rw [toMatrix_mul, toMatrix_expGroup, toMatrix_expGroup, toMatrix_expGroup]
      simpa [chartSegment, chartMap, horizontal, squash, toSource] using hq
    all_goals
      simp [chartSegment, chartMap, squash, toSource, ofTarget, tubeMap, adjointPoint, liePoint,
        pr, Conjugation.mk, Conjugation.out, toMatrix_expGroup, MatrixConj.mk, MatrixConj.out]
      rfl
  · simp only [chartSegment, zero_smul, add_zero, hL, hp1]
  · simp [releaseMap, hp0, ProductIsotopy.tripleMap_one, squash]
  · refine Prod.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) ?_) (Prod.ext ?_ rfl) <;>
    · simp [releaseMap, ofTarget, toSource, adjointPoint, liePoint, MatrixConj.mk, MatrixConj.out]
      exact one_smul ℝ _

end KTheory.ConjugationTwisting
