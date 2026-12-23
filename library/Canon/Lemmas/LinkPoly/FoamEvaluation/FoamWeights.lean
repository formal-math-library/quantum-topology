/-
The weights of coloured foams between webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackGluing

/-!
# The colour matrix of a foam between two webs

A coloured foam from `Γ` to `Γ'` multiplies the factors of the colourings below it by a number
that depends on it alone, and the factors of those above it by the same number.  Summed with the
numerators this gives the colour matrix of the foam, by which colour vectors and covectors are
carried.

* `GlFoam.FoamBetween.topPigments_stack`, `GlFoam.FoamBetween.bottomPigments_stack`: the
  colourings that a stack induces on its bounding webs.
* `GlFoam.FoamBetween.transferWeight`: the number of a coloured foam.
* `GlFoam.FoamBetween.colourMatrix`: the colour matrix, with
  `GlFoam.FoamBetween.colourVector_stack` and `GlFoam.FoamBetween.colourCovector_stack`.
-/

namespace GlFoam

open Triangulation

namespace FoamBetween

variable {N : ℕ}

section Ends

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- The side of a stack over a segment of its top web comes from the upper foam. -/
theorem topSide_stack (e : Fin Γ₂.numEdges) :
    (F.stack G).topSide e = F.upperSide G (G.topSide e) := by
  obtain ⟨t₀, t₁, -⟩ := G.topSide_spec e
  have ht : tail (F.stackVertex G) (F.upperSide G (G.topSide e)) = (Γ₂.tail e, 1) := by
    rw [tail_upperSide, t₀]; simp [upperHalf]
  have hh : head (F.stackVertex G) (F.upperSide G (G.topSide e)) = (Γ₂.head e, 1) := by
    rw [head_upperSide, t₁]; simp [upperHalf]
  obtain ⟨e', he'⟩ := (F.stack G).exists_topSide.choose_spec.2.1 (F.upperSide G (G.topSide e))
    (congrArg Prod.snd ht) (congrArg Prod.snd hh)
  obtain rfl : e' = e := Γ₂.eq_of_ends (by
    have h₀ : tail (F.stackVertex G) ((F.stack G).topSide e') = (Γ₂.tail e', 1) :=
      ((F.stack G).topSide_spec e').1
    have h₁ : head (F.stackVertex G) ((F.stack G).topSide e') = (Γ₂.head e', 1) :=
      ((F.stack G).topSide_spec e').2.1
    rw [show (F.stack G).topSide e' = F.upperSide G (G.topSide e) from he'.symm, ht] at h₀
    rw [show (F.stack G).topSide e' = F.upperSide G (G.topSide e) from he'.symm, hh] at h₁
    simp only [Prod.mk.injEq, and_true] at h₀ h₁
    rw [h₀, h₁])
  exact he'.symm

/-- The side of a stack over a segment of its bottom web comes from the lower foam. -/
theorem bottomSide_stack (e : Fin Γ₀.numEdges) :
    (F.stack G).bottomSide e = F.lowerSide G (F.bottomSide e) := by
  obtain ⟨t₀, t₁, -⟩ := F.bottomSide_spec e
  have ht : tail (F.stackVertex G) (F.lowerSide G (F.bottomSide e)) = (Γ₀.head e, 0) := by
    rw [tail_lowerSide, t₀]; simp [lowerHalf]
  have hh : head (F.stackVertex G) (F.lowerSide G (F.bottomSide e)) = (Γ₀.tail e, 0) := by
    rw [head_lowerSide, t₁]; simp [lowerHalf]
  obtain ⟨e', he'⟩ := (exists_bottomSide (F.stack G)).choose_spec.2.1
    (F.lowerSide G (F.bottomSide e)) (congrArg Prod.snd ht) (congrArg Prod.snd hh)
  obtain rfl : e' = e := Γ₀.eq_of_ends (by
    have h₀ : tail (F.stackVertex G) ((F.stack G).bottomSide e') = (Γ₀.head e', 0) :=
      ((F.stack G).bottomSide_spec e').1
    have h₁ : head (F.stackVertex G) ((F.stack G).bottomSide e') = (Γ₀.tail e', 0) :=
      ((F.stack G).bottomSide_spec e').2.1
    rw [show (F.stack G).bottomSide e' = F.lowerSide G (F.bottomSide e) from he'.symm, ht] at h₀
    rw [show (F.stack G).bottomSide e' = F.lowerSide G (F.bottomSide e) from he'.symm, hh] at h₁
    simp only [Prod.mk.injEq, and_true] at h₀ h₁
    rw [h₀, h₁])
  exact he'.symm

/-- A stack puts on its top web what its upper foam puts there. -/
theorem topPigments_stack (c : Colouring N (F.stack G).toFoam) :
    (F.stack G).topPigments c = G.topPigments (F.upperColouring G c) := by
  funext e
  show c.pigments ((F.stack G).topSide e).1 = _
  rw [topSide_stack]
  rfl

/-- A stack puts on its bottom web what its lower foam puts there. -/
theorem bottomPigments_stack (c : Colouring N (F.stack G).toFoam) :
    (F.stack G).bottomPigments c = F.bottomPigments (F.lowerColouring G c) := by
  funext e
  show c.pigments ((F.stack G).bottomSide e).1 = _
  rw [bottomSide_stack]
  rfl

variable {Γ₃ : PlaneWeb} (W : FoamBetween Γ₁ Γ₂) (H : FoamBetween Γ₂ Γ₃)

/-- A colouring of three stacked foams in the two orders: one weight and the same three parts. -/
theorem restrict_stackAssoc (c : Colouring N ((F.stack W).stack H).toFoam) :
    let d := (F.stackAssoc W H).colouringEquiv N c
    F.lowerColouring (W.stack H) d = F.lowerColouring W ((F.stack W).lowerColouring H c) ∧
      W.lowerColouring H (F.upperColouring (W.stack H) d) =
        F.upperColouring W ((F.stack W).lowerColouring H c) ∧
      W.upperColouring H (F.upperColouring (W.stack H) d) = (F.stack W).upperColouring H c ∧
      d.colourWeight = c.colourWeight := by
  intro d
  have hc := (F.stackAssoc W H).pigments_colouringEquiv c
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd H.numTriangles (Fin.castAdd W.numTriangles t))
      erw [assocTriangle_lowest] at this
      exact this
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd H.numTriangles (Fin.natAdd F.numTriangles t))
      erw [assocTriangle_middle] at this
      exact this
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.natAdd (F.numTriangles + W.numTriangles) t)
      erw [assocTriangle_highest] at this
      exact this
  · show (-1) ^ d.sign / d.denominator = _
    rw [Foam.Relabelling.sign_colouringEquiv, Foam.Relabelling.denominator_colouringEquiv]
    rfl

end Ends

variable {Γ Γ' : PlaneWeb}

open Classical in
/-- The number by which a coloured foam between two webs multiplies the factors of the weights:
read with a fixed filling of the web above it, and `0` where there is none. -/
noncomputable def transferWeight (W : FoamBetween Γ Γ')
    (cW : Colouring N W.toFoam) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  if hγ : IsFillable (W.topPigments cW) then
    upperWeight (W.stack (filling _ hγ).2.1)
        (W.glueColouring _ cW ((filling _ hγ).1.upperColouring _ (filling _ hγ).2.2.1)
          ((filling _ hγ).2.2.2.symm.trans (topPigments_lowerColouring _ _ _))) /
      upperWeight (filling _ hγ).2.1
        ((filling _ hγ).1.upperColouring _ (filling _ hγ).2.2.1)
  else 0

/-- The two ways of factoring the weight of three stacked coloured foams. -/
theorem lowerWeight_mul_upperWeight_stack (F : FoamBetween PlaneWeb.empty Γ)
    (W : FoamBetween Γ Γ') (G : FoamBetween Γ' PlaneWeb.empty) (x : Colouring N F.toFoam)
    (y : Colouring N W.toFoam) (z : Colouring N G.toFoam)
    (e₁ : F.topPigments x = W.bottomPigments y) (e₂ : W.topPigments y = G.bottomPigments z) :
    lowerWeight (F.stack W) (F.glueColouring W x y e₁) * upperWeight G z =
      lowerWeight F x * upperWeight (W.stack G) (W.glueColouring G y z e₂) := by
  obtain ⟨hx, hy⟩ := restrict_glueColouring F W x y e₁
  have e₂' : (F.stack W).topPigments (F.glueColouring W x y e₁) = G.bottomPigments z := by
    rw [topPigments_stack, hy, e₂]
  obtain ⟨hxy, hz⟩ := restrict_glueColouring (F.stack W) G _ z e₂'
  obtain ⟨d₁, d₂, d₃, d₄⟩ := F.restrict_stackAssoc W G
    ((F.stack W).glueColouring G (F.glueColouring W x y e₁) z e₂')
  rw [hxy, hx] at d₁
  rw [hxy, hy] at d₂
  rw [hz] at d₃
  have hup : F.upperColouring (W.stack G) ((F.stackAssoc W G).colouringEquiv N
      ((F.stack W).glueColouring G (F.glueColouring W x y e₁) z e₂')) =
        W.glueColouring G y z e₂ :=
    (W.stackColouringEquiv G).injective (Subtype.ext (by
      obtain ⟨hy', hz'⟩ := restrict_glueColouring W G y z e₂
      exact Prod.ext (d₂.trans hy'.symm) (d₃.trans hz'.symm)))
  calc lowerWeight (F.stack W) (F.glueColouring W x y e₁) * upperWeight G z
      = ((F.stack W).glueColouring G (F.glueColouring W x y e₁) z e₂').colourWeight := by
        rw [colourWeight_stack, hxy, hz]
    _ = _ := d₄.symm
    _ = lowerWeight F x * upperWeight (W.stack G) (W.glueColouring G y z e₂) := by
        rw [colourWeight_stack, d₁, hup]

/-- A coloured foam carries the factors below it by its transfer weight. -/
theorem lowerWeight_stack (F : FoamBetween PlaneWeb.empty Γ) (W : FoamBetween Γ Γ')
    (c : Colouring N (F.stack W).toFoam) :
    lowerWeight (F.stack W) c =
      lowerWeight F (F.lowerColouring W c) * transferWeight W (F.upperColouring W c) := by
  have hglue : c = F.glueColouring W (F.lowerColouring W c) (F.upperColouring W c)
      (F.topPigments_lowerColouring W c) :=
    ((F.stackColouringEquiv W).symm_apply_apply c).symm
  unfold transferWeight
  split_ifs with hγ
  · obtain ⟨G, z, hz, hfill⟩ : ∃ (G : FoamBetween Γ' PlaneWeb.empty) (z : Colouring N G.toFoam),
        ∃ hz : W.topPigments (F.upperColouring W c) = G.bottomPigments z,
        upperWeight (W.stack (filling _ hγ).2.1) (W.glueColouring _ (F.upperColouring W c)
          ((filling _ hγ).1.upperColouring _ (filling _ hγ).2.2.1)
          ((filling _ hγ).2.2.2.symm.trans (topPigments_lowerColouring _ _ _))) /
          upperWeight (filling _ hγ).2.1
            ((filling _ hγ).1.upperColouring _ (filling _ hγ).2.2.1) =
        upperWeight (W.stack G) (W.glueColouring G _ z hz) / upperWeight G z :=
      ⟨_, _, _, rfl⟩
    have hne : upperWeight G z ≠ 0 := (upperWeight_ne_zero_iff G z).2 (hz ▸ hγ)
    rw [hfill, mul_div_assoc', eq_div_iff hne]
    conv_lhs => rw [hglue]
    exact lowerWeight_mul_upperWeight_stack F W G _ _ z _ hz
  · rw [mul_zero]
    by_contra hne
    have := (lowerWeight_ne_zero_iff _ c).1 hne
    rw [topPigments_stack] at this
    exact hγ this

/-- A coloured foam carries the factors above it by its transfer weight. -/
theorem upperWeight_stack (W : FoamBetween Γ Γ') (G : FoamBetween Γ' PlaneWeb.empty)
    (c : Colouring N (W.stack G).toFoam) :
    upperWeight (W.stack G) c =
      transferWeight W (W.lowerColouring G c) * upperWeight G (W.upperColouring G c) := by
  by_cases hγ : IsFillable (W.bottomPigments (W.lowerColouring G c))
  · obtain ⟨F, G₀, c₀, h₀⟩ := id hγ
    have hne : lowerWeight F (F.lowerColouring G₀ c₀) ≠ 0 :=
      (lowerWeight_ne_zero_iff _ _).2 (h₀.symm ▸ hγ)
    refine mul_left_cancel₀ hne ?_
    have e₁ : F.topPigments (F.lowerColouring G₀ c₀) =
        W.bottomPigments (W.lowerColouring G c) := h₀
    have key := lowerWeight_mul_upperWeight_stack F W G (F.lowerColouring G₀ c₀)
      (W.lowerColouring G c) (W.upperColouring G c) e₁ (W.topPigments_lowerColouring G c)
    rw [lowerWeight_stack] at key
    obtain ⟨hx, hy⟩ := restrict_glueColouring F W _ _ e₁
    rw [hx, hy] at key
    rw [show c = W.glueColouring G (W.lowerColouring G c) (W.upperColouring G c)
      (W.topPigments_lowerColouring G c) from ((W.stackColouringEquiv G).symm_apply_apply c).symm]
    obtain ⟨hx', hy'⟩ := restrict_glueColouring W G _ _ (W.topPigments_lowerColouring G c)
    rw [hx', hy', ← key]
    exact mul_assoc _ _ _
  · have h0 : upperWeight (W.stack G) c = 0 := by
      by_contra hne
      have := (upperWeight_ne_zero_iff _ c).1 hne
      rw [bottomPigments_stack] at this
      exact hγ this
    rw [h0]
    unfold transferWeight
    split_ifs with hγ'
    · have h1 : ∀ (z : Colouring N (filling _ hγ').2.1.toFoam)
          (hz : W.topPigments (W.lowerColouring G c) = (filling _ hγ').2.1.bottomPigments z),
          upperWeight (W.stack (filling _ hγ').2.1)
            (W.glueColouring _ (W.lowerColouring G c) z hz) = 0 := fun z hz => by
        by_contra hne
        have := (upperWeight_ne_zero_iff _ _).1 hne
        rw [bottomPigments_stack, (restrict_glueColouring W _ _ _ hz).1] at this
        exact hγ this
      rw [h1, zero_div, zero_mul]
    · rw [zero_mul]

/-- A transfer weight does not vanish between fillable colourings. -/
theorem transferWeight_ne_zero (W : FoamBetween Γ Γ') (cW : Colouring N W.toFoam)
    (hb : IsFillable (W.bottomPigments cW)) (ht : IsFillable (W.topPigments cW)) :
    transferWeight W cW ≠ 0 := by
  unfold transferWeight
  rw [dif_pos ht]
  refine div_ne_zero ((upperWeight_ne_zero_iff _ _).2 ?_)
    ((upperWeight_ne_zero_iff _ _).2 ?_)
  · rw [bottomPigments_stack, (restrict_glueColouring W _ _ _ _).1]
    exact hb
  · rw [← topPigments_lowerColouring, (filling _ ht).2.2.2]
    exact ht

open Classical in
/-- The colour matrix of a foam between two webs: for colourings of the two webs, the sum over the
colourings of the foam that induce them of numerator times transfer weight. -/
noncomputable def colourMatrix (N : ℕ) (W : FoamBetween Γ Γ') :
    Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ)) :=
  fun γ γ' => ∑ cW ∈ Finset.univ.filter (fun cW : Colouring N W.toFoam =>
      W.bottomPigments cW = γ ∧ W.topPigments cW = γ'),
    algebraMap (MvPolynomial (Fin N) ℤ) _ (W.numerator cW) * transferWeight W cW

/-- A sum over the colourings of a stack is a sum over the pairs that agree in the middle, sorted
by the colouring of the middle. -/
theorem sum_stack_colouring {Γ₀ Γ₁ Γ₂ : PlaneWeb} {M : Type*} [AddCommMonoid M]
    (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)
    (f : Colouring N F.toFoam → Colouring N G.toFoam → M) :
    ∑ c : Colouring N (F.stack G).toFoam, f (F.lowerColouring G c) (F.upperColouring G c) =
      ∑ γ, ∑ x ∈ Finset.univ.filter (fun x => F.topPigments x = γ),
        ∑ y ∈ Finset.univ.filter (fun y => G.bottomPigments y = γ), f x y := by
  classical
  have hsub := Finset.sum_subtype (p := fun p : Colouring N F.toFoam × Colouring N G.toFoam =>
    F.topPigments p.1 = G.bottomPigments p.2) (F := inferInstance)
    (Finset.univ.filter fun p => F.topPigments p.1 = G.bottomPigments p.2) (by simp)
    (fun p => f p.1 p.2)
  rw [← (F.stackColouringEquiv G).sum_comp] at hsub
  refine hsub.symm.trans ?_
  rw [← Finset.sum_fiberwise _ (fun p => F.topPigments p.1)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_product']
  refine Finset.sum_congr ?_ fun p _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  exact ⟨fun hp => ⟨hp.2, hp.1.symm.trans hp.2⟩, fun hp => ⟨hp.1.trans hp.2.symm, hp.1⟩⟩

open Classical in
/-- **Transfer.**  The colour vector of a stack is that of the lower foam times the colour
matrix of the upper one. -/
theorem colourVector_stack (F : FoamBetween PlaneWeb.empty Γ) (W : FoamBetween Γ Γ') :
    colourVector N (F.stack W) = Matrix.vecMul (colourVector N F) (colourMatrix N W) := by
  funext γ'
  simp only [Matrix.vecMul, dotProduct]
  unfold colourVector colourMatrix
  rw [Finset.sum_filter]
  refine Eq.trans ?_ ((F.sum_stack_colouring W fun x y => if W.topPigments y = γ' then
    (algebraMap (MvPolynomial (Fin N) ℤ) _ (F.numerator x) * lowerWeight F x) *
      (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (W.numerator y) * transferWeight W y) else 0).trans ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [topPigments_stack]
    split_ifs
    · rw [numerator_stack, map_mul, lowerWeight_stack]; exact mul_mul_mul_comm _ _ _ _
    · rfl
  · refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter]

open Classical in
/-- The colour covector of a stack is the colour matrix of the lower foam applied to that of the
upper one. -/
theorem colourCovector_stack (W : FoamBetween Γ Γ')
    (G : FoamBetween Γ' PlaneWeb.empty) :
    colourCovector N (W.stack G) = Matrix.mulVec (colourMatrix N W) (colourCovector N G) := by
  funext γ
  simp only [Matrix.mulVec, dotProduct]
  unfold colourCovector colourMatrix
  rw [Finset.sum_filter]
  refine Eq.trans ?_ ((W.sum_stack_colouring G fun x y => if W.bottomPigments x = γ then
    (algebraMap (MvPolynomial (Fin N) ℤ) _ (W.numerator x) * transferWeight W x) *
      (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (G.numerator y) * upperWeight G y) else 0).trans ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [bottomPigments_stack]
    split_ifs
    · rw [numerator_stack, map_mul, upperWeight_stack]; exact mul_mul_mul_comm _ _ _ _
    · rfl
  · refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [Finset.sum_mul_sum, show (Finset.univ.filter fun cW : Colouring N W.toFoam =>
      W.bottomPigments cW = γ ∧ W.topPigments cW = γ') =
        (Finset.univ.filter fun cW : Colouring N W.toFoam => W.topPigments cW = γ').filter
          (fun cW => W.bottomPigments cW = γ) by ext; simp [and_comm]]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · exact Finset.sum_const_zero

end FoamBetween

end GlFoam
