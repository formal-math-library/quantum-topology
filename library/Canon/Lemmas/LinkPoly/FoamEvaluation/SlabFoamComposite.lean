/-
The colour matrix of a stack of two slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMatrix

/-!
# Composites of slab foams

A foam, two slab foams and a foam stacked as (lower, composite, upper) and as (lower with first,
second with upper) differ by a change of the height.  So transfer weights multiply and, when the
colourings of the web in between can be filled, the colour matrix of a composite is the product of
the colour matrices.

* `GlFoam.SlabFoam.stackPair`: the change of bracketing.
* `GlFoam.SlabFoam.transferWeight_stack`, `GlFoam.SlabFoam.colourMatrix_stack`: the composites.
* `GlFoam.SlabFoam.colourMatrix_eq_zero`, `GlFoam.SlabFoam.colourMatrix_toSlab`: the entries away
  from the colourings and the case of a foam between webs.
-/

namespace GlFoam

open Triangulation

/-- The change of the height that widens the second quarter of the slab to its middle half. -/
noncomputable def pairHeight (z : ℝ) : ℝ :=
  if z ≤ 1 / 4 then z else if z ≤ 1 / 2 then 2 * z - 1 / 4 else z / 2 + 1 / 2

/-- The change of the height is strictly increasing. -/
theorem pairHeight_strictMono : StrictMono pairHeight := by
  intro x y h
  unfold pairHeight
  split_ifs <;> linarith

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ : PlaneWeb} {N : ℕ}

section Pair

variable (F : SlabFoam Γ₀ Γ₁) (W : SlabFoam Γ₁ Γ₂) (W' : SlabFoam Γ₂ Γ₃) (G : SlabFoam Γ₃ Γ₄)

/-- The triangles of four stacked foams in the two bracketings. -/
def pairTriangle :
    Fin (F.numTriangles + (W.numTriangles + W'.numTriangles) + G.numTriangles) ≃
      Fin (F.numTriangles + W.numTriangles + (W'.numTriangles + G.numTriangles)) :=
  finCongr (by omega)

/-- A triangle of the first of four foams. -/
theorem pairTriangle_first (t : Fin F.numTriangles) :
    F.pairTriangle W W' G
        (Fin.castAdd G.numTriangles (Fin.castAdd (W.numTriangles + W'.numTriangles) t)) =
      Fin.castAdd (W'.numTriangles + G.numTriangles) (Fin.castAdd W.numTriangles t) :=
  Fin.ext rfl

/-- A triangle of the second of four foams. -/
theorem pairTriangle_second (t : Fin W.numTriangles) :
    F.pairTriangle W W' G
        (Fin.castAdd G.numTriangles (Fin.natAdd F.numTriangles (Fin.castAdd W'.numTriangles t))) =
      Fin.castAdd (W'.numTriangles + G.numTriangles) (Fin.natAdd F.numTriangles t) :=
  Fin.ext rfl

/-- A triangle of the third of four foams. -/
theorem pairTriangle_third (t : Fin W'.numTriangles) :
    F.pairTriangle W W' G
        (Fin.castAdd G.numTriangles (Fin.natAdd F.numTriangles (Fin.natAdd W.numTriangles t))) =
      Fin.natAdd (F.numTriangles + W.numTriangles) (Fin.castAdd G.numTriangles t) :=
  Fin.ext (Nat.add_assoc F.numTriangles W.numTriangles t).symm

/-- A triangle of the last of four foams. -/
theorem pairTriangle_last (t : Fin G.numTriangles) :
    F.pairTriangle W W' G
        (Fin.natAdd (F.numTriangles + (W.numTriangles + W'.numTriangles)) t) =
      Fin.natAdd (F.numTriangles + W.numTriangles) (Fin.natAdd W'.numTriangles t) :=
  Fin.ext (by simp only [pairTriangle, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)

/-- Four stacked foams in the two bracketings are the same triangles, at other heights. -/
noncomputable def stackPair :
    ((F.stack (W.stack W')).stack G).toFoam.Relabelling
      ((F.stack W).stack (W'.stack G)).toFoam where
  tri := F.pairTriangle W W' G
  point v := (v.1, pairHeight v.2)
  shift _ := 0
  injOn := fun v _ w _ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (pairHeight_strictMono.injective h.2)
  vertex_eq t k := by
    show (F.stack W).stackVertex (W'.stack G) _ (k + 0) =
      (((F.stack (W.stack W')).stackVertex G t k).1,
        pairHeight ((F.stack (W.stack W')).stackVertex G t k).2)
    induction t using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left t =>
        erw [pairTriangle_first]
        obtain ⟨h₀, h₁⟩ := F.height_mem t k
        simp only [stackVertex, stack, Fin.append_left, add_zero, lowerHalf]
        refine Prod.ext rfl ?_
        show _ = pairHeight _
        unfold pairHeight
        split_ifs <;> linarith
      | right t =>
        induction t using Fin.addCases with
        | left t =>
          erw [pairTriangle_second]
          obtain ⟨h₀, h₁⟩ := W.height_mem t k
          simp only [stackVertex, stack, Fin.append_left, Fin.append_right, add_zero,
            lowerHalf, upperHalf]
          refine Prod.ext rfl ?_
          show _ = pairHeight _
          unfold pairHeight
          split_ifs <;> linarith
        | right t =>
          erw [pairTriangle_third]
          obtain ⟨h₀, h₁⟩ := W'.height_mem t k
          simp only [stackVertex, stack, Fin.append_left, Fin.append_right, add_zero,
            lowerHalf, upperHalf]
          refine Prod.ext rfl ?_
          show _ = pairHeight _
          unfold pairHeight
          split_ifs <;> linarith
    | right t =>
      erw [pairTriangle_last]
      obtain ⟨h₀, h₁⟩ := G.height_mem t k
      simp only [stackVertex, stack, Fin.append_right, add_zero, upperHalf]
      refine Prod.ext rfl ?_
      show _ = pairHeight _
      unfold pairHeight
      split_ifs <;> linarith
  next_eq := by
    rintro ⟨t, k⟩
    show (F.stack W).stackNext (W'.stack G) (F.pairTriangle W W' G t, k + 0) =
      (F.pairTriangle W W' G ((F.stack (W.stack W')).stackNext G (t, k)).1,
        ((F.stack (W.stack W')).stackNext G (t, k)).2 + 0)
    rw [add_zero, add_zero]
    induction t using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left t =>
        have hn : (F.stack (W.stack W')).prev (F.lowerSide (W.stack W') (t, k)) =
            F.lowerSide (W.stack W') (F.prev (t, k)) := F.stackNext_lowerSide (W.stack W') (t, k)
        erw [(F.stack (W.stack W')).stackNext_lowerSide G (F.lowerSide (W.stack W') (t, k)), hn,
          pairTriangle_first, pairTriangle_first]
        exact ((F.stack W).stackNext_lowerSide (W'.stack G) (F.lowerSide W (t, k))).trans
          (congrArg _ (F.stackNext_lowerSide W (t, k)))
      | right t =>
        induction t using Fin.addCases with
        | left t =>
          have hn : (F.stack (W.stack W')).prev (F.upperSide (W.stack W') (W.lowerSide W' (t, k))) =
              F.upperSide (W.stack W') (W.lowerSide W' (W.prev (t, k))) :=
            (F.stackNext_upperSide (W.stack W') (W.lowerSide W' (t, k))).trans
              (congrArg _ (W.stackNext_lowerSide W' (t, k)))
          erw [(F.stack (W.stack W')).stackNext_lowerSide G
              (F.upperSide (W.stack W') (W.lowerSide W' (t, k))), hn,
            pairTriangle_second, pairTriangle_second]
          exact ((F.stack W).stackNext_lowerSide (W'.stack G) (F.upperSide W (t, k))).trans
            (congrArg _ (F.stackNext_upperSide W (t, k)))
        | right t =>
          have hn : (F.stack (W.stack W')).prev (F.upperSide (W.stack W') (W.upperSide W' (t, k))) =
              F.upperSide (W.stack W') (W.upperSide W' (W'.prev (t, k))) :=
            (F.stackNext_upperSide (W.stack W') (W.upperSide W' (t, k))).trans
              (congrArg _ (W.stackNext_upperSide W' (t, k)))
          erw [(F.stack (W.stack W')).stackNext_lowerSide G
              (F.upperSide (W.stack W') (W.upperSide W' (t, k))), hn,
            pairTriangle_third, pairTriangle_third]
          exact ((F.stack W).stackNext_upperSide (W'.stack G) (W'.lowerSide G (t, k))).trans
            (congrArg _ (W'.stackNext_lowerSide G (t, k)))
    | right t =>
      erw [(F.stack (W.stack W')).stackNext_upperSide G (t, k), pairTriangle_last,
        pairTriangle_last]
      exact ((F.stack W).stackNext_upperSide (W'.stack G) (W'.upperSide G (t, k))).trans
        (congrArg _ (W'.stackNext_upperSide G (t, k)))
  thickness_eq t := by
    show (F.stack W).stackLabel (W'.stack G) (F.pairTriangle W W' G t) =
      (F.stack (W.stack W')).stackLabel G t
    induction t using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left t =>
        erw [pairTriangle_first]
        exact (((F.stack W).stackLabel_lowerSide (W'.stack G) (F.lowerSide W (t, 0))).trans
            (F.stackLabel_lowerSide W (t, 0))).trans
          (((F.stack (W.stack W')).stackLabel_lowerSide G (F.lowerSide (W.stack W') (t, 0))).trans
            (F.stackLabel_lowerSide (W.stack W') (t, 0))).symm
      | right t =>
        induction t using Fin.addCases with
        | left t =>
          erw [pairTriangle_second]
          exact (((F.stack W).stackLabel_lowerSide (W'.stack G) (F.upperSide W (t, 0))).trans
              (F.stackLabel_upperSide W (t, 0))).trans
            (((F.stack (W.stack W')).stackLabel_lowerSide G
              (F.upperSide (W.stack W') (W.lowerSide W' (t, 0)))).trans
              ((F.stackLabel_upperSide (W.stack W') (W.lowerSide W' (t, 0))).trans
                (W.stackLabel_lowerSide W' (t, 0)))).symm
        | right t =>
          erw [pairTriangle_third]
          exact (((F.stack W).stackLabel_upperSide (W'.stack G) (W'.lowerSide G (t, 0))).trans
              (W'.stackLabel_lowerSide G (t, 0))).trans
            (((F.stack (W.stack W')).stackLabel_lowerSide G
              (F.upperSide (W.stack W') (W.upperSide W' (t, 0)))).trans
              ((F.stackLabel_upperSide (W.stack W') (W.upperSide W' (t, 0))).trans
                (W.stackLabel_upperSide W' (t, 0)))).symm
    | right t =>
      erw [pairTriangle_last]
      exact (((F.stack W).stackLabel_upperSide (W'.stack G) (W'.upperSide G (t, 0))).trans
          (W'.stackLabel_upperSide G (t, 0))).trans
        ((F.stack (W.stack W')).stackLabel_upperSide G (t, 0)).symm

/-- A colouring of four stacked foams in the two bracketings: one weight and the same four
parts. -/
theorem restrict_stackPair
    (c : Colouring N ((F.stack (W.stack W')).stack G).toFoam) :
    let d := (F.stackPair W W' G).colouringEquiv N c
    let p := F.upperColouring (W.stack W') ((F.stack (W.stack W')).lowerColouring G c)
    F.lowerColouring W ((F.stack W).lowerColouring (W'.stack G) d) =
        F.lowerColouring (W.stack W') ((F.stack (W.stack W')).lowerColouring G c) ∧
      F.upperColouring W ((F.stack W).lowerColouring (W'.stack G) d) =
        W.lowerColouring W' p ∧
      W'.lowerColouring G ((F.stack W).upperColouring (W'.stack G) d) =
        W.upperColouring W' p ∧
      W'.upperColouring G ((F.stack W).upperColouring (W'.stack G) d) =
        (F.stack (W.stack W')).upperColouring G c ∧
      d.colourWeight = c.colourWeight := by
  intro d p
  have hc := (F.stackPair W W' G).pigments_colouringEquiv c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd G.numTriangles (Fin.castAdd (W.numTriangles + W'.numTriangles) t))
      erw [pairTriangle_first] at this
      exact this
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd G.numTriangles
        (Fin.natAdd F.numTriangles (Fin.castAdd W'.numTriangles t)))
      erw [pairTriangle_second] at this
      exact this
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd G.numTriangles
        (Fin.natAdd F.numTriangles (Fin.natAdd W.numTriangles t)))
      erw [pairTriangle_third] at this
      exact this
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.natAdd (F.numTriangles + (W.numTriangles + W'.numTriangles)) t)
      erw [pairTriangle_last] at this
      exact this
  · show (-1) ^ d.sign / d.denominator = _
    rw [Foam.Relabelling.sign_colouringEquiv, Foam.Relabelling.denominator_colouringEquiv]
    rfl

end Pair

variable {Γ Γ' Γ'' : PlaneWeb}

/-- **Transfer weights multiply.**  The weight of a coloured composite is the product of the
weights of its parts, when the colouring of the web in between can be filled. -/
theorem transferWeight_stack (W : SlabFoam Γ Γ') (W' : SlabFoam Γ' Γ'')
    (c : Colouring N (W.stack W').toFoam)
    (hm : FoamBetween.IsFillable (W.topPigments (W.lowerColouring W' c))) :
    transferWeight (W.stack W') c =
      transferWeight W (W.lowerColouring W' c) * transferWeight W' (W.upperColouring W' c) := by
  classical
  set y := W.lowerColouring W' c with hy
  set y' := W.upperColouring W' c with hy'
  by_cases hb : FoamBetween.IsFillable (W.bottomPigments y); swap
  · rw [transferWeight, dif_neg fun hh => hb (by simpa [bottomPigments_stack] using hh.1),
      transferWeight, dif_neg fun hh => hb hh.1, zero_mul]
  by_cases ht : FoamBetween.IsFillable (W'.topPigments y'); swap
  · rw [transferWeight, dif_neg fun hh => ht (by simpa [topPigments_stack] using hh.2),
      transferWeight.eq_def W' y', dif_neg fun hh => ht hh.2, mul_zero]
  obtain ⟨F, G₀, c₀, e₁⟩ := id hb
  obtain ⟨F₁, G, c₁, e₂⟩ := id ht
  set x := F.lowerColouring G₀ c₀
  set z := F₁.upperColouring G c₁
  have e₂' : W'.topPigments y' = G.toSlab.bottomPigments z :=
    e₂.symm.trans (F₁.topPigments_lowerColouring G c₁)
  have e₁' : F.toSlab.topPigments x = (W.stack W').bottomPigments c := by
    rw [bottomPigments_stack]
    exact e₁
  obtain ⟨ka, kb⟩ := restrict_glueColouring F.toSlab (W.stack W') x c e₁'
  have e₃ : (F.toSlab.stack (W.stack W')).topPigments
      (F.toSlab.glueColouring (W.stack W') x c e₁') = G.toSlab.bottomPigments z := by
    rw [topPigments_stack, kb, topPigments_stack]
    exact e₂'
  obtain ⟨la, lb⟩ := restrict_glueColouring (F.toSlab.stack (W.stack W')) G.toSlab _ z e₃
  set C := (F.toSlab.stack (W.stack W')).glueColouring G.toSlab _ z e₃
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := F.toSlab.restrict_stackPair W W' G.toSlab C
  rw [la, ka] at r₁
  rw [la, kb] at r₂ r₃
  rw [lb] at r₄
  obtain ⟨ma, mb⟩ := restrict_glueColouring F.toSlab W x y e₁
  obtain ⟨na, nb⟩ := restrict_glueColouring W' G.toSlab y' z e₂'
  have e : (F.toSlab.stack W).topPigments (F.toSlab.glueColouring W x y e₁) =
      (W'.stack G.toSlab).bottomPigments (W'.glueColouring G.toSlab y' z e₂') := by
    rw [topPigments_stack, bottomPigments_stack, mb, na]
    exact W.topPigments_lowerColouring W' c
  obtain ⟨pa, pb⟩ := restrict_glueColouring (F.toSlab.stack W) (W'.stack G.toSlab) _ _ e
  have hC : (F.toSlab.stackPair W W' G.toSlab).colouringEquiv N C =
      (F.toSlab.stack W).glueColouring (W'.stack G.toSlab) _ _ e :=
    ((F.toSlab.stack W).stackColouringEquiv (W'.stack G.toSlab)).injective (Subtype.ext (Prod.ext
      (((F.toSlab.stackColouringEquiv W).injective (Subtype.ext (Prod.ext
        (r₁.trans ma.symm) (r₂.trans mb.symm)))).trans pa.symm)
      (((W'.stackColouringEquiv G.toSlab).injective (Subtype.ext (Prod.ext
        (r₃.trans na.symm) (r₄.trans nb.symm)))).trans pb.symm)))
  rw [hC, colourWeight_stack_pair F W W' G x y y' z e₁ e₂' e hb hm ht,
    colourWeight_stack_stack F (W.stack W') G C
      (by rw [la, kb, bottomPigments_stack]; exact hb)
      (by rw [la, kb, topPigments_stack]; exact ht), la, lb, ka, kb] at r₅
  refine (mul_left_cancel₀ ((FoamBetween.lowerWeight_ne_zero_iff F x).2
    ((show F.topPigments x = W.bottomPigments y from e₁).symm ▸ hb))
    (mul_right_cancel₀ ((FoamBetween.upperWeight_ne_zero_iff G z).2 ?_) r₅)).symm
  exact (show W'.topPigments y' = G.bottomPigments z from e₂') ▸ ht

open Classical in
/-- **The matrix of a composite.**  When the colourings of the web in between can be filled, the
colour matrix of a composite is the product of the colour matrices. -/
theorem colourMatrix_stack (W : SlabFoam Γ Γ') (W' : SlabFoam Γ' Γ'')
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ) :
    colourMatrix N (W.stack W') = colourMatrix N W * colourMatrix N W' := by
  set ι := algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
  ext γ γ''
  let a := fun y : Colouring N W.toFoam =>
    if W.bottomPigments y = γ then ι (W.numerator y) * transferWeight W y else 0
  let b := fun y' : Colouring N W'.toFoam =>
    if W'.topPigments y' = γ'' then ι (W'.numerator y') * transferWeight W' y' else 0
  rw [Matrix.mul_apply]
  show ∑ c ∈ Finset.univ.filter (fun c : Colouring N (W.stack W').toFoam =>
    (W.stack W').bottomPigments c = γ ∧ (W.stack W').topPigments c = γ''), _ = _
  rw [Finset.sum_filter]
  refine Eq.trans ?_ ((sum_stack_colouring W W' fun y y' => a y * b y').trans ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [bottomPigments_stack, topPigments_stack, numerator_stack, map_mul,
      transferWeight_stack W W' c (hΓ' _ (W.isColouring_topPigments _))]
    simp only [a, b]
    split_ifs <;> simp_all
    ring
  · refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [← Finset.sum_mul_sum]
    unfold colourMatrix
    simp only [a, b, ← Finset.sum_filter, Finset.filter_filter, and_comm]
    rfl

/-- A colour matrix lives on the colourings of the two webs. -/
theorem colourMatrix_eq_zero (W : SlabFoam Γ Γ')
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hγ : ¬ (Γ.IsColouring γ ∧ Γ'.IsColouring γ')) : colourMatrix N W γ γ' = 0 := by
  classical
  refine Finset.sum_eq_zero fun c hc => absurd ?_ hγ
  obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hc).2
  exact ⟨W.isColouring_bottomPigments c, W.isColouring_topPigments c⟩

/-- The colour matrix of a foam between webs is its colour matrix as a slab foam, when the
colourings of the two webs can be filled. -/
theorem colourMatrix_toSlab (W : FoamBetween Γ Γ')
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ) :
    colourMatrix N W.toSlab = FoamBetween.colourMatrix N W := by
  classical
  ext γ γ'
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [transferWeight_toSlab W y (hΓ _ (W.isColouring_bottomPigments y))
    (hΓ' _ (W.isColouring_topPigments y))]

end SlabFoam

end GlFoam
