/-
The sideways crossings of `E_i` and `F_i` as data for crossing two blocks of strands.
-/
import Canon.Lemmas.FoamCategories.Invariance.SwapCrossing
import Canon.Lemmas.KacMoody.Spanning.ClosedCrossF
import Canon.Lemmas.KacMoody.Spanning.HalfPitchfork
import Canon.Lemmas.KacMoody.Spanning.Base

/-!
# Blocks of strands `E_i` and `F_i` crossing each other

For `Q_ii = 0` the sideways crossings, the caps and cups, and the dots and crossings of strands
`E_i` and `F_i` satisfy the relations of `FoamCat.IsSwapData`, for the order `E_i F_i`
(`FoamCat.isSwapData_blockSwapUp`) and for the order `F_i E_i` (`FoamCat.isSwapData_blockSwapDown`).

## Main results

* `FoamCat.isSwapData_blockSwapUp`, `FoamCat.isSwapData_blockSwapDown`.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The negatives of the operators of a span are operators of a span. -/
theorem isSpanOp_neg {a : X}
    {T : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d e : List (Letter I)} (hT : IsSpanOp (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a T d e) :
    IsSpanOp (α := α) (R := R) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) a
      (fun ur v => -T ur v) d e := by
  obtain ⟨ht, m, hm, hT⟩ := hT
  refine ⟨ht, fun μ => -m μ, fun μ => Submodule.neg_mem _ (hm μ), fun ur v => ?_⟩
  ext f : 1
  simp [hT]

variable (a : X) (i : I)

/-- Two sideways crossings `σ'` over a crossing of two strands `E_i`. -/
theorem cross_mul_sigma'_mul_sigma' [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0)
    (ur v : List (Letter I)) :
    (Zcross a ((-1, i) :: ur) i i v *
        (Zsigma' a ur i i ((1, i) :: v) * Zsigma' a ((1, i) :: ur) i i v) :
      Module.End k (UFam k α R a)) =
      Zsigma' a ur i i ((1, i) :: v) * Zsigma' a ((1, i) :: ur) i i v *
        Zcross a ur i i ((-1, i) :: v) := by
  have hs := (isCellOp_sigma' (α := α) (R := R) a i i).isSpanOp
  have hx := (isCellOp_cross (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i i).isSpanOp
  have hu := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  have hl := (isCellOp_lcounit (α := α) (R := R) a i).isSpanOp
  have e₁ := exch_mul a hs hu [(1, i)] (ur := ur) (r := v)
    (ur₁ := (1, i) :: (-1, i) :: (1, i) :: ur) (ur₂ := (1, i) :: (1, i) :: (-1, i) :: ur)
    (v₁ := (1, i) :: v) (v₂ := (1, i) :: (1, i) :: (-1, i) :: v)
    (by simp) (by simp) (by simp) (by simp)
  have e₂ := exch_mul a hs hx [] (ur := ur) (r := (-1, i) :: v)
    (ur₁ := (-1, i) :: (1, i) :: ur) (ur₂ := (1, i) :: (-1, i) :: ur)
    (v₁ := (1, i) :: (1, i) :: (-1, i) :: v) (v₂ := (1, i) :: (1, i) :: (-1, i) :: v)
    (by simp) (by simp) (by simp) (by simp)
  have e₃ := exch_mul a hx hu [] (ur := (-1, i) :: ur) (r := v)
    (ur₁ := (1, i) :: (1, i) :: (-1, i) :: ur) (ur₂ := (1, i) :: (1, i) :: (-1, i) :: ur)
    (v₁ := v) (v₂ := (1, i) :: (-1, i) :: v)
    (by simp) (by simp) (by simp) (by simp)
  have e₄ := exch_mul a hl hx [] (ur := ur) (r := (-1, i) :: v)
    (ur₁ := ur) (ur₂ := (1, i) :: (-1, i) :: ur)
    (v₁ := (1, i) :: (1, i) :: (-1, i) :: v) (v₂ := (1, i) :: (1, i) :: (-1, i) :: v)
    (by simp) (by simp) (by simp) (by simp)
  have hcap : ∀ w, (Zsigma' a ur i i ((1, i) :: w) * Zlcounit a ((1, i) :: ur) i w :
      Module.End k (UFam k α R a)) =
      Zcross a ((-1, i) :: ur) i i w * Zlcounit a ur i ((1, i) :: w) :=
    fun w => LinearMap.ext fun f => Zsigma'_Zlcounit (h := h) (Q := Q) (c := c) a ur i i w f
  have hbraid : ∀ w, (Zcross a ((-1, i) :: ur) i i ((1, i) :: w) *
      (Zcross a ((1, i) :: (-1, i) :: ur) i i w * Zcross a ((-1, i) :: ur) i i ((1, i) :: w)) :
      Module.End k (UFam k α R a)) =
      Zcross a ((1, i) :: (-1, i) :: ur) i i w * (Zcross a ((-1, i) :: ur) i i ((1, i) :: w) *
        Zcross a ((1, i) :: (-1, i) :: ur) i i w) := fun w => by
    ext f : 1
    have e := Zcross_braid (Q := Q) a ((-1, i) :: ur) i i w f
    simpa [hQ0, divDiff] using e
  have hσσ : (Zsigma' a ur i i ((1, i) :: v) * Zsigma' a ((1, i) :: ur) i i v :
      Module.End k (UFam k α R a)) =
      Zlunit a ((1, i) :: (1, i) :: (-1, i) :: ur) i v *
        (Zcross a ((1, i) :: (-1, i) :: ur) i i ((-1, i) :: v) *
          (Zcross a ((-1, i) :: ur) i i ((1, i) :: (-1, i) :: v) *
            Zlcounit a ur i ((1, i) :: (1, i) :: (-1, i) :: v))) := by
    change _ * (Zlunit a ((1, i) :: (-1, i) :: (1, i) :: ur) i v *
      Zcross a ((-1, i) :: (1, i) :: ur) i i ((-1, i) :: v) *
      Zlcounit a ((1, i) :: ur) i ((1, i) :: (-1, i) :: v)) = _
    rw [mul_assoc (Zlunit a _ i v), ← mul_assoc, e₁, mul_assoc,
      ← mul_assoc (Zsigma' a ur i i _) (Zcross a _ i i _), e₂, mul_assoc, hcap]
  rw [hσσ, ← mul_assoc, e₃]
  simp only [mul_assoc]
  rw [← mul_assoc (Zcross a ((-1, i) :: ur) i i _) (Zcross a ((1, i) :: (-1, i) :: ur) i i _),
    ← mul_assoc (Zcross a _ i i _ * _) (Zcross a _ i i _), mul_assoc (Zcross a _ i i _), hbraid,
    mul_assoc, mul_assoc, ← e₄]

/-- Two sideways crossings `σ` over a crossing of two strands `F_i`. -/
theorem crossF_mul_sigma_mul_sigma [HasCoreRel α Q R] (hQ0 : Q i i = 0)
    (ur v : List (Letter I)) :
    (ZcrossF a ((1, i) :: ur) i i v *
        (Zsigma a ur i i ((-1, i) :: v) * Zsigma a ((-1, i) :: ur) i i v) :
      Module.End k (UFam k α R a)) =
      Zsigma a ur i i ((-1, i) :: v) * Zsigma a ((-1, i) :: ur) i i v *
        ZcrossF a ur i i ((1, i) :: v) := by
  ext f : 1
  simp [ZcrossF_Zsigma_Zsigma' (Q := Q) a ur i i v, hQ0]

/-- Two sideways crossings `σ` under a crossing of two strands `E_i`. -/
theorem cross_mul_sigma_mul_sigma [HasCoreRel α Q R] (hQ0 : Q i i = 0)
    (ur v : List (Letter I)) :
    (Zcross a ur i i ((-1, i) :: v) *
        (Zsigma a ((1, i) :: ur) i i v * Zsigma a ur i i ((1, i) :: v)) :
      Module.End k (UFam k α R a)) =
      Zsigma a ((1, i) :: ur) i i v * Zsigma a ur i i ((1, i) :: v) *
        Zcross a ((-1, i) :: ur) i i v := by
  ext f : 1
  simp [Zcross_Zsigma_Zsigma' (Q := Q) a ur i i v, hQ0]

/-- Nested cups `η'` followed by a crossing of their legs `F_i` are the nested cups followed by
the crossing of their legs `E_i`. -/
theorem lunit_mul_lunit_mul_crossF [HasLeftRel α h Q c R]
    (ur v : List (Letter I)) :
    (Zlunit a ur i v * (Zlunit a ((1, i) :: ur) i ((-1, i) :: v) *
        ZcrossF a ((1, i) :: (1, i) :: ur) i i v) : Module.End k (UFam k α R a)) =
      Zlunit a ur i v * (Zlunit a ((1, i) :: ur) i ((-1, i) :: v) *
        Zcross a ur i i ((-1, i) :: (-1, i) :: v)) := by
  ext f : 1
  have hu := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  have hs := (isCellOp_sigma' (α := α) (R := R) a i i).isSpanOp
  have e₁ := fun g => hu.exch hu ((1, i) :: ur) [(-1, i)] v g
  have e₂ := fun g => hu.exch hs ((1, i) :: ur) [] ((-1, i) :: v) g
  have e₃ := fun g => hu.exch hu ur [] v g
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil] at e₁ e₂ e₃
  have e₄ := fun g => hs.sees ((1, i) :: ur) ((-1, i) :: v) g
  simp only [List.cons_append, List.nil_append] at e₄
  simp only [Module.End.mul_apply]
  rw [ZcrossF_eq_Zlunit_Zsigma'_Zlcounit (h := h) (Q := Q) (c := c), e₁, e₂, Zlunit_Zlcounit,
    e₄, e₃, Zlunit_Zsigma' (h := h) (Q := Q) (c := c)]

/-- Two sideways crossings `σ'` under a crossing of two strands `F_i`. -/
theorem crossF_mul_sigma'_mul_sigma' [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0)
    (ur v : List (Letter I)) :
    (ZcrossF a ur i i ((1, i) :: v) *
        (Zsigma' a ((-1, i) :: ur) i i v * Zsigma' a ur i i ((-1, i) :: v)) :
      Module.End k (UFam k α R a)) =
      Zsigma' a ((-1, i) :: ur) i i v * Zsigma' a ur i i ((-1, i) :: v) *
        ZcrossF a ((1, i) :: ur) i i v := by
  have hu := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  have hl := (isCellOp_lcounit (α := α) (R := R) a i).isSpanOp
  have hx := (isCellOp_cross (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i i).isSpanOp
  have hy := (isCellOp_crossF (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i i).isSpanOp
  ext f : 1
  -- the two crossings as two cups, two crossings and two caps
  have hσσ : ∀ g : UFam k α R a,
      Zsigma' a ((-1, i) :: ur) i i v (Zsigma' a ur i i ((-1, i) :: v) g) =
      Zlunit a ((1, i) :: (-1, i) :: (-1, i) :: ur) i v
        (Zlunit a ((1, i) :: (1, i) :: (-1, i) :: (-1, i) :: ur) i ((-1, i) :: v)
          (Zcross a ((-1, i) :: (-1, i) :: ur) i i ((1, i) :: (-1, i) :: (-1, i) :: v)
            (Zcross a ((1, i) :: (-1, i) :: (-1, i) :: ur) i i ((-1, i) :: (-1, i) :: v)
              (Zlcounit a ((-1, i) :: ur) i ((1, i) :: (1, i) :: (-1, i) :: (-1, i) :: v)
                (Zlcounit a ur i ((1, i) :: (-1, i) :: (-1, i) :: v) g))))) := fun g => by
    have e₁ := fun g => hl.exch hu ((-1, i) :: ur) [(1, i)] ((-1, i) :: v) g
    have e₂ := fun g => hl.exch hx ((-1, i) :: ur) [] ((-1, i) :: (-1, i) :: v) g
    have e₃ := fun g => hx.exch hu ((-1, i) :: (-1, i) :: ur) [] ((-1, i) :: v) g
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_nil] at e₁ e₂ e₃
    rw [Zsigma'_apply a ((-1, i) :: ur), Zsigma'_apply a ur, e₁, e₂, e₃]
  have e₁ := fun g => hy.exch hu ur [(1, i)] v g
  have e₂ := fun g => hy.exch hu ur [(1, i), (1, i)] ((-1, i) :: v) g
  have e₃ := fun g => hy.exch hx ur [] ((1, i) :: (-1, i) :: (-1, i) :: v) g
  have e₄ := fun g => hy.exch hx ur [(1, i)] ((-1, i) :: (-1, i) :: v) g
  have e₅ := fun g => hx.exch hy ((-1, i) :: (-1, i) :: ur) [(1, i)] v g
  have e₆ := fun g => hx.exch hy ((1, i) :: (-1, i) :: (-1, i) :: ur) [] v g
  have e₇ := fun g => hl.exch hy ((-1, i) :: ur) [(1, i), (1, i)] v g
  have e₈ := fun g => hl.exch hy ur [(1, i)] v g
  have hbraid : ∀ g : UFam k α R a,
      Zcross a ((-1, i) :: (-1, i) :: ur) i i ((1, i) :: (-1, i) :: (-1, i) :: v)
        (Zcross a ((1, i) :: (-1, i) :: (-1, i) :: ur) i i ((-1, i) :: (-1, i) :: v)
          (Zcross a ((-1, i) :: (-1, i) :: ur) i i ((1, i) :: (-1, i) :: (-1, i) :: v) g)) =
      Zcross a ((1, i) :: (-1, i) :: (-1, i) :: ur) i i ((-1, i) :: (-1, i) :: v)
        (Zcross a ((-1, i) :: (-1, i) :: ur) i i ((1, i) :: (-1, i) :: (-1, i) :: v)
          (Zcross a ((1, i) :: (-1, i) :: (-1, i) :: ur) i i ((-1, i) :: (-1, i) :: v) g)) :=
    fun g => by
      simpa [hQ0, divDiff] using
        Zcross_braid (Q := Q) a ((-1, i) :: (-1, i) :: ur) i i ((-1, i) :: (-1, i) :: v) g
  have hcup := fun g => LinearMap.congr_fun (lunit_mul_lunit_mul_crossF (α := α) (R := R)
    (h := h) (c := c) (Q := Q) a i ((1, i) :: (-1, i) :: (-1, i) :: ur) v) g
  simp only [Module.End.mul_apply] at hcup
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  simp only [Module.End.mul_apply]
  rw [hσσ, hσσ, e₁, e₂, e₃, e₄, ZcrossF_Zlcounit_Zlcounit (h := h) (Q := Q) (c := c), hbraid,
    ← hcup, ← e₅, ← e₆, ← e₇, ← e₈]

variable (k α R h c) in
/-- The crossings, caps and cups of strands `E_i F_i`. -/
noncomputable def blockSwapUp : SwapData k α R a where
  la := (1, i)
  lb := (-1, i)
  σ := fun ur v => Zsigma a ur i i v
  σ' := fun ur v => Zsigma' a ur i i v
  cap := fun ur v => Zcounit a ur i v
  cup := fun ur v => Zlunit a ur i v
  xA := fun ur v => Zdot a ur i v
  xB := fun ur v => ZdotF a ur i v
  tA := fun ur v => Zcross a ur i i v
  tB := fun ur v => -ZcrossF a ur i i v
  mid := fun n ur v => ZccwBub h c a ur i n v
  deg := fun v => (h i (wordAct (act α) v a)).toNat

variable (k α R h c) in
/-- The crossings, caps and cups of strands `F_i E_i`. -/
noncomputable def blockSwapDown : SwapData k α R a where
  la := (-1, i)
  lb := (1, i)
  σ := fun ur v => Zsigma' a ur i i v
  σ' := fun ur v => Zsigma a ur i i v
  cap := fun ur v => Zlcounit a ur i v
  cup := fun ur v => Zunit a ur i v
  xA := fun ur v => ZdotF a ur i v
  xB := fun ur v => Zdot a ur i v
  tA := fun ur v => -ZcrossF a ur i i v
  tB := fun ur v => Zcross a ur i i v
  mid := fun n ur v => ZcwBub h c a ur i n v
  deg := fun v => (-h i (wordAct (act α) v a)).toNat

/-- The sideways crossings of `E_i F_i` satisfy the relations of two crossing letters. -/
theorem isSwapData_blockSwapUp [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0) :
    IsSwapData (blockSwapUp k α R h c a i) 1 (-1) where
  span_σ := (isCellOp_sigma (α := α) (R := R) a i i).isSpanOp
  span_σ' := (isCellOp_sigma' (α := α) (R := R) a i i).isSpanOp
  span_cap := (isCellOp_counit (α := α) (R := R) a i).isSpanOp
  span_cup := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  span_xA := (isCellOp_dot (α := α) (R := R) a i).isSpanOp
  span_xB := (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp
  span_tA := (isCellOp_cross (α := α) (R := R) a i i).isSpanOp
  span_tB := isSpanOp_neg (isCellOp_crossF (α := α) (R := R) a i i).isSpanOp
  round_trip ur v := by
    ext f : 1
    have e := P_add_Zsigma_Zsigma' (h := h) (Q := Q) (c := c) a ur i v f
    simp only [blockSwapUp, LinearMap.add_apply, Module.End.mul_apply, LinearMap.sum_apply]
    rw [add_comm, e]
  cap_dot ur v := LinearMap.ext fun f => (ZdotF_Zcounit (Q := Q) a ur i v f).symm
  fork_cap ur v := LinearMap.ext fun f => by
    simp [blockSwapUp, Zsigma_Zcounit' (Q := Q) a ur i i v f]
  fork_cup ur v := LinearMap.ext fun f => by
    simp [blockSwapUp, Zlunit_Zsigma' (h := h) (Q := Q) (c := c) a ur i i v f]
  braidB ur v := LinearMap.ext fun f => by
    have e := LinearMap.congr_fun (crossF_mul_sigma_mul_sigma (R := R) a i hQ0 ur v) f
    simp only [Module.End.mul_apply] at e
    simp [blockSwapUp, e]
  braidA ur v := cross_mul_sigma'_mul_sigma' (h := h) (c := c) a i hQ0 ur v
  braidA' ur v := cross_mul_sigma_mul_sigma a i hQ0 ur v
  blockA ur v m := isNilHeckeAt_blockUp R (α := α) a ur v i hQ0 m
  blockB ur v m := isNilHeckeAt_blockDown R (α := α) a ur v i hQ0 m

/-- The sideways crossings of `F_i E_i` satisfy the relations of two crossing letters. -/
theorem isSwapData_blockSwapDown [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0) :
    IsSwapData (blockSwapDown k α R h c a i) (-1) 1 where
  span_σ := (isCellOp_sigma' (α := α) (R := R) a i i).isSpanOp
  span_σ' := (isCellOp_sigma (α := α) (R := R) a i i).isSpanOp
  span_cap := (isCellOp_lcounit (α := α) (R := R) a i).isSpanOp
  span_cup := (isCellOp_unit (α := α) (R := R) a i).isSpanOp
  span_xA := (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp
  span_xB := (isCellOp_dot (α := α) (R := R) a i).isSpanOp
  span_tA := isSpanOp_neg (isCellOp_crossF (α := α) (R := R) a i i).isSpanOp
  span_tB := (isCellOp_cross (α := α) (R := R) a i i).isSpanOp
  round_trip ur v := by
    have hxy : Commute (ZdotF a ur i ((1, i) :: v) : Module.End k (UFam k α R a))
        (Zdot a ((-1, i) :: ur) i v) :=
      exch_mul a (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp
        (isCellOp_dot (α := α) (R := R) a i).isSpanOp [] (by simp) (by simp) (by simp) (by simp)
    have hcap : ∀ m g, (ZdotF a ur i ((1, i) :: v) ^ m) (Zlcounit a ur i v g) =
        ((Zdot a ((-1, i) :: ur) i v ^ m) (Zlcounit a ur i v g) : UFam k α R a) := fun m g =>
      LinearMap.congr_fun (pow_mul_eq_pow_mul hxy
        (LinearMap.ext fun g => ZdotF_Zlcounit (h := h) (Q := Q) (c := c) a ur i v g) m) g
    have hcup : ∀ m g, Zunit a ur i v ((ZdotF a ur i ((1, i) :: v) ^ m) g) =
        (Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) g) : UFam k α R a) := fun m => by
      induction m with
      | zero => intro g; rfl
      | succ m ih =>
        intro g
        have e : ZdotF a ur i ((1, i) :: v) ((Zdot a ((-1, i) :: ur) i v ^ m) g) =
            (Zdot a ((-1, i) :: ur) i v ^ m) (ZdotF a ur i ((1, i) :: v) g) :=
          LinearMap.congr_fun (hxy.pow_right m).eq g
        rw [pow_succ, Module.End.mul_apply, ih, ← e, Zunit_ZdotF (Q := Q), pow_succ',
          Module.End.mul_apply]
    ext f : 1
    have e := P_add_Zsigma'_Zsigma (h := h) (Q := Q) (c := c) a ur i v f
    simp only [blockSwapDown, LinearMap.add_apply, Module.End.mul_apply, LinearMap.sum_apply,
        hcap, hcup]
    rw [add_comm, e]
  cap_dot ur v := LinearMap.ext fun f => ZdotF_Zlcounit (h := h) (Q := Q) (c := c) a ur i v f
  fork_cap ur v := LinearMap.ext fun f => by
    simp [blockSwapDown, Zsigma'_Zlcounit (h := h) (Q := Q) (c := c) a ur i i v f]
  fork_cup ur v := LinearMap.ext fun f => by
    simp [blockSwapDown, Zunit_ZcrossF (Q := Q) a ur i i v f]
  braidB ur v := cross_mul_sigma'_mul_sigma' (h := h) (c := c) a i hQ0 ur v
  braidA ur v := LinearMap.ext fun f => by
    have e := LinearMap.congr_fun (crossF_mul_sigma_mul_sigma (R := R) a i hQ0 ur v) f
    simp only [Module.End.mul_apply] at e
    simp [blockSwapDown, e]
  braidA' ur v := LinearMap.ext fun f => by
    have e := LinearMap.congr_fun
      (crossF_mul_sigma'_mul_sigma' (R := R) (h := h) (c := c) a i hQ0 ur v) f
    simp only [Module.End.mul_apply] at e
    simp [blockSwapDown, e]
  blockA ur v m := isNilHeckeAt_blockDown R (α := α) a ur v i hQ0 m
  blockB ur v m := isNilHeckeAt_blockUp R (α := α) a ur v i hQ0 m

end FoamCat
