/-
Crossings of the strands `F_i` of the Kac–Moody 2-categories.
-/
import Canon.Lemmas.KacMoody.CalcCell
import Canon.Lemmas.KacMoody.CalcCore
import Canon.Lemmas.KacMoody.Brundan.CalcLeftSwap

/-!
# Crossings of downward strands

In the 2-categories presented with the generators `KacMoody.Gen`, the crossing of two strands
`F_i F_j` is the mate of the crossing `τ_ij` under the duality with unit `η` and counit `ε`:
`KacMoody.ZcrossF a ur i j v` is the operator of
`τ'_ij = (η_j F_i F_j) ; (F_j σ_ji F_j) ; (F_j F_i ε_j)` from `F_i F_j` to `F_j F_i`, where
`σ_ji` is the sideways crossing. It is an operator of spans of diagrams
(`KacMoody.isCellOp_crossF`), so it satisfies the interchange law with all other operators.

* `KacMoody.Zunit_ZcrossF`, `KacMoody.Zsigma_Zcounit'`: the pitchforks
  `(F_i η_j) ; (τ'_ij E_j) = (η_j F_i) ; (F_j σ_ji)` and
  `(σ_ji F_j) ; (F_i ε_j) = (E_j τ'_ij) ; (ε_j F_i)`, from the zigzag relations.
* `KacMoody.isCellOp_lunitA`, `KacMoody.isCellOp_lcounitA`: in Rouquier's 2-category the images
  of the cup and the cap of the second duality are operators of spans of diagrams.
* `KacMoody.ZlunitA_ZcrossF_Zsigma`: rotation. If the image `η'_i` of the cup slides through a
  strand `E_j` on its left up to a scalar, `(E_j η'_i) ; (τ_ji F_i) ; (E_i σ_ji) = s (η'_i E_j)`,
  then it slides through a strand `F_j` on its right up to the same scalar:
  `(η'_i F_j) ; (E_i τ'_ij) ; (σ_ij F_i) = s (F_j η'_i)`.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

section Core

variable {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The operator of the crossing `τ'_ij` from `F_i F_j` to `F_j F_i` between the words
`ur.reverse` and `v`: the mate `(η_j F_i F_j) ; (F_j σ_ji F_j) ; (F_j F_i ε_j)` of the crossing
`τ_ij`. -/
noncomputable def ZcrossF (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  Zunit a ur j ((-1, i) :: (-1, j) :: v) * Zsigma a ((-1, j) :: ur) j i ((-1, j) :: v) *
    Zcounit a ((-1, i) :: (-1, j) :: ur) j v

/-- The operator of the crossing on strands `F_i F_j`, applied to a family. -/
theorem ZcrossF_apply (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZcrossF a ur i j v f = Zunit a ur j ((-1, i) :: (-1, j) :: v)
      (Zsigma a ((-1, j) :: ur) j i ((-1, j) :: v)
        (Zcounit a ((-1, i) :: (-1, j) :: ur) j v f)) :=
  rfl

/-- The crossings on the strands `F_i F_j` are operators of spans of diagrams. -/
theorem isCellOp_crossF (a : X) (i j : I) :
    IsCellOp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a
      (fun ur v => ZcrossF a ur i j v) [(-1, i), (-1, j)] [(-1, j), (-1, i)] :=
  (((isCellOp_unit a j).whisk [] [(-1, i), (-1, j)]).comp
    ((isCellOp_sigma a j i).whisk [(-1, j)] [(-1, j)])).comp
      ((isCellOp_counit a j).whisk [(-1, j), (-1, i)] [])

/-- A pitchfork: `(σ_ji F_j) ; (F_i ε_j) = (E_j τ'_ij) ; (ε_j F_i)`. -/
theorem Zsigma_Zcounit' [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur j i ((-1, j) :: v) (Zcounit a ((-1, i) :: ur) j v f) =
      ZcrossF a ((1, j) :: ur) i j v (Zcounit a ur j ((-1, i) :: v) f) := by
  have e1 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zcounit a ((-1, i) :: (-1, j) :: (1, j) :: ur) j v (Zcounit a ur j ((-1, i) :: v) g) =
        Zcounit a ur j ((-1, i) :: (1, j) :: (-1, j) :: v) (Zcounit a ((-1, i) :: ur) j v g) :=
    fun g => ((isCellOp_counit a j).exch (isCellOp_counit a j) ur [(-1, i)] v g).symm
  have e2 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zsigma a ((-1, j) :: (1, j) :: ur) j i ((-1, j) :: v)
          (Zcounit a ur j ((-1, i) :: (1, j) :: (-1, j) :: v) g) =
        Zcounit a ur j ((1, j) :: (-1, i) :: (-1, j) :: v) (Zsigma a ur j i ((-1, j) :: v) g) :=
    fun g => ((isCellOp_counit a j).exch (isCellOp_sigma a j i) ur [] ((-1, j) :: v) g).symm
  rw [ZcrossF_apply, e1, e2, Zunit_Zcounit, P_Zsigma a _ _ _ _ _ _ (by simp)]

/-- A pitchfork: `(F_i η_j) ; (τ'_ij E_j) = (η_j F_i) ; (F_j σ_ji)`. -/
theorem Zunit_ZcrossF [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ((-1, i) :: ur) j v (ZcrossF a ur i j ((1, j) :: v) f) =
      Zunit a ur j ((-1, i) :: v) (Zsigma a ((-1, j) :: ur) j i v f) := by
  have e1 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zunit a ((-1, i) :: ur) j v (Zunit a ur j ((-1, i) :: (-1, j) :: (1, j) :: v) g) =
        Zunit a ur j ((-1, i) :: v) (Zunit a ((-1, i) :: (1, j) :: (-1, j) :: ur) j v g) :=
    fun g => ((isCellOp_unit a j).exch (isCellOp_unit a j) ur [(-1, i)] v g).symm
  have e2 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zunit a ((-1, i) :: (1, j) :: (-1, j) :: ur) j v
          (Zsigma a ((-1, j) :: ur) j i ((-1, j) :: (1, j) :: v) g) =
        Zsigma a ((-1, j) :: ur) j i v (Zunit a ((1, j) :: (-1, i) :: (-1, j) :: ur) j v g) :=
    fun g => ((isCellOp_sigma a j i).exch (isCellOp_unit a j) ((-1, j) :: ur) [] v g).symm
  rw [ZcrossF_apply, e1, e2, Zunit_Zcounit, Zsigma_P a _ _ _ _ _ _ (by simp)]

end Core

variable {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The images of the cups of the second duality are operators of spans of diagrams. -/
theorem isCellOp_lunitA (c : X → I → kˣ) (a : X) (i : I) :
    IsCellOp (α := α) (R := R) a (fun ur v => ZlunitA c a ur i v) [] [(1, i), (-1, i)] := by
  refine ⟨(isGenFam_phi (h := h) i 0).target, ⟨fun μ => imgUA k α h c (Gen.lunit i μ),
    fun μ => imgUA_mem_cells k α h c (Gen.lunit i μ), fun ur v => ?_⟩,
    fun ur v f => P_ZlunitA a ur ur i v _ rfl f, fun ur v f => ZlunitA_P a ur ur i v _ rfl f⟩
  rw [rep_whisk_imgUA_lunit k α c a _ _ _ i rfl, List.reverse_reverse]

/-- The images of the caps of the second duality are operators of spans of diagrams. -/
theorem isCellOp_lcounitA (c : X → I → kˣ) (a : X) (i : I) :
    IsCellOp (α := α) (R := R) a (fun ur v => ZlcounitA c a ur i v) [(-1, i), (1, i)] [] := by
  refine ⟨(isGenFam_chi (h := h) i 0).target, ⟨fun μ => imgUA k α h c (Gen.lcounit i μ),
    fun μ => imgUA_mem_cells k α h c (Gen.lcounit i μ), fun ur v => ?_⟩,
    fun ur v f => P_ZlcounitA a ur ur i v _ rfl f, fun ur v f => ZlcounitA_P a ur ur i v _ rfl f⟩
  rw [rep_whisk_imgUA_lcounit k α c a _ _ _ i rfl, List.reverse_reverse]

/-- Rotation of a pitchfork: if the image `η'_i` of the cup of the second duality slides
through a strand `E_j` on its left up to a scalar `s`, in the form
`(E_j η'_i) ; (τ_ji F_i) ; (E_i σ_ji) = s (η'_i E_j)` between a strand `F_j` on each side, then
`(η'_i F_j) ; (E_i τ'_ij) ; (σ_ij F_i) = s (F_j η'_i)`. -/
theorem ZlunitA_ZcrossF_Zsigma [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (s : k)
    (H : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a,
      ZlunitA c a ((1, j) :: (-1, j) :: ur) i ((-1, j) :: v)
          (Zcross a ((-1, j) :: ur) j i ((-1, i) :: (-1, j) :: v)
            (Zsigma a ((1, i) :: (-1, j) :: ur) j i ((-1, j) :: v) f)) =
        s • ZlunitA c a ((-1, j) :: ur) i ((1, j) :: (-1, j) :: v) f)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i ((-1, j) :: v)
        (ZcrossF a ((1, i) :: ur) i j v (Zsigma a ur i j ((-1, i) :: v) f)) =
      s • ZlunitA c a ((-1, j) :: ur) i v f := by
  have ea : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, ZlunitA c a ((-1, j) :: ur) i ((1, j) :: (-1, j) :: v)
        (Zcounit a ((-1, i) :: (1, i) :: (-1, j) :: ur) j v g) =
      Zcounit a ((-1, j) :: ur) j v (ZlunitA c a ((-1, j) :: ur) i v g) := fun g =>
    (isCellOp_lunitA c a i).exch (isCellOp_counit a j) ((-1, j) :: ur) [] v g
  have eb : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zunit a ur j ((-1, j) :: v) (ZlunitA c a ((1, j) :: (-1, j) :: ur) i ((-1, j) :: v) g) =
      ZlunitA c a ur i ((-1, j) :: v) (Zunit a ur j ((1, i) :: (-1, i) :: (-1, j) :: v) g) :=
    fun g => (isCellOp_unit a j).exch (isCellOp_lunitA c a i) ur [] ((-1, j) :: v) g
  have ec : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zcross a ((-1, j) :: ur) j i ((-1, i) :: (-1, j) :: v)
        (ZcrossF a ((1, j) :: (1, i) :: (-1, j) :: ur) i j v g) =
      ZcrossF a ((1, i) :: (1, j) :: (-1, j) :: ur) i j v
        (Zcross a ((-1, j) :: ur) j i ((-1, j) :: (-1, i) :: v) g) := fun g =>
    (isCellOp_cross a j i).exch (isCellOp_crossF a i j) ((-1, j) :: ur) [] v g
  have ed : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zunit a ur j ((1, i) :: (-1, i) :: (-1, j) :: v)
        (ZcrossF a ((1, i) :: (1, j) :: (-1, j) :: ur) i j v g) =
      ZcrossF a ((1, i) :: ur) i j v (Zunit a ur j ((1, i) :: (-1, j) :: (-1, i) :: v) g) :=
    fun g => (isCellOp_unit a j).exch (isCellOp_crossF a i j) ur [(1, i)] v g
  rw [Zsigma_apply, ← ed, ← ec, ← Zsigma_Zcounit', ← eb, H, ea, map_smul, Zunit_Zcounit',
    P_ZlunitA a _ _ _ _ _ (by simp)]

end KacMoody
