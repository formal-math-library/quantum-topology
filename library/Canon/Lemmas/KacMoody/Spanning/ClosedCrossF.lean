/-
Closure of the normal forms under a crossing of two strands `F`.
-/
import Canon.Lemmas.KacMoody.Spanning.ClosedCross
import Canon.Lemmas.KacMoody.Spanning.Caps

/-!
# Closure of the normal forms under a crossing of two strands `F`

The step of the induction on words for the crossing `τ'_ij : F_i F_j → F_j F_i`: if the normal
forms at every word smaller than `w'` have the closure properties `KacMoody.Spanning.Closed`,
then a crossing that ends at `w'`, followed by a normal form at `w'`, is a normal form
(`KacMoody.Spanning.closed_crossF`); the normal forms at the words `F_b E_x` are a hypothesis.

* `KacMoody.ZcrossF_Zsigma_Zsigma_of_ne`, `KacMoody.ZcrossF_Zsigma_Zsigma'`: the braid relation
  for a strand `E_l` and two strands `F_i`, `F_j`; for `l = i` the two sides differ by the terms
  of the braid relation for `E_j E_i F_i` between a unit and a counit of `j`.
* `KacMoody.ZdotF_pow_apply_P`: a zigzag of a strand `F_i` with dots is a power of the dot on
  `F_i`.
* `KacMoody.Spanning.ZcrossF_Zcap`, `KacMoody.Spanning.ZcrossF_Zsigma_Zcounit`: a strand `F` is
  pulled through a cap on its left.
* `KacMoody.Spanning.NF.crossF_cap`, `KacMoody.Spanning.NF.crossF_sigma`: a crossing followed
  by a cap with dots, or by a sideways crossing, on its first strand and the letter before it.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

section Identities

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- A power of a dot on the strand `E_i` passes through the sideways crossing `σ_ij` with
`i ≠ j`. -/
theorem Zdots_Zsigma_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I)) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i ((-1, j) :: v) ^ n) (Zsigma a ur i j v f) =
      Zsigma a ur i j v ((Zdot a ((-1, j) :: ur) i v ^ n) f) :=
  pow_apply_comm_left (fun g => by
    rw [Zsigma_apply, Zsigma_apply, ← sw_unit_dot_0, Zdot_Zcross_of_ne' a _ hij.symm,
      sw_dot_counit_0]) n f

/-- The zigzag of a strand `F_i` with `n` dots on its middle strand `E_i` is the `n`-th power
of the dot on `F_i`. -/
theorem ZdotF_pow_apply_P [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (ZdotF a ur i v ^ n) (P a ur ((-1, i) :: v) f) =
      Zunit a ur i ((-1, i) :: v) ((Zdot a ((-1, i) :: ur) i ((-1, i) :: v) ^ n)
        (Zcounit a ((-1, i) :: ur) i v f)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply, Zunit_Zcounit']
  | succ n ih =>
    have e1 := fun g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a =>
      Zgen_ZdotF_exch (isGenFam_unit i) a ur [] v i g
    have e2 := fun g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a =>
      Zgen_ZdotF_exch (isGenFam_dot i) a ((-1, i) :: ur) [] v i g
    simp only [List.append_nil, List.nil_append, List.reverse_cons, List.reverse_nil,
      List.cons_append, Zgen_unit, Zgen_dot] at e1 e2
    rw [pow_succ', Module.End.mul_apply, ih, ← e1,
      pow_apply_comm_right (fun g => (e2 g).symm), ZdotF_Zcounit, pow_succ,
      Module.End.mul_apply]

/-- The crossing of two strands `F_i F_j` on the right of a strand `E_l`, followed by the two
sideways crossings of `E_l` with `F_j` and `F_i`: the counit of `j` of the crossing moves to
the end and the unit of `j` to the front, around the crossing `τ_jl` and the sideways crossings
of `E_j` and `E_l` with `F_i`. -/
theorem ZcrossF_Zsigma_Zsigma_eq [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j l : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZcrossF a ((1, l) :: ur) i j v (Zsigma a ur l j ((-1, i) :: v)
        (Zsigma a ((-1, j) :: ur) l i v f)) =
      Zunit a ur j ((1, l) :: (-1, i) :: (-1, j) :: v)
        (Zcross a ((-1, j) :: ur) j l ((-1, i) :: (-1, j) :: v)
          (Zsigma a ((1, l) :: (-1, j) :: ur) j i ((-1, j) :: v)
            (Zsigma a ((-1, j) :: ur) l i ((1, j) :: (-1, j) :: v)
              (Zcounit a ((1, l) :: (-1, i) :: (-1, j) :: ur) j v f)))) := by
  have e1 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zcounit a ((-1, i) :: (-1, j) :: (1, l) :: ur) j v (Zsigma a ur l j ((-1, i) :: v) g) =
        Zsigma a ur l j ((-1, i) :: (1, j) :: (-1, j) :: v)
          (Zcounit a ((-1, i) :: (1, l) :: (-1, j) :: ur) j v g) :=
    fun g => ((isCellOp_sigma a l j).exch (isCellOp_counit a j) ur [(-1, i)] v g).symm
  have e2 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zcounit a ((-1, i) :: (1, l) :: (-1, j) :: ur) j v (Zsigma a ((-1, j) :: ur) l i v g) =
        Zsigma a ((-1, j) :: ur) l i ((1, j) :: (-1, j) :: v)
          (Zcounit a ((1, l) :: (-1, i) :: (-1, j) :: ur) j v g) :=
    fun g => ((isCellOp_sigma a l i).exch (isCellOp_counit a j) ((-1, j) :: ur) [] v g).symm
  have e3 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zsigma a ((-1, j) :: (1, l) :: ur) j i ((-1, j) :: v)
          (Zsigma a ur l j ((-1, i) :: (1, j) :: (-1, j) :: v) g) =
        Zsigma a ur l j ((1, j) :: (-1, i) :: (-1, j) :: v)
          (Zsigma a ((1, l) :: (-1, j) :: ur) j i ((-1, j) :: v) g) :=
    fun g => ((isCellOp_sigma a l j).exch (isCellOp_sigma a j i) ur [] ((-1, j) :: v) g).symm
  rw [ZcrossF_apply, e1, e2, e3, Zunit_Zsigma]

/-- The two sideways crossings of a strand `E_l` with `F_i` and `F_j`, followed by the crossing
of the two strands `F_i F_j` on the left of `E_l`: the unit of `j` of the crossing moves to the
front and its counit to the end, around the sideways crossings of `E_l` and `E_j` with `F_i`
and the crossing `τ_jl`. -/
theorem Zsigma_Zsigma_ZcrossF_eq [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j l : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ur l i ((-1, j) :: v) (Zsigma a ((-1, i) :: ur) l j v
        (ZcrossF a ur i j ((1, l) :: v) f)) =
      Zunit a ur j ((1, l) :: (-1, i) :: (-1, j) :: v)
        (Zsigma a ((1, j) :: (-1, j) :: ur) l i ((-1, j) :: v)
          (Zsigma a ((-1, j) :: ur) j i ((1, l) :: (-1, j) :: v)
            (Zcross a ((-1, i) :: (-1, j) :: ur) j l ((-1, j) :: v)
              (Zcounit a ((1, l) :: (-1, i) :: (-1, j) :: ur) j v f)))) := by
  have e1 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zsigma a ((-1, i) :: ur) l j v (Zunit a ur j ((-1, i) :: (-1, j) :: (1, l) :: v) g) =
        Zunit a ur j ((-1, i) :: (1, l) :: (-1, j) :: v)
          (Zsigma a ((-1, i) :: (1, j) :: (-1, j) :: ur) l j v g) :=
    fun g => ((isCellOp_unit a j).exch (isCellOp_sigma a l j) ur [(-1, i)] v g).symm
  have e2 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zsigma a ur l i ((-1, j) :: v) (Zunit a ur j ((-1, i) :: (1, l) :: (-1, j) :: v) g) =
        Zunit a ur j ((1, l) :: (-1, i) :: (-1, j) :: v)
          (Zsigma a ((1, j) :: (-1, j) :: ur) l i ((-1, j) :: v) g) :=
    fun g => ((isCellOp_unit a j).exch (isCellOp_sigma a l i) ur [] ((-1, j) :: v) g).symm
  have e3 : ∀ g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a,
      Zsigma a ((-1, i) :: (1, j) :: (-1, j) :: ur) l j v
          (Zsigma a ((-1, j) :: ur) j i ((-1, j) :: (1, l) :: v) g) =
        Zsigma a ((-1, j) :: ur) j i ((1, l) :: (-1, j) :: v)
          (Zsigma a ((1, j) :: (-1, i) :: (-1, j) :: ur) l j v g) :=
    fun g => ((isCellOp_sigma a j i).exch (isCellOp_sigma a l j) ((-1, j) :: ur) [] v g).symm
  rw [ZcrossF_apply, e1, e2, e3, Zsigma_Zcounit]

/-- The braid relation for a strand `E_l` and two strands `F_i`, `F_j` with `i ≠ l`:
`(E_l τ'_ij) ; (σ_lj F_i) ; (F_j σ_li) = (σ_li F_j) ; (F_i σ_lj) ; (τ'_ij E_l)`. -/
theorem ZcrossF_Zsigma_Zsigma_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i l : I}
    (hil : i ≠ l) (j : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZcrossF a ((1, l) :: ur) i j v (Zsigma a ur l j ((-1, i) :: v)
        (Zsigma a ((-1, j) :: ur) l i v f)) =
      Zsigma a ur l i ((-1, j) :: v) (Zsigma a ((-1, i) :: ur) l j v
        (ZcrossF a ur i j ((1, l) :: v) f)) := by
  rw [ZcrossF_Zsigma_Zsigma_eq (Q := Q), Zsigma_Zsigma_ZcrossF_eq (Q := Q),
    Zcross_Zsigma_Zsigma_of_ne (Q := Q) a ((-1, j) :: ur) j hil ((-1, j) :: v)]

/-- The braid relation for a strand `E_i` and two strands `F_i`, `F_j`: the two sides differ
by the terms of the braid relation for `E_j E_i F_i` between a unit and a counit of `j`; a
monomial `u^p v^q` of `Q_ij` contributes the composites with `r + s = p - 1`. -/
theorem ZcrossF_Zsigma_Zsigma' [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZcrossF a ((1, i) :: ur) i j v (Zsigma a ur i j ((-1, i) :: v)
        (Zsigma a ((-1, j) :: ur) i i v f)) =
      Zsigma a ur i i ((-1, j) :: v) (Zsigma a ((-1, i) :: ur) i j v
        (ZcrossF a ur i j ((1, i) :: v) f)) -
      ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
        Zunit a ur j ((1, i) :: (-1, i) :: (-1, j) :: v)
          ((Zdot a ((-1, j) :: ur) j ((1, i) :: (-1, i) :: (-1, j) :: v) ^ m 1)
            ((Zdot a ((1, j) :: (-1, j) :: ur) i ((-1, i) :: (-1, j) :: v) ^ (m 0 - 1 - r))
              (Zcounit a ((1, j) :: (-1, j) :: ur) i ((-1, j) :: v)
                (Zunit a ((-1, j) :: ur) i ((1, j) :: (-1, j) :: v)
                  ((Zdot a ((-1, i) :: (-1, j) :: ur) i ((1, j) :: (-1, j) :: v) ^ r)
                    (Zcounit a ((1, i) :: (-1, i) :: (-1, j) :: ur) j v f)))))) := by
  rw [ZcrossF_Zsigma_Zsigma_eq (Q := Q), Zsigma_Zsigma_ZcrossF_eq (Q := Q),
    Zcross_Zsigma_Zsigma' (Q := Q) a ((-1, j) :: ur) j i ((-1, j) :: v), map_sub]
  simp only [map_sum, map_smul]

end Identities

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- A cap with dots on the left of a strand `F_j` only sees the entries at its word of a family
after dots on `F_j`. -/
theorem Zcap_ZdotF_pow_P (a : X) (ur : List (Letter I)) (i : I) (p : ℕ) (j : I) (q : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zcap a ur i p ((-1, j) :: v) ((ZdotF a ur j v ^ q) (P a ur ((-1, j) :: v) f)) =
      Zcap a ur i p ((-1, j) :: v) ((ZdotF a ur j v ^ q) f) := by
  cases q with
  | zero =>
    rw [pow_zero, Module.End.one_apply, Module.End.one_apply, Zcap_apply, Zcap_apply,
      Zcounit_P a _ _ _ _ _ rfl]
  | succ q => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ZdotF_P a _ _ _ _ _ rfl]

/-- A unit of `j` on the left of `E_i F_i F_j`, dots on the strands `E_j` and `E_i`, the counit
of `i` and the counit of `j`: a cap of `i` with dots on the left of the strand `F_j`, after
dots on `F_j`. -/
theorem Zunit_Zdots_Zdots_Zcounit_Zcounit [HasCoreRel α Q R] (a : X) (ur : List (Letter I))
    (i j : I) (v : List (Letter I)) (p q : ℕ) (f : UFam k α R a) :
    Zunit a ur j ((1, i) :: (-1, i) :: (-1, j) :: v)
        ((Zdot a ((1, j) :: (-1, j) :: ur) i ((-1, i) :: (-1, j) :: v) ^ p)
          ((Zdot a ((-1, j) :: ur) j ((1, i) :: (-1, i) :: (-1, j) :: v) ^ q)
            (Zcounit a ((1, j) :: (-1, j) :: ur) i ((-1, j) :: v)
              (Zcounit a ((-1, j) :: ur) j v f)))) =
      Zcap a ur i p ((-1, j) :: v) ((ZdotF a ur j v ^ q) f) := by
  rw [sw_unit_dots_0, sw_dots_counit_0, sw_unit_counit_0, ← Zcap_apply,
    ← ZdotF_pow_apply_P (Q := Q), Zcap_ZdotF_pow_P]

/-- A crossing of two strands `F_i F_j` on the right of a strand `E_i`, the sideways crossing
of `E_i` and `F_j` and the counit of `i`: the strand `F_j` is pulled through the cap, which
gives the polynomial `Q_ij` in the dots of the cap and of the strand `F_j`. -/
theorem ZcrossF_Zsigma_Zcounit [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    ZcrossF a ((1, i) :: ur) i j v (Zsigma a ur i j ((-1, i) :: v)
        (Zcounit a ((-1, j) :: ur) i v f)) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        Zcap a ur i (m 0) ((-1, j) :: v) ((ZdotF a ur j v ^ m 1) f) := by
  have e1 : ∀ g : UFam k α R a,
      Zcounit a ((-1, i) :: (-1, j) :: (1, i) :: ur) j v (Zsigma a ur i j ((-1, i) :: v) g) =
        Zsigma a ur i j ((-1, i) :: (1, j) :: (-1, j) :: v)
          (Zcounit a ((-1, i) :: (1, i) :: (-1, j) :: ur) j v g) :=
    fun g => ((isCellOp_sigmaU a i j).exch (isCellOp_counitU a j) ur [(-1, i)] v g).symm
  have e3 : ∀ g : UFam k α R a,
      Zsigma a ((-1, j) :: (1, i) :: ur) j i ((-1, j) :: v)
          (Zsigma a ur i j ((-1, i) :: (1, j) :: (-1, j) :: v) g) =
        Zsigma a ur i j ((1, j) :: (-1, i) :: (-1, j) :: v)
          (Zsigma a ((1, i) :: (-1, j) :: ur) j i ((-1, j) :: v) g) :=
    fun g => ((isCellOp_sigmaU a i j).exch (isCellOp_sigmaU a j i) ur [] ((-1, j) :: v) g).symm
  rw [ZcrossF_apply, e1, ← sw_counit_counit_0, e3, Zunit_Zsigma (Q := Q),
    Zsigma_Zcounit (Q := Q), Zcross_Zcross (Q := Q)]
  simp only [KLRAlgebra.evalTwo, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Zunit_P a _ _ _ _ _ (by simp), Zunit_Zdots_Zdots_Zcounit_Zcounit (Q := Q)]

/-- A power of a dot on a strand `E_l` passes through a crossing of two strands `F` on its
right. -/
theorem ZcrossF_Zdots (a : X) (ur : List (Letter I)) (l i j : I) (v : List (Letter I)) (t : ℕ)
    (f : UFam k α R a) :
    ZcrossF a ((1, l) :: ur) i j v ((Zdot a ur l ((-1, j) :: (-1, i) :: v) ^ t) f) =
      (Zdot a ur l ((-1, i) :: (-1, j) :: v) ^ t) (ZcrossF a ((1, l) :: ur) i j v f) :=
  pow_apply_comm_right
    (fun g => ((isCellOp_dotU a l).exch (isCellOp_crossFU a i j) ur [] v g).symm) t f

/-- A pitchfork with dots: a crossing of two strands `F_i F_j` on the right of a strand `E_j`
followed by a cap of `j` with dots on the left is the dots, the sideways crossing of `E_j` and
`F_i` and the counit of `j` on the right. -/
theorem ZcrossF_Zcap [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (t : ℕ) (f : UFam k α R a) :
    ZcrossF a ((1, j) :: ur) i j v (Zcap a ur j t ((-1, i) :: v) f) =
      (Zdot a ur j ((-1, i) :: (-1, j) :: v) ^ t)
        (Zsigma a ur j i ((-1, j) :: v) (Zcounit a ((-1, i) :: ur) j v f)) := by
  rw [Zcap_apply, ZcrossF_Zdots, ← Zsigma_Zcounit' (Q := Q)]

/-- A crossing of two strands `F_i F_j` on the right of a strand `E_i`, the sideways crossing
of `E_i` and `F_j` and a cap of `i` with dots, for `i ≠ j`: the strand `F_j` is pulled through
the cap. -/
theorem ZcrossF_Zsigma_Zcap_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I)) (t : ℕ) (f : UFam k α R a) :
    ZcrossF a ((1, i) :: ur) i j v (Zsigma a ur i j ((-1, i) :: v)
        (Zcap a ((-1, j) :: ur) i t v f)) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        Zcap a ur i (t + m 0) ((-1, j) :: v) ((ZdotF a ur j v ^ m 1) f) := by
  rw [Zcap_apply, ← Zdots_Zsigma_of_ne (Q := Q) a ur hij, ZcrossF_Zdots,
    ZcrossF_Zsigma_Zcounit (Q := Q), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Zcap_apply, Zcap_apply, pow_apply_pow]

/-- A crossing of two strands `F_i F_i` on the right of a strand `E_i`, the sideways crossing
of `E_i` and `F_i` and a cap of `i` with dots, when `Q_ii = 0`: a sum of crossings followed by
caps with dots on the left. -/
theorem ZcrossF_Zsigma_Zcap_self [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0) (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (t : ℕ) (f : UFam k α R a) :
    ZcrossF a ((1, i) :: ur) i i v (Zsigma a ur i i ((-1, i) :: v)
        (Zcap a ((-1, i) :: ur) i t v f)) =
      ∑ s ∈ Finset.range t, ZcrossF a ((1, i) :: ur) i i v
        (Zcap a ur i s ((-1, i) :: v) ((ZdotF a ur i v ^ (t - 1 - s)) f)) := by
  have e := Zdots_Zsigma (Q := Q) a ur i ((-1, i) :: v) t (Zcounit a ((-1, i) :: ur) i v f)
  rw [Zcap_apply, eq_add_of_sub_eq e.symm, map_add, ZcrossF_Zdots,
    ZcrossF_Zsigma_Zcounit (Q := Q), hQ0 i, MvPolynomial.support_zero, Finset.sum_empty,
    map_zero, zero_add, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← ZdotF_pow_apply_P (Q := Q), ← Zcap_apply, Zcap_ZdotF_pow_P]

/-- The normal forms at a word with the closure properties are stable under the powers of the
dot on a letter `F_i`. -/
theorem Closed.dotFs {a : X} {w' : List (Letter I)} (hC : Closed k α R a w')
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (hw : ur.reverse ++ (-1, i) :: v = w')
    (q : ℕ) {f : UFam k α R a} (hf : NF a w' f) : NF a w' ((ZdotF a ur i v ^ q) f) := by
  induction q with
  | zero => simpa using hf
  | succ q ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hC.dotF ur i v hw _ ih

/-- A crossing of two strands `F` after a cap with dots that meets it: the case of
`KacMoody.Spanning.closed_crossF` of a normal form that starts with a cap on the first strand
of the crossing and the letter `E_j` before it. By a pitchfork the strand `F_i` is pulled
through the cap; for `i = j` the dots of the cap leave caps with dots on the left. -/
theorem NF.crossF_cap [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (t : ℕ) (hC : Closed k α R a (ur.reverse ++ (-1, i) :: v))
    {g : UFam k α R a} (hg : NF a (ur.reverse ++ (-1, i) :: v) g) :
    NF a (ur.reverse ++ (1, j) :: (-1, i) :: (-1, j) :: v)
      (ZcrossF a ((1, j) :: ur) i j v (Zcap a ur j t ((-1, i) :: v) g)) := by
  have hmain : NF a (ur.reverse ++ (1, j) :: (-1, i) :: (-1, j) :: v)
      (Zsigma a ur j i ((-1, j) :: v) (Zcap a ((-1, i) :: ur) j t v g)) :=
    NF.sigma' ur j i ((-1, j) :: v)
      ((NF.cap ((-1, i) :: ur) j v t g (hg.congr (by simp))).congr (by simp)) (by simp)
  rw [ZcrossF_Zcap (Q := Q)]
  by_cases hji : j = i
  · subst hji
    rw [Zdots_Zsigma (Q := Q), ← Zcap_apply]
    refine NF.sub hmain (NF.sum _ fun s _ => ?_)
    rw [← ZdotF_pow_apply_P (Q := Q), ← Zcap_apply, Zcap_ZdotF_pow_P]
    exact NF.cap' ur j ((-1, j) :: v) s (hC.dotFs ur j v rfl _ hg) (by simp)
  · rw [Zdots_Zsigma_of_ne (Q := Q) a ur hji, ← Zcap_apply]
    exact hmain

/-- A crossing of two strands `F` after a sideways crossing that meets it: the case of
`KacMoody.Spanning.closed_crossF` of a normal form that starts with the sideways crossing of
the first strand of the crossing and the letter `E_l` before it. The strand `E_l` is pulled to
the right through both strands by the braid relation; its correction terms, and the caps on
`E_l` and the second strand, are caps with dots on the left of the strand `F_j`. -/
theorem NF.crossF_sigma [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0) (a : X)
    (ur : List (Letter I)) (i j l : I) (v : List (Letter I))
    (hC₂ : Closed k α R a (ur.reverse ++ (-1, j) :: (-1, i) :: (1, l) :: v))
    (hC₃ : Closed k α R a (ur.reverse ++ (-1, j) :: v)) {f : UFam k α R a}
    (hf : NF a (ur.reverse ++ (-1, j) :: (1, l) :: (-1, i) :: v) f) :
    NF a (ur.reverse ++ (1, l) :: (-1, i) :: (-1, j) :: v)
      (ZcrossF a ((1, l) :: ur) i j v (Zsigma a ur l j ((-1, i) :: v) f)) := by
  have h1 := NF.nfAt ((-1, j) :: ur) l i v (hf.congr (by simp))
  clear hf
  induction h1 with
  | sigma g hg =>
    have hmain : NF a (ur.reverse ++ (1, l) :: (-1, i) :: (-1, j) :: v)
        (Zsigma a ur l i ((-1, j) :: v) (Zsigma a ((-1, i) :: ur) l j v
          (ZcrossF a ur i j ((1, l) :: v) g))) :=
      NF.sigma' ur l i ((-1, j) :: v)
        ((NF.sigma ((-1, i) :: ur) l j v _
          ((hC₂.crossF ur i j ((1, l) :: v) rfl g (hg.congr (by simp))).congr
            (by simp))).congr (by simp))
        (by simp)
    by_cases hil : i = l
    · subst hil
      rw [ZcrossF_Zsigma_Zsigma' (Q := Q)]
      refine NF.sub hmain (NF.sum _ fun m _ => NF.smul _ _ _ (NF.sum _ fun r _ => ?_))
      rw [sw_dots_dots_0, sw_dots_counit_0 a ((-1, i) :: (-1, j) :: ur) i r j v,
        sw_unit_counit_0 a ((-1, j) :: ur) i j v, Zunit_Zdots_Zdots_Zcounit_Zcounit (Q := Q)]
      exact NF.cap' ur i ((-1, j) :: v) _
        (hC₃.dotFs ur j v rfl _
          ((hC₂.unit ((-1, j) :: ur) i v (by simp) _
            (hC₂.dots ((-1, i) :: (-1, j) :: ur) i v (by simp) r (hg.congr (by simp)))).congr
              (by simp)))
        (by simp)
    · rw [ZcrossF_Zsigma_Zsigma_of_ne (Q := Q) a ur hil j v]
      exact hmain
  | cap hli t g hg =>
    obtain rfl := hli
    by_cases hlj : l = j
    · obtain rfl := hlj
      rw [ZcrossF_Zsigma_Zcap_self hQ0]
      exact NF.sum _ fun s _ => NF.crossF_cap (Q := Q) a ur l l v s hC₃
        (hC₃.dotFs ur l v rfl _ (hg.congr (by simp)))
    · rw [ZcrossF_Zsigma_Zcap_of_ne (Q := Q) a ur hlj]
      exact NF.sum _ fun m _ => NF.smul _ _ _
        (NF.cap' ur l ((-1, j) :: v) _ (hC₃.dotFs ur j v rfl _ (hg.congr (by simp))) (by simp))
  | add f g _ _ ihf ihg =>
    rw [map_add, map_add]
    exact NF.add _ _ _ ihf ihg
  | smul r f _ ih =>
    rw [map_smul, map_smul]
    exact NF.smul _ r _ ih
  | zero =>
    rw [map_zero, map_zero]
    exact NF.zero _

/-- A sideways crossing or a cap at two letters `E_i' F_l` that meets the two letters
`F_j F_i` of a word stands at the first of them and the letter before it. -/
theorem eq_of_meets_FF {ur ur' v v' : List (Letter I)} {i j i' l : I}
    (e : ur.reverse ++ (-1, j) :: (-1, i) :: v = ur'.reverse ++ (1, i') :: (-1, l) :: v')
    (h1 : ur'.length < ur.length + 2) (h2 : ur.length < ur'.length + 2) :
    ur = (1, i') :: ur' ∧ l = j ∧ v' = (-1, i) :: v := by
  rcases Nat.le_total ur.length ur'.length with hl | hl
  · obtain ⟨q, hq, hv⟩ := exists_append_of_append_eq e (by simpa using hl)
    have hlen : ur'.length = ur.length + q.length := by simpa using congrArg List.length hq
    match q, hq, hv, hlen with
    | [], _, hv, _ =>
      simp only [List.nil_append, List.cons.injEq] at hv
      exact absurd hv.1.symm (E_ne_F i' j)
    | [z], _, hv, _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv
      exact absurd hv.2.1.symm (E_ne_F i' i)
    | z :: z' :: q, _, _, hlen =>
      simp only [List.length_cons] at hlen
      omega
  · obtain ⟨q, hq, hv⟩ := exists_append_of_append_eq e.symm (by simpa using hl)
    have hlen : ur.length = ur'.length + q.length := by simpa using congrArg List.length hq
    match q, hq, hv, hlen with
    | [], _, hv, _ =>
      simp only [List.nil_append, List.cons.injEq] at hv
      exact absurd hv.1 (E_ne_F i' j)
    | [z], hq, hv, _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv
      obtain ⟨rfl, hi, rfl⟩ := hv
      refine ⟨?_, (Prod.mk.inj hi).2, rfl⟩
      have := congrArg List.reverse hq
      simpa using this
    | z :: z' :: q, _, _, hlen =>
      simp only [List.length_cons] at hlen
      omega

/-- Closure of the normal forms under a crossing of two strands `F` that ends at the word `w'`,
given the closure properties at the smaller words and the case of the normal forms at the words
`F_b E_x`. A sideways crossing or a cap of the normal form away from the crossing is moved past
it by the interchange law; one that meets it stands on its first strand and a letter `E_l`
before it, and is treated by `KacMoody.Spanning.NF.crossF_sigma` and
`KacMoody.Spanning.NF.crossF_cap`. -/
theorem closed_crossF [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0) (a : X)
    (w' : List (Letter I)) (ih : ∀ w'', Lt w'' w' → Closed k α R a w'')
    (hbase : ∀ (ur : List (Letter I)) (i j : I) (v : List (Letter I)) (br x : List I)
      (T B : Module.End k (UFam k α R a)),
      ur.reverse ++ (-1, j) :: (-1, i) :: v = (Fword br).reverse ++ Eword x →
      PosOp a (Fword br) x br T → B ∈ Algebra.adjoin k (farBub k α R a) →
      NF a (ur.reverse ++ (-1, i) :: (-1, j) :: v)
        (ZcrossF a ur i j v (T (capsOp a br (B (seed k α R a))))))
    (ur : List (Letter I)) (i j : I) (v : List (Letter I))
    (hw : ur.reverse ++ (-1, j) :: (-1, i) :: v = w') (f : UFam k α R a) (hf : NF a w' f) :
    NF a (ur.reverse ++ (-1, i) :: (-1, j) :: v) (ZcrossF a ur i j v f) := by
  refine (NF.of_spanOp_at (isCellOp_crossFU (α := α) (R := R) a i j).isSpanOp w' ?_ ?_ ?_ ?_
    ur v (by simpa using hw) f hf).congr (by simp)
  · intro ur₁ v₁ g hlt hg
    exact ((ih _ hlt).crossF ur₁ i j v₁ (by simp) g hg).congr (by simp)
  · intro ur₁ v₁ br x T B _ e hT hB
    exact (hbase ur₁ i j v₁ br x T B (by simpa using e) hT hB).congr (by simp)
  · intro ur₁ v₁ ur' i' l v' g e₀ e h1 h2 hg
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_meets_FF (by simpa using e) (by simpa using h1) h2
    subst e₀
    have hlt : Lt (ur'.reverse ++ (-1, l) :: (-1, i) :: (1, i') :: v₁)
        (ur'.reverse ++ (1, i') :: (-1, l) :: (-1, i) :: v₁) := by
      refine Or.inr ⟨by simp, ?_⟩
      simp only [inv_append, inv_cons_E, inv_cons_F, countF_cons_E, countF_cons_F]
      omega
    exact (NF.crossF_sigma hQ0 a ur' i l i' v₁ (ih _ (by simpa using hlt))
      (ih _ (Lt.of_length (by simp))) (hg.congr (by simp))).congr (by simp)
  · intro ur₁ v₁ ur' i' v' t g e₀ e h1 h2 hg
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_meets_FF (by simpa using e) (by simpa using h1) h2
    subst e₀
    exact (NF.crossF_cap (Q := Q) a ur' i i' v₁ t (ih _ (Lt.of_length (by simp)))
      (hg.congr (by simp))).congr (by simp)

end Spanning

end KacMoody
