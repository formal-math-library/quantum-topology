/-
Pitchforks, dot slides and the mixed braid relation for the sideways crossing.
-/
import Canon.Lemmas.KacMoody.CalcSwapSigma
import Canon.Lemmas.KLR.FlipVertical

/-!
# The sideways crossing: pitchforks, dot slides, mixed braid relation

Consequences of the quiver Hecke relations and of the duality between `E_i` and `F_i` for the
sideways crossing `σ_ij : E_i F_j → F_j E_i` (`KacMoody.Zsigma`), as equalities of operators
with arbitrary words on both sides. They hold in every 2-category presented with the generators
`KacMoody.Gen` whose relations contain `KacMoody.coreRel`.

* `KacMoody.Zunit_Zsigma`, `KacMoody.Zsigma_Zcounit`: a strand `E_i` passes through the unit
  and the counit of `j` (pitchforks).
* `KacMoody.Zdot_Zsigma` and its version for powers `KacMoody.Zdots_Zsigma`: a dot on the
  strand `E_i` passes through `σ_ii`, up to the composite of the counit and the unit.
* `KacMoody.Zsigma_Zsigma`: two sideways crossings over a common strand `F_l` are a unit of
  `l`, two crossings and a counit of `l`.
* `KacMoody.Zcross_Zsigma_Zsigma`, `KacMoody.Zcross_Zsigma_Zsigma'`,
  `KacMoody.Zcross_Zsigma_Zsigma_self`: the braid relation
  for two strands `E_i`, `E_j` and a strand `F_l`; for `l = j` the two sides differ by the
  image of the divided difference of `Q_ji` under the duality.
* `KacMoody.Zcross_Zcross_of_symm`: for a symmetric `Q`, the square of a crossing in the form
  `τ_ij ; τ_ji = Q_ij(x₁, x₂)`.
* `KacMoody.Zcross_Zsigma_Zdots_Zcounit`, `KacMoody.Zunit_Zdots_Zsigma_Zcross`: for a symmetric
  `Q`, a dotted counit, or a dotted unit, of `j` pulled through a strand `E_i` of another colour
  and back picks up the polynomial `Q_ij`, respectively `Q_ji`.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- Applying a power of an operator after another power of it adds the exponents. -/
theorem pow_apply_pow {M : Type*} [AddCommMonoid M] [Module k M] (A : Module.End k M)
    (m n : ℕ) (f : M) : (A ^ m) ((A ^ n) f) = (A ^ (m + n)) f := by
  rw [pow_add, Module.End.mul_apply]

/-- A pitchfork: the unit of `j` on the right of a strand `E_i`, followed by the sideways
crossing of `E_i` and `F_j`, is the unit of `j` on the left of `E_i` followed by the crossing
`τ_ji`. In symbols `(E_i η_j) ; (σ_ij E_j) = (η_j E_i) ; (F_j τ_ji)`. -/
theorem Zunit_Zsigma [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ((1, i) :: ur) j v (Zsigma a ur i j ((1, j) :: v) f) =
      Zunit a ur j ((1, i) :: v) (Zcross a ((-1, j) :: ur) j i v f) := by
  rw [Zsigma_apply, ← sw_unit_unit_1, ← sw_cross_unit_0, Zunit_Zcounit,
    Zcross_P a _ _ _ _ _ _ (by simp)]

/-- A pitchfork: the sideways crossing of `E_i` and `F_j` on the right of a strand `E_j`,
followed by the counit of `j`, is the crossing `τ_ji` followed by the counit of `j` on the right
of `E_i`. In symbols `(E_j σ_ij) ; (ε_j E_i) = (τ_ji F_j) ; (E_i ε_j)`. -/
theorem Zsigma_Zcounit [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ((1, j) :: ur) i j v (Zcounit a ur j ((1, i) :: v) f) =
      Zcross a ur j i ((-1, j) :: v) (Zcounit a ((1, i) :: ur) j v f) := by
  rw [Zsigma_apply, ← sw_counit_counit_1, ← sw_counit_cross_0, Zunit_Zcounit,
    P_Zcross a _ _ _ _ _ _ (by simp)]

/-- A power of a dot on the first strand passes through a crossing of two strands of different
colours. -/
theorem Zdots_Zcross_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I)) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i ((1, j) :: v) ^ n) (Zcross a ur i j v f) =
      Zcross a ur i j v ((Zdot a ((1, j) :: ur) i v ^ n) f) :=
  pow_apply_comm_left (fun g => Zdot_Zcross_of_ne a ur hij v g) n f

/-- A power of a dot on the second strand passes through a crossing of two strands of
different colours. -/
theorem Zdots_Zcross_of_ne' [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I)) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ((1, i) :: ur) j v ^ n) (Zcross a ur i j v f) =
      Zcross a ur i j v ((Zdot a ur j ((1, i) :: v) ^ n) f) :=
  pow_apply_comm_left (fun g => Zdot_Zcross_of_ne' a ur hij v g) n f

/-- A dot on the strand `E_i` passes through the sideways crossing `σ_ii` up to the composite
of the counit and the unit: `(x F_i) ; σ = σ ; (F_i x) - ε ; η`. -/
theorem Zdot_Zsigma [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i ((-1, i) :: v) (Zsigma a ur i i v f) =
      Zsigma a ur i i v (Zdot a ((-1, i) :: ur) i v f) - Zcounit a ur i v (Zunit a ur i v f) := by
  rw [Zsigma_apply, Zsigma_apply, ← sw_unit_dot_0, Zdot_Zcross', map_sub,
    sw_dot_counit_0, P_Zcounit a _ _ _ _ _ (by simp), sw_unit_counit_0]

/-- A power of a dot on the strand `E_i` passes through the sideways crossing `σ_ii` up to
dotted composites of the counit and the unit:
`(x F_i)^n ; σ = σ ; (F_i x)^n - ∑_{s < n} (x F_i)^s ; ε ; η ; (F_i x)^(n-1-s)`. -/
theorem Zdots_Zsigma [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i ((-1, i) :: v) ^ n) (Zsigma a ur i i v f) =
      Zsigma a ur i i v ((Zdot a ((-1, i) :: ur) i v ^ n) f) -
        ∑ s ∈ Finset.range n, (Zdot a ur i ((-1, i) :: v) ^ s)
          (Zcounit a ur i v (Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ (n - 1 - s)) f))) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e : ∀ s ∈ Finset.range n, (Zdot a ur i ((-1, i) :: v) ^ s)
        (Zcounit a ur i v (Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ (n - 1 - s))
          (Zdot a ((-1, i) :: ur) i v f)))) =
        (Zdot a ur i ((-1, i) :: v) ^ s)
          (Zcounit a ur i v (Zunit a ur i v
            ((Zdot a ((-1, i) :: ur) i v ^ (n + 1 - 1 - s)) f))) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [show n + 1 - 1 - s = n - 1 - s + 1 by omega, pow_succ, Module.End.mul_apply]
    rw [pow_succ, Module.End.mul_apply, Zdot_Zsigma, map_sub, ih, Finset.sum_congr rfl e,
      Finset.sum_range_succ, pow_succ, Module.End.mul_apply,
      show n + 1 - 1 - n = 0 by omega, pow_zero, Module.End.one_apply]
    abel

/-- Two sideways crossings over a common strand `F_l`: the composite
`(E_j σ_il) ; (σ_jl E_i)` is a unit of `l` on the left, the crossings `τ_lj` and `τ_li`, and a
counit of `l` on the right. -/
theorem Zsigma_Zsigma [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j l : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zsigma a ((1, j) :: ur) i l v (Zsigma a ur j l ((1, i) :: v) f) =
      Zunit a ur l ((1, j) :: (1, i) :: (-1, l) :: v)
        (Zcross a ((-1, l) :: ur) l j ((1, i) :: (-1, l) :: v)
          (Zcross a ((1, j) :: (-1, l) :: ur) l i ((-1, l) :: v)
            (Zcounit a ((1, i) :: (1, j) :: (-1, l) :: ur) l v f))) := by
  rw [Zsigma_apply a ((1, j) :: ur), ← sw_sigma_counit_1, ← sw_sigma_cross_0, Zunit_Zsigma]

/-- The braid relation for strands `E_i`, `E_j` and a strand `F_j`: the two sides differ by the
divided difference of `Q_ji` in the dots of the strands `E_j E_i E_j`, between a unit and a
counit of `j`. -/
theorem Zcross_Zsigma_Zsigma [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j ((-1, j) :: v) (Zsigma a ((1, j) :: ur) i j v
        (Zsigma a ur j j ((1, i) :: v) f)) =
      Zsigma a ((1, i) :: ur) j j v (Zsigma a ur i j ((1, j) :: v)
        (Zcross a ((-1, j) :: ur) i j v f)) -
      Zunit a ur j ((1, i) :: (1, j) :: (-1, j) :: v)
        (KLRAlgebra.divDiff (Q j i)
          (P a ((-1, j) :: ur) ((1, j) :: (1, i) :: (1, j) :: (-1, j) :: v))
          (Zdot a ((-1, j) :: ur) j ((1, i) :: (1, j) :: (-1, j) :: v))
          (Zdot a ((1, j) :: (-1, j) :: ur) i ((1, j) :: (-1, j) :: v))
          (Zdot a ((1, i) :: (1, j) :: (-1, j) :: ur) j ((-1, j) :: v))
          (Zcounit a ((1, i) :: (1, j) :: (-1, j) :: ur) j v f)) := by
  have hb := Zcross_braid (Q := Q) a ((-1, j) :: ur) j i ((-1, j) :: v)
    (Zcounit a ((1, i) :: (1, j) :: (-1, j) :: ur) j v f)
  rw [Zsigma_Zsigma, ← sw_unit_cross_0, eq_sub_of_add_eq hb.symm, map_sub, sw_cross_counit_0,
    ← Zsigma_Zsigma]

/-- The braid relation for two strands `E_i` and a strand `F_i` when `Q_ii = 0`:
`(τ_ii F_i) ; (E_i σ_ii) ; (σ_ii E_i) = (E_i σ_ii) ; (σ_ii E_i) ; (F_i τ_ii)`. -/
theorem Zcross_Zsigma_Zsigma_self [HasCoreRel α Q R] (hQ₀ : ∀ i, Q i i = 0) (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i i ((-1, i) :: v) (Zsigma a ((1, i) :: ur) i i v
        (Zsigma a ur i i ((1, i) :: v) f)) =
      Zsigma a ((1, i) :: ur) i i v (Zsigma a ur i i ((1, i) :: v)
        (Zcross a ((-1, i) :: ur) i i v f)) := by
  rw [Zcross_Zsigma_Zsigma, hQ₀]
  simp [KLRAlgebra.divDiff]

/-- A unit and a counit of `j` around dots on the strands `E_j E_i E_j`: the dots on the two
strands `E_j` move to the counit and to the unit, the dots on `E_i` to the front. -/
theorem Zunit_Zdots_Zcounit (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (r s q : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur j ((1, i) :: (1, j) :: (-1, j) :: v)
        ((Zdot a ((-1, j) :: ur) j ((1, i) :: (1, j) :: (-1, j) :: v) ^ r)
          ((Zdot a ((1, i) :: (1, j) :: (-1, j) :: ur) j ((-1, j) :: v) ^ s)
            ((Zdot a ((1, j) :: (-1, j) :: ur) i ((1, j) :: (-1, j) :: v) ^ q)
              (Zcounit a ((1, i) :: (1, j) :: (-1, j) :: ur) j v f)))) =
      (Zdot a ur i ((1, j) :: (-1, j) :: v) ^ q) ((Zdot a ((1, i) :: ur) j ((-1, j) :: v) ^ s)
        (Zcounit a ((1, i) :: ur) j v (Zunit a ur j ((1, i) :: v)
          ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ r) f)))) := by
  rw [sw_dots_dots_1, sw_dots_dots_0, sw_dots_counit_1, sw_unit_dots_1, sw_unit_dots_0,
    sw_unit_counit_1, ← sw_dots_dots_0]

/-- The braid relation for strands `E_i`, `E_j` and a strand `F_j`, with the difference of the
two sides written out: a monomial `u^p v^q` of `Q_ji` contributes the composites
`x_i^q ; (E_i x_j^s F_j) ; (E_i ε_j) ; (η_j E_i) ; (F_j x_j^r E_i)` with `r + s = p - 1`. -/
theorem Zcross_Zsigma_Zsigma' [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j ((-1, j) :: v) (Zsigma a ((1, j) :: ur) i j v
        (Zsigma a ur j j ((1, i) :: v) f)) =
      Zsigma a ((1, i) :: ur) j j v (Zsigma a ur i j ((1, j) :: v)
        (Zcross a ((-1, j) :: ur) i j v f)) -
      ∑ m ∈ (Q j i).support, (Q j i).coeff m • ∑ r ∈ Finset.range (m 0),
        (Zdot a ur i ((1, j) :: (-1, j) :: v) ^ m 1)
          ((Zdot a ((1, i) :: ur) j ((-1, j) :: v) ^ (m 0 - 1 - r))
            (Zcounit a ((1, i) :: ur) j v (Zunit a ur j ((1, i) :: v)
              ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ r) f)))) := by
  rw [Zcross_Zsigma_Zsigma]
  congr 1
  simp only [KLRAlgebra.divDiff, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Zunit_P a _ _ _ _ _ (by simp), Zunit_Zdots_Zcounit]

/-- The square of a crossing for a symmetric `Q`, with the dot on the first strand for the first
variable: `τ_ij ; τ_ji = Q_ij(x₁, x₂)`. -/
theorem Zcross_Zcross_of_symm [HasCoreRel α Q R]
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j v (Zcross a ur j i v f) =
      KLRAlgebra.evalTwo (Q i j) (P a ur ((1, i) :: (1, j) :: v)) (Zdot a ur i ((1, j) :: v))
        (Zdot a ((1, i) :: ur) j v) f := by
  rw [Zcross_Zcross, hQsymm i j, KLRAlgebra.evalTwo_rename_swap]
  exact LinearMap.ext fun g => sw_dot_dot_0 a ur i j v g

/-- For a symmetric `Q` and `i ≠ j`, a dotted counit of `j` on the left of a strand `E_i`,
pulled through `E_i` by `τ_ij` and `σ_ij`, is the polynomial `Q_ij` in the dots of `E_i E_j`
followed by the dotted counit on the right of `E_i`: the composite
`(τ_ij F_j) ; (E_j σ_ij) ; (x_j^n F_j E_i) ; (ε_j E_i)` is
`Q_ij(x_i, x_j) ; (E_i x_j^n F_j) ; (E_i ε_j)`. -/
theorem Zcross_Zsigma_Zdots_Zcounit [HasCoreRel α Q R]
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I)) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j ((-1, j) :: v) (Zsigma a ((1, j) :: ur) i j v
        ((Zdot a ur j ((-1, j) :: (1, i) :: v) ^ n) (Zcounit a ur j ((1, i) :: v) f))) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        (Zdot a ur i ((1, j) :: (-1, j) :: v) ^ m 0)
          ((Zdot a ((1, i) :: ur) j ((-1, j) :: v) ^ (n + m 1))
            (Zcounit a ((1, i) :: ur) j v f)) := by
  rw [← sw_dots_sigma_0, Zsigma_Zcounit, ← Zdots_Zcross_of_ne' a ur hij,
    Zcross_Zcross_of_symm hQsymm]
  simp only [KLRAlgebra.evalTwo, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [P_Zdot_pow a _ _ _ _ _ (by simp), P_Zdot_pow a _ _ _ _ _ (by simp),
    P_Zcounit a _ _ _ _ _ (by simp), ← sw_dots_dots_0, pow_apply_pow]

/-- For a symmetric `Q` and `i ≠ j`, a dotted unit of `j` on the right of a strand `E_i`,
pulled through `E_i` by `σ_ij` and `τ_ij`, is the dotted unit on the left of `E_i` followed by
the polynomial `Q_ji` in the dots of `E_j E_i`: the composite
`(E_i η_j) ; (E_i F_j x_j^n) ; (σ_ij E_j) ; (F_j τ_ij)` is
`(η_j E_i) ; (F_j x_j^n E_i) ; (F_j Q_ji(x_j, x_i))`. -/
theorem Zunit_Zdots_Zsigma_Zcross [HasCoreRel α Q R]
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I)) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ((1, i) :: ur) j v ((Zdot a ((-1, j) :: (1, i) :: ur) j v ^ n)
        (Zsigma a ur i j ((1, j) :: v) (Zcross a ((-1, j) :: ur) i j v f))) =
      ∑ m ∈ (Q j i).support, (Q j i).coeff m •
        Zunit a ur j ((1, i) :: v) ((Zdot a ((-1, j) :: ur) j ((1, i) :: v) ^ (n + m 0))
          ((Zdot a ((1, j) :: (-1, j) :: ur) i v ^ m 1) f)) := by
  rw [← sw_sigma_dots_0, Zunit_Zsigma, ← Zdots_Zcross_of_ne a _ hij.symm,
    Zcross_Zcross_of_symm hQsymm]
  simp only [KLRAlgebra.evalTwo, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← P_Zdot_pow a _ _ _ _ _ (by simp), Zunit_P a _ _ _ _ _ (by simp), pow_apply_pow]

end KacMoody
