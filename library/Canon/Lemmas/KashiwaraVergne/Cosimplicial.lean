import Canon.KashiwaraVergne.Solution
import Canon.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.Tder
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# Tuples of series: degrees, brackets, cofaces and Lie series of tuples

The vocabulary of the proof of the theorem of Alekseev and Torossian on the existence of
symmetric solutions of the Kashiwara–Vergne problem. A tangential derivation of the algebra of
noncommutative formal series in `n` variables is given by a tuple of `n` series; this file
defines, for such tuples,

* `KV.Ass.homPart K X d`, `KV.Ass.homComp d`: the series that are homogeneous of degree `d`, and
  the part of degree `d` of a series;
* `KV.tupleDegGE K n m`, `KV.tupleHom K n d`, `KV.homTuple d`: the tuples whose members start in
  degree `m`, the tuples whose members are homogeneous of degree `d`, and the part of degree `d`
  of a tuple;
* `KV.tbr a b`: the tuple of the commutator of the tangential derivations of `a` and `b`;
* `KV.insLin s`: the map `KV.ins s` as a linear map, and the differentials `KV.dTwo`,
  `KV.dThree` of the source, alternating sums of the coface maps from two to three and from
  three to four strands; `KV.piTwo`, the functional `π` of the source on tuples in three
  variables;
* `KV.tr.map T`: the map induced on the spaces `tr` by a linear map of series that preserves
  the span of `1` and the commutators;
* `KV.commWord`, `KV.bracketWord`: iterated commutators in a ring, and iterated brackets of
  tuples, along a word;
* `KV.lieEval Λ c`: the value of a Lie series `Λ` at a family `c` of tuples, computed in the Lie
  algebra of tuples, and `KV.bch a b`, the Campbell–Hausdorff series of two tuples;
* `KV.rTuple K`, `KV.tTuple K`: the tuples `r = (y, 0)` and `t = (y, x)` in two variables.
-/

namespace KV

variable {K : Type*} [Field K] {X Y : Type*}

/-! ### Homogeneous series and tuples -/

variable (K X) in
/-- The series that are homogeneous of degree `d`: all their terms of degree `e ≠ d` vanish. -/
noncomputable def Ass.homPart (d : ℕ) : Submodule K (Ass K X) :=
  ⨅ e : {e : ℕ // e ≠ d},
    LinearMap.ker (GradedCompletion.component (FreeAlgebra.gradedPart K X) e.1)

/-- A series is homogeneous of degree `d` when its terms of degree `e ≠ d` vanish. -/
theorem Ass.mem_homPart_iff {d : ℕ} {f : Ass K X} :
    f ∈ Ass.homPart K X d ↔
      ∀ e, e ≠ d → GradedCompletion.component (FreeAlgebra.gradedPart K X) e f = 0 := by
  simp [Ass.homPart, Submodule.mem_iInf]

/-- The part of degree `d` of a series, as a series. -/
noncomputable def Ass.homComp (d : ℕ) : Ass K X →ₗ[K] Ass K X :=
  (FreeAlgebra.lift K (Ass.gen : X → Ass K X)).toLinearMap ∘ₗ
    GradedCompletion.component (FreeAlgebra.gradedPart K X) d

variable (K) in
/-- The tuples of series in `n` variables all of whose members have no term of degree below
`m`. -/
noncomputable def tupleDegGE (n m : ℕ) : Submodule K (Fin n → Ass K (Fin n)) :=
  ⨅ k, (GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) m).comap (LinearMap.proj k)

/-- A tuple lies in `KV.tupleDegGE K n m` when all its members start in degree `m`. -/
theorem mem_tupleDegGE_iff {n m : ℕ} {a : Fin n → Ass K (Fin n)} :
    a ∈ tupleDegGE K n m ↔
      ∀ k, a k ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) m := by
  simp [tupleDegGE, Submodule.mem_iInf]

variable (K) in
/-- The tuples of series in `n` variables all of whose members are homogeneous of degree `d`:
the tangential derivations that are homogeneous of degree `d`. -/
noncomputable def tupleHom (n d : ℕ) : Submodule K (Fin n → Ass K (Fin n)) :=
  ⨅ k, (Ass.homPart K (Fin n) d).comap (LinearMap.proj k)

/-- A tuple lies in `KV.tupleHom K n d` when all its members are homogeneous of degree `d`. -/
theorem mem_tupleHom_iff {n d : ℕ} {a : Fin n → Ass K (Fin n)} :
    a ∈ tupleHom K n d ↔ ∀ k, a k ∈ Ass.homPart K (Fin n) d := by
  simp [tupleHom, Submodule.mem_iInf]

/-- The part of degree `d` of a tuple of series: the tuple of the parts of degree `d`. -/
noncomputable def homTuple {n : ℕ} (d : ℕ) :
    (Fin n → Ass K (Fin n)) →ₗ[K] (Fin n → Ass K (Fin n)) :=
  LinearMap.pi fun k => Ass.homComp d ∘ₗ LinearMap.proj k

/-- The members of the part of degree `d` of a tuple. -/
@[simp]
theorem homTuple_apply {n : ℕ} (d : ℕ) (a : Fin n → Ass K (Fin n)) (k : Fin n) :
    homTuple d a k = Ass.homComp d (a k) :=
  rfl

/-! ### The bracket of tuples -/

/-- The bracket of two tuples of series: the tuple `c` with
`c_k = u(b_k) - v(a_k) + [a_k, b_k]`, where `u`, `v` are the tangential derivations of `a`,
`b`. It is the tuple of the commutator `[u, v]` (`KV.tupleDer_mul_sub_mul`). -/
noncomputable def tbr {n : ℕ} (a b : Fin n → Ass K (Fin n)) : Fin n → Ass K (Fin n) :=
  fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)

/-- The commutator of two tangential derivations is the tangential derivation of the bracket
of their tuples. -/
theorem tupleDer_tbr {n : ℕ} (a b : Fin n → Ass K (Fin n)) :
    tupleDer (tbr a b) = tupleDer a * tupleDer b - tupleDer b * tupleDer a :=
  (tupleDer_mul_sub_mul a b).symm

/-- The bracket of two tuples in `KV.tder K n` lies in `KV.tder K n`. -/
theorem tbr_mem_tder {n : ℕ} {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (hb : b ∈ tder K n) : tbr a b ∈ tder K n :=
  bracket_mem_tder ha hb

/-! ### Cofaces and the differentials -/

/-- The map `KV.ins s` of tuples, as a linear map. -/
noncomputable def insLin {m n : ℕ} (s : Fin n → Option (Fin m)) :
    (Fin m → Ass K (Fin m)) →ₗ[K] (Fin n → Ass K (Fin n)) where
  toFun := ins s
  map_add' a b := by
    funext i
    cases h : s i <;> simp [ins, h]
  map_smul' c a := by
    funext i
    cases h : s i <;> simp [ins, h]

/-- `KV.insLin s` is `KV.ins s`. -/
@[simp]
theorem insLin_apply {m n : ℕ} (s : Fin n → Option (Fin m)) (a : Fin m → Ass K (Fin m)) :
    insLin s a = ins s a :=
  rfl

/-- `KV.ins s` is additive. -/
theorem ins_add {m n : ℕ} (s : Fin n → Option (Fin m)) (a b : Fin m → Ass K (Fin m)) :
    ins s (a + b) = ins s a + ins s b :=
  map_add (insLin (K := K) s) a b

/-- `KV.ins s` commutes with differences. -/
theorem ins_sub {m n : ℕ} (s : Fin n → Option (Fin m)) (a b : Fin m → Ass K (Fin m)) :
    ins s (a - b) = ins s a - ins s b :=
  map_sub (insLin (K := K) s) a b

/-- `KV.ins s` commutes with negation. -/
theorem ins_neg {m n : ℕ} (s : Fin n → Option (Fin m)) (a : Fin m → Ass K (Fin m)) :
    ins s (-a) = -ins s a :=
  map_neg (insLin (K := K) s) a

/-- `KV.ins s` commutes with scalar multiplication. -/
theorem ins_smul {m n : ℕ} (s : Fin n → Option (Fin m)) (c : K) (a : Fin m → Ass K (Fin m)) :
    ins s (c • a) = c • ins s a :=
  map_smul (insLin (K := K) s) c a

/-- `KV.ins s` sends the zero tuple to the zero tuple. -/
theorem ins_zero {m n : ℕ} (s : Fin n → Option (Fin m)) :
    ins s (0 : Fin m → Ass K (Fin m)) = 0 :=
  map_zero (insLin (K := K) s)

/-- The differential `d u = u^{2,3} - u^{12,3} + u^{1,23} - u^{1,2}` from tuples in two
variables to tuples in three variables. -/
noncomputable def dTwo : (Fin 2 → Ass K (Fin 2)) →ₗ[K] (Fin 3 → Ass K (Fin 3)) :=
  insLin (K := K) (m := 2) (n := 3) ![none, some 0, some 1] -
    insLin (K := K) (m := 2) (n := 3) ![some 0, some 0, some 1] +
    insLin (K := K) (m := 2) (n := 3) ![some 0, some 1, some 1] -
    insLin (K := K) (m := 2) (n := 3) ![some 0, some 1, none]

/-- The value of the differential on a tuple in two variables. -/
theorem dTwo_apply (u : Fin 2 → Ass K (Fin 2)) :
    dTwo u = ins ![none, some 0, some 1] u - ins ![some 0, some 0, some 1] u +
      ins ![some 0, some 1, some 1] u - ins ![some 0, some 1, none] u :=
  rfl

/-- The differential `d φ = φ^{2,3,4} - φ^{12,3,4} + φ^{1,23,4} - φ^{1,2,34} + φ^{1,2,3}` from
tuples in three variables to tuples in four variables. -/
noncomputable def dThree : (Fin 3 → Ass K (Fin 3)) →ₗ[K] (Fin 4 → Ass K (Fin 4)) :=
  insLin (K := K) (m := 3) (n := 4) ![none, some 0, some 1, some 2] -
    insLin (K := K) (m := 3) (n := 4) ![some 0, some 0, some 1, some 2] +
    insLin (K := K) (m := 3) (n := 4) ![some 0, some 1, some 1, some 2] -
    insLin (K := K) (m := 3) (n := 4) ![some 0, some 1, some 2, some 2] +
    insLin (K := K) (m := 3) (n := 4) ![some 0, some 1, some 2, none]

/-- The value of the differential on a tuple in three variables. -/
theorem dThree_apply (φ : Fin 3 → Ass K (Fin 3)) :
    dThree φ = ins ![none, some 0, some 1, some 2] φ - ins ![some 0, some 0, some 1, some 2] φ +
      ins ![some 0, some 1, some 1, some 2] φ - ins ![some 0, some 1, some 2, some 2] φ +
      ins ![some 0, some 1, some 2, none] φ :=
  rfl

/-- The functional `π` on tuples in three variables: on the tuple
`(α [y, z], β [z, x], γ [x, y])` it takes the value `α + β + γ`. -/
noncomputable def piTwo : (Fin 3 → Ass K (Fin 3)) →ₗ[K] K :=
  (Ass.coeff ([1, 2] : List (Fin 3))).comp (LinearMap.proj (0 : Fin 3)) +
    (Ass.coeff ([2, 0] : List (Fin 3))).comp (LinearMap.proj (1 : Fin 3)) +
    (Ass.coeff ([0, 1] : List (Fin 3))).comp (LinearMap.proj (2 : Fin 3))

/-- The value of `π` on a tuple. -/
theorem piTwo_apply (φ : Fin 3 → Ass K (Fin 3)) :
    piTwo φ = Ass.coeff [1, 2] (φ 0) + Ass.coeff [2, 0] (φ 1) + Ass.coeff [0, 1] (φ 2) :=
  rfl

/-! ### Maps induced on `tr` -/

/-- The linear map on `tr` induced by a linear map on series that kills `1` and the
commutators. -/
noncomputable def tr.lift {M : Type*} [AddCommGroup M] [Module K M] (φ : Ass K X →ₗ[K] M)
    (h : trKer K X ≤ LinearMap.ker φ) : tr K X →ₗ[K] M :=
  (trKer K X).liftQ φ h

/-- The induced map sends the class of `f` to `φ f`. -/
@[simp]
theorem tr.lift_mk {M : Type*} [AddCommGroup M] [Module K M] (φ : Ass K X →ₗ[K] M)
    (h : trKer K X ≤ LinearMap.ker φ) (f : Ass K X) : tr.lift φ h (tr.mk f) = φ f :=
  Submodule.liftQ_apply _ _ _

/-- The map induced on the spaces `tr` by a linear map `T` of series that sends the span of `1`
and the commutators into the span of `1` and the commutators, for instance an algebra map or a
derivation; the zero map for other `T`. -/
noncomputable def tr.map (T : Ass K X →ₗ[K] Ass K Y) : tr K X →ₗ[K] tr K Y :=
  open Classical in
  if h : trKer K X ≤ LinearMap.ker (tr.mk ∘ₗ T) then tr.lift (tr.mk ∘ₗ T) h else 0

/-- The induced map on `tr` sends the class of `f` to the class of `T f`. -/
theorem tr.map_mk {T : Ass K X →ₗ[K] Ass K Y} (h : trKer K X ≤ LinearMap.ker (tr.mk ∘ₗ T))
    (f : Ass K X) : tr.map T (tr.mk f) = tr.mk (T f) := by
  rw [tr.map, dif_pos h, tr.lift_mk, LinearMap.comp_apply]

/-! ### Iterated brackets and Lie series of tuples -/

/-- The iterated commutator `[⋯[[N y₁, N y₂], N y₃], ⋯, N y_d]` in a ring along a word
`y₁ y₂ ⋯ y_d`; zero for the empty word. -/
def commWord {R : Type*} [Ring R] (N : Y → R) : List Y → R
  | [] => 0
  | y :: w => w.foldl (fun acc z => acc * N z - N z * acc) (N y)

/-- The iterated bracket `[⋯[[c y₁, c y₂], c y₃], ⋯, c y_d]` of tuples along a word
`y₁ y₂ ⋯ y_d`; zero for the empty word. -/
noncomputable def bracketWord {n : ℕ} (c : Y → Fin n → Ass K (Fin n)) :
    List Y → Fin n → Ass K (Fin n)
  | [] => 0
  | y :: w => w.foldl (fun acc z => tbr acc (c z)) (c y)

/-- The value `Λ(c)` of a Lie series `Λ` in the letters `Y` at a family `c` of tuples of series
without constant terms, computed in the Lie algebra of tuples: by the theorem of Dynkin, Specht
and Wever the term of degree `d` of `Λ` is `1 / d` times the sum over the words `w` of length
`d` of the coefficient of `w` times the iterated bracket along `w`; these are summed over
`d`. -/
noncomputable def lieEval [Fintype Y] {n : ℕ} (Λ : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) :
    Fin n → Ass K (Fin n) :=
  fun k => Ass.sum fun d => (d : K)⁻¹ •
    ∑ w : Fin d → Y, Ass.coeff (List.ofFn w) Λ • bracketWord c (List.ofFn w) k

/-- The Campbell–Hausdorff series `ch(a, b)` of two tuples of series, computed in the Lie
algebra of tuples: for tuples in `KV.tder K n` its tangential automorphism is the composite
`exp a ∘ exp b`. -/
noncomputable def bch [CharZero K] {n : ℕ} (a b : Fin n → Ass K (Fin n)) :
    Fin n → Ass K (Fin n) :=
  lieEval (ch (Ass.gen 0) (Ass.gen 1) : Ass K (Fin 2)) ![a, b]

variable (K) in
/-- The tuple `r = (y, 0)` in two variables. -/
noncomputable def rTuple : Fin 2 → Ass K (Fin 2) :=
  ![Ass.gen 1, 0]

variable (K) in
/-- The tuple `t = (y, x)` in two variables. -/
noncomputable def tTuple : Fin 2 → Ass K (Fin 2) :=
  ![Ass.gen 1, Ass.gen 0]

end KV
