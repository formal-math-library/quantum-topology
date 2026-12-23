import Canon.Associator.Drinfeld
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoChords

/-!
# Lie polynomials and infinitesimal braids over an algebra over the rational numbers

Over a commutative `ℚ`-algebra the homogeneous Lie polynomials are the homogeneous primitive
polynomials, and the Drinfeld–Kohno Lie algebra embeds into the horizontal chord diagrams. Both
facts follow from the right-normed bracketing, which multiplies a homogeneous Lie element by its
degree.

## Main statements

* `Published.Links.GrothendieckTeichmuller.freeComul_toFreeAlgebra`,
  `Published.Links.GrothendieckTeichmuller.exists_toFreeAlgebra_eq`.
* `Published.Links.GrothendieckTeichmuller.toChords_injective`.
-/

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published.Links.GrothendieckTeichmuller

open FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-! ### Primitive polynomials -/

/-- The polynomial of a Lie element is primitive. -/
theorem freeComul_toFreeAlgebra (u : FreeLieAlgebra R X) :
    Associator.freeComul R X (toFreeAlgebra R X u) =
      toFreeAlgebra R X u ⊗ₜ[R] 1 + 1 ⊗ₜ[R] toFreeAlgebra R X u := by
  let S : LieSubalgebra R (FreeLieAlgebra R X) :=
    { LinearMap.eqLocus ((Associator.freeComul R X).toLinearMap ∘ₗ (toFreeAlgebra R X).toLinearMap)
        ((Algebra.TensorProduct.includeLeft.toLinearMap +
          Algebra.TensorProduct.includeRight.toLinearMap) ∘ₗ (toFreeAlgebra R X).toLinearMap) with
      lie_mem' := fun {a b} ha hb => by
        change Associator.freeComul R X (toFreeAlgebra R X a) =
          toFreeAlgebra R X a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] toFreeAlgebra R X a at ha
        change Associator.freeComul R X (toFreeAlgebra R X b) =
          toFreeAlgebra R X b ⊗ₜ[R] 1 + 1 ⊗ₜ[R] toFreeAlgebra R X b at hb
        change Associator.freeComul R X (toFreeAlgebra R X ⁅a, b⁆) =
          toFreeAlgebra R X ⁅a, b⁆ ⊗ₜ[R] 1 + 1 ⊗ₜ[R] toFreeAlgebra R X ⁅a, b⁆
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, ha, hb]
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          sub_tmul, tmul_sub]
        abel }
  have hS : S = ⊤ := eq_top_of_forall_of_mem fun x => by
    change Associator.freeComul R X (toFreeAlgebra R X (of R x)) =
      toFreeAlgebra R X (of R x) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] toFreeAlgebra R X (of R x)
    simp [toFreeAlgebra, Associator.freeComul]
  have hu : u ∈ S := hS ▸ LieSubalgebra.mem_top u
  exact hu

variable (R X) in
/-- The product of the right-normed bracketing of the first factor with the second factor. -/
noncomputable def dynkinMul : FreeAlgebra R X ⊗[R] FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  LinearMap.mul' R _ ∘ₗ TensorProduct.map ((toFreeAlgebra R X).toLinearMap ∘ₗ dynkin R X) .id

variable (R X) in
/-- The product of the constant term of the first factor with the second factor. -/
noncomputable def constantMul : FreeAlgebra R X ⊗[R] FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
  Algebra.TensorProduct.lift ((Algebra.ofId R _).comp FreeAlgebra.algebraMapInv) (AlgHom.id R _)
    fun a b => Algebra.commutes (FreeAlgebra.algebraMapInv a) b

/-- The value at a pure tensor. -/
theorem dynkinMul_tmul (a b : FreeAlgebra R X) :
    dynkinMul R X (a ⊗ₜ b) = toFreeAlgebra R X (dynkin R X a) * b := by
  simp [dynkinMul]

/-- The value at a pure tensor. -/
theorem constantMul_tmul (a b : FreeAlgebra R X) :
    constantMul R X (a ⊗ₜ b) = FreeAlgebra.algebraMapInv a • b := by
  rw [Algebra.smul_def]
  exact Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- The right-normed bracketing of a product with a variable. -/
theorem dynkin_ι_mul (x : X) (a : FreeAlgebra R X) :
    dynkin R X (FreeAlgebra.ι R x * a) =
      ⁅of R x, dynkin R X a⁆ + FreeAlgebra.algebraMapInv a • of R x := by
  have h : toFreeAlgebra R X (of R x) = FreeAlgebra.ι R x := lift_of_apply _ _
  rw [dynkin_mul, ← h, adjointRep_toFreeAlgebra, LieAlgebra.ad_apply, dynkin_toFreeAlgebra_of]

/-- Multiplication with the coproduct of a variable. -/
theorem dynkinMul_ι_mul (x : X) (z : FreeAlgebra R X ⊗[R] FreeAlgebra R X) :
    dynkinMul R X (Associator.freeComul R X (FreeAlgebra.ι R x) * z) =
      FreeAlgebra.ι R x * (dynkinMul R X z + constantMul R X z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, map_add, map_add, ha, hb]; noncomm_ring
  | tmul a b =>
    have h : toFreeAlgebra R X (of R x) = FreeAlgebra.ι R x := lift_of_apply _ _
    simp only [Associator.freeComul, FreeAlgebra.lift_ι_apply, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add, dynkinMul_tmul, constantMul_tmul,
      dynkin_ι_mul, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_smul, h,
      smul_mul_assoc, mul_smul_comm, mul_add, sub_mul, mul_assoc]
    abel

/-- The product of the constant terms of the coproduct with the other factors is the polynomial. -/
theorem constantMul_freeComul (a : FreeAlgebra R X) :
    constantMul R X (Associator.freeComul R X a) = a := by
  have h : (constantMul R X).comp (Associator.freeComul R X) = AlgHom.id R _ :=
    FreeAlgebra.hom_ext (funext fun x => by
      simp [Associator.freeComul, constantMul_tmul, FreeAlgebra.algebraMapInv])
  exact DFunLike.congr_fun h a

/-- A homogeneous polynomial of degree `d` is multiplied by `d`. -/
theorem dynkinMul_freeComul {d : ℕ} {a : FreeAlgebra R X}
    (ha : a ∈ FreeAlgebra.gradedPart R X d) :
    dynkinMul R X (Associator.freeComul R X a) = d • a := by
  rw [FreeAlgebra.gradedPart] at ha
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, Algebra.TensorProduct.one_def,
      dynkinMul_tmul]
    simp [dynkin_apply]
  | add a b i _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
  | mem_mul m hm i a _ ih =>
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨x, rfl⟩ := hm
      rw [map_mul, dynkinMul_ι_mul, ih, constantMul_freeComul, mul_add, mul_smul_comm, succ_nsmul]
    | zero => simp
    | add p q _ _ hp hq => rw [add_mul, map_add, map_add, hp, hq, smul_add]
    | smul r p _ hp => rw [smul_mul_assoc, map_smul, map_smul, hp, smul_comm]

/-- A homogeneous polynomial of positive degree has no constant term. -/
theorem algebraMapInv_eq_zero {d : ℕ} {a : FreeAlgebra R X}
    (ha : a ∈ FreeAlgebra.gradedPart R X (d + 1)) : FreeAlgebra.algebraMapInv a = 0 := by
  rw [FreeAlgebra.gradedPart, pow_succ'] at ha
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem m hm b _ =>
    rw [map_mul]
    induction hm using Submodule.span_induction with
    | mem m hm => obtain ⟨x, rfl⟩ := hm; simp [FreeAlgebra.algebraMapInv]
    | zero => simp
    | add p q _ _ hp hq => rw [map_add, add_mul, hp, hq, add_zero]
    | smul r p _ hp => rw [map_smul, smul_mul_assoc, hp, smul_zero]
  | add p _ q _ hp hq => rw [map_add, hp, hq, add_zero]

/-- The right-normed bracketing keeps the degree. -/
theorem dynkin_mem_gradedPart {d : ℕ} {a : FreeAlgebra R X}
    (ha : a ∈ FreeAlgebra.gradedPart R X d) : dynkin R X a ∈ gradedPart R X d := by
  rw [FreeAlgebra.gradedPart] at ha
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    simp [dynkin_apply]
  | add a b i _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem_mul m hm i a ha ih =>
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨x, rfl⟩ := hm
      rw [dynkin_ι_mul]
      refine add_mem ?_ ?_
      · rw [Nat.succ_eq_add_one, add_comm]
        exact lie_mem_gradedPart (of_mem_gradedPart_one x) ih
      · cases i with
        | zero => exact Submodule.smul_mem _ _ (of_mem_gradedPart_one x)
        | succ i => rw [algebraMapInv_eq_zero (d := i) ha, zero_smul]; exact zero_mem _
    | zero => simp
    | add p q _ _ hp hq => rw [add_mul, map_add]; exact add_mem hp hq
    | smul r p _ hp => rw [smul_mul_assoc, map_smul]; exact Submodule.smul_mem _ r hp

/-- A positive integer has an inverse in a `ℚ`-algebra. -/
theorem exists_mul_natCast_eq_one (R : Type*) [CommRing R] [Algebra ℚ R] {d : ℕ} (hd : d ≠ 0) :
    ∃ r : R, r * d = 1 :=
  ⟨algebraMap ℚ R (d : ℚ)⁻¹, by
    rw [← map_natCast (algebraMap ℚ R) d, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hd),
      map_one]⟩

/-- In a module over a `ℚ`-algebra multiplication with a positive integer is injective. -/
theorem eq_zero_of_nsmul_eq_zero (R : Type*) [CommRing R] [Algebra ℚ R] {M : Type*}
    [AddCommGroup M] [Module R M] {d : ℕ} (hd : d ≠ 0) {x : M} (h : d • x = 0) : x = 0 := by
  obtain ⟨r, hr⟩ := exists_mul_natCast_eq_one R hd
  rw [← one_smul R x, ← hr, mul_smul, Nat.cast_smul_eq_nsmul, h, smul_zero]

/-- **Friedrichs' criterion**: over a commutative `ℚ`-algebra a homogeneous primitive polynomial
of positive degree `d` is the polynomial of a Lie element of degree `d`. -/
theorem exists_toFreeAlgebra_eq [Algebra ℚ R] {d : ℕ} (hd : d ≠ 0) {a : FreeAlgebra R X}
    (ha : a ∈ FreeAlgebra.gradedPart R X d)
    (h : Associator.freeComul R X a = a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] a) :
    ∃ u ∈ gradedPart R X d, toFreeAlgebra R X u = a := by
  have e := dynkinMul_freeComul ha
  have h1 : dynkin R X 1 = 0 := by simp [dynkin_apply]
  rw [h, map_add, dynkinMul_tmul, dynkinMul_tmul, mul_one, h1, map_zero, zero_mul, add_zero] at e
  obtain ⟨r, hr⟩ := exists_mul_natCast_eq_one R hd
  refine ⟨r • dynkin R X a, Submodule.smul_mem _ _ (dynkin_mem_gradedPart ha), ?_⟩
  rw [map_smul, e, ← Nat.cast_smul_eq_nsmul R, smul_smul, hr, one_smul]

/-- A linear map that respects two gradings and is injective in each degree is injective. -/
theorem injective_of_gradedPart {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {f : M →ₗ[R] N} {A : ℕ → Submodule R M} {B : ℕ → Submodule R N}
    (hA : ⨆ d, A d = ⊤) (hB : iSupIndep B) (hAB : ∀ d, ∀ a ∈ A d, f a ∈ B d)
    (h0 : ∀ d, ∀ a ∈ A d, f a = 0 → a = 0) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ a).1
    (hA ▸ Submodule.mem_top : a ∈ ⨆ d, A d)
  rw [Finsupp.sum, map_sum] at ha
  exact Finset.sum_eq_zero fun d hd => h0 d _ (hg d)
    ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero B).1 hB g.support (fun d => f (g d))
      (fun d _ => hAB d _ (hg d)) ha d hd)

/-- Over a commutative `ℚ`-algebra the free Lie algebra embeds into the noncommutative
polynomials. -/
theorem toFreeAlgebra_injective [Algebra ℚ R] : Function.Injective (toFreeAlgebra R X) := by
  refine injective_of_gradedPart (f := (toFreeAlgebra R X).toLinearMap) iSup_gradedPart
    FreeAlgebra.iSupIndep_gradedPart (fun d a ha => toFreeAlgebra_mem_gradedPart ha)
    fun d a ha h => ?_
  rcases eq_or_ne d 0 with rfl | hd
  · rwa [gradedPart_zero, Submodule.mem_bot] at ha
  · refine eq_zero_of_nsmul_eq_zero R hd ?_
    rw [← dynkin_toFreeAlgebra_of_mem ha]
    exact (congrArg (dynkin R X) h).trans (map_zero _)

/-! ### Infinitesimal braids -/

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

variable {n : ℕ}

variable (R) in
/-- The action of a Lie element `a` on pairs of a Lie element and a scalar that sends `(b, c)` to
`(⁅a, b⁆ + c • a, 0)`. -/
noncomputable def bracketOperator (a : DrinfeldKohnoLieAlgebra R n) :
    Module.End R (DrinfeldKohnoLieAlgebra R n × R) :=
  ((LieAlgebra.ad R (DrinfeldKohnoLieAlgebra R n) a).coprod
    (LinearMap.toSpanSingleton R (DrinfeldKohnoLieAlgebra R n) a)).prod 0

/-- The value of the action. -/
theorem bracketOperator_apply (a b : DrinfeldKohnoLieAlgebra R n) (c : R) :
    bracketOperator R a (b, c) = (⁅a, b⁆ + c • a, 0) := by
  simp [bracketOperator]

/-- Commuting Lie elements act by commuting operators. -/
theorem bracketOperator_mul_comm {a b : DrinfeldKohnoLieAlgebra R n} (h : ⁅a, b⁆ = 0) :
    bracketOperator R a * bracketOperator R b = bracketOperator R b * bracketOperator R a := by
  have h' : ⁅b, a⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  refine LinearMap.ext fun ⟨x, c⟩ => ?_
  simp only [Module.End.mul_apply, bracketOperator_apply, lie_add, lie_smul, h, h', smul_zero,
    add_zero, zero_smul, leibniz_lie a b x, zero_lie, zero_add]

variable (R n) in
/-- The action of the horizontal chord diagrams in which each chord acts as its Lie element. -/
noncomputable def bracketRep :
    HorizontalAlgebra R n →ₐ[R] Module.End R (DrinfeldKohnoLieAlgebra R n × R) :=
  HorizontalAlgebra.liftFamily (fun i j => bracketOperator R (genFamily R i j))
    (fun i j => by rw [genFamily_comm])
    (fun i j l hij hil hjl => by
      have h : bracketOperator R (genFamily R i l) + bracketOperator R (genFamily R j l) =
          bracketOperator R (genFamily R i l + genFamily R j l) :=
        LinearMap.ext fun ⟨x, c⟩ => by
          simp only [LinearMap.add_apply, bracketOperator_apply, add_lie, smul_add,
            Prod.mk_add_mk, add_zero]
          congr 1
          abel
      rw [h]
      exact bracketOperator_mul_comm (lie_genFamily_add R i j l hij hil hjl))
    (fun i j l m hij hlm hil him hjl hjm =>
      bracketOperator_mul_comm (lie_genFamily_of_disjoint R i j l m hij hlm hil him hjl hjm))

/-- A Lie monomial of degree `d` sends `(b, c)` to its bracket with `b` plus `c d` times itself. -/
theorem bracketRep_monomial (m : FreeMagma (Chord n)) (b : DrinfeldKohnoLieAlgebra R n) (c : R) :
    bracketRep R n (toChords R n (mk R (monomial R (Chord n) m))) (b, c) =
      (⁅mk R (monomial R (Chord n) m), b⁆ + c • m.length • mk R (monomial R (Chord n) m), 0) := by
  induction m using FreeMagma.recOnMul generalizing b c with
  | ih1 x =>
    obtain ⟨i, j, h, rfl⟩ := x.exists_eq_mk
    change bracketRep R n (toChords R n (gen R i j h)) (b, c) =
      (⁅gen R i j h, b⁆ + c • 1 • gen R i j h, 0)
    rw [toChords_gen, bracketRep, HorizontalAlgebra.liftFamily_chord, bracketOperator_apply,
      genFamily_of_ne R h, one_smul]
  | ih2 u v hu hv =>
    rw [monomial_mul, LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub,
      map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hu, hv,
      hu, hv]
    set U := mk R (monomial R (Chord n) u)
    set V := mk R (monomial R (Chord n) v)
    change _ = (_ + c • (u.length + v.length) • _, _)
    simp only [zero_smul, add_zero, lie_add, lie_smul, lie_nsmul, Prod.mk_sub_mk, sub_zero]
    congr 1
    rw [leibniz_lie U V b, ← lie_skew V U]
    module

/-- An element of degree `d` sends `(0, 1)` to `d` times itself. -/
theorem bracketRep_toChords {d : ℕ} {a : DrinfeldKohnoLieAlgebra R n}
    (ha : a ∈ DrinfeldKohnoLieAlgebra.gradedPart R n d) :
    bracketRep R n (toChords R n a) (0, 1) = (d • a, 0) := by
  obtain ⟨x, hx, rfl⟩ := ha
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl, rfl⟩ := hx
    refine (bracketRep_monomial m 0 1).trans ?_
    rw [lie_zero, zero_add, one_smul]
    rfl
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero, Prod.mk_zero_zero]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, hx, hy, smul_add, Prod.mk_add_mk, add_zero]
  | smul r x _ hx =>
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, hx, Prod.smul_mk, smul_zero, smul_comm]

/-- Over a commutative `ℚ`-algebra the Drinfeld–Kohno Lie algebra embeds into the horizontal chord
diagrams. -/
theorem toChords_injective [Algebra ℚ R] : Function.Injective (toChords R n) := by
  refine injective_of_gradedPart (f := (toChords R n).toLinearMap)
    (DrinfeldKohnoLieAlgebra.iSup_gradedPart R)
    (DirectSum.Decomposition.isInternal (HorizontalAlgebra.gradedPart R n)).submodule_iSupIndep
    (fun d a ha => toChords_mem_gradedPart R ha) fun d a ha h => ?_
  have e := bracketRep_toChords ha
  replace h : toChords R n a = 0 := h
  rw [h, map_zero, LinearMap.zero_apply, Prod.zero_eq_mk] at e
  rcases eq_or_ne d 0 with rfl | hd
  · rwa [DrinfeldKohnoLieAlgebra.gradedPart, FreeLieAlgebra.gradedPart_zero, Submodule.map_bot,
      Submodule.mem_bot] at ha
  · exact eq_zero_of_nsmul_eq_zero R hd (Prod.ext_iff.1 e).1.symm

end Published.Links.GrothendieckTeichmuller
