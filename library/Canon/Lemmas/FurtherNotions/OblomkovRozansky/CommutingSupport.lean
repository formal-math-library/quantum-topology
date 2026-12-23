/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FrameChange
import Canon.OblomkovRozansky.ClosureFunctor
import Canon.OblomkovRozansky.CommutingSupport

/-!
# The homology of a closure lives on the commuting locus

Along a curve on which the potential is affine its slope has a homotopy for the fibre differential.
On the closure these slopes give the entries of `[X, Y]`, and, after the homotopies are made to
commute with the torus, also those of the commutator of the moved triple.  A function with such a
homotopy differs from a null-homotopic operator on the invariant cochains by an operator raising
the degree of forms, so one of its powers kills the homology.

## Main results

* `OblomkovRozansky.exists_pow_smul_homology_eq_zero`: functions with a homotopy act nilpotently.
* `OblomkovRozansky.isSupportedOnCommutingLocus_closureComplex`: the support of a closure.
* `OblomkovRozansky.PeriodicComplex.IsSupportedOnCommutingLocus.of_iso`: the support depends only on
  the class in the derived category.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky

open FreeTriple (functions entry evalAt)

/-- If `f` differs from a null-homotopic map by a map whose `N`th power is zero, then `f ^ N`
kills the homology. -/
theorem pow_smul_endomorphismHomology_eq_zero {A M : Type} [CommRing A] [AddCommGroup M]
    [Module A M] {d H : Module.End A M} (hd : ∀ m, d (d m) = 0) {f : A} {N : ℕ}
    (hN : (f • (1 : Module.End A M) - (d * H + H * d)) ^ N = 0) (x : EndomorphismHomology d) :
    f ^ N • x = 0 := by
  set E : Module.End A M := f • 1 - (d * H + H * d) with hE
  have key : ∀ k m, d m = 0 → d ((E ^ k) m) = 0 ∧ ∃ u, d u = f ^ k • m - (E ^ k) m := by
    intro k m hm
    induction k with
    | zero => exact ⟨by simpa using hm, 0, by simp⟩
    | succ k ih =>
      obtain ⟨h, u, hu⟩ := ih
      have hEv : E ((E ^ k) m) = f • (E ^ k) m - d (H ((E ^ k) m)) := by
        show f • (E ^ k) m - (d (H ((E ^ k) m)) + H (d ((E ^ k) m))) = _
        rw [h, map_zero, add_zero]
      rw [pow_succ' E, Module.End.mul_apply, hEv]
      refine ⟨by simp [h, hd], f • u + H ((E ^ k) m), ?_⟩
      rw [map_add, map_smul, hu, smul_sub, smul_smul, ← pow_succ']
      abel
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨-, u, hu⟩ := key N m hm
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨u, ?_⟩
  show d u = f ^ N • m
  rw [hu, hN]
  simp

variable {n : ℕ}

/-- The element of the torus with the diagonal of `b`. -/
def borelTorus (z : ClosurePoint n) : StrongGroup Unit n 1 :=
  ((), fun _ i => borelEntry i z.b, 1)

/-- The torus acting on a point divides the diagonal part. -/
theorem borelTorus_smul (t : Fin 1 → Fin n → ℂˣ) (z : ClosurePoint n) :
    borelTorus (strongIncl Unit n 1 ((), t, 1) • z) = borelTorus z * ((), t, 1)⁻¹ := by
  refine Prod.ext rfl (Prod.ext (funext fun k => funext fun i => ?_) (by simp [borelTorus]))
  obtain rfl : k = 0 := Subsingleton.elim _ _
  show borelEntry i (z.b * (borelDiag (t 0))⁻¹) = borelEntry i z.b * (t 0 i)⁻¹
  rw [map_mul, map_inv]
  congr 2
  exact Units.ext (Matrix.diagonal_apply_eq _ _)

/-- The diagonal part, as an element of the group, is regular together with its inverse. -/
theorem comp_borelTorus_mem {a : EquivGroup Unit n 1 → ℂ}
    (ha : a ∈ equivGroupRing unitFunctions n 1) :
    (fun z => a (strongIncl Unit n 1 (borelTorus z))) ∈ closureRing n ∧
      (fun z => a (strongIncl Unit n 1 (borelTorus z))⁻¹) ∈ closureRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · exact ⟨Subalgebra.algebraMap_mem _ (c ()), Subalgebra.algebraMap_mem _ (c ())⟩
    · rcases eq_or_ne p.2.1 p.2.2 with h | h
      · refine ⟨?_, ?_⟩
        · convert b_mem_closureRing p.2.1 p.2.1 using 1
          funext z
          simp [strongIncl, borelTorus, borelEntry, h]
        · convert bInv_mem_closureRing p.2.1 using 1
          funext z
          simp [strongIncl, borelTorus, borelEntry, h, ← map_inv]
      · refine ⟨?_, ?_⟩ <;>
          simp [strongIncl, borelTorus, h, ← map_inv, ← Pi.zero_def]
    · refine ⟨?_, ?_⟩
      · convert bInv_mem_closureRing p.2 using 1
        funext z
        simp [strongIncl, borelTorus, borelEntry]
      · convert b_mem_closureRing p.2 p.2 using 1
        funext z
        simp [strongIncl, borelTorus, borelEntry, ← map_inv]
    · rcases hy with rfl | rfl | rfl | rfl <;>
        simp [strongIncl, borelTorus, ← Pi.one_def]
  | algebraMap c => exact ⟨Subalgebra.algebraMap_mem _ c, Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩

/-- A homotopy of a function invariant under the torus can be chosen to commute with the torus:
read it in the frame of the diagonal of `b`. -/
theorem exists_torus_homotopy (Q : MixedFactorization (closureSpace n) fun _ => 0)
    {a : ClosurePoint n → ℂ} (ha : ∀ t z, a (strongIncl Unit n 1 ((), t, 1) • z) = a z)
    (h : Q.IsNullScalar a) :
    ∃ L : ClosurePoint n → Module.End ℂ Q.carrier,
      (∀ w, (fun z => L z w) ∈ regularMaps (closureSpace n).ring Q.carrier) ∧
      (∀ t z w, L (strongIncl Unit n 1 ((), t, 1) • z) (Q.rep (strongIncl Unit n 1 ((), t, 1)) w) =
        Q.rep (strongIncl Unit n 1 ((), t, 1)) (L z w)) ∧
      ∀ z w, Q.diff ∅ z (L z w) + L z (Q.diff ∅ z w) = a z • w := by
  obtain ⟨L, hreg, -, hsum⟩ := h
  let g : ClosurePoint n → EquivGroup Unit n 1 := fun z => strongIncl Unit n 1 (borelTorus z)
  refine ⟨fun z => Q.rep (g z)⁻¹ ∘ₗ L (g z • z) ∘ₗ Q.rep (g z), fun w => ?_, fun t z w => ?_,
    fun z w => ?_⟩
  · have h₁ : (fun z => Q.rep (g z) w) ∈ regularMaps (closureSpace n).ring Q.carrier :=
      comp_mem_regularMaps g (fun _ hc => (comp_borelTorus_mem hc).1) (Q.rational w)
    have h₂ : ∀ v, (fun z => Q.rep (g z)⁻¹ v) ∈ regularMaps (closureSpace n).ring Q.carrier :=
      fun v => comp_mem_regularMaps (fun z => (g z)⁻¹)
        (fun _ hc => (comp_borelTorus_mem hc).2) (Q.rational v)
    suffices h₃ : ∀ v, (fun z => L (g z • z) v) ∈ regularMaps (closureSpace n).ring Q.carrier from
      apply_mem_regularMaps (S := closureSpace n) (L := fun z => Q.rep (g z)⁻¹) h₂
        (apply_mem_regularMaps (S := closureSpace n) (L := fun z => L (g z • z)) h₃ h₁)
    refine fun v => comp_mem_regularMaps (fun z => g z • z) (fun c hc => ?_) (hreg v)
    have hc' := (closureSpace n).regular_smul c hc
    suffices ∀ u ∈ prodRing (equivGroupRing unitFunctions n 1) (closureRing n),
        (fun z => u (g z, z)) ∈ closureRing n from this _ hc'
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      exacts [(comp_borelTorus_mem he).1, he]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · have hg : g (strongIncl Unit n 1 ((), t, 1) • z) =
        g z * (strongIncl Unit n 1 ((), t, 1))⁻¹ := by
      show strongIncl Unit n 1 (borelTorus _) = _
      rw [borelTorus_smul, map_mul, map_inv]
    simp only [LinearMap.comp_apply]
    rw [hg, ← mul_smul, inv_mul_cancel_right, ← Module.End.mul_apply (Q.rep _) (Q.rep _) w,
      ← map_mul, inv_mul_cancel_right, _root_.mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  · have hd : ∀ u, Q.diff ∅ (g z • z) (Q.rep (g z) u) = Q.rep (g z) (Q.diff ∅ z u) := fun u =>
      (Q.homogeneous.equivariant (borelTorus z) ∅ z u).trans (by simp [borelTorus, g])
    refine Function.LeftInverse.injective (Q.rep.inv_self_apply (g z)) ?_
    simp only [LinearMap.comp_apply]
    rw [map_add, ← hd, Q.rep.self_inv_apply, Q.rep.self_inv_apply, ← hd, hsum, map_smul,
      show a (g z • z) = a z from ha _ z]

variable (P : MixedFactorization (restrictedSpace n) fun _ => 0)

/-- A power of a function of the moved triple with a homotopy kills the homology of the
invariants. -/
theorem exists_pow_smul_homology_eq_zero (f : functions n)
    (hf : (elementPullback P).IsNullScalar fun z => (f : FreeTriple n → ℂ) (moved z)) :
    ∃ N, ∀ x : (invariantComplex P).Homology, f ^ N • x = 0 := by
  obtain ⟨L, hreg, hequiv, hsum⟩ := exists_torus_homotopy (elementPullback P) (fun t z => by
    rw [moved_smul, show scalingPart n (strongIncl Unit n 1 ((), t, 1)) = 1 from rfl, one_smul]) hf
  let H : Module.End (functions n) (invariantSections P) :=
    { toFun := fun m => ⟨fun T z => (-1 : ℂ) ^ T.card • L z (m.1 T z),
        fun T => Submodule.smul_mem _ ((-1 : ℂ) ^ T.card) (apply_mem_regularMaps hreg (m.2.1 T)),
        fun t => funext fun T => funext fun z => by
          have hm := congrFun (congrFun (m.2.2 t) T) z
          show (monomialWeight Unit T ((), t, 1) : ℂ) •
            (elementPullback P).rep (strongIncl Unit n 1 ((), t, 1))
              ((-1 : ℂ) ^ T.card • L ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z)
                (m.1 T ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z))) = _
          rw [map_smul, ← hequiv, smul_inv_smul, smul_comm, ← map_smul]
          exact congrArg (fun v => (-1 : ℂ) ^ T.card • L z v) hm⟩
      map_add' := fun m m' => Subtype.ext (funext fun T => funext fun z => by
        show (-1 : ℂ) ^ T.card • L z (m.1 T z + m'.1 T z) = _
        rw [map_add, smul_add]
        rfl)
      map_smul' := fun c m => Subtype.ext (funext fun T => funext fun z => by
        show (-1 : ℂ) ^ T.card • L z ((c : FreeTriple n → ℂ) (moved z) • m.1 T z) =
          (c : FreeTriple n → ℂ) (moved z) • (-1 : ℂ) ^ T.card • L z (m.1 T z)
        rw [map_smul, smul_comm]) }
  let D : Module.End (functions n) (invariantSections P) := (invariantComplex P).differential
  let E : Module.End (functions n) (invariantSections P) := f • 1 - (D * H + H * D)
  have hE : ∀ k (m : invariantSections P) U, U.card < k → ((E ^ k) m).1 U = 0 := by
    intro k m
    induction k with
    | zero => exact fun U hU => absurd hU (Nat.not_lt_zero _)
    | succ k ih =>
      intro U hU
      funext z
      rw [pow_succ', Module.End.mul_apply]
      set v := (E ^ k) m
      have hv : ∀ V : Finset (Root n 1), V.card < U.card → v.1 V = 0 := fun V hV =>
        ih V (hV.trans_le (Nat.le_of_lt_succ hU))
      show (f : FreeTriple n → ℂ) (moved z) • v.1 U z -
        ((elementPullback P).total (H v).1 U z +
          (-1 : ℂ) ^ U.card • L z ((elementPullback P).total v.1 U z)) = 0
      rw [(elementPullback P).total_apply_of_lower hv,
        (elementPullback P).total_apply_of_lower (m := (H v).1) fun V hV => funext fun z => by
          show (-1 : ℂ) ^ V.card • L z (v.1 V z) = 0
          rw [hv V hV]
          simp]
      show _ - ((-1 : ℂ) ^ U.card •
        (elementPullback P).diff ∅ z ((-1 : ℂ) ^ U.card • L z (v.1 U z)) + _) = 0
      rw [map_smul, map_smul, smul_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        one_smul, one_smul, hsum, sub_self]
  refine ⟨Fintype.card (Root n 1) + 1, pow_smul_endomorphismHomology_eq_zero
    (invariantComplex P).differential_differential (H := H) ?_⟩
  exact LinearMap.ext fun m => Subtype.ext (funext fun U =>
    hE _ m U (Nat.lt_succ_of_le U.card_le_univ))

variable (X : MixedFactorization (configurationSpace n 2) (potential n))

/-- Homotopies on `𝒳_2` restrict to the closure. -/
theorem isNullScalar_closure {e : ConfigPoint n 2 → ℂ} (h : X.IsNullScalar e) :
    (restrictToClosureObj X).IsNullScalar fun z => e (closurePoint z) := by
  obtain ⟨L, hreg, -, hsum⟩ := h
  refine EquivariantFactorization.isNullScalar_of_trivial (fun z => L (closurePoint z))
    (fun w => comp_mem_regularMaps closurePoint (fun _ => comp_closurePoint_mem) (hreg w))
    fun z w => ?_
  have hd : restrictField X.diff ∅ z = X.diff ∅ (closurePoint z) := by
    simp [restrictField, BorelSpace.mergeField, mergeForms, splitRoots]
  show restrictField X.diff ∅ z _ + L (closurePoint z) (restrictField X.diff ∅ z w) = _
  rw [hd]
  exact hsum _ w

/-- The elementary matrix `1 + t E_{ji}`. -/
def shear {i j : Fin n} (h : i < j) (t : ℂ) : GL (Fin n) ℂ :=
  ⟨transvection j i t, transvection j i (-t),
    by rw [transvection_mul_transvection_same _ _ h.ne']; simp,
    by rw [transvection_mul_transvection_same _ _ h.ne']; simp⟩

/-- The trace along the shear, corrected at `(j, j)`, is affine in the parameter. -/
theorem trace_shear {i j : Fin n} (h : i < j) (t : ℂ) (M Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : Y j j = 0) :
    ((M + (t * M i j) • Matrix.single j j 1) *
        ((shear h t).val * Y * ((shear h t)⁻¹).val)).trace =
      (M * Y).trace + t * (Y * M - M * Y) i j := by
  set E : Matrix (Fin n) (Fin n) ℂ := Matrix.single j i 1
  have hW : (shear h t).val * Y * ((shear h t)⁻¹).val =
      Y + t • (E * Y - Y * E) - (t * t * Y i j) • E := by
    have hEE : E * Y * E = Y i j • E := by
      simp [E, Matrix.single_mul_mul_single, Matrix.smul_single]
    show transvection j i t * Y * transvection j i (-t) = _
    rw [transvection, transvection, show Matrix.single j i t = t • E by simp [E],
      show Matrix.single j i (-t) = -(t • E) by simp [E, Matrix.single_neg]]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hEE, smul_sub]
    module
  have h₁ : (M * (E * Y)).trace = (Y * M) i j ∧ (M * (Y * E)).trace = (M * Y) i j := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.trace_mul_comm M, Matrix.mul_assoc E Y M, Matrix.trace_single_mul, one_smul]
    · rw [← Matrix.mul_assoc M Y E, Matrix.trace_mul_single]
      simp
  have h₂ : (M * E).trace = M i j := by simp [E, Matrix.trace_mul_single]
  have h₃ : (Y + t • (E * Y - Y * E) - (t * t * Y i j) • E) j j = t * Y i j := by
    simp [E, hY, h.ne, h.ne']
  rw [hW, add_mul, trace_add, Matrix.smul_mul, trace_smul, Matrix.trace_single_mul, h₃]
  simp only [mul_sub, mul_add, Matrix.mul_smul, trace_sub, trace_add, trace_smul, h₁.1, h₁.2, h₂,
    smul_eq_mul, one_mul, Matrix.sub_apply]
  ring

/-- The upper entries of `[Y', X]` have homotopies on the closure. -/
theorem isNullScalar_bracket {i j : Fin n} (h : i < j) :
    (restrictToClosureObj X).IsNullScalar fun z =>
      (z.Y' * z.triple.X - z.triple.X * z.Y') i j := by
  let M : ConfigPoint n 2 → Matrix (Fin n) (Fin n) ℂ := fun x =>
    ((x.g 0)⁻¹).val * x.X * (x.g 0).val
  let K : ConfigPoint n 2 → Matrix (Fin n) (Fin n) ℂ := fun x =>
    (x.g 1).val * x.Y 1 * ((x.g 1)⁻¹).val
  let c : ℂ → ConfigPoint n 2 → ConfigPoint n 2 := fun t x =>
    ⟨x.X + (t * M x i j) • ((x.g 0).val * Matrix.single j j 1 * ((x.g 0)⁻¹).val),
      Function.update x.g 0 (x.g 0 * shear h t), x.Y, x.Y_strict⟩
  have hM : ∀ p q, (fun x => M x p q) ∈ configRing n 2 :=
    matrixMul_mem (matrixMul_mem (gInv_mem_configRing 0) X_mem_configRing) (g_mem_configRing 0)
  have key : X.IsNullScalar fun x =>
      (x.Y 0 * M x - M x * x.Y 0) i j -
        M x i j * (((x.g 0)⁻¹).val * K x * (x.g 0).val) j j := by
    refine isNullScalar_configCurve X c (fun x => ?_) (fun g t x => ?_) (fun a ha => ?_)
      fun t x => ?_
    · refine ConfigPoint.ext ?_ ?_ rfl
      · simp [c]
      · have : shear h 0 = 1 := Units.ext (by simp [shear])
        simp [c, this]
    · have hg : M (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • x) = M x := by
        simp [M, smul_X, smul_g, Matrix.mul_inv_rev, Matrix.mul_assoc]
      refine ConfigPoint.ext ?_ ?_ rfl
      · simp [c, hg, smul_X, smul_g, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      · funext k
        fin_cases k <;> simp [c, smul_g, mul_assoc]
    · induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨l, rfl⟩) | ⟨q, rfl⟩
        · convert add_mem (snd_mem_prodRing (R := polyRing) (X_mem_configRing q.1 q.2))
            (mul_mem (mul_mem (fst_mem_prodRing (R' := configRing n 2) id_mem_polyRing)
              (snd_mem_prodRing (R := polyRing) (hM i j)))
              (snd_mem_prodRing (R := polyRing) (matrixMul_mem
                (matrixMul_mem (g_mem_configRing (n := n) (ℓ := 2) 0)
                  fun p p' => (configRing n 2).algebraMap_mem (Matrix.single j j (1 : ℂ) p p'))
                (gInv_mem_configRing 0) q.1 q.2))) using 1
          funext p
          simp [c]
        · by_cases hq : q.1 = 0
          · convert add_mem (snd_mem_prodRing (R := polyRing) (g_mem_configRing 0 q.2.1 q.2.2))
              (mul_mem (fst_mem_prodRing (R' := configRing n 2) id_mem_polyRing)
                (snd_mem_prodRing (R := polyRing) (matrixMul_mem
                  (g_mem_configRing (n := n) (ℓ := 2) 0)
                  (fun p p' => (configRing n 2).algebraMap_mem (Matrix.single j i (1 : ℂ) p p'))
                  q.2.1 q.2.2))) using 1
            funext p
            show (Function.update p.2.g 0 (p.2.g 0 * shear h p.1) q.1).val q.2.1 q.2.2 = _
            rw [hq, Function.update_self]
            show ((p.2.g 0).val * (1 + Matrix.single j i p.1)) q.2.1 q.2.2 = _
            rw [mul_add, mul_one, show Matrix.single j i p.1 = p.1 • Matrix.single j i 1 by simp,
              Matrix.mul_smul]
            rfl
          · convert snd_mem_prodRing (R := polyRing) (g_mem_configRing q.1 q.2.1 q.2.2) using 1
            funext p
            simp [c, hq]
        · convert snd_mem_prodRing (R := polyRing) (detInv_mem_configRing l) using 1
          funext p
          by_cases hl : l = 0 <;> simp [c, hl, shear, det_transvection_of_ne _ _ h.ne']
        · exact snd_mem_prodRing (Y_mem_configRing q.1 q.2.1 q.2.2)
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · have hX : x.X = (x.g 0).val * M x * ((x.g 0)⁻¹).val := by simp [M, Matrix.mul_assoc]
      have h₁ : ((c t x).X * ((x.g 0 * shear h t).val * x.Y 0 *
          ((x.g 0 * shear h t)⁻¹).val)).trace =
            (x.X * ((x.g 0).val * x.Y 0 * ((x.g 0)⁻¹).val)).trace +
              t * (x.Y 0 * M x - M x * x.Y 0) i j := by
        have e₁ : ∀ A B : Matrix (Fin n) (Fin n) ℂ, ((x.g 0).val * A * ((x.g 0)⁻¹).val *
            ((x.g 0).val * B * ((x.g 0)⁻¹).val)).trace = (A * B).trace := fun A B => by
          rw [show (x.g 0).val * A * ((x.g 0)⁻¹).val * ((x.g 0).val * B * ((x.g 0)⁻¹).val) =
              (x.g 0).val * (A * B) * ((x.g 0)⁻¹).val by simp [Matrix.mul_assoc],
            Matrix.trace_units_conj]
        rw [show (c t x).X = (x.g 0).val * (M x + (t * M x i j) • Matrix.single j j 1) *
              ((x.g 0)⁻¹).val by
            conv_lhs => simp only [c]; rw [hX]
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul],
          show (x.g 0 * shear h t).val * x.Y 0 * ((x.g 0 * shear h t)⁻¹).val =
              (x.g 0).val * ((shear h t).val * x.Y 0 * ((shear h t)⁻¹).val) * ((x.g 0)⁻¹).val by
            simp [Matrix.mul_assoc],
          hX, e₁, e₁, trace_shear h t _ _ (x.Y_strict 0 j j le_rfl)]
      have h₂ : ((c t x).X * K x).trace = (x.X * K x).trace +
          t * M x i j * (((x.g 0)⁻¹).val * K x * (x.g 0).val) j j := by
        simp only [c]
        rw [add_mul, trace_add, Matrix.smul_mul, trace_smul,
          Matrix.trace_mul_comm (_ * _ * _) (K x),
          trace_mul_conj_single, smul_eq_mul]
      simp only [potential, Matrix.mul_sub, trace_sub]
      show ((c t x).X * ((Function.update x.g 0 (x.g 0 * shear h t) 0).val * x.Y 0 *
            ((Function.update x.g 0 (x.g 0 * shear h t) 0)⁻¹).val)).trace -
          ((c t x).X * ((Function.update x.g 0 (x.g 0 * shear h t) 1).val * x.Y 1 *
            ((Function.update x.g 0 (x.g 0 * shear h t) 1)⁻¹).val)).trace =
        (x.X * ((x.g 0).val * x.Y 0 * ((x.g 0)⁻¹).val)).trace - (x.X * K x).trace + t * _
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), h₁, h₂]
      ring
  convert isNullScalar_closure X key using 1
  funext z
  simp [M, K, closurePoint, z.triple.strictlyUpper le_rfl]

/-- The entries of `[X, Y]` have homotopies on the closure. -/
theorem isNullScalar_commutator (i j : Fin n) :
    (restrictToClosureObj X).IsNullScalar fun z =>
      (z.triple.X * z.triple.Y - z.triple.Y * z.triple.X) i j := by
  let P := restrictToClosureObj X
  have hG : ∀ a b, P.IsNullScalar fun z => (z.Y' - z.triple.Y) a b := fun a b => by
    convert isNullScalar_closure X (isNullScalar_frameGap_self X 0 b a) using 1
    funext z
    simp [frameGap, closurePoint]
  have hB : P.IsNullScalar fun z => (z.Y' * z.triple.X - z.triple.X * z.Y') i j := by
    rcases lt_or_ge i j with h | h
    · exact isNullScalar_bracket X h
    · convert EquivariantFactorization.isNullScalar_zero (P := P) using 1
      funext z
      have h₁ : ∀ k, z.Y' i k * z.triple.X k j = 0 := fun k => by
        rcases le_or_gt k i with hk | hk
        · simp [z.Y'_strict i k hk]
        · simp [z.triple.upper (show j < k from h.trans_lt hk)]
      have h₂ : ∀ k, z.triple.X i k * z.Y' k j = 0 := fun k => by
        rcases lt_or_ge k i with hk | hk
        · simp [z.triple.upper hk]
        · simp [z.Y'_strict k j (h.trans hk)]
      simp [Matrix.mul_apply, h₁, h₂]
  have hX : ∀ a b, (fun z : RestrictedPoint n => z.triple.X a b) ∈ (restrictedSpace n).ring :=
    fun a b => triple_mem_restrictedRing (entry 0 a b).2
  have h1 : ∀ a b, (fun _ : RestrictedPoint n => (1 : Matrix (Fin n) (Fin n) ℂ) a b) ∈
      (restrictedSpace n).ring := fun a b => Subalgebra.algebraMap_mem _ _
  have hneg : (-1 : RestrictedPoint n → ℂ) ∈ (restrictedSpace n).ring := neg_mem (one_mem _)
  convert ((hB.mul hneg).add
    ((EquivariantFactorization.isNullScalar_mul_mul hX h1 hG i j).mul hneg)).add
    (EquivariantFactorization.isNullScalar_mul_mul h1 hX hG i j) using 1
  funext z
  simp [Matrix.mul_sub, Matrix.sub_mul]

/-- The homology of every closure is supported on the commuting locus. -/
theorem isSupportedOnCommutingLocus_closureComplex :
    (closureComplex X).IsSupportedOnCommutingLocus := by
  intro p _ hne x
  obtain ⟨i, j, hij⟩ : ∃ i j, (p.X * p.Y) i j ≠ (p.Y * p.X) i j := by
    by_contra! h
    exact hne (Matrix.ext h)
  let f : functions n := ∑ k, (entry 0 i k * entry 1 k j - entry 1 i k * entry 0 k j)
  have hf : ∀ q : FreeTriple n, (f : FreeTriple n → ℂ) q = (q.X * q.Y - q.Y * q.X) i j :=
    fun q => by
    simp [f, Finset.sum_apply, Matrix.mul_apply]
    rfl
  obtain ⟨N, hN⟩ := exists_pow_smul_homology_eq_zero (restrictToClosureObj X) f (by
    have hb : ∀ a b, (fun z : ClosurePoint n => (z.b : GL (Fin n) ℂ).val a b) ∈
        (closureSpace n).ring := b_mem_closureRing
    have hb' : ∀ a b, (fun z : ClosurePoint n => ((z.b : GL (Fin n) ℂ)⁻¹).val a b) ∈
        (closureSpace n).ring := fun a b => by
      simpa [Matrix.coe_units_inv] using matrixInv_mem (S := (closureSpace n).ring) hb (by
        convert Subalgebra.prod_mem (closureRing n) (t := Finset.univ)
          (fun (k : Fin n) _ => bInv_mem_closureRing k) using 1
        funext z
        simp [Matrix.det_of_isUpperTriangular z.b.2, Finset.prod_inv_distrib]) a b
    convert EquivariantFactorization.isNullScalar_mul_mul
      (M := elementPullback (restrictToClosureObj X)) hb hb'
      (fun a b => (isNullScalar_commutator X a b).pullback (forgetElement n)) i j using 1
    funext z
    rw [hf, show (moved z).X = (z.b : GL (Fin n) ℂ).val * z.point.triple.X *
        ((z.b : GL (Fin n) ℂ)⁻¹).val by
      show FreeTriple.pairFactor (pointElement z) 0 •
        conj (FreeTriple.matrixPart (pointElement z)) z.point.triple.pair 0 = _
      simp [pointElement, FreeTriple.pairFactor, FreeTriple.pair, conj],
      show (moved z).Y = (z.b : GL (Fin n) ℂ).val * z.point.triple.Y *
        ((z.b : GL (Fin n) ℂ)⁻¹).val by
      show FreeTriple.pairFactor (pointElement z) 1 •
        conj (FreeTriple.matrixPart (pointElement z)) z.point.triple.pair 1 = _
      simp [pointElement, FreeTriple.pairFactor, FreeTriple.pair, conj]]
    simp [forgetElement, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc])
  have hu : f ^ N ∈ nonvanishing p := by
    show IsUnit (evalAt p (f ^ N))
    rw [map_pow]
    simpa [evalAt, hf] using (sub_ne_zero.2 hij).isUnit.pow N
  induction x using LocalizedModule.induction_on with
  | _ m s =>
    rw [← LocalizedModule.zero_mk (S := nonvanishing p) s, LocalizedModule.mk_eq]
    exact ⟨⟨f ^ N, hu⟩, (hN _).trans (hN _).symm⟩

open CategoryTheory in
/-- The support of the homology depends only on the class in the derived category. -/
theorem PeriodicComplex.IsSupportedOnCommutingLocus.of_iso {n : ℕ} {P Q : PeriodicComplex n}
    (h : Q.IsSupportedOnCommutingLocus)
    (e : (stableQuasiIsos n).Q.obj P ≅ (stableQuasiIsos n).Q.obj Q) :
    P.IsSupportedOnCommutingLocus := fun p hp hne x => by
  let F : PeriodicComplex n ⥤ Type :=
    { obj := fun P => LocalizedModule (nonvanishing p) P.Homology
      map := fun f => ↾(fun z => LocalizedModule.map (nonvanishing p) (homologyMap f) z)
      map_id := fun P => by
        ext z
        induction z using LocalizedModule.induction_on with
        | h a s =>
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          exact LocalizedModule.map_mk _ _ _ _
      map_comp := fun f g => by
        ext z
        change LocalizedModule.map (nonvanishing p) (homologyMap (f ≫ g)) z =
          LocalizedModule.map (nonvanishing p) (homologyMap g)
            (LocalizedModule.map (nonvanishing p) (homologyMap f) z)
        induction z using LocalizedModule.induction_on with
        | h a s =>
          rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          rfl }
  have hF : (stableQuasiIsos n).IsInvertedBy F := fun _ _ f hf =>
    (isIso_iff_bijective _).2 (hf p hp)
  let i := ((Localization.Construction.lift F hF).mapIso e).toEquiv
  exact i.injective (a₂ := (0 : LocalizedModule (nonvanishing p) P.Homology))
    ((h p hp hne _).trans (h p hp hne _).symm)

end OblomkovRozansky
