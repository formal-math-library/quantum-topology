/-
The elements of Aiston and Morton go to the Schur functions under multiplicative traces.
-/
import Canon.Lemmas.Hecke.BlockTrace
import Canon.Lemmas.Hecke.Seminormal.SchurTrace
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.TuraevAssembly
import Canon.SymmetricFunction.Schur

/-!
# Traces on the skein algebras of braids and Schur functions

Let `τ n` be linear maps on the skein algebras of braids over a field, constant on products in
either order, with values in a module with an associative commutative product with unit, that
multiply when a positive cycle is added beside a braid; the closure in the annulus is such a
family.  Let `Q_μ` be the value at the normalised element of Aiston and Morton of `μ`.  Then a
multiplicative linear map from the symmetric functions that sends `h_k` to `Q_(k)` sends the
determinant of Jacobi and Trudi of every size to `Q_μ`.

## Main results

* `Homfly.apply_jacobiTrudi_eq`: the image of every Jacobi–Trudi determinant.
* `Homfly.exists_map_complete`: such a map exists.
-/

open Equiv Finset HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace Homfly

variable {K : Type*} [Field K] {x : Kˣ} (s : Kˣ) {z : K}
  (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) {C : Type*} [AddCommGroup C] [Module K C]

/-- The identification with the Hecke algebra commutes with adding strands after. -/
theorem heckeToSkein_incl {m n : ℕ} (h : m ≤ n)
    (y : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m) :
    heckeToSkein x s hz n (incl _ _ h y) = SkeinAlgebra.castHom x z h (heckeToSkein x s hz m y) := by
  have e : (heckeToSkein x s hz n).toAlgHom.comp (incl _ _ h) =
      (SkeinAlgebra.castHom x z h).comp (heckeToSkein x s hz m).toAlgHom :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, incl_T, heckeToSkein_T, map_smul,
        SkeinAlgebra.castHom_ofBraid, SkeinAlgebra.castBraid, Braid.BraidGroup.lift_σ]
  exact DFunLike.congr_fun e y

/-- An ascending word goes to a multiple of the positive cycle. -/
theorem heckeToSkein_cw (m p : ℕ) :
    heckeToSkein x s hz (m + 1) (Induced.cw m p) =
      ((x⁻¹ * s : Kˣ) : K) ^ (m - p) •
        SkeinAlgebra.ofBraid _ z (SkeinAlgebra.cycleBraid m p) := by
  have e : List.range' p (m - p) = ((List.finRange m).drop p).map Fin.val := by
    rw [List.map_drop, List.map_coe_finRange_eq_range, List.range_eq_range', List.drop_range']
    simp
  rw [Induced.cw, SkeinAlgebra.cycleBraid, e, List.map_map, map_list_prod, map_list_prod,
    List.map_map, List.map_map, show m - p = ((List.finRange m).drop p).length by simp,
    ← List.prod_map_smul_const]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Induced.gen_of_lt i.isLt, Fin.eta, heckeToSkein_T]

variable {μC : C →ₗ[K] C →ₗ[K] C} {e : C} {a : ℕ → C}
  (hassoc : ∀ p q r, μC (μC p q) r = μC p (μC q r)) (hcomm : ∀ p q, μC p q = μC q p)
  (hone : ∀ p, μC e p = p)
  (τ : ∀ n, SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n →ₗ[K] C) (hτ0 : τ 0 1 = e)
  (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) = μC (τ p (SkeinAlgebra.ofBraid _ _ β)) (a (m - p)))

include hblock in
/-- The rule for added cycles on the Hecke algebra. -/
theorem apply_heckeToSkein_cw (p m : ℕ) (hp : p ≤ m)
    (y : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) p) :
    τ (m + 1) (heckeToSkein x s hz (m + 1)
        (incl _ _ (hp.trans (Nat.le_succ m)) y * Induced.cw m p)) =
      μC (τ p (heckeToSkein x s hz p y))
        (((x⁻¹ * s : Kˣ) : K) ^ (m - p) • a (m - p)) := by
  rw [map_mul, heckeToSkein_incl, heckeToSkein_cw, mul_smul_comm, map_smul, map_smul]
  refine congrArg _ (LinearMap.congr_fun (SkeinAlgebra.linearMap_ext x z
    (f := (τ (m + 1)).comp ((LinearMap.mulRight K
      (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.cycleBraid m p))).comp
        (SkeinAlgebra.castHom x z (hp.trans (Nat.le_succ m))).toLinearMap))
    (g := (μC.flip (a (m - p))).comp (τ p)) fun β => ?_) _)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, SkeinAlgebra.castHom_ofBraid,
    LinearMap.mulRight_apply, ← map_mul, LinearMap.flip_apply]
  exact hblock p m hp β

include hassoc hcomm hone hτ0 htr hblock in
/-- **Multiplicative traces carry Jacobi–Trudi determinants to the values at the elements of
Aiston and Morton.** -/
theorem apply_jacobiTrudi_eq [CharZero K] (hs : Transcendental ℤ (s : K))
    (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) {f : MvPolynomial ℕ K →ₗ[K] C}
    (hmul : ∀ p q, f (p * q) = μC (f p) (f q)) (hf1 : f 1 = e)
    (hX : ∀ (j : ℕ) (ν : YoungDiagram) (α : K),
      (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) →
      braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
        α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) →
      f (MvPolynomial.X j) =
        α⁻¹ • τ _ (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν)))
    (μ : YoungDiagram) {α : K}
    (hα : braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ) *
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ) =
        α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ))
    (N : ℕ) (hN : μ.colLen 0 ≤ N) :
    f (Matrix.det (Matrix.of fun i j : Fin N =>
        SymmetricFunction.complete K ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))) =
      α⁻¹ • τ _ (braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ)) := by
  classical
  let _ : CommRing C :=
    { ‹AddCommGroup C› with
      mul := fun p q => μC p q
      one := e
      mul_assoc := hassoc
      mul_comm := hcomm
      one_mul := hone
      mul_one := fun p => (hcomm p e).trans (hone p)
      left_distrib := fun p q r => map_add (μC p) q r
      right_distrib := fun p q r => LinearMap.map_add₂ μC p q r
      zero_mul := fun p => LinearMap.map_zero₂ μC p
      mul_zero := fun p => map_zero (μC p) }
  let _ : Algebra K C := Algebra.ofModule (fun r p q => LinearMap.map_smul₂ μC r p q)
    (fun r p q => map_smul (μC p) r q)
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  let σ : ∀ n, HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n →ₗ[K] C :=
    fun n => (τ n).comp ((heckeToSkein x s hz n).toLinearMap.comp (rev _ _))
  have hσ : ∀ n u, σ n u = τ n (heckeToSkein x s hz n (rev _ _ u)) := fun _ _ => rfl
  have hτc : ∀ n u w, τ n (u * w) = τ n (w * u) := apply_mul_comm τ htr
  have hfam : IsTraceFamily (s * s) σ := by
    refine ⟨?_, fun n u w => ?_, fun k l u w => ?_⟩
    · rw [hσ, rev_one, map_one]
      exact hτ0
    · rw [hσ, hσ, rev_mul, rev_mul, map_mul (heckeToSkein x s hz n), map_mul (heckeToSkein x s hz n)]
      exact hτc n _ _
    · rw [hσ, hσ, hσ, rev_mul, rev_incl, rev_shift, ← (commute_incl_shift _ _ _ _).eq]
      exact Induced.map_incl_mul_shift_of_blocks (μ := μC) (e := e)
        (τ := fun n => (τ n).comp (heckeToSkein x s hz n).toLinearMap)
        (A := fun j => ((x⁻¹ * s : Kˣ) : K) ^ j • a j) hassoc
        (fun p => (hcomm p e).trans (hone p)) (show τ 0 (heckeToSkein x s hz 0 1) = e by
          rw [map_one]; exact hτ0)
        (fun n u w => by
          simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
          exact hτc n _ _)
        (fun p m hp y => apply_heckeToSkein_cw s hz τ hblock p m hp y) k l _ _
  -- the value at an element of Aiston and Morton, by a tableau of its shape
  have hval : ∀ (ν : YoungDiagram) (α : K),
      braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
        α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) →
      ∃ P : Std ν.cells.card, P.shape = ν ∧ α⁻¹ •
        τ _ (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν)) =
        σ _ (matUnit ht P P) := by
    intro ν α hα
    obtain ⟨P, β, E, hP, hβ, hE, hEE, he, htrace⟩ :=
      exists_quasiIdempotent x s hz hs ht ν (rfl : ν.cells.card = ν.cells.card)
    rw [aistonMortonAt_self] at he
    rw [← he, ← map_mul, ← rev_mul, hEE, map_smul, map_smul] at hα
    have hne : heckeToSkein x s hz ν.cells.card (rev _ _ E) ≠ 0 := fun e0 => hE (by
      rw [← rev_rev _ _ E, (map_eq_zero_iff _ (AlgEquiv.injective _)).1 e0, map_zero])
    obtain rfl := smul_left_injective K hne hα
    refine ⟨P, hP, ?_⟩
    rw [← he, ← hσ, htrace (σ _) (hfam.map_mul_comm _), smul_smul, inv_mul_cancel₀ hβ, one_smul]
  obtain ⟨P, hP, hQ⟩ := hval μ α hα
  rw [hQ, hfam.apply_matUnit_eq_jtDet ht N P (by rw [hP]; exact hN), hP]
  let F : MvPolynomial ℕ K →ₐ[K] C := AlgHom.ofLinearMap f hf1 hmul
  have hcomplete : ∀ p : ℤ,
      F (SymmetricFunction.complete K p) = JacobiTrudi.extend (rowValue σ ht) p := by
    intro p
    rw [SymmetricFunction.complete]
    split_ifs with h0 h1
    · rw [map_zero, JacobiTrudi.extend_of_neg _ h0]
    · rw [map_one, h1, ← Int.natCast_zero, JacobiTrudi.extend_natCast, hfam.rowValue_zero ht]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = ((j + 1 : ℕ) : ℤ) := ⟨p.toNat - 1, by omega⟩
      rw [JacobiTrudi.extend_natCast, Int.toNat_natCast, Nat.add_sub_cancel]
      have hrow : ∀ i, (Std.row (j + 1)).shape.rowLen i = if i = 0 then j + 1 else 0 := by
        have hmem : ∀ i c, (i, c) ∈ (Std.row (j + 1)).shape ↔ i = 0 ∧ c < j + 1 := by
          intro i c
          rw [Std.mem_shape]
          constructor
          · rintro ⟨k, hk⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hk
            exact ⟨rfl, k.isLt⟩
          · rintro ⟨rfl, hc⟩
            exact ⟨⟨c, hc⟩, rfl⟩
        intro i
        have h2 : ∀ c, c < (Std.row (j + 1)).shape.rowLen i ↔ i = 0 ∧ c < j + 1 := fun c => by
          rw [← mem_iff_lt_rowLen]
          exact hmem i c
        split_ifs with hi
        · refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
          · exact lt_irrefl _ ((h2 _).1 hlt).2
          · exact lt_irrefl _ ((h2 _).2 ⟨hi, hlt⟩)
        · by_contra hne
          exact hi ((h2 0).1 (Nat.pos_of_ne_zero hne)).1
      obtain ⟨-, α', -, hα'⟩ := exists_smul_mul_self x s hz hs (Std.row (j + 1)).shape
      obtain ⟨P', hP', hQ'⟩ := hval _ α' hα'
      rw [show F (MvPolynomial.X j) = f (MvPolynomial.X j) from rfl, hX j _ α' hrow hα', hQ']
      have key : ∀ {n : ℕ} (_ : n = j + 1) (P : Std n), P.shape = (Std.row (j + 1)).shape →
          σ n (matUnit ht P P) = rowValue σ ht (j + 1) := by
        rintro n rfl P hP
        exact hfam.apply_matUnit_congr ht hP
      exact key (Std.row (j + 1)).card_shape P' hP'
  rw [show f (Matrix.det (Matrix.of fun i j : Fin N =>
      SymmetricFunction.complete K ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))) =
      F (Matrix.det (Matrix.of fun i j : Fin N =>
      SymmetricFunction.complete K ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))) from rfl,
    AlgHom.map_det, JacobiTrudi.jtDet]
  congr 1
  ext i j
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, hcomplete]
  rfl

include hassoc hcomm hone in
/-- **A multiplicative map that sends `h_k` to the value at the element of the row of `k` cells
exists.** -/
theorem exists_map_complete [CharZero K] (hs : Transcendental ℤ (s : K))
    (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) :
    ∃ f : MvPolynomial ℕ K →ₗ[K] C, (∀ p q, f (p * q) = μC (f p) (f q)) ∧ f 1 = e ∧
      ∀ (j : ℕ) (ν : YoungDiagram) (α : K),
        (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) →
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
            braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
          α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) →
        f (MvPolynomial.X j) =
          α⁻¹ • τ _ (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν)) := by
  classical
  let val : ℕ → C := fun j =>
    if h : ∃ c : C, ∀ (ν : YoungDiagram) (α : K),
        (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) →
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
            braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
          α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) →
        c = α⁻¹ • τ _ (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν))
    then h.choose else 0
  obtain ⟨f, hmul, hf1, hX⟩ := exists_polynomialMap μC e val hassoc hone hcomm
  refine ⟨f, hmul, hf1, fun j ν α hν hα => ?_⟩
  have h : ∃ c : C, ∀ (ν' : YoungDiagram) (α' : K),
      (∀ i, ν'.rowLen i = if i = 0 then j + 1 else 0) →
      braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν'.cells.card (aistonMortonSum x s ν') *
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν'.cells.card (aistonMortonSum x s ν') =
        α' • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν'.cells.card (aistonMortonSum x s ν') →
      c = α'⁻¹ • τ _ (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν'.cells.card (aistonMortonSum x s ν')) :=
    ⟨_, fun ν' α' hν' hα' => by
      obtain rfl : ν' = ν := eq_of_forall_rowLen_eq fun i => (hν' i).trans (hν i).symm
      obtain rfl := smul_left_injective K (exists_smul_mul_self x s hz hs ν').1
        (hα.symm.trans hα')
      rfl⟩
  rw [hX]
  exact (congrArg id (dif_pos h)).trans (h.choose_spec ν α hν hα)

end Homfly
