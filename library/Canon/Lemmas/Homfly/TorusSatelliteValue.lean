/-
The torus braids times an element of Aiston and Morton under multiplicative traces.
-/
import Canon.Lemmas.Hecke.Seminormal.RevTrace
import Canon.Lemmas.Hecke.Seminormal.TorusCable
import Canon.Lemmas.Hecke.Seminormal.TorusPlethysmSym
import Canon.Lemmas.Homfly.SchurClosure

/-!
# Torus braids with the pattern of a partition

Let `τ n` be traces on the skein algebras of braids that multiply when a positive cycle is added
beside a braid, and `Q_ν` the value at the normalised element of Aiston and Morton.  For `l = |λ|`,
`N = m l` and `n` prime to `m`, the trace of the torus braid on `N` strands with `l n` twists
times the normalised element of `λ` on the first `l` strands is
`∑ x ^ (n l (N - 1)) w ^ (n κ_ν) r_ν Q_ν`, where `w ^ m = s`, `κ` is twice the sum of the contents
and the integers `r_ν` are the coefficients of `ψ_m s_λ` in the Schur functions.

* `Homfly.exists_torusSatellite_value`: this value.
-/

open Equiv Finset HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R)

/-- The bundle at the first strand is the element on the first strands. -/
theorem slot_zero_eq_incl {l N : ℕ} (h : l ≤ N) (y : HeckeAlgebraB R a b l) :
    slot a b N 0 y = incl a b h y := by
  have h0 : 0 + l ≤ N := by omega
  rw [slot_of_le a b h0]
  refine DFunLike.congr_fun (HeckeAlgebraB.algHom_ext a b (f := (incl a b h0).comp (shift a b 0))
    (g := incl a b h) fun i => ?_) y
  rw [AlgHom.comp_apply, shift_T, incl_T, incl_T]
  congr 1
  exact Fin.ext (by simp)

end HeckeAlgebraB

namespace Homfly

variable {K : Type} [Field K] {x : Kˣ} (s : Kˣ) {z : K}
  (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) {C : Type*} [AddCommGroup C] [Module K C]

/-- The identification takes the image of a braid to a multiple of its class. -/
theorem heckeToSkein_braidHom {n : ℕ} (β : Braid.BraidGroup n) :
    heckeToSkein x s hz n
        (braidHom (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n β) =
      (((x⁻¹ * s) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) : Kˣ) : K) •
        SkeinAlgebra.ofBraid _ z β := by
  let g : Braid.BraidGroup n →* SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n :=
    { toFun := fun γ =>
        (((x⁻¹ * s) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n γ) : Kˣ) : K) •
          SkeinAlgebra.ofBraid _ z γ
      map_one' := by simp
      map_mul' := fun γ δ => by
        rw [map_mul (Braid.BraidGroup.exponentSum n), map_mul (SkeinAlgebra.ofBraid _ z), toAdd_mul,
          zpow_add, Units.val_mul, smul_mul_smul_comm] }
  let f : Braid.BraidGroup n →* SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n :=
    (heckeToSkein x s hz n : _ ≃ₐ[K] _).toAlgHom.toMonoidHom.comp
      (braidHom (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n)
  have h : f.toHomUnits = g.toHomUnits := Braid.BraidGroup.hom_ext fun i => Units.ext (by
    show f (Braid.BraidGroup.σ i) = g (Braid.BraidGroup.σ i)
    show heckeToSkein x s hz n (braidHom _ _ n (Braid.BraidGroup.σ i)) =
      (((x⁻¹ * s) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.σ i)) :
        Kˣ) : K) • SkeinAlgebra.ofBraid _ z (Braid.BraidGroup.σ i)
    rw [braidHom_σ, heckeToSkein_T, Braid.BraidGroup.toAdd_exponentSum_σ, zpow_one])
  exact congrArg
    (fun F : Braid.BraidGroup n →* (SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n)ˣ =>
      ((F β : (SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n)ˣ) : SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n)) h

include hz in
/-- **The normalised element of Aiston and Morton for traces**: it is the image of an element on
which every trace takes its value at a primitive idempotent of its shape. -/
theorem exists_normalised_heckeElt [CharZero K] (hs : Transcendental ℤ (s : K))
    (ht : Admissible (s * s)) (ν : YoungDiagram) {m : ℕ} (h : ν.cells.card = m) {α : K}
    (hα : braidSkeinClass ((x⁻¹ : Kˣ) : K) z m (aistonMortonAt x s ν h) *
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z m (aistonMortonAt x s ν h) =
      α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z m (aistonMortonAt x s ν h)) :
    ∃ (P : Std m) (q : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m),
      P.shape = ν ∧ heckeToSkein x s hz m q =
        α⁻¹ • braidSkeinClass ((x⁻¹ : Kˣ) : K) z m (aistonMortonAt x s ν h) ∧
      ∀ φ : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m →ₗ[K] C,
        (∀ u v, φ (u * v) = φ (v * u)) → φ q = φ (matUnit ht P P) := by
  obtain ⟨P, β, E, hP, hβ, hE, hEE, he, htrace⟩ := exists_quasiIdempotent x s hz hs ht ν h
  rw [← he, ← map_mul, ← rev_mul, hEE, map_smul, map_smul] at hα
  have hne : heckeToSkein x s hz m (rev _ _ E) ≠ 0 := fun e0 => hE (by
    rw [← rev_rev _ _ E, (map_eq_zero_iff _ (AlgEquiv.injective _)).1 e0, map_zero])
  obtain rfl := smul_left_injective K hne hα
  refine ⟨P, β⁻¹ • rev _ _ E, hP, by rw [map_smul, he], fun φ hφ => ?_⟩
  have h1 := htrace (φ.comp (rev _ _)) fun u v => by
    simp only [LinearMap.comp_apply, rev_mul]
    exact hφ _ _
  simp only [LinearMap.comp_apply, rev_matUnit_self] at h1
  rw [map_smul, h1, smul_smul, inv_mul_cancel₀ hβ, one_smul]

variable {μC : C →ₗ[K] C →ₗ[K] C} {e : C} {a : ℕ → C}
  (hassoc : ∀ p q r, μC (μC p q) r = μC p (μC q r)) (hcomm : ∀ p q, μC p q = μC q p)
  (hone : ∀ p, μC e p = p)
  (τ : ∀ n, SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n →ₗ[K] C) (hτ0 : τ 0 1 = e)
  (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) = μC (τ p (SkeinAlgebra.ofBraid _ _ β)) (a (m - p)))

include hz hassoc hcomm hone hτ0 htr hblock in
/-- **Torus braids with the pattern of a partition under a multiplicative trace.**  There are
integers `r_ν`, the coefficients of `ψ s_λ` in the Schur functions for every `ψ` with
`ψ p_j = p_((k + 1) j)`, such that the value at the torus braid with `(b + 1) n` twists on
`N = (k + 1) (b + 1)` strands times the normalised element of `λ` on the first `b + 1` strands is
the sum of the values `f s_ν` of a multiplicative map with the normalised rows at the `h_j`, with
the coefficients `x ^ (n (b + 1) (N - 1)) w ^ (n κ_ν) r_ν`. -/
theorem exists_torusSatellite_value [CharZero K] [DecidableEq YoungDiagram]
    (hs : Transcendental ℤ (s : K)) {f : MvPolynomial ℕ K →ₗ[K] C}
    (hmul : ∀ p q, f (p * q) = μC (f p) (f q)) (hf1 : f 1 = e)
    (hX : ∀ (j : ℕ) (ν : YoungDiagram) (α : K),
      (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) →
      braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
        α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) →
      f (MvPolynomial.X j) =
        α⁻¹ • τ _ (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν)))
    {N k b : ℕ} (hN : N = (k + 1) * (b + 1)) (hlN : b + 1 ≤ N) {w : Kˣ} (hw : w ^ (k + 1) = s)
    (lam : YoungDiagram) (hlam : lam.cells.card = b + 1) (n : ℤ)
    (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) :
    ∃ r : YoungDiagram → ℤ,
      (∀ (P : ℕ → MvPolynomial ℕ ℤ)
        (_ : ∀ j : ℕ, ((j + 1 : ℕ) : MvPolynomial ℕ ℤ) * SymmetricFunction.complete ℤ (j + 1 : ℕ) =
          ∑ i ∈ Finset.range (j + 1), P (i + 1) * SymmetricFunction.complete ℤ (j - i : ℕ))
        (ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ)
        (_ : ∀ j, ψ (P (j + 1)) = P ((k + 1) * (j + 1))),
        ψ (SymmetricFunction.schur ℤ lam) =
          ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
            r ν • SymmetricFunction.schur ℤ ν) ∧
      ∀ α : K, braidSkeinClass ((x⁻¹ : Kˣ) : K) z (b + 1) (aistonMortonAt x s lam hlam) *
            braidSkeinClass ((x⁻¹ : Kˣ) : K) z (b + 1) (aistonMortonAt x s lam hlam) =
          α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z (b + 1) (aistonMortonAt x s lam hlam) →
        τ N (SkeinAlgebra.ofBraid _ z (Braid.torusBraid N ((b + 1 : ℕ) * n)) *
            SkeinAlgebra.castHom x z hlN
              (α⁻¹ • braidSkeinClass ((x⁻¹ : Kˣ) : K) z (b + 1) (aistonMortonAt x s lam hlam))) =
          ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
            (((x ^ (n * ((b + 1 : ℕ) * (N - 1 : ℕ))) * w ^ (n * (2 * contentSum ν)) : Kˣ) : K) *
              r ν) • f (SymmetricFunction.schur K ν) := by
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
  let σ : ∀ m, HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m →ₗ[K] C :=
    fun m => (τ m).comp (heckeToSkein x s hz m).toLinearMap
  have hσ : ∀ m y, σ m y = τ m (heckeToSkein x s hz m y) := fun _ _ => rfl
  have hτc : ∀ m u v, τ m (u * v) = τ m (v * u) := apply_mul_comm τ htr
  have hfam : IsTraceFamily (s * s) σ := by
    refine ⟨?_, fun m u v => ?_, fun p q u v => ?_⟩
    · rw [hσ, map_one]
      exact hτ0
    · rw [hσ, hσ, map_mul (heckeToSkein x s hz m), map_mul (heckeToSkein x s hz m)]
      exact hτc m _ _
    · rw [hσ, hσ, hσ]
      exact Induced.map_incl_mul_shift_of_blocks (μ := μC) (e := e)
        (τ := fun m => (τ m).comp (heckeToSkein x s hz m).toLinearMap)
        (A := fun j => ((x⁻¹ * s : Kˣ) : K) ^ j • a j) hassoc
        (fun p => (hcomm p e).trans (hone p)) (show τ 0 (heckeToSkein x s hz 0 1) = e by
          rw [map_one]; exact hτ0)
        (fun m u v => by
          simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
          exact hτc m _ _)
        (fun p m hp y => apply_heckeToSkein_cw s hz τ hblock p m hp y) p q _ _
  -- the values of `f`
  let F : MvPolynomial ℕ K →ₐ[K] C := AlgHom.ofLinearMap f hf1 hmul
  have hF : ∀ ν : YoungDiagram, f (SymmetricFunction.schur K ν) =
      JacobiTrudi.jtDet (rowValue σ ht) (ν.rowSeq (ν.colLen 0)) := by
    intro ν
    refine JacobiTrudi.map_schur (F : MvPolynomial ℕ K →+* C) (hfam.rowValue_zero ht)
      (fun j => ?_) ν le_rfl
    have hrow : ∀ i, (Std.row (j + 1)).shape.rowLen i = if i = 0 then j + 1 else 0 :=
      Std.rowLen_shape_row (j + 1)
    obtain ⟨-, α', -, hα'⟩ := exists_smul_mul_self x s hz hs (Std.row (j + 1)).shape
    have hα'' : braidSkeinClass ((x⁻¹ : Kˣ) : K) z (Std.row (j + 1)).shape.cells.card
          (aistonMortonAt x s (Std.row (j + 1)).shape rfl) *
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z (Std.row (j + 1)).shape.cells.card
          (aistonMortonAt x s (Std.row (j + 1)).shape rfl) =
        α' • braidSkeinClass ((x⁻¹ : Kˣ) : K) z (Std.row (j + 1)).shape.cells.card
          (aistonMortonAt x s (Std.row (j + 1)).shape rfl) := by
      rw [aistonMortonAt_self]
      exact hα'
    obtain ⟨P', q, hP', hq, hφq⟩ :=
      exists_normalised_heckeElt (C := C) s hz hs ht _ rfl hα''
    show f (MvPolynomial.X j) = rowValue σ ht (j + 1)
    rw [hX j _ α' hrow hα', ← map_smul, ← aistonMortonAt_self, ← hq, ← hσ,
      hφq (σ _) (hfam.map_mul_comm _)]
    have key : ∀ {m : ℕ} (_ : m = j + 1) (P : Std m), P.shape = (Std.row (j + 1)).shape →
        σ m (matUnit ht P P) = rowValue σ ht (j + 1) := by
      rintro m rfl P hP
      exact hfam.apply_matUnit_congr ht hP
    exact key (Std.row (j + 1)).card_shape P' hP'
  obtain ⟨U, hU, -⟩ := exists_std_rowReading lam hlam
  obtain ⟨r, hr, hpsi⟩ := exists_torusPlethysm_schur hN U n hn
  refine ⟨r, fun P hP ψ hψ => hU ▸ hpsi P hP ψ hψ, fun α hα => ?_⟩
  obtain ⟨P', q, hP', hq, hφq⟩ :=
    exists_normalised_heckeElt (C := C) s hz hs ht lam hlam hα
  have hu : (w * w) ^ (k + 1) = s * s := by rw [mul_pow, hw]
  have hval := hfam.apply_torusCable_mul_slot ht hu hN U n hn (fun ν => hr ν ht hu) (q := q)
    fun φ hφ => by
      rw [hφq φ hφ]
      have e1 := matUnit_mul_matUnit ht (U := P') (V := U) (V' := U) (W := P')
        (hP'.trans hU.symm) (hU.trans hP'.symm)
      have e2 := matUnit_mul_matUnit ht (U := U) (V := P') (V' := P') (W := U)
        (hU.trans hP'.symm) (hP'.trans hU.symm)
      rw [if_pos rfl] at e1 e2
      rw [← e1, hφ, e2]
  rw [hσ, map_mul (heckeToSkein x s hz N), slot_zero_eq_incl _ _ hlN, heckeToSkein_incl, hq,
    heckeToSkein_braidHom, smul_mul_assoc, map_smul] at hval
  have hbraid : Braid.torusBraid N ((b + 1 : ℕ) * n) =
      (Garside.ascProd (Braid.BraidGroup.σNat N) (N - 1) ^ (b + 1)) ^ n := by
    rw [Braid.torusBraid_eq_ascProd_zpow, zpow_mul, zpow_natCast]
  rw [← hbraid, Braid.toAdd_exponentSum_torusBraid] at hval
  set c : Kˣ := (x⁻¹ * s) ^ ((((b + 1 : ℕ) : ℤ) * n) * ((N - 1 : ℕ) : ℤ))
  have hcancel := congrArg (fun v => ((c⁻¹ : Kˣ) : K) • v) hval
  simp only [smul_smul, Units.inv_mul, one_smul, Finset.smul_sum] at hcancel
  refine hcancel.trans (Finset.sum_congr rfl fun ν _ => ?_)
  rw [hF, ← mul_assoc]
  congr 2
  rw [zp, ← Units.val_mul]
  congr 1
  have hchoose : 2 * ((N.choose 2 : ℕ) : ℤ) = (N : ℤ) * ((N - 1 : ℕ) : ℤ) := by
    rw [Nat.choose_two_right, ← Nat.cast_mul, ← Nat.cast_ofNat, ← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
  rw [show c = x ^ (-((((b + 1 : ℕ) : ℤ) * n) * ((N - 1 : ℕ) : ℤ))) *
      w ^ (((k + 1 : ℕ) : ℤ) * ((((b + 1 : ℕ) : ℤ) * n) * ((N - 1 : ℕ) : ℤ))) by
    simp only [c]
    rw [mul_zpow, inv_zpow', zpow_mul w, zpow_natCast, hw],
    mul_inv, ← zpow_neg, ← zpow_neg, neg_neg, ← zpow_two, ← zpow_mul, mul_assoc, ← zpow_add]
  congr 2
  · ring
  · have hN' : (N : ℤ) = ((k + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) := by rw [hN]; push_cast; ring
    linear_combination n * hchoose + (n * ((N - 1 : ℕ) : ℤ)) * hN'

end Homfly
