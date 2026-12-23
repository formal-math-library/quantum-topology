/-
Satellites of the closed idempotents along torus knots, over the ring of coefficients.
-/
import Canon.Combinatorics.Young.ContentSum
import Canon.Lemmas.Homfly.Annulus.TorusValue
import Canon.Lemmas.Homfly.TorusPlethysm.Basis
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.SchurIndependent

/-!
# Satellites of the closed idempotents along torus knots

Let `Φ` be a linear map of the skein of the annulus that carries the closure of a braid `β` on
`l` strands to `v ^ (-n l)` times the closure of `(σ₀ ⋯ σ_(m l - 2)) ^ (n l) β`, as the tube
around the torus knot of type `(m, n)` does.  Where the change of coefficients into a field is
injective on the closed braids, `Φ Q_λ = ∑ c_μ v ^ (-n |λ|) w ^ (n κ_μ) Q_μ` with `w ^ m = s`
and the `c_μ` the coefficients of the plethysm of `s_λ` with the power sum `p_m`.

## Main results

* `Homfly.TorusPlethysm.apply_idempotentClosure`: the formula over the ring.
* `Homfly.TorusPlethysm.apply_idempotentClosure_twist`: the case of the full twist.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open YoungDiagram Annulus Braid SymmetricFunction

variable {R : Type*} [CommRing R]

/-- A linear map given on the closed braids on `l` strands is given on the closures of all
combinations. -/
theorem apply_closure {x v : Rˣ} {z : R}
    {Φ : ClosedSkein region x v z →ₗ[R] ClosedSkein region x v z} {l N : ℕ} (hl : l ≤ N)
    (c : R) (g : BraidGroup N)
    (hΦ : ∀ β : BraidGroup l, Φ (braidClosure x v z β) =
      c • braidClosure x v z (g * SkeinAlgebra.castBraid hl β))
    (y : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z l) :
    Φ (closure x v z l y) =
      c • closure x v z N (SkeinAlgebra.ofBraid _ z g * SkeinAlgebra.castHom x z hl y) := by
  refine DFunLike.congr_fun (SkeinAlgebra.linearMap_ext x z
    (f := Φ.comp (closure x v z l))
    (g := c • (closure x v z N).comp
      ((LinearMap.mulLeft R (SkeinAlgebra.ofBraid _ z g)).comp
        (SkeinAlgebra.castHom x z hl).toLinearMap)) fun β => ?_) y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply]
  rw [closure_ofBraid, hΦ, SkeinAlgebra.castHom_ofBraid, ← map_mul, closure_ofBraid]

/-- The skein algebra is spanned by the classes of braids. -/
theorem skeinAlgebra_induction {x : Rˣ} {z : R} {l : ℕ}
    {P : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z l → Prop}
    (of : ∀ β, P (SkeinAlgebra.ofBraid _ z β)) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (r : R) (a), P a → P (r • a)) (y : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z l) : P y := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ y
  induction a using MonoidAlgebra.induction_on with
  | of β => exact of β
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | smul r a ha => rw [map_smul]; exact smul r _ ha

variable {R' : Type*} [CommRing R'] {σ : R →+* R'} {x v : Rˣ} {z : R} {x' v' : R'ˣ} {z' : R'}

/-- The change of coefficients on the class of a braid. -/
theorem mapCoeff_ofBraid (h : ParamMap σ x v z x' v' z') {n : ℕ} (β : BraidGroup n) :
    SkeinAlgebra.mapCoeff h n (SkeinAlgebra.ofBraid _ z β) = SkeinAlgebra.ofBraid _ z' β := by
  rw [show SkeinAlgebra.ofBraid ((x⁻¹ : Rˣ) : R) z β =
      RingQuot.mkAlgHom R (skeinRel R ((x⁻¹ : Rˣ) : R) z n) (MonoidAlgebra.single β 1) from rfl,
    SkeinAlgebra.mapCoeff_mk]
  simp only [MonoidAlgebra.mapRingHom_single, map_one]
  rfl

/-- The change of coefficients commutes with the maps that add strands. -/
theorem mapCoeff_castHom (h : ParamMap σ x v z x' v' z') {l N : ℕ} (hl : l ≤ N)
    (y : SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z l) :
    SkeinAlgebra.mapCoeff h N (SkeinAlgebra.castHom x z hl y) =
      SkeinAlgebra.castHom x' z' hl (SkeinAlgebra.mapCoeff h l y) := by
  induction y using skeinAlgebra_induction with
  | of β => rw [SkeinAlgebra.castHom_ofBraid, mapCoeff_ofBraid, mapCoeff_ofBraid,
      SkeinAlgebra.castHom_ofBraid]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => rw [map_smul, SkeinAlgebra.mapCoeff_smul, SkeinAlgebra.mapCoeff_smul,
      map_smul, ha]

section Descent

variable {K : Type} [Field K] [CharZero K] {σ : R →+* K} {v s w : Rˣ} {v' s' : Kˣ}
  (h : ParamMap σ 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) 1 v' ((s' : K) - ((s'⁻¹ : Kˣ) : K))) (hs' : σ s = s')
  (hst : Transcendental ℤ (s' : K))
  (hinjOn : Set.InjOn (ClosedSkein.map h)
    ((⨆ k, closureSpan 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) k : Submodule R _) :
      Set (ClosedSkein region 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)))))
  {Q : YoungDiagram → ClosedSkein region 1 v ((s : R) - ((s⁻¹ : Rˣ) : R))}
  (hQ : ∀ μ, IsIdempotentClosure 1 v s μ (Q μ))
  {Φ : ClosedSkein region 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) →ₗ[R] ClosedSkein region 1 v ((s : R) - ((s⁻¹ : Rˣ) : R))}

include hs' hst hinjOn hQ in
/-- **The satellite of a torus knot by a closed idempotent**, over the ring. -/
theorem apply_idempotentClosure {m : ℕ} (hm : 0 < m) (hw : w ^ m = s) {n : ℤ}
    (hn : IsCoprime (m : ℤ) n)
    (hΦ : ∀ (l : ℕ) (β : BraidGroup l) (hl : l ≤ m * l),
      Φ (braidClosure 1 v _ β) = ((v ^ (-(n * l)) : Rˣ) : R) •
        braidClosure 1 v _ (torusBraid (m * l) (l * n) * SkeinAlgebra.castBraid hl β))
    {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} (hψ : IsPowerSumPlethysm m ψ)
    (lam : YoungDiagram) {c : YoungDiagram →₀ ℤ}
    (hc : ψ (schur ℤ lam) = c.sum fun μ a => a • schur ℤ μ) :
    Φ (Q lam) = c.sum fun μ a => ((a : R) *
      ((v ^ (-(n * lam.cells.card)) * w ^ (n * (2 * μ.contentSum)) : Rˣ) : R)) • Q μ := by
  classical
  obtain ⟨α, hα, hQlam⟩ := hQ lam
  rcases Nat.eq_zero_or_pos lam.cells.card with h0 | hpos
  · -- the empty pattern
    obtain rfl : lam = ⊥ := YoungDiagram.ext (by
      rw [Finset.card_eq_zero.1 h0, YoungDiagram.cells_bot])
    have hschur : schur ℤ ⊥ = 1 := by
      have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) := by
        rw [show (⊥ : YoungDiagram).colLen 0 = 0 by
          rw [YoungDiagram.colLen_eq_card]; simp [YoungDiagram.col]]
        infer_instance
      exact Matrix.det_isEmpty
    have hc1 : c = Finsupp.single ⊥ 1 := by
      refine LinearIndependent.finsuppLinearCombination_injective (linearIndependent_schur ℤ) ?_
      rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply, ← hc,
        hschur, map_one]
    have hκ : YoungDiagram.contentSum ⊥ = 0 := by simp [YoungDiagram.contentSum]
    rw [hc1, Finsupp.sum_single_index (by simp), hκ]
    simp only [h0, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, one_mul, Units.val_one,
      Int.cast_one, one_smul]
    have he : ∀ (l : ℕ) (hl : (⊥ : YoungDiagram).cells.card = l), l = 0 →
        closure 1 v _ l (braidSkeinClass ((1⁻¹ : Rˣ) : R) ((s : R) - ((s⁻¹ : Rˣ) : R)) l
          (aistonMortonAt 1 s ⊥ hl)) =
          ClosedSkein.mk 1 v _ (ClosedLink.empty region) := by
      rintro l hl rfl
      rw [aistonMortonAt, braidSkeinClass_aistonMortonAt_zero, ← braidClosure_zero 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)),
        ← map_one (SkeinAlgebra.ofBraid ((1⁻¹ : Rˣ) : R) ((s : R) - ((s⁻¹ : Rˣ) : R))), closure_ofBraid]
    have hN : ∀ (N : ℕ) (g : BraidGroup N), N = 0 →
        braidClosure 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) g = ClosedSkein.mk 1 v _ (ClosedLink.empty region) := by
      rintro N g rfl
      rw [← braidClosure_zero 1 v ((s : R) - ((s⁻¹ : Rˣ) : R))]
      have := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
      exact congrArg _ (Subsingleton.elim _ _)
    have hemp : Φ (ClosedSkein.mk 1 v _ (ClosedLink.empty region)) =
        ClosedSkein.mk 1 v _ (ClosedLink.empty region) := by
      rw [← braidClosure_zero 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)), hΦ 0 1 (Nat.zero_le _), hN _ _ (mul_zero m),
        braidClosure_zero]
      simp
    have e := he _ rfl h0
    rw [aistonMortonAt_self, ← mkAlgHom_eq_skeinClass] at e
    have e1 : (α : R) • Q ⊥ = ClosedSkein.mk 1 v _ (ClosedLink.empty region) := hQlam.trans e
    have e2 := congrArg Φ e1
    rw [map_smul, hemp, ← e1] at e2
    exact (α.isUnit.smul_left_cancel).1 e2
  · -- the reduction to the field
    set l := lam.cells.card
    have hl : l ≤ m * l := Nat.le_mul_of_pos_left l hm
    have hΦe := apply_closure (Φ := Φ) hl _ (torusBraid (m * l) (l * n)) (fun β => hΦ l β hl)
      (aistonMortonElement 1 s lam)
    rw [← hQlam, map_smul] at hΦe
    have hmem : Φ (Q lam) ∈ ⨆ k, closureSpan 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) k := by
      refine Submodule.mem_iSup_of_mem (m * l) ?_
      rw [← one_smul R (Φ (Q lam)), ← Units.inv_mul α, mul_smul, hΦe, ← range_closure]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
    refine hinjOn hmem (Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem μ.cells.card (hQ μ).mem_closureSpan)) ?_
    obtain ⟨αK, hαK, hQK⟩ := (hQ lam).map h hs'
    have h3 := congrArg (ClosedSkein.map h) hΦe
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_closure, map_mul, mapCoeff_ofBraid,
      mapCoeff_castHom, mapCoeff_aistonMortonElement h hs'] at h3
    -- the scalars of the idempotents over the field
    choose β hβ hβQ using fun ν => (hQ ν).map h hs'
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hw' : Units.map (σ : R →* K) w ^ (k + 1) = s' := by
      rw [← map_pow, hw]
      exact Units.ext hs'
    -- the value over the field
    obtain ⟨r, hr, hval⟩ : ∃ r : YoungDiagram → ℤ,
        (ψ (schur ℤ lam) =
          ∑ ν ∈ (Finset.univ : Finset (Std ((k + 1) * l))).image Std.shape,
            r ν • schur ℤ ν) ∧
        closure 1 v' _ ((k + 1) * l)
            (SkeinAlgebra.ofBraid _ _ (torusBraid ((k + 1) * l) (l * n)) *
              SkeinAlgebra.castHom 1 _ hl
                ((αK : K)⁻¹ • aistonMortonElement (1 : Kˣ) s' lam)) =
          ∑ ν ∈ (Finset.univ : Finset (Std ((k + 1) * l))).image Std.shape,
            (((Units.map (σ : R →* K) w ^ (n * (2 * ν.contentSum)) : Kˣ) : K) * r ν) •
              ClosedSkein.map h (Q ν) := by
      have key : ∀ (j : ℕ) (hj : lam.cells.card = j) (hlj : j ≤ (k + 1) * j), 0 < j →
          braidSkeinClass ((1⁻¹ : Kˣ) : K) ((s' : K) - ((s'⁻¹ : Kˣ) : K)) j (aistonMortonAt 1 s' lam hj) *
              braidSkeinClass _ _ j (aistonMortonAt 1 s' lam hj) =
            (αK : K) • braidSkeinClass _ _ j (aistonMortonAt 1 s' lam hj) →
          ∃ r : YoungDiagram → ℤ,
            (ψ (schur ℤ lam) =
              ∑ ν ∈ (Finset.univ : Finset (Std ((k + 1) * j))).image Std.shape,
                r ν • schur ℤ ν) ∧
            closure 1 v' _ ((k + 1) * j)
                (SkeinAlgebra.ofBraid _ _ (torusBraid ((k + 1) * j) (j * n)) *
                  SkeinAlgebra.castHom 1 _ hlj
                    ((αK : K)⁻¹ • braidSkeinClass _ _ j (aistonMortonAt 1 s' lam hj))) =
              ∑ ν ∈ (Finset.univ : Finset (Std ((k + 1) * j))).image Std.shape,
                (((Units.map (σ : R →* K) w ^ (n * (2 * ν.contentSum)) : Kˣ) : K) * r ν) •
                  ClosedSkein.map h (Q ν) := by
        rintro j hj hlj hj0 hE
        obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
        obtain ⟨r, hr, hval⟩ := exists_closure_torusBraid_mul v' (x := (1 : Kˣ)) hst rfl rfl hlj
          hw' lam hj n hn
        refine ⟨r, hr _ (succ_mul_complete ℤ) ψ fun i => hψ _ i.succ_pos, ?_⟩
        refine (hval _ (fun ν => (β ν : K)) hE fun ν _ => ?_).trans
          (Finset.sum_congr rfl fun ν _ => ?_)
        · have := hβ ν
          rwa [aistonMortonElement, mkAlgHom_eq_skeinClass] at this
        · have := hβQ ν
          rw [aistonMortonElement, mkAlgHom_eq_skeinClass] at this
          refine (congrArg (fun q => _ • (β ν : K)⁻¹ • q) this.symm).trans ?_
          rw [inv_smul_smul₀ (Units.ne_zero _), one_zpow, one_mul]
          rfl
      have hαK' := hαK
      rw [aistonMortonElement, mkAlgHom_eq_skeinClass, ← aistonMortonAt_self] at hαK'
      obtain ⟨r, hr, hval⟩ := key l rfl hl hpos hαK'
      rw [aistonMortonAt_self, ← mkAlgHom_eq_skeinClass] at hval
      exact ⟨r, hr, hval⟩
    have hc' : c = ∑ ν ∈ (Finset.univ : Finset (Std ((k + 1) * l))).image Std.shape,
        Finsupp.single ν (r ν) := by
      refine LinearIndependent.finsuppLinearCombination_injective (linearIndependent_schur ℤ) ?_
      rw [map_sum, Finsupp.linearCombination_apply, ← hc, hr]
      simp only [Finsupp.linearCombination_single]
    rw [hc', ← Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by
      rw [Int.cast_add, add_mul, add_smul]]
    simp only [Int.cast_zero, zero_mul, zero_smul, Finsupp.sum_single_index, map_sum,
      LinearMap.map_smulₛₗ, map_mul, map_intCast]
    have hαne : σ (α : R) ≠ 0 := (α.isUnit.map σ).ne_zero
    have hQmap : (αK : K) • ClosedSkein.map h (Q lam) = σ (α : R) • ClosedSkein.map h (Q lam) := by
      rw [hQK, ← LinearMap.map_smulₛₗ, hQlam, map_closure, mapCoeff_aistonMortonElement h hs']
    have hαeq : (αK : K) = σ (α : R) := by
      have hne : aistonMortonElement (1 : Kˣ) s' lam ≠ 0 := by
        rw [aistonMortonElement, mkAlgHom_eq_skeinClass]
        exact (exists_smul_mul_self (1 : Kˣ) s' rfl hst lam).1
      have e1 := congrArg (SkeinAlgebra.mapCoeff h _) hα
      rw [map_mul, SkeinAlgebra.mapCoeff_smul, mapCoeff_aistonMortonElement h hs', hαK] at e1
      exact smul_left_injective K hne e1
    rw [map_smul, Algebra.mul_smul_comm, map_smul, hαeq] at hval
    rw [← inv_smul_smul₀ hαne (ClosedSkein.map h (Φ (Q lam))), h3, smul_comm, hval,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hT : σ ((v ^ (-(n * l)) * w ^ (n * (2 * ν.contentSum)) : Rˣ) : R) =
        σ ((v ^ (-(n * l)) : Rˣ) : R) *
          ((Units.map (σ : R →* K) w ^ (n * (2 * ν.contentSum)) : Kˣ) : K) := by
      rw [Units.val_mul, map_mul, ← map_zpow]
      rfl
    rw [smul_smul, hT]
    congr 1
    ring

include hs' hst hinjOn hQ in
/-- **The full twist on a closed idempotent**, over the ring: it multiplies `Q_μ` by
`v ^ (-|μ|) s ^ κ_μ`. -/
theorem apply_idempotentClosure_twist
    (hΦ : ∀ (l : ℕ) (β : BraidGroup l) (hl : l ≤ 1 * l),
      Φ (braidClosure 1 v _ β) = ((v ^ (-((1 : ℤ) * l)) : Rˣ) : R) •
        braidClosure 1 v _ (torusBraid (1 * l) (l * (1 : ℤ)) * SkeinAlgebra.castBraid hl β))
    (μ : YoungDiagram) :
    Φ (Q μ) = ((v ^ (-(μ.cells.card : ℤ)) * s ^ (2 * μ.contentSum) : Rˣ) : R) • Q μ := by
  have hψ : IsPowerSumPlethysm 1 (RingHom.id (MvPolynomial ℕ ℤ)) := fun k _ => by
    rw [RingHom.id_apply, one_mul]
  rw [apply_idempotentClosure h hs' hst hinjOn hQ Nat.one_pos (pow_one s) (n := 1)
    isCoprime_one_right hΦ hψ μ (c := Finsupp.single μ 1) (by simp),
    Finsupp.sum_single_index (by simp)]
  simp

end Descent

end Homfly.TorusPlethysm
