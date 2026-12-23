/-
Homogeneous coordinates near the classes with spinors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliQuotient

/-!
# Homogeneous coordinates near the classes with spinors

The coordinates of the moduli space from the Szegő kernel have poles at the classes with spinors.
Divided by the determinant at a separating pair they are smooth and have no common zeros.

## Main definition

* `FurtherTheory.Faithful.thetaCoordinates`

## Main results

* `FurtherTheory.Faithful.isEntrySmoothAt_thetaCoordinates`
* `FurtherTheory.Faithful.thetaCoordinates_ne_zero`
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The coordinates from the Szegő kernel, divided by the conjugate of its determinant at `p` and
`q` and extended continuously to the classes with spinors. -/
def thetaCoordinates (h : SurfaceGroupExtension 2 →* SL(2, ℝ)) (x : Fin 3 → ℂ) (p q : ℂ) :
    SpecialUnitaryModuli 2 2 0 → Fin 4 → ℂ :=
  extendFrom (spinorLocus h)ᶜ fun y => (conj (szegoDet h p q y))⁻¹ • szegoCoordinates h x y

/-- The determinant at two points is a linear function of the coordinates. -/
theorem exists_linear_szegoCoordinates {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}
    (hx : Szego.IsTriple (markingHom h) x m) {p q : ℂ} (hp : p ∈ upperHalfPlaneSet)
    (hq : q ∈ upperHalfPlaneSet) (hpq : ∀ γ, moebius (markingHom h γ) p ≠ q) :
    ∃ Λ : (Fin 4 → ℂ) →L[ℂ] ℂ, ∀ y ∉ spinorLocus h,
      Λ (szegoCoordinates h x y) = conj (szegoDet h p q y) := by
  have hpc := isProperCocompact_markingHom le_rfl hh
  have hfree := eq_one_of_moebius_markingHom le_rfl hh
  obtain ⟨y₁, hy₁⟩ := nonempty_compl_spinorLocus hh
  obtain ⟨ρ₁, rfl⟩ := isOpenQuotientMap_mk.surjective y₁
  have hS₁ := (mk_notMem_spinorLocus.1 hy₁).isSzegoKernel hpc hfree
  set S₁ := szegoKernel (markingHom h) (surfaceHom ρ₁)
  set A := (S₁ p q).det - ∑ k, Szego.values x S₁ k * (m k p * m k q)
  refine ⟨conj A • ContinuousLinearMap.proj 0 + ∑ k : Fin 3, conj (m k p * m k q) •
    ContinuousLinearMap.proj k.succ, fun y hy => ?_⟩
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective y
  have hS := (mk_notMem_spinorLocus.1 hy).isSzegoKernel hpc hfree
  have h1 : ∀ k, szegoCoordinates h x (Quotient.mk'' ρ) k.succ =
      conj (Szego.values x (szegoKernel (markingHom h) (surfaceHom ρ)) k) := fun k => by
    rw [Szego.values, ← szegoDet_mk le_rfl hh hS (hx.mem _) (hx.mem _)]
    rfl
  rw [szegoDet_mk le_rfl hh hS hp hq, Szego.det_eq_add_sum hS hS₁ hpc hfree hx hp hq hpq]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, h1, smul_eq_mul]
  rw [show szegoCoordinates h x (Quotient.mk'' ρ) 0 = 1 from rfl]
  simp only [A, map_add, map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]
  have h2 : ∀ k, conj (m k p) * conj (m k q) * conj (Szego.values x (szegoKernel (markingHom h)
    (surfaceHom ρ)) k) = conj (Szego.values x (szegoKernel (markingHom h) (surfaceHom ρ)) k) *
      (conj (m k p) * conj (m k q)) := fun k => mul_comm _ _
  simp only [h2]
  ring

section Family

variable (Q : QuantumModuli 2 2 0) {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension 2 →* SL(2, ℝ)} {z : T}
  {ρ : centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0)} {p q : ℂ}
  (hh : ∀ z, IsTeichmullerPoint (h z))
  (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)
  (hpq : IsSeparatingPair (markingHom (h z)) (surfaceHom ρ) p q) {x : Fin 3 → ℂ}
  {m : Fin 3 → ℂ → ℂ} (hx : Szego.IsTriple (markingHom (h z)) x m)
  (hpx : ∀ i γ, moebius (markingHom (h z) γ) (x i) ≠ p)
  (hqx : ∀ i γ, moebius (markingHom (h z) γ) (x i) ≠ q)
include Q hh hs hpq hx hpx hqx

/-- Near a class the coordinates are smooth, and the first one is zero where there are spinors. -/
theorem exists_contDiffAt_thetaCoordinates :
    ∃ Φ : T × (Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin 4 → ℂ, ContDiffAt ℝ ∞ Φ (z, entries ρ) ∧
      ∀ᶠ y : T × centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0) in 𝓝 (z, ρ),
        thetaCoordinates (h y.1) x p q (Quotient.mk'' y.2) = Φ (y.1, entries y.2) ∧
        Φ (y.1, entries y.2) 0 = (conj (szegoDet (h y.1) p q (Quotient.mk'' y.2)))⁻¹ ∧
        (Quotient.mk'' y.2 ∉ spinorLocus (h y.1) → Φ (y.1, entries y.2) =
          (conj (szegoDet (h y.1) p q (Quotient.mk'' y.2)))⁻¹ •
            szegoCoordinates (h y.1) x (Quotient.mk'' y.2)) := by
  obtain ⟨F, hF, hFS⟩ := isEntrySmoothAt_inv_szegoDet le_rfl hh hs hpq
  have hq : ∀ i γ, moebius (markingHom (h z) γ) q ≠ x i := fun i γ e => hqx i γ⁻¹ (by
    rw [← e, map_inv, moebius_inv_moebius _ hpq.right_mem])
  have h1 : ∀ k : Fin 3, _ := fun k => exists_contDiffAt_szegoDet_div le_rfl hh hs hpq
    (hx.mem (k + 1)) (hx.mem (k + 2)) (hq _) (hq _) (hpx _)
      (hx.moebius_ne (by fin_cases k <;> decide))
  choose G hG hGS using h1
  have hΦ : ContDiffAt ℝ ∞ (fun y => Matrix.vecCons (conj (F y)) fun k => conj (G k y))
      (z, entries ρ) := contDiffAt_pi.2 fun i => by
    refine Fin.cases ?_ (fun k => ?_) i
    exacts [conjCLE.contDiff.contDiffAt.comp _ hF, conjCLE.contDiff.contDiffAt.comp _ (hG k)]
  have h2 : ∀ᶠ y : T × centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0) in 𝓝 (z, ρ),
      Quotient.mk'' y.2 ∉ spinorLocus (h y.1) →
        (conj (szegoDet (h y.1) p q (Quotient.mk'' y.2)))⁻¹ •
          szegoCoordinates (h y.1) x (Quotient.mk'' y.2) =
        Matrix.vecCons (conj (F (y.1, entries y.2))) fun k => conj (G k (y.1, entries y.2)) := by
    filter_upwards [hFS, eventually_all.2 hGS] with y h3 h4 hy
    refine funext fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, ← h3, map_inv₀]
      exact mul_one _
    · rw [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_succ, ← h4 k hy, map_div₀, div_eq_inv_mul]
      rfl
  refine ⟨_, hΦ, ?_⟩
  filter_upwards [eventually_extendFrom_eq (.of_forall fun z => dense_compl_spinorLocus Q (hh z))
    (f := fun z y => (conj (szegoDet (h z) p q y))⁻¹ • szegoCoordinates (h z) x y) hΦ h2, h2, hFS]
      with y h3 h4 h5
  refine ⟨h3, ?_, fun hy => (h4 hy).symm⟩
  rw [Matrix.cons_val_zero, ← h5, map_inv₀]

/-- **The coordinates are smooth** near every class. -/
theorem isEntrySmoothAt_thetaCoordinates :
    IsEntrySmoothAt (fun z ρ => thetaCoordinates (h z) x p q (Quotient.mk'' ρ)) z ρ := by
  obtain ⟨Φ, hΦ, h1⟩ := exists_contDiffAt_thetaCoordinates Q hh hs hpq hx hpx hqx
  exact ⟨Φ, hΦ, h1.mono fun y hy => hy.1⟩

/-- The first coordinate. -/
theorem thetaCoordinates_zero : thetaCoordinates (h z) x p q (Quotient.mk'' ρ) 0 =
    (conj (szegoDet (h z) p q (Quotient.mk'' ρ)))⁻¹ := by
  obtain ⟨Φ, -, h1⟩ := exists_contDiffAt_thetaCoordinates Q hh hs hpq hx hpx hqx
  exact (congrFun h1.self_of_nhds.1 0).trans h1.self_of_nhds.2.1

/-- The coordinates of a class without spinors. -/
theorem thetaCoordinates_eq (hρ : Quotient.mk'' ρ ∉ spinorLocus (h z)) :
    thetaCoordinates (h z) x p q (Quotient.mk'' ρ) =
      (conj (szegoDet (h z) p q (Quotient.mk'' ρ)))⁻¹ •
        szegoCoordinates (h z) x (Quotient.mk'' ρ) := by
  obtain ⟨Φ, -, h1⟩ := exists_contDiffAt_thetaCoordinates Q hh hs hpq hx hpx hqx
  exact h1.self_of_nhds.1.trans (h1.self_of_nhds.2.2 hρ)

/-- **The coordinates have no common zeros.** -/
theorem thetaCoordinates_ne_zero : thetaCoordinates (h z) x p q (Quotient.mk'' ρ) ≠ 0 := by
  obtain ⟨Λ, hΛ⟩ := exists_linear_szegoCoordinates (hh z) hx hpq.left_mem hpq.right_mem
    (moebius_ne_of_forall_ne hpq.left_mem hpq.moebius_ne)
  have hd := dense_compl_spinorLocus Q (hh z)
  have h1 : Tendsto (fun y => Λ (thetaCoordinates (h z) x p q y)) (𝓝 (Quotient.mk'' ρ)) _ :=
    (Λ.continuous.continuousAt.comp (IsEntrySmoothAt.continuousAt
      (G := fun z => thetaCoordinates (h z) x p q)
        (isEntrySmoothAt_thetaCoordinates Q hh hs hpq hx hpx hqx))).tendsto
  have h2 : ∀ᶠ y in 𝓝 (Quotient.mk'' ρ), y ∉ spinorLocus (h z) →
      Λ (thetaCoordinates (h z) x p q y) = 1 := by
    filter_upwards [(Continuous.prodMk_right z).continuousAt.eventually
      (eventually_isSeparatingPair le_rfl hh hs hpq)] with y hy hyD
    obtain ⟨ρ', rfl⟩ := isOpenQuotientMap_mk.surjective y
    have hpq' := hy ρ' rfl
    rw [thetaCoordinates_eq Q hh hs hpq' hx hpx hqx hyD, map_smul, hΛ _ hyD, smul_eq_mul,
      inv_mul_cancel₀ ((map_ne_zero _).2 (szegoDet_ne_zero le_rfl (hh z) hpq' hyD))]
  have h3 : Λ (thetaCoordinates (h z) x p q (Quotient.mk'' ρ)) = 1 :=
    tendsto_nhds_unique_of_frequently_eq h1 tendsto_const_nhds
      ((mem_closure_iff_frequently.1 (hd (Quotient.mk'' ρ))).and_eventually h2 |>.mono
        fun y hy => hy.2 hy.1)
  intro h0
  rw [h0, map_zero] at h3
  exact zero_ne_one h3

end Family

end FurtherTheory.Faithful

end
