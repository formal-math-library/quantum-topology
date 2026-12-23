import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.KroneckerBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Charts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Collapse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.TangentPlanes

/-!
# The determinant line along the exceptional sphere

Where a pair on a blow-up is multiplication by `i` in the two charts along the exceptional
sphere, the determinant line of its tangent planes over the sphere is the dual of the
tautological one: a non-zero vector of it at a line gives the non-zero vector of that line on
which it takes the value one.  So the punctured plane receives the non-zero vectors over the
sphere, by a map over the sphere.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.exceptional`: the
  exceptional sphere.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.chartImage`: the tangent vectors of
  a chart in `ℂⁿ`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.exists_toPuncturedPlane`:
  the map. -/

open scoped Manifold ContDiff Topology ComplexConjugate

open Set Function Filter Metric Topology AlgebraicTopology BordismB Kirby Kirby.ProjectivePlane
  FurtherProofs.DInvariant.Kirby.ProjectivePlane

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

open FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp (C2 planeChart affineCoord
  affineCoord_apply)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
@[reducible] private def S2 : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- A point of the line at infinity has coordinates with last one zero. -/
theorem exists_mk_eq_infLine (z : S2) :
    ∃ w : { v : Fin 3 → ℂ // v ≠ 0 }, w.1 2 = 0 ∧ infLine z = mk w := by
  show ∃ w : { v : Fin 3 → ℂ // v ≠ 0 }, w.1 2 = 0 ∧ lineFun isLinePair_infinity z = mk w
  rw [lineFun]
  split_ifs
  · exact ⟨_, by simp, rfl⟩
  · exact ⟨_, by simp, rfl⟩

/-- On the line at infinity a chart has second coordinate zero. -/
theorem snd_eq_zero_of_planeChart_eq {k : Fin 3} (hk : k ≠ 2) {q : C2} {z : S2}
    (e : planeChart k q = infLine z) : q.2 = 0 := by
  obtain ⟨w, hw, hz⟩ := exists_mk_eq_infLine z
  rw [hz, planeChart, chartInv] at e
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 e
  have h2 : vec k (toR4.symm (affineCoord q)) 2 = 0 := by
    simpa [hw] using (congrFun ha 2).symm
  rw [vec_last hk, affineCoord_apply, ContinuousLinearEquiv.symm_apply_apply] at h2
  have hu : ((1 + Complex.normSq q.1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne'
  simpa using (mul_eq_zero.1 h2).resolve_left hu

/-- The homogeneous coordinates on the line of a point of a chart. -/
def homVec (k : Fin 3) (q : C2) : C2 := (vec k (q.1, 0) 0, vec k (q.1, 0) 1)

/-- They are not both zero. -/
theorem homVec_ne_zero {k : Fin 3} (hk : k ≠ 2) (q : C2) : homVec k q ≠ 0 := fun h => by
  fin_cases k
  · simpa [homVec, vec_zero] using congrArg Prod.fst h
  · simpa [homVec, vec_one] using congrArg Prod.snd h
  · exact hk rfl

/-- They are continuous. -/
theorem continuous_homVec (k : Fin 3) : Continuous (homVec k) :=
  ((contDiff_vec k 0).continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
    ((contDiff_vec k 1).continuous.comp (continuous_fst.prodMk continuous_const))

/-- A vector of the plane which is not zero as a point of the line at infinity. -/
def toInfinity : C(↥({0}ᶜ : Set C2), ↥({origin}ᶜ : Set ProjectivePlane)) where
  toFun v := ⟨mk ⟨![v.1.1, v.1.2, 0], fun h => v.2 (Prod.ext (congrFun h 0) (congrFun h 1))⟩,
    mem_compl_origin.2 (not_and_or.1 fun h => v.2 (Prod.ext h.1 h.2))⟩
  continuous_toFun := (continuous_mk.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _

/-- The line through a multiple of the coordinates of a point of a chart is the point. -/
theorem sphereProj_toInfinity {k : Fin 3} (hk : k ≠ 2) {q : C2} {z : S2}
    (e : planeChart k q = infLine z) {a : ℂ} {v : ↥({0}ᶜ : Set C2)}
    (hv : (v : C2) = a • homVec k q) : sphereProj (toInfinity v) = z := by
  have hq := snd_eq_zero_of_planeChart_eq hk e
  have hz : toInfinity v = infinityLine z := by
    refine Subtype.ext (Eq.trans ?_ e)
    rw [planeChart, chartInv]
    refine mk_eq_mk_iff.2 ⟨a, funext fun l => ?_⟩
    show a * vec k (toR4.symm (affineCoord q)) l = ![v.1.1, v.1.2, 0] l
    rw [affineCoord_apply, ContinuousLinearEquiv.symm_apply_apply, hq, hv]
    fin_cases k
    · fin_cases l <;> simp [homVec, vec_zero]
    · fin_cases l <;> simp [homVec, vec_one]
    · exact absurd rfl hk
  rw [hz]
  exact ContinuousMap.congr_fun sphereProj_infinityLine z

/-- Punctured `ℂ × ℂ` has no classes of degree two. -/
theorem subsingleton_cohomology_two_puncturedPlane :
    Subsingleton (singularCohomologyB ℤ ↥({0}ᶜ : Set C2) ℤ 2) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℤ 3
  obtain ⟨h⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere (F := R4)
  have := hx.subsingleton (j := 2) two_ne_zero (by norm_num)
  have := (singularCohomologyB.equivOfHomotopyEquiv ℤ ℤ 2 h).symm.toEquiv.subsingleton
  exact (singularCohomologyB.equivOfHomotopyEquiv ℤ ℤ 2
    (toR4.toHomeomorph.subtype (q := (· ∈ ({0}ᶜ : Set R4))) fun p => by
      simp).toHomotopyEquiv).symm.toEquiv.subsingleton

variable {A B : BordismB.ClosedOrientedManifold 3} {W W' : BordismB A B} {i : R4 → W.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : reversedPlane.carrier → W'.carrier}

/-- The exceptional sphere. -/
def IsBlowUp.exceptional (h : IsBlowUp W W' i j₁ j₂) : C(S2, W'.carrier) :=
  (rightMap h).comp infinityLine

variable {n : ℕ} {ι : W'.carrier → EuclideanSpace ℝ (Fin n)}
  {S : AlmostComplexPair W'.orientation}

/-- A tangent vector of a chart in the complex coordinates of an immersion. -/
def chartImage (j₂ : reversedPlane.carrier → W'.carrier) (S : AlmostComplexPair W'.orientation)
    (ι : W'.carrier → EuclideanSpace ℝ (Fin n)) (k : Fin 3) (q v : C2) : Fin n → ℂ :=
  S.complexDiff ι (chartMap j₂ k q) (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) (chartMap j₂ k) q v)

/-- The Plücker vector of the coordinate vectors of a chart. -/
@[reducible] def chartPlucker (j₂ : reversedPlane.carrier → W'.carrier)
    (S : AlmostComplexPair W'.orientation) (ι : W'.carrier → EuclideanSpace ℝ (Fin n)) (k : Fin 3)
    (q : C2) : Fin n → Fin n → ℂ :=
  plucker (chartImage j₂ S ι k q (1, 0)) (chartImage j₂ S ι k q (0, 1))

namespace IsBlowUp

/-- Where the structure is multiplication by `i`, the images of a chart are complex linear. -/
theorem chartImage_eq {k : Fin 3} {q : C2} (hP : chartMap j₂ k q ∉ S.punctures)
    (hJ : IsComplexAt j₂ S.J k q) (v : C2) :
    chartImage j₂ S ι k q v =
      v.1 • chartImage j₂ S ι k q (1, 0) + v.2 • chartImage j₂ S ι k q (0, 1) := by
  let D := mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) (chartMap j₂ k) q
  have hD : ∀ w : C2,
      chartImage j₂ S ι k q (Complex.I • w) = Complex.I • chartImage j₂ S ι k q w := fun w => by
    simp only [chartImage, ← hJ w]
    exact complexifiedDiff_J (S.J_J hP) _
  have hre : ∀ (t : ℝ) (w : C2),
      chartImage j₂ S ι k q (t • w) = (t : ℂ) • chartImage j₂ S ι k q w := fun t w => by
    have e : (D (t • w) : R4) = t • (D w : R4) := D.map_smul t w
    rw [Complex.coe_smul]
    exact (congrArg (S.complexDiff ι (chartMap j₂ k q)) e).trans
      ((S.complexDiff ι (chartMap j₂ k q)).map_smul t _)
  have hadd : ∀ w w' : C2, chartImage j₂ S ι k q (w + w') =
      chartImage j₂ S ι k q w + chartImage j₂ S ι k q w' := fun w w' => by
    have e : (D (w + w') : R4) = (D w : R4) + D w' := D.map_add w w'
    exact (congrArg (S.complexDiff ι (chartMap j₂ k q)) e).trans
      ((S.complexDiff ι (chartMap j₂ k q)).map_add _ _)
  have hz : ∀ (ζ : ℂ) (w : C2),
      chartImage j₂ S ι k q (ζ • w) = ζ • chartImage j₂ S ι k q w := fun ζ w => by
    rw [← Complex.re_add_im ζ, add_smul, add_smul, hadd, mul_smul, mul_smul,
      Complex.coe_smul ζ.re, Complex.coe_smul ζ.im, hre, hre, hD]
  rw [← hz, ← hz, ← hadd]
  congr 1
  simp

/-- The coordinate vectors of a chart stay independent. -/
theorem chartPlucker_ne_zero (h : IsBlowUp W W' i j₁ j₂)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) {k : Fin 3} (hk : k ≠ 2) {q : C2}
    (hP : chartMap j₂ k q ∉ S.punctures) (hJ : IsComplexAt j₂ S.J k q) :
    chartPlucker j₂ S ι k q ≠ 0 :=
  plucker_ne_zero_iff.2 fun s t e => by
    rw [← chartImage_eq hP hJ (s, t)] at e
    have h1 := (S.complexDiff_injective hinj _) (e.trans (map_zero _).symm)
    exact Prod.ext_iff.1 ((IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (h.isLocalDiffeomorph_chartMap hk q) (by simp)).injective
      (h1.trans (map_zero _).symm) : ((s, t) : C2) = 0)

/-- The Plücker vectors of the two charts on the sphere. -/
theorem chartPlucker_transition (h : IsBlowUp W W' i j₁ j₂) {q : C2} (hu : q.1 ≠ 0) (hq : q.2 = 0)
    (hP : chartMap j₂ 0 (q.1⁻¹, q.1 * q.2) ∉ S.punctures)
    (hJ : IsComplexAt j₂ S.J 0 (q.1⁻¹, q.1 * q.2)) :
    chartPlucker j₂ S ι 1 q = (-q.1⁻¹) • chartPlucker j₂ S ι 0 (q.1⁻¹, q.1 * q.2) := by
  let τ : C2 → C2 := fun p => (p.1⁻¹, p.1 * p.2)
  have hd : HasFDerivAt τ
      (((-(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (q.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + q.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)) q :=
    hasFDerivAt_transition hu
  have hdR := hd.restrictScalars ℝ
  have he : chartMap j₂ 1 =ᶠ[𝓝 q] chartMap j₂ 0 ∘ τ := by
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hu] with p hp
    exact chartMap_transition hp
  have hLL : ∀ v : C2, chartImage j₂ S ι 1 q v =
      chartImage j₂ S ι 0 (τ q) ((-(q.1 ^ 2)⁻¹) * v.1, q.1 * v.2 + q.2 * v.1) := fun v =>
    apply_of_transition he
      ((h.isLocalDiffeomorph_chartMap (by decide) (τ q)).mdifferentiableAt (by simp)) hdR
      (fun x w => S.complexDiff ι x w) v
  have hlin := fun v : C2 => chartImage_eq (ι := ι) hP hJ v
  show plucker (chartImage j₂ S ι 1 q (1, 0)) (chartImage j₂ S ι 1 q (0, 1)) = _
  rw [hLL, hLL, hlin, hlin (_, q.1 * (0, 1).2 + _), plucker_comb, hq]
  congr 1
  simp
  field_simp

/-- The determinant line over a point of the sphere in a chart. -/
theorem exists_eq_smul_chartPlucker (h : IsBlowUp W W' i j₁ j₂)
    (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι) (hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))
    (r : C(S2, ↥(S.punctures : Set W'.carrier)ᶜ)) {k : Fin 3} (hk : k ≠ 2) {q : C2} {z : S2}
    (hr : chartMap j₂ k q = (r z : W'.carrier)) (hJ : IsComplexAt j₂ S.J k q)
    (M : ((S.planeFamily ι hι hinj).comap r).Line) (hM : M.1.1 = z) :
    ∃ δ : ℂ, M.1.2 = δ • chartPlucker j₂ S ι k q := by
  obtain ⟨u, hu, v, hv, e⟩ := M.2
  have hP : chartMap j₂ k q ∉ S.punctures := hr ▸ (r z).2
  have hmemL : ∀ w ∈ ((S.planeFamily ι hι hinj).comap r).plane M.1.1, ∃ v : C2,
      w = v.1 • chartImage j₂ S ι k q (1, 0) + v.2 • chartImage j₂ S ι k q (0, 1) := by
    rw [hM]
    rintro w ⟨b, rfl⟩
    have key : ∀ (x y : W'.carrier), x = y → ∀ w : R4,
        S.complexDiff ι x w = S.complexDiff ι y w := fun x y e w => by subst e; rfl
    obtain ⟨v, hv⟩ := (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (h.isLocalDiffeomorph_chartMap hk q) (by simp)).surjective (b : R4)
    exact ⟨v, ((key _ _ hr.symm b).trans
      (congrArg (fun w : R4 => S.complexDiff ι (chartMap j₂ k q) w) hv.symm)).trans
        (chartImage_eq hP hJ v)⟩
  obtain ⟨v₁, rfl⟩ := hmemL u hu
  obtain ⟨v₂, rfl⟩ := hmemL v hv
  exact ⟨_, e.trans (plucker_comb _ _ _ _ _ _)⟩

/-- **The non-zero vectors of the determinant line along the exceptional sphere map to the
punctured plane** over the sphere. -/
theorem exists_toPuncturedPlane (h : IsBlowUp W W' i j₁ j₂)
    (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι) (hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))
    (r : C(S2, ↥(S.punctures : Set W'.carrier)ᶜ)) (hr : ∀ z, (r z : W'.carrier) = h.exceptional z)
    (hS : ∀ (k : Fin 3) (q : C2), k ≠ 2 → q.2 = 0 →
      chartMap j₂ k q ∉ S.punctures ∧ IsComplexAt j₂ S.J k q) :
    ∃ Λ : C(↥((S.planeFamily ι hι hinj).comap r).lineNeZero, ↥({0}ᶜ : Set C2)),
      ∀ M, (sphereProj.comp toInfinity) (Λ M) =
        ((S.planeFamily ι hι hinj).comap r).lineProj M.1 := by
  classical
  let O : Fin 3 → Set S2 := fun k => infLine ⁻¹' affine k
  have hO : ∀ k, IsOpen (O k) := fun k => (isOpen_affine k).preimage infLine.continuous
  let qk : Fin 3 → S2 → C2 := fun k z => affineCoord.symm (chartFun k (infLine z))
  have hqk : ∀ {k z}, z ∈ O k → planeChart k (qk k z) = infLine z := fun {k z} hz => by
    simp only [qk, planeChart, affineCoord.apply_symm_apply]
    exact chartInv_chartFun hz
  have hqc : ∀ k, ContinuousOn (qk k) (O k) := fun k =>
    affineCoord.symm.continuous.comp_continuousOn
      ((chart k).continuousOn.comp infLine.continuous.continuousOn fun z hz => hz)
  have hq2 : ∀ {k z}, k ≠ 2 → z ∈ O k → (qk k z).2 = 0 := fun hk hz =>
    snd_eq_zero_of_planeChart_eq hk (hqk hz)
  have hcover : ∀ z, z ∈ O 0 ∨ z ∈ O 1 := fun z => compl_origin_subset (line_infinity_ne_origin z)
  have hqr : ∀ {k z}, z ∈ O k → chartMap j₂ k (qk k z) = (r z : W'.carrier) := fun {k z} hz =>
    (congrArg (planeMap j₂) (hqk hz)).trans (hr z).symm
  let T : PlaneFamily S2 n := (S.planeFamily ι hι hinj).comap r
  -- the vector on which a non-zero vector of the determinant line takes the value one
  let base : ↥T.lineNeZero → S2 := fun M => M.1.1.1
  have hbase : Continuous base := T.lineProj.continuous.comp continuous_subtype_val
  let sgn : Fin 3 → ℂ := fun k => if k = 1 then 1 else -1
  let coef : Fin 3 → ↥T.lineNeZero → ℂ := fun k M =>
    invFun (fun δ : ℂ => δ • chartPlucker j₂ S ι k (qk k (base M))) M.1.1.2
  have hcoef : ∀ {k} (M : ↥T.lineNeZero), k ≠ 2 → base M ∈ O k →
      coef k M ≠ 0 ∧ M.1.1.2 = coef k M • chartPlucker j₂ S ι k (qk k (base M)) :=
    fun {k} M hk hz => by
    obtain ⟨δ, hδ⟩ := h.exists_eq_smul_chartPlucker hι hinj r hk (hqr hz)
      (hS k _ hk (hq2 hk hz)).2 M.1 rfl
    have e : coef k M • chartPlucker j₂ S ι k (qk k (base M)) = M.1.1.2 :=
      invFun_eq (f := fun δ : ℂ => δ • chartPlucker j₂ S ι k (qk k (base M))) ⟨δ, hδ.symm⟩
    exact ⟨fun h0 => M.2 (by rw [← e, h0, zero_smul]), e.symm⟩
  let val : Fin 3 → ↥T.lineNeZero → C2 := fun k M =>
    ((coef k M)⁻¹ * sgn k) • homVec k (qk k (base M))
  have hsgn : ∀ k, sgn k ≠ 0 := fun k => by simp [sgn]; split_ifs <;> norm_num
  have hagree : ∀ M, base M ∈ O 0 → base M ∈ O 1 → val 0 M = val 1 M := fun M h₀ h₁ => by
    obtain ⟨hu, e⟩ := h.eq_transition (q := qk 1 (base M)) (q' := qk 0 (base M))
      (congrArg (planeMap j₂) ((hqk h₁).trans (hqk h₀).symm))
    obtain ⟨hc₁, e₁⟩ := hcoef M (by decide) h₁
    obtain ⟨hc₀, e₀⟩ := hcoef M (by decide) h₀
    have hP₀ := hS 0 _ (by decide) (hq2 (by decide) h₀)
    rw [h.chartPlucker_transition hu (hq2 (by decide) h₁) (e ▸ hP₀.1) (e ▸ hP₀.2), ← e, smul_smul,
      e₀] at e₁
    have hcc : coef 0 M = coef 1 M * -(qk 1 (base M)).1⁻¹ :=
      smul_left_injective ℂ (h.chartPlucker_ne_zero hinj (by decide) hP₀.1 hP₀.2) e₁
    simp only [val, hcc, e, homVec, vec_zero, vec_one, sgn]
    refine Prod.ext ?_ ?_ <;> simp <;> field_simp
  let v : ↥T.lineNeZero → C2 := fun M => if base M ∈ O 1 then val 1 M else val 0 M
  have hv : ∀ {k} (M : ↥T.lineNeZero), k ≠ 2 → base M ∈ O k → v M = val k M :=
    fun {k} M hk hz => by
    by_cases h1 : base M ∈ O 1
    · rcases ((by decide : ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1) k hk) with rfl | rfl
      · exact (if_pos h1).trans (hagree M hz h1).symm
      · exact if_pos h1
    · obtain rfl : k = 0 := by
        fin_cases k
        · rfl
        · exact absurd hz h1
        · exact absurd rfl hk
      exact if_neg h1
  have hvne : ∀ M, v M ≠ 0 := fun M => by
    rcases hcover (base M) with hz | hz
    all_goals
      rw [hv M (by decide) hz]
      exact smul_ne_zero (mul_ne_zero (inv_ne_zero (hcoef M (by decide) hz).1) (hsgn _))
        (homVec_ne_zero (by decide) _)
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun M₀ => by
    obtain ⟨k, hk, hz⟩ : ∃ k : Fin 3, k ≠ 2 ∧ base M₀ ∈ O k := (hcover (base M₀)).elim
      (fun h => ⟨0, by decide, h⟩) fun h => ⟨1, by decide, h⟩
    obtain ⟨a₁, ha₁⟩ := Function.ne_iff.1 (h.chartPlucker_ne_zero (ι := ι) hinj hk
      (hS k _ hk (hq2 hk hz)).1 (hS k _ hk (hq2 hk hz)).2)
    obtain ⟨a₂, ha₂⟩ := Function.ne_iff.1 ha₁
    have hq : ContinuousAt (fun M : ↥T.lineNeZero => qk k (base M)) M₀ :=
      ((hqc k).continuousAt ((hO k).mem_nhds hz)).comp hbase.continuousAt
    have hLc : ∀ w : C2, ContinuousAt (fun z : ↥(O k) => chartImage j₂ S ι k (qk k z) w)
        ⟨base M₀, hz⟩ := fun w =>
      S.continuousAt_complexDiff hι (b := fun z : ↥(O k) => chartMap j₂ k (qk k z))
        (f := fun z : ↥(O k) => mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) (chartMap j₂ k) (qk k z) w)
        (fun z => (hS k _ hk (hq2 hk z.2)).1)
        (((IsLocalDiffeomorph.contMDiff (h.isLocalDiffeomorph_chartMap hk)).continuous_tangentMap
          (by simp)).comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, C2)).symm.continuous.comp
            ((hqc k).domRestrict.prodMk continuous_const))).continuousAt
    have hPc : ContinuousAt
        (fun M : ↥T.lineNeZero => chartPlucker j₂ S ι k (qk k (base M)) a₁ a₂) M₀ := by
      have h1 : ContinuousAt (fun z : ↥(O k) => chartPlucker j₂ S ι k (qk k z) a₁ a₂)
          ⟨base M₀, hz⟩ := by
        simp only [chartPlucker, plucker]
        exact ((continuousAt_pi.1 (hLc _) a₁).mul (continuousAt_pi.1 (hLc _) a₂)).sub
          ((continuousAt_pi.1 (hLc _) a₂).mul (continuousAt_pi.1 (hLc _) a₁))
      have h3 : ContinuousAt (fun z : S2 => chartPlucker j₂ S ι k (qk k z) a₁ a₂) (base M₀) :=
        ((hO k).isOpenEmbedding_subtypeVal.continuousAt_iff (g := fun z : S2 =>
          chartPlucker j₂ S ι k (qk k z) a₁ a₂) (x := ⟨base M₀, hz⟩)).1 h1
      exact h3.comp hbase.continuousAt
    have hMc : ContinuousAt (fun M : ↥T.lineNeZero => M.1.1.2 a₁ a₂) M₀ := by
      fun_prop
    have hM₀ : M₀.1.1.2 a₁ a₂ ≠ 0 := by
      rw [(hcoef M₀ hk hz).2]
      exact mul_ne_zero (hcoef M₀ hk hz).1 ha₂
    have hcont : ContinuousAt (fun M : ↥T.lineNeZero =>
        (chartPlucker j₂ S ι k (qk k (base M)) a₁ a₂ / M.1.1.2 a₁ a₂ * sgn k) •
          homVec k (qk k (base M))) M₀ :=
      ((hPc.div hMc hM₀).mul continuousAt_const).smul
        ((continuous_homVec k).continuousAt.comp hq)
    refine hcont.congr ?_
    filter_upwards [((hO k).preimage hbase).mem_nhds hz,
      hPc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds ha₂)] with M hM hMP
    rw [hv M hk hM]
    obtain ⟨hc0, e⟩ := hcoef M hk hM
    have hMP' : chartPlucker j₂ S ι k (qk k (base M)) a₁ a₂ ≠ 0 := hMP
    simp only [val, e, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel_right₀ hMP' (coef k M)]
  let Λ : C(↥T.lineNeZero, ↥({0}ᶜ : Set C2)) := ⟨fun M => ⟨v M, hvne M⟩, hvc.subtype_mk _⟩
  refine ⟨Λ, fun M => ?_⟩
  rcases hcover (base M) with hz | hz
  all_goals
    exact sphereProj_toInfinity (by decide) (hqk hz) (hv M (by decide) hz)

end IsBlowUp

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
