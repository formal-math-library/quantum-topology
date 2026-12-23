/-
Families of weak solutions near a map of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Coefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.Forms
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.WeakSolutions

/-!
# Families of weak solutions

If the linearised equation with its border is invertible and the defect is small, there is exactly
one small weak solution for small values of the added equations, and it depends differentiably on
them.

## Main results

* `KnotContact.Gluing.exists_weak_family`
-/

open Set Metric Topology Filter MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone)
open FloerAnalysis
open ScaledHalfPlane (IsMarking IsWeight area scale sections operator)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- The defect of a smooth map is measurable. -/
theorem aestronglyMeasurable_defect {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {w : ℂ → ℝ}
    {u : ℂ → Phase} (hX : IsMarking X) (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hu : ContDiffOn ℝ ∞ u (upperHalf \ X))
    (h : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0 ∧ (complexFrame J (u z)).IsInvertible) :
    AEStronglyMeasurable (defect N J X u) (area X w) := by
  refine (ScaledHalfPlane.aestronglyMeasurable_of_continuousOn (X := X) ?_).mono_ac
    (ScaledHalfPlane.area_absolutelyContinuous X w)
  have hd (e : ℂ) : ContinuousOn (fun z => scale X z • fderivWithin ℝ u upperHalf z e)
      (upperHalf \ X) := (ScaledHalfPlane.continuousOn_scale hX).smul
    ((ScaledHalfPlane.continuousOn_fderivWithin hu).clm_apply continuousOn_const)
  have hP : ContinuousOn (fun z => complexFrame J (u z)) (upperHalf \ X) := fun z hz =>
    (contDiffAt_complexFrame hJ (h z hz).1).continuousAt.comp_continuousWithinAt
      (hu.continuousOn z hz)
  have hi : ContinuousOn (fun z => (complexFrame J (u z)).inverse) (upperHalf \ X) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (f := fun z => complexFrame J (u z))
      ((h z hz).2.contDiffAt_map_inverse (n := 1)).continuousAt (hP z hz)
  have hJu : ContinuousOn (fun z => J (u z)) (upperHalf \ X) := fun z hz =>
    (hJ.contDiffAt (isOpen_fibre_ne_zero.mem_nhds (h z hz).1)).continuousAt.comp_continuousWithinAt
      (hu.continuousOn z hz)
  refine (hi.clm_apply ((hd 1).add (hJu.clm_apply (hd Complex.I)))).congr fun z hz => ?_
  rw [defect, lowTerm_zero hN (h z hz).1]
  simp [turn]

/-- Bounds for the jets with the added unknowns. -/
theorem norm_addUnknowns_le {X : Finset ℂ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ Vec}
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : GLUB.Jets (area X w) 4 Vec (sections X w F)}
    (hA : ∀ ξ, (A.val ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).1) ∧
      (A.ds ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.1) ∧
      (A.dt ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.2))
    {T : P →L[ℝ] Lp E 4 (area X w)} {S : ℝ} {hS : 0 ≤ S}
    {hT : ∀ q, ∀ᵐ z ∂area X w, ‖T q z‖ ≤ S * ‖q‖} :
    ‖(addUnknowns A T S hS hT).dt‖ ≤ 1 ∧ ‖(addUnknowns A T S hS hT).val‖ ≤ 1 + ‖T‖ := by
  have hinl : ‖ContinuousLinearMap.inl ℝ Vec E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hinr : ‖ContinuousLinearMap.inr ℝ Vec E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have h1 : ∀ ξ, ‖A.dt ξ‖ ≤ ‖ξ‖ := fun ξ => Lp.norm_le_norm_of_ae_le (by
    filter_upwards [(hA ξ).2.2] with z hz
    rw [hz]
    exact (norm_snd_le _).trans (norm_snd_le _))
  have h2 : ∀ ξ, ‖A.val ξ‖ ≤ ‖ξ‖ := fun ξ => Lp.norm_le_norm_of_ae_le (by
    filter_upwards [(hA ξ).1] with z hz
    rw [hz]
    exact norm_fst_le _)
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine (ContinuousLinearMap.le_of_opNorm_le _ ((ContinuousLinearMap.norm_compLpL_le _).trans
      hinl) (A.dt x.1)).trans ?_
    exact mul_le_mul_of_nonneg_left ((h1 x.1).trans (norm_fst_le x)) zero_le_one
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine (norm_add_le ((ContinuousLinearMap.inl ℝ Vec E).compLpL 4 (area X w) (A.val x.1))
      ((ContinuousLinearMap.inr ℝ Vec E).compLpL 4 (area X w) (T x.2))).trans ?_
    rw [add_mul]
    refine add_le_add ((ContinuousLinearMap.le_of_opNorm_le _ ((ContinuousLinearMap.norm_compLpL_le
      _).trans hinl) _).trans (mul_le_mul_of_nonneg_left ((h2 x.1).trans (norm_fst_le x))
        zero_le_one)) ((ContinuousLinearMap.le_of_opNorm_le _ ((ContinuousLinearMap.norm_compLpL_le
      _).trans hinr) _).trans ?_)
    rw [one_mul]
    exact (T.le_opNorm x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))

/-- **The small weak solutions** for given coefficients. -/
theorem exists_weak_solutions {U Q : Type*} [Fintype U] [DecidableEq U] [Fintype Q]
    {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {w : ℂ → ℝ} {u : ℂ → Phase} {m : Motion U}
    {f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)} {n : ℕ} {C M : ℝ}
    (hadm : (linearised N J X w u m f).IsAdmissible n C)
    (hinv : (linearised N J X w u m f).IsInvertible M) (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hu : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0 ∧ (∀ v, J (u z) (J (u z) v) = -v) ∧
      (complexFrame J (u z)).IsInvertible)
    (hm : Continuous m.part) (hmC : ∀ z, ‖m.part z‖ ≤ C)
    (hmL : ∀ j, eLpNorm (fun z => m.part z (Pi.single j 1)) 4 (area X w) ≤ ENNReal.ofReal C)
    {c : GLUB.Coefficients (area X w) 4 (Vec × ℂ × ℂ)}
    (hc : IsEquation N J X u (fun _ q => slopeOf ((1 / 2 : ℝ) • q)) c)
    {A : GLUB.Jets (area X w) 4 Vec (sections X w fun s => boundarySpace N J (u s))}
    (hA : ∀ ξ, (A.val ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).1) ∧
      (A.ds ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.1) ∧
      (A.dt ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.2))
    {D r s : ℝ} (hD : 1 + Fintype.card U * (2 * C) ≤ D) (hAD : A.supConst ≤ D) (hCD : 2 * C ≤ D)
    (hr : 0 < r) (hrc : r < c.radius) (hB : 8 * M * c.bound * (1 + D) * r ≤ 1)
    (hs0 : 0 ≤ s) (hs : 2 * M * s * (1 + D) < r)
    (hdef : eLpNorm (defect N J X u) 4 (area X w) ≤ ENNReal.ofReal s) :
    ∃ η : (Q → ℝ) → (sections X w fun s => boundarySpace N J (u s)) × (U → ℝ),
      ContDiffOn ℝ 1 η (ball 0 s) ∧ ∀ y, ‖y‖ ≤ s →
        pairEquation N J X w u m (η y) =ᵐ[area X w] 0 ∧
        (∀ v : ℂ → Vec, ContinuousOn v (upperHalf \ X) →
          (fun z => ((η y).1.1 z).1) =ᵐ[area X w] v → ∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i) ∧
        (∀ (x : (sections X w fun s => boundarySpace N J (u s)) × (U → ℝ)) (v : ℂ → Vec),
          ContinuousOn v (upperHalf \ X) → (fun z => (x.1.1 z).1) =ᵐ[area X w] v →
          (∀ z ∈ upperHalf \ X, ‖v z‖ ≤ r / 2) → (∀ z, ‖m.part z x.2‖ ≤ r / 2) →
          pairEquation N J X w u m x =ᵐ[area X w] 0 →
          (∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i) → x = η y) ∧
        ∀ ε, ‖y‖ ≤ ε → eLpNorm (defect N J X u) 4 (area X w) ≤ ENNReal.ofReal ε →
          ‖η y‖ ≤ 2 * M * ε := by
  have hX : IsMarking X := hadm.isMarking
  have hC : 0 ≤ C := (norm_nonneg _).trans (hmC 0)
  have : CompleteSpace (sections X w fun s => boundarySpace N J (u s)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨T, hTn, hTm⟩ := exists_parts hC hm hmL
  have hS : 0 ≤ 2 * C := by positivity
  have hT : ∀ q, ∀ᵐ z ∂area X w, ‖T q z‖ ≤ 2 * C * ‖q‖ := fun q => by
    filter_upwards [hTm q] with z hz
    rw [hz, norm_smul, Real.norm_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((m.part z).le_of_opNorm_le (hmC z) q) two_pos.le
  obtain ⟨e, heM, he1, he2⟩ : ∃ e : ((sections X w fun s => boundarySpace N J (u s)) × (U → ℝ))
      ≃L[ℝ] Lp Vec 4 (area X w) × (Q → ℝ), ‖(e.symm : Lp Vec 4 (area X w) × (Q → ℝ) →L[ℝ]
        (sections X w fun s => boundarySpace N J (u s)) × (U → ℝ))‖ ≤ M ∧
    (∀ x, (e x).1 =ᵐ[area X w] fun z =>
      operator X w (fun s => boundarySpace N J (u s)) (linearTerm N J u) x.1 z +
        scale X z • ∑ j, x.2 j • (linearised N J X w u m f).vector j z) ∧
    ∀ v, ScaledHalfPlane.IsTest X (fun s => boundarySpace N J (u s)) v →
      ∀ ξ : sections X w fun s => boundarySpace N J (u s),
        (ξ.1 : ℂ → _) =ᵐ[area X w] ScaledHalfPlane.jet X v →
          ∀ y i, (e (ξ, y)).2 i = (f i).sum fun z ℓ => ℓ (v z) := hinv
  have hsym : GLUA.IsBoundedField (area X w) (ScaledHalfPlane.symbol X (linearTerm N J u)) :=
    ScaledHalfPlane.isBoundedField_symbol hX hadm.continuousOn_term hadm.norm_term_le
  -- the data of the small solution
  have hD1 : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
  have hc3 : IsTriangular c := by
    filter_upwards [ScaledHalfPlane.ae_mem_area X w] with z hz v hv
    rw [hc.a_eq z hz v hv, hc.b_eq z hz v hv]
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hn1, hn2⟩ := norm_addUnknowns_le hA (hS := hS) (hT := hT)
  have hL : ‖(addUnknowns A T (2 * C) hS hT).dt‖ ≤ D ∧ ‖(addUnknowns A T (2 * C) hS hT).val‖ ≤ D ∧
      max A.supConst (2 * C) ≤ D :=
    ⟨hn1.trans hD1, hn2.trans ((add_le_add le_rfl hTn).trans hD), max_le hAD hCD⟩
  have h0 : c.InBall (addUnknowns A T (2 * C) hS hT) 0 := by
    have h1 : (addUnknowns A T (2 * C) hS hT).val 0 =ᵐ[area X w] 0 := by
      rw [map_zero]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [h1] with z hz
    rw [hz]
    exact mem_closedBall_self c.radius_pos.le
  have he (x) : e x = (firstComponent (area X w) 4 Vec (ℂ × ℂ)
      (c.deriv (addUnknowns A T (2 * C) hS hT) h0 x),
        (ContinuousLinearMap.snd ℝ _ _).comp (e : _ →L[ℝ] Lp Vec 4 (area X w) × (Q → ℝ)) x) :=
    Prod.ext (Lp.ext ((he1 x).trans (coeFn_deriv f hc hA hTm hX hN hu hsym h0 x).symm)) rfl
  have hop (ε : ℝ) (hε : 0 ≤ ε) (h : eLpNorm (defect N J X u) 4 (area X w) ≤ ENNReal.ofReal ε) :
      ‖c.op (addUnknowns A T (2 * C) hS hT) 0‖ ≤ ε := by
    have h1 : c.op (addUnknowns A T (2 * C) hS hT) 0 =ᵐ[area X w]
        fun z => (defect N J X u z, 0) := by
      filter_upwards [coeFn_op hc hA hTm h0, Lp.coeFn_zero (Vec × Vec × Vec) 4 (area X w)]
        with z h1 h2
      refine h1.trans (congrArg (·, 0) ?_)
      have h3 : ((0 : (sections X w fun s => boundarySpace N J (u s)) × (U → ℝ)).1.1 : ℂ → _) z =
        0 := h2
      rw [pairEquation, h3]
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, slopeOf_zero, zero_add, defect]
    rw [Lp.norm_def, eLpNorm_congr_ae h1, eLpNorm_congr_norm_ae (g := defect N J X u)
      (.of_forall fun z => by simp)]
    exact ENNReal.toReal_le_of_le_ofReal hε h
  have hpair (x : (sections X w fun s => boundarySpace N J (u s)) × (U → ℝ))
      (h : ∀ᵐ z ∂area X w, ‖A.val x.1 z‖ ≤ r ∧ ‖T x.2 z‖ ≤ r) :
      c.op (addUnknowns A T (2 * C) hS hT) x = 0 ↔ pairEquation N J X w u m x =ᵐ[area X w] 0 := by
    have hx : c.InBall (addUnknowns A T (2 * C) hS hT) x := by
      filter_upwards [(ae_norm_addUnknowns_val_le_iff (J := A) (hS := hS) (hT := hT) x).2 h]
        with z hz
      exact mem_closedBall_zero_iff.2 (hz.trans hrc.le)
    refine ⟨fun h0 => ?_, fun h0 => Lp.ext ?_⟩
    · filter_upwards [coeFn_op hc hA hTm hx, Lp.coeFn_zero (Vec × ℂ × ℂ) 4 (area X w)] with z h1 h2
      simp only [h0, h2] at h1
      exact (congrArg Prod.fst h1).symm
    · filter_upwards [coeFn_op hc hA hTm hx, Lp.coeFn_zero (Vec × ℂ × ℂ) 4 (area X w), h0]
        with z h1 h2 h3
      simp only [h1, h2, h3]
      rfl
  have hform (ξ : sections X w fun s => boundarySpace N J (u s)) {v : ℂ → Vec}
      (hv : ContinuousOn v (upperHalf \ X)) (hξ : (fun z => (ξ.1 z).1) =ᵐ[area X w] v)
      (y : U → ℝ) (i : Q) : (e (ξ, y)).2 i = (f i).sum fun z ℓ => ℓ (v z) :=
    hadm.snd_apply (e := e.toContinuousLinearMap) he2 ξ hv hξ y i
  obtain ⟨η, hη, hηy⟩ := hc3.exists_smooth_small_solution _ hr hrc le_rfl hL h0 e he heM hB
    (hop s hs0 hdef) hs
  refine ⟨η, hη, fun y hy => ?_⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hηy y hy
  refine ⟨(hpair _ h4).1 h2, fun v hv hξ i => ?_, fun x v hv hξ g1 g2 g3 g4 => ?_,
    fun ε hyε hdε => ?_⟩
  · exact (hform (η y).1 hv hξ (η y).2 i).symm.trans (congrFun h3 i)
  · have hx : ∀ᵐ z ∂area X w, ‖A.val x.1 z‖ ≤ r ∧ ‖T x.2 z‖ ≤ r := by
      filter_upwards [(hA x.1).1, hξ, hTm x.2, ScaledHalfPlane.ae_mem_area X w] with z k1 k2 k3 k4
      rw [k1, k3, norm_smul, Real.norm_two]
      exact ⟨k2 ▸ (g1 z k4).trans (half_le_self hr.le), by linarith [g2 z]⟩
    exact h5 x ((hpair x hx).2 g3) (funext fun i => (hform x.1 hv hξ x.2 i).trans (g4 i)) hx
  · have hM : 0 ≤ M := le_trans (by positivity) heM
    rcases le_total ε s with h | h
    · obtain ⟨ζ, k1, ⟨k2, k3, k4⟩, -⟩ := hc3.exists_small_solution _ hr hrc.le le_rfl hL h0 e he heM
        hB (hop ε ((norm_nonneg y).trans hyε) hdε) hyε ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans hs.le)
      rw [← h5 ζ k2 k3 k4]
      exact k1
    · exact h1.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- The sizes of the solutions and of the data. -/
theorem exists_sizes (M M₀ A : ℝ) {D r₀ ρ₀ : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀) (hρ₀ : 0 < ρ₀) :
    ∃ r > 0, r ≤ r₀ ∧ r < ρ₀ ∧ 8 * |M| * |M₀| * (1 + D) * r ≤ 1 ∧
      ∃ s > 0, 2 * |M| * s * (1 + D) < r ∧ A * (2 * |M| * s) ≤ r / 2 := by
  set B : ℝ := 8 * |M| * |M₀| * (1 + D)
  have hB : 0 ≤ B := by positivity
  set r : ℝ := min r₀ (min (ρ₀ / 2) (1 / (B + 1)))
  have hr : 0 < r := by positivity
  have hsr := mul_div_cancel₀ r (by positivity : 4 * (|M| + 1) * (1 + D + |A|) ≠ 0)
  have hs : 0 < r / (4 * (|M| + 1) * (1 + D + |A|)) := by positivity
  set s : ℝ := r / (4 * (|M| + 1) * (1 + D + |A|))
  have h1 : B * r ≤ 1 := by
    have h1 : r ≤ 1 / (B + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have h2 := mul_nonneg (abs_nonneg M) hs.le
  have h3 := mul_nonneg (abs_nonneg A) hs.le
  refine ⟨r, hr, min_le_left _ _,
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₀), h1, s, hs, ?_,
    (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans ?_⟩
  · rw [← hsr]
    nlinarith [mul_nonneg h2 hD, mul_nonneg h2 (abs_nonneg A)]
  · rw [← hsr]
    nlinarith [mul_nonneg h2 hD, mul_nonneg h2 (abs_nonneg A)]

/-- **Families of weak solutions.** -/
theorem exists_weak_family {U Q : Type} [Fintype U] [DecidableEq U] [Fintype Q] (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (C M A : ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ > 0, ρ ≤ r₀ ∧ ∃ s > 0, ∃ K ≥ 0, A * (K * s) ≤ ρ ∧ ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (w : ℂ → ℝ)
      (u : ℂ → Phase) (m : Motion U) (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)),
      (linearised N T.acs X w u m f).IsAdmissible n C →
      (linearised N T.acs X w u m f).IsInvertible M →
      IsBoundedMap L X C u → (∀ z ∈ upperHalf \ X, κ ≤ w z) →
      Continuous m.part → (∀ z, ‖m.part z‖ ≤ C) →
      (∀ j, eLpNorm (fun z => m.part z (Pi.single j 1)) 4 (area X w) ≤ ENNReal.ofReal C) →
      eLpNorm (defect N T.acs X u) 4 (area X w) ≤ ENNReal.ofReal s →
      ∃ η : (Q → ℝ) → (sections X w fun s => boundarySpace N T.acs (u s)) × (U → ℝ),
        ContDiffOn ℝ 1 η (ball 0 s) ∧ ∀ y, ‖y‖ ≤ s →
          pairEquation N T.acs X w u m (η y) =ᵐ[area X w] 0 ∧
          (∀ v : ℂ → Vec, ContinuousOn v (upperHalf \ X) →
            (fun z => ((η y).1.1 z).1) =ᵐ[area X w] v → ∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i) ∧
          (∀ (x : (sections X w fun s => boundarySpace N T.acs (u s)) × (U → ℝ)) (v : ℂ → Vec),
            ContinuousOn v (upperHalf \ X) → (fun z => (x.1.1 z).1) =ᵐ[area X w] v →
            (∀ z ∈ upperHalf \ X, ‖v z‖ ≤ ρ) → (∀ z, ‖m.part z x.2‖ ≤ ρ) →
            pairEquation N T.acs X w u m x =ᵐ[area X w] 0 →
            (∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i) → x = η y) ∧
          ∀ ε, ‖y‖ ≤ ε → eLpNorm (defect N T.acs X u) 4 (area X w) ≤ ENNReal.ofReal ε →
            ‖η y‖ ≤ K * ε := by
  obtain ⟨C₀, hC₀⟩ := exists_isTwist
  obtain ⟨ρ₀, hρ₀, M₀, hcoef⟩ := hN.exists_coefficients h𝒯 hL (max C C₀) (ℂ × ℂ)
  obtain ⟨CJ, hCJ⟩ := ScaledHalfPlane.exists_jets 3 n C hκ
  obtain ⟨Cf, -, hframe⟩ := exists_complexFrame_bound h𝒯 C
  have hD0 : 0 ≤ 1 + |CJ| + 2 * |C| * (Fintype.card U + 1) := by positivity
  obtain ⟨r, hr, hrr₀, hrρ, hB, s, hs, hsr, hsA⟩ := exists_sizes M M₀ A hD0 hr₀ hρ₀
  refine ⟨r / 2, half_pos hr, (half_le_self hr.le).trans hrr₀, s, hs, 2 * |M|, by positivity, hsA,
    fun T hT X w u m f hadm hinv hu hκw hm hmC hmL hdef => ?_⟩
  have hX : IsMarking X := hadm.isMarking
  have hw : IsWeight X C w := hadm.isWeight
  have hC : 0 ≤ C := (norm_nonneg _).trans (hmC 0)
  have hu0 : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0 ∧ (∀ v, T.acs (u z) (T.acs (u z) v) = -v) ∧
      (complexFrame T.acs (u z)).IsInvertible := fun z hz =>
    ⟨hu.fibre_ne_zero z hz, h𝒯.apply_apply T hT _ (hu.fibre_ne_zero z hz),
      (hframe T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).1⟩
  have hmeas : AEStronglyMeasurable (defect N T.acs X u) (area X w) :=
    aestronglyMeasurable_defect hX hN.contDiffOn (h𝒯.contDiffOn_acs T hT) hu.contDiffOn
      fun z hz => ⟨(hu0 z hz).1, (hu0 z hz).2.2⟩
  obtain ⟨c, hcr, hcb, hc⟩ := hcoef T hT X w u (fun _ q => slopeOf ((1 / 2 : ℝ) • q)) hX
    ⟨hw.contDiffOn, hw.pos, fun z hz => (hw.slope z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.pos z hz).le)⟩
    ⟨hu.contDiffOn, hu.fibre_ne_zero, fun z hz => (hu.norm_le z hz).trans (le_max_left _ _),
      fun z hz => (hu.gradient_le z hz).trans (le_max_left _ _), hu.boundary⟩
    ⟨(hC₀ X).contDiffOn, fun z hz q hq => ((hC₀ X).norm_le z hz q hq).trans (le_max_right _ _),
      fun z hz q hq => ((hC₀ X).norm_fderiv_le z hz q hq).trans (le_max_right _ _),
      fun z hz q hq => ((hC₀ X).norm_fderiv_fderiv_le z hz q hq).trans (le_max_right _ _)⟩
    (by
      simp only [smul_zero, slopeOf_zero]
      exact ⟨hmeas, hdef.trans_lt ENNReal.ofReal_lt_top⟩)
  obtain ⟨J, hJC, hJ⟩ := hCJ X w hX hadm.card_le hw hκw fun s => boundarySpace N T.acs (u s)
  have hM : (linearised N T.acs X w u m f).IsInvertible |M| :=
    hinv.imp fun e he => ⟨he.1.trans (le_abs_self M), he.2⟩
  have h1 := mul_nonneg hC (Nat.cast_nonneg (α := ℝ) (Fintype.card U))
  have h2 : 0 ≤ M₀ := hcb ▸ c.bound_nonneg
  rw [abs_of_nonneg hC] at hB hsr
  rw [abs_of_nonneg h2, ← hcb] at hB
  refine exists_weak_solutions hadm hM hN.contDiffOn hu0 hm hmC hmL hc hJ ?_ ?_ ?_ hr
    (hrρ.trans_eq hcr.symm) hB hs.le hsr hdef
  · linarith [abs_nonneg CJ]
  · linarith [le_abs_self CJ]
  · linarith [abs_nonneg CJ]

end KnotContact.Gluing

end
