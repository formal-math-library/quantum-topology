/-
The topology of the local models of dotted surfaces.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Implant
import Canon.Lemmas.FurtherNotions.AnnularCobordism.NeckValue

/-!
# The topology of the neck, of its caps and of the sphere

The neck is a circle times a line, and each of its caps is a plane, being a surface of revolution
that meets the axis in one point.

## Main results

* `FurtherNotions.AnnularCobordism.neckHomeomorph`: the neck.
* `FurtherNotions.AnnularCobordism.revolutionHomeomorph`: surfaces of revolution.
* `FurtherNotions.AnnularCobordism.eulerCharacteristic_sphere`: the sphere.
-/

open Set Filter Topology AlgebraicTopology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- A map to a normed group is continuous if its norm is and it is continuous where it is not
zero. -/
theorem continuous_of_norm {X V : Type*} [TopologicalSpace X] [SeminormedAddCommGroup V] {f : X → V}
    (hn : Continuous fun x => ‖f x‖) (h : ∀ x, ‖f x‖ ≠ 0 → ContinuousAt f x) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => by
    by_cases hx : ‖f x‖ = 0
    · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun y => norm_sub_le _ _) ?_
      simpa [hx] using (hn.tendsto x).add_const ‖f x‖
    · exact h x hx

/-- **A surface of revolution** that meets the axis in one point is a plane. -/
def revolutionHomeomorph {h : ℝ → ℝ} {t₀ : ℝ} (hc : Continuous h) (h0 : h t₀ = 0)
    (hpos : ∀ t, t₀ < t → 0 < h t) : {q : ℂ × ℝ | t₀ ≤ q.2 ∧ ‖q.1‖ = h q.2} ≃ₜ ℂ where
  toFun q := ((q.1.2 - t₀) / h q.1.2) • q.1.1
  invFun w := ⟨((h (t₀ + ‖w‖) / ‖w‖) • w, t₀ + ‖w‖), by simp, by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [h0]
    · have h1 := norm_pos_iff.2 hw
      have h2 := hpos (t₀ + ‖w‖) (by linarith)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']⟩
  left_inv := by
    rintro ⟨⟨z, t⟩, ht, hz⟩
    dsimp only at ht hz
    rcases ht.eq_or_lt with rfl | ht
    · have : z = 0 := norm_eq_zero.1 (hz.trans h0)
      simp [this]
    · have h2 := hpos t ht
      have hn : ‖((t - t₀) / h t) • z‖ = t - t₀ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h2.le), hz,
          div_mul_cancel₀ _ h2.ne']
      refine Subtype.ext (Prod.ext ?_ ?_)
      · dsimp only
        rw [hn, add_sub_cancel, smul_smul, div_mul_div_cancel₀ (by linarith : t - t₀ ≠ 0),
          div_self h2.ne', one_smul]
      · dsimp only
        rw [hn, add_sub_cancel]
  right_inv w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have h1 := norm_pos_iff.2 hw
      have h2 := hpos (t₀ + ‖w‖) (by linarith)
      dsimp only
      rw [add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ h2.ne', div_self h1.ne', one_smul]
  continuous_toFun := by
    have hn : ∀ q : {q : ℂ × ℝ | t₀ ≤ q.2 ∧ ‖q.1‖ = h q.2},
        ‖((q.1.2 - t₀) / h q.1.2) • q.1.1‖ = q.1.2 - t₀ := by
      rintro ⟨⟨z, t⟩, ht, hz⟩
      dsimp only at ht hz ⊢
      rcases ht.eq_or_lt with rfl | ht
      · simp
      · have h2 := hpos t ht
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h2.le), hz,
          div_mul_cancel₀ _ h2.ne']
    refine continuous_of_norm (by simp only [hn]; fun_prop) fun q hq => ?_
    rw [hn, sub_ne_zero] at hq
    have h2 := hpos q.1.2 (q.2.1.lt_of_ne' hq)
    exact ((by fun_prop : Continuous fun q : {q : ℂ × ℝ | t₀ ≤ q.2 ∧ ‖q.1‖ = h q.2} =>
      q.1.2 - t₀).continuousAt.div (by fun_prop : Continuous fun q : {q : ℂ × ℝ | t₀ ≤ q.2 ∧
        ‖q.1‖ = h q.2} => h q.1.2).continuousAt h2.ne').smul (by fun_prop)
  continuous_invFun := by
    have hn : ∀ w : ℂ, ‖(h (t₀ + ‖w‖) / ‖w‖) • w‖ = h (t₀ + ‖w‖) := fun w => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp [h0]
      · have h1 := norm_pos_iff.2 hw
        have h2 := hpos (t₀ + ‖w‖) (by linarith)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']
    have h1 : Continuous fun w : ℂ => (h (t₀ + ‖w‖) / ‖w‖) • w :=
      continuous_of_norm (by simp only [hn]; fun_prop) fun w hw => by
        have hw' : w ≠ 0 := fun h' => hw (by simp [h'])
        exact (ContinuousAt.div (by fun_prop) (by fun_prop) (norm_ne_zero_iff.2 hw')).smul
          continuousAt_id
    exact (h1.prodMk (by fun_prop)).subtype_mk _

/-- A part of the neck is a circle times a part of the line. -/
def neckHomeomorph (T : Set ℝ) : ↥(neck ∩ Prod.snd ⁻¹' T) ≃ₜ Circle × T where
  toFun q := (⟨q.1.1, mem_sphere_zero_iff_norm.2 q.2.1⟩, ⟨q.1.2, q.2.2⟩)
  invFun p := ⟨((p.1 : ℂ), (p.2 : ℝ)), p.1.norm_coe, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The two ends of the line have homology of finite type. -/
theorem isHomologyFinite_ends : IsHomologyFinite {t : ℝ | 1 / 2 < |t|} 2 := by
  set K : Set ℝ := {t : ℝ | 1 / 2 < |t|} with hK
  have h1 : K ∩ Ioi 0 = Ioi (1 / 2) := by
    ext t
    simp only [hK, mem_inter_iff, mem_ofPred_eq, mem_Ioi]
    exact ⟨fun h => h.1.trans_eq (abs_of_pos h.2),
      fun h => ⟨h.trans_le (le_abs_self t), by linarith⟩⟩
  have h2 : K ∩ Iio 0 = Iio (-(1 / 2)) := by
    ext t
    simp only [hK, mem_inter_iff, mem_ofPred_eq, mem_Iio]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h.1.trans_eq (abs_of_neg h.2)
      linarith
    · exact ⟨(by linarith : 1 / 2 < -t).trans_le (neg_le_abs t), by linarith⟩
  have h3 : K ∩ Ioi 0 ∩ Iio 0 = ∅ := by
    rw [inter_assoc, Ioi_inter_Iio, Ioo_self, inter_empty]
  have := (convex_Ioi (1 / 2 : ℝ)).contractibleSpace nonempty_Ioi
  have := (convex_Iio (-(1 / 2) : ℝ)).contractibleSpace nonempty_Iio
  refine (isHomologyFinite_of_isOpen (K := K) isOpen_Ioi isOpen_Iio (fun t ht => ?_)
    (by rw [h1]; exact isHomologyFinite_of_contractibleSpace)
    (by rw [h2]; exact isHomologyFinite_of_contractibleSpace)
    (by rw [h3]; exact isHomologyFinite_of_isEmpty.mono zero_le_one)).1
  rw [hK, mem_ofPred_eq] at ht
  exact (lt_or_gt_of_ne (abs_pos.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans ht))).symm

/-- A part of the neck has Euler characteristic zero. -/
theorem exists_isHomologyFinite_neck {T : Set ℝ} {N : ℕ} (hT : IsHomologyFinite T N) :
    IsHomologyFinite ↥(neck ∩ Prod.snd ⁻¹' T) (N + 2) ∧
      eulerCharacteristic ↥(neck ∩ Prod.snd ⁻¹' T) = 0 := by
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hT
  exact ⟨h1.of_homeomorph (neckHomeomorph T).symm,
    (eulerCharacteristic_eq_of_homeomorph (neckHomeomorph T)).trans h2⟩

/-- The neck is connected. -/
theorem isConnected_neck : IsConnected neck := by
  have e : Circle × (univ : Set ℝ) ≃ₜ ↥(neck ∩ Prod.snd ⁻¹' univ) := (neckHomeomorph univ).symm
  have : ConnectedSpace (univ : Set ℝ) := isConnected_iff_connectedSpace.1 isConnected_univ
  have : ConnectedSpace ↥(neck ∩ Prod.snd ⁻¹' univ) := e.surjective.connectedSpace e.continuous
  rw [← inter_univ neck, ← preimage_univ (f := Prod.snd)]
  exact isConnected_iff_connectedSpace.2 this

/-- The two caps are mirror images of each other. -/
theorem capProfile_neg (t : ℝ) : capProfile (-t) = capProfile t := by simp [capProfile]

/-- From the levels `± 1 / 2` on the caps are the neck. -/
theorem capProfile_of_le_abs {t : ℝ} (h : 1 / 2 ≤ |t|) : capProfile t = 1 :=
  capProfile_of_ge (by
    rw [← sq_abs]
    nlinarith)

/-- Above the level `1 / 4` the squared radius of the caps is positive. -/
theorem capProfile_pos {t : ℝ} (h : 1 / 4 < t) : 0 < capProfile t := by
  rcases le_total (t ^ 2) (9 / 64) with ht | ht
  · rw [capProfile_of_le ht]
    nlinarith
  · exact zero_lt_one.trans_le (one_le_capProfile_of_eighth_le (by linarith))

/-- At the level `1 / 4` the squared radius of the caps is zero. -/
theorem capProfile_quarter : capProfile (1 / 4) = 0 := by
  rw [capProfile_of_le (by norm_num)]
  norm_num

/-- The squared radius is not negative from the level `1 / 4` on only. -/
theorem quarter_le_of_capProfile_nonneg {t : ℝ} (ht : 0 < t) (h : 0 ≤ capProfile t) :
    1 / 4 ≤ t := by
  by_contra! h'
  have h2 : t ^ 2 < 1 / 16 := by nlinarith
  rw [capProfile_of_le (by linarith)] at h
  linarith

/-- The upper cap as a surface of revolution. -/
theorem caps_inter_pos : caps ∩ {q | 0 < q.2} =
    {q : ℂ × ℝ | 1 / 4 ≤ q.2 ∧ ‖q.1‖ = √(capProfile q.2)} := by
  ext ⟨z, t⟩
  constructor
  · rintro ⟨hz, ht⟩
    have hz : ‖z‖ ^ 2 = capProfile t := hz
    exact ⟨quarter_le_of_capProfile_nonneg ht (hz ▸ sq_nonneg _), by
      rw [← hz, Real.sqrt_sq (norm_nonneg _)]⟩
  · rintro ⟨ht, hz⟩
    dsimp only at ht hz
    have h0 : 0 ≤ capProfile t := by
      rcases ht.eq_or_lt with rfl | ht
      exacts [capProfile_quarter.ge, (capProfile_pos ht).le]
    exact ⟨by rw [caps, mem_ofPred_eq, hz, Real.sq_sqrt h0], lt_of_lt_of_le (by norm_num) ht⟩

/-- The upper cap is a plane. -/
def upperCapHomeomorph : ↥(caps ∩ {q | 0 < q.2}) ≃ₜ ℂ :=
  (Homeomorph.setCongr caps_inter_pos).trans (revolutionHomeomorph
    (h := fun t => √(capProfile t)) (t₀ := 1 / 4)
    (Real.continuous_sqrt.comp contDiff_capProfile.continuous)
    (by rw [capProfile_quarter, Real.sqrt_zero]) fun t ht => Real.sqrt_pos.2 (capProfile_pos ht))

/-- The lower cap is a plane. -/
def lowerCapHomeomorph : ↥(caps ∩ {q | q.2 < 0}) ≃ₜ ℂ :=
  (((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)).sets (t := caps ∩ {q | 0 < q.2}) (by
    ext ⟨z, t⟩
    simp [caps, capProfile_neg])).trans upperCapHomeomorph

/-- The caps do not meet the middle level. -/
theorem caps_eq_union : caps = caps ∩ {q | 0 < q.2} ∪ caps ∩ {q | q.2 < 0} := by
  rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
  rintro ⟨z, t⟩ hz
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact Or.inr h
  · have hz : ‖z‖ ^ 2 = capProfile 0 := hz
    rw [capProfile_of_le (by norm_num)] at hz
    nlinarith [sq_nonneg ‖z‖]
  · exact Or.inl h

/-- The Euler characteristic of the caps is two. -/
theorem isHomologyFinite_caps : IsHomologyFinite caps 2 ∧ eulerCharacteristic caps = 2 := by
  have hC := isHomologyFinite_of_contractibleSpace (X := ℂ)
  have h0 : IsEmpty ↥(caps ∩ {q | 0 < q.2} ∩ {q | q.2 < 0}) := ⟨fun ⟨q, h1, h2⟩ =>
    lt_asymm (show 0 < q.2 from h1.2) h2⟩
  obtain ⟨h1, h2⟩ := isHomologyFinite_of_isOpen (K := caps)
    (isOpen_lt continuous_const continuous_snd) (isOpen_lt continuous_snd continuous_const)
    (fun q hq => (caps_eq_union.le hq).imp And.right And.right)
    (hC.of_homeomorph upperCapHomeomorph.symm) (hC.of_homeomorph lowerCapHomeomorph.symm)
    (isHomologyFinite_of_isEmpty.mono zero_le_one)
  refine ⟨h1, h2.trans ?_⟩
  rw [eulerCharacteristic_eq_of_homeomorph upperCapHomeomorph,
    eulerCharacteristic_eq_of_homeomorph lowerCapHomeomorph,
    eulerCharacteristic_of_isEmpty (X := ↥(caps ∩ {q | 0 < q.2} ∩ {q | q.2 < 0})),
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace ℂ]
  norm_num

/-- The upper cap is connected. -/
theorem isConnected_upperCap : IsConnected (caps ∩ {q | 0 < q.2}) :=
  have := upperCapHomeomorph.symm.surjective.connectedSpace upperCapHomeomorph.symm.continuous
  isConnected_iff_connectedSpace.2 this

/-- The lower cap is connected. -/
theorem isConnected_lowerCap : IsConnected (caps ∩ {q | q.2 < 0}) :=
  have := lowerCapHomeomorph.symm.surjective.connectedSpace lowerCapHomeomorph.symm.continuous
  isConnected_iff_connectedSpace.2 this

/-- The unit sphere of `ℂ × ℝ` is the unit sphere of Euclidean space. -/
def sphereHomeomorph : sphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun q := ⟨!₂[q.1.1.re, q.1.1.im, q.1.2], by
    have h : ‖q.1.1‖ ^ 2 + q.1.2 ^ 2 = 1 := q.2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
    linarith⟩
  invFun p := ⟨(⟨p.1 0, p.1 1⟩, p.1 2), by
    have h := mem_sphere_zero_iff_norm.1 p.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
    rw [sphere, mem_ofPred_eq, Complex.sq_norm, Complex.normSq_apply]
    linarith⟩
  left_inv q := rfl
  right_inv p := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        Complex.equivRealProdCLM.symm (p.1 0, p.1 1) := by fun_prop
    exact (h.prodMk (by fun_prop)).subtype_mk _

/-- The Euler characteristic of the sphere is two. -/
theorem eulerCharacteristic_sphere : eulerCharacteristic sphere = 2 := by
  obtain ⟨-, h⟩ := (isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere 2
  rw [eulerCharacteristic_eq_of_homeomorph sphereHomeomorph,
    ← eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd _), h,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]
  norm_num

/-- The sphere is compact. -/
theorem isCompact_sphere : IsCompact sphere :=
  have := sphereHomeomorph.symm.compactSpace
  isCompact_iff_compactSpace.2 this

/-- The sphere is connected. -/
theorem isConnected_sphere : IsConnected sphere := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1
      (_root_.isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have := sphereHomeomorph.symm.surjective.connectedSpace sphereHomeomorph.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

end FurtherNotions.AnnularCobordism
