/-
The Cheeger–Chern–Simons cocycle on singular chains of SL(n, ℂ).
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.MatrixStraightening
import Canon.Lemmas.Gauge.CheegerChernSimons.PeriodLattice
import Canon.Ptolemy.BoundaryUnipotent

/-!
# The cocycle on chains of `SL(n, ℂ)`

A singular three-chain of `SL(n, ℂ)` is straightened and `-(1/6) trace (g⁻¹ dg)³` is integrated
over it, modulo `4π²`. The value is invariant under left translations and vanishes on chains in left
cosets of the upper unitriangular group `N` and on cycles.

## Main results

* `Gauge.chainCocycle_push_mulLeft`: left invariance.
* `Gauge.chainCocycle_single_eq_zero`, `Gauge.chainCocycle_eq_zero_of_cycle`: the vanishing.
-/

open TopologicalSpace SingularSubdivision Finsupp
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {q : ℕ}

/-- The matrices in the left coset `a N`. -/
def cosetPlane (a : SpecialLinearGroup (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {Y | ∀ i j, j ≤ i → ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Y) i j =
    (1 : Matrix (Fin n) (Fin n) ℂ) i j}

/-- The left cosets of `N` in the open set of matrices. -/
def cosetCover (n : ℕ) : Set (Set (detSlit n)) :=
  Set.range fun a : SpecialLinearGroup (Fin n) ℂ => Subtype.val ⁻¹' cosetPlane a

/-- A coset is convex. -/
theorem convex_cosetPlane (a : SpecialLinearGroup (Fin n) ℂ) : Convex ℝ (cosetPlane a) := by
  intro X hX Y hY s t _ _ hst i j hij
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  show s • ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X) i j + t • _ = _
  rw [hX i j hij, hY i j hij, ← add_smul, hst, one_smul]

/-- The points of a coset have determinant one. -/
theorem det_of_mem_cosetPlane {a : SpecialLinearGroup (Fin n) ℂ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (h : Y ∈ cosetPlane a) : Y.det = 1 := by
  have h1 : ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Y).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have hji : j < i := hij
      rw [h i j hji.le, Matrix.one_apply_ne hji.ne'])]
    exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, Matrix.one_apply_eq]
  rwa [det_mul, (a⁻¹).2, one_mul] at h1

theorem cosetPlane_subset_detSlit (a : SpecialLinearGroup (Fin n) ℂ) :
    cosetPlane a ⊆ detSlit n := fun Y hY => by
  show Y.det ∈ Complex.slitPlane
  rw [det_of_mem_cosetPlane hY]
  exact Complex.one_mem_slitPlane

theorem cosetCover_subset_hullCover : cosetCover n ⊆ hullCover n := by
  rintro _ ⟨a, rfl⟩
  exact (convexHull_min (Set.image_preimage_subset _ _) (convex_cosetPlane a)).trans
    (cosetPlane_subset_detSlit a)

/-- A simplex in a coset of `N`. -/
theorem isSmall_cosetCover {σ : C(Splx q, SpecialLinearGroup (Fin n) ℂ)}
    (a : SpecialLinearGroup (Fin n) ℂ) (h : ∀ t, a⁻¹ * σ t ∈ Ptolemy.unipotentSubgroup n) :
    IsSmall (cosetCover n) ((slInclusion n).comp σ) := by
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  rintro _ ⟨t, rfl⟩ i j hij
  obtain ⟨b, hb, he⟩ := h t
  have hb' : ((b : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    rcases hij.lt_or_eq with h' | rfl
    · rw [b.2 h', Matrix.one_apply_ne (ne_of_gt h')]
    · rw [Matrix.one_apply_eq]
      exact congrFun hb j
  show ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (σ t : Matrix (Fin n) (Fin n) ℂ)) i j = _
  exact (congrArg (fun g : SpecialLinearGroup (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) i j)
    he).symm.trans hb'

/-- The straight homotopy of a simplex in a coset stays in it. -/
theorem isSmall_straightPrism {σ : C(Splx q, detSlit n)} (h : IsSmall (cosetCover n) σ) :
    IsSmall (cosetCover n) (straightPrism n q σ) := by
  obtain ⟨_, ⟨a, rfl⟩, hσ⟩ := h
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have hv := Manifold.straightValue_mem (ι := Subtype.val) (U := cosetPlane a)
    (convexHull_min (Set.image_preimage_subset _ _) (convex_cosetPlane a)) hσ
  rintro _ ⟨x, rfl⟩
  show (straightPrism n q σ x).1 ∈ cosetPlane a
  simp only [straightPrism, Manifold.straight,
    dif_pos fun y => cosetPlane_subset_detSlit a (hv y), ContinuousMap.coe_mk]
  rw [coe_intoDetSlit n (cosetPlane_subset_detSlit a (hv x))]
  exact hv x

/-- The prism of a chain in cosets stays in them. -/
theorem smallSupp_prismChain {c : SChain (detSlit n) q} (hc : SmallSupp (cosetCover n) c) :
    SmallSupp (cosetCover n) (prismChain (straightPrism n) q c) := by
  refine hc.apply _ fun σ hσ => ?_
  simp only [prismChain, Finsupp.linearCombination_single, one_smul]
  exact smallSupp_real _ _ fun w _ => (isSmall_straightPrism hσ).comp _

/-- A matrix with unit diagonal and zeros below, having the entries of the given one above. -/
def upperUnitPart (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j ≤ i then (1 : Matrix (Fin n) (Fin n) ℂ) i j else Z i j

theorem det_upperUnitPart (Z : Matrix (Fin n) (Fin n) ℂ) : (upperUnitPart Z).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
    have hji : j < i := hij
    simp [upperUnitPart, hji.le, Matrix.one_apply_ne hji.ne'])]
  exact Finset.prod_eq_one fun i _ => by simp [upperUnitPart]

theorem contDiff_upperUnitPart : ContDiff ℝ ∞ (upperUnitPart (n := n)) :=
  contDiff_iff_contDiffAt.2 fun Z => contDiffAt_of_entries fun i j => by
    by_cases h : j ≤ i <;> simp [upperUnitPart, h, contDiffAt_const, contDiffAt_entry]

/-- **Chains in cosets have integral zero.** -/
theorem cubicPeriod_unitDet_eq_zero
    {d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ}
    (hd : SmallSupp (cosetCover n) (Manifold.toSChain 3 d)) :
    cubicPeriod (unitDet n) d = 0 := by
  classical
  rw [← d.sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have hmem : (⟨σ.1, σ.continuous⟩ : C(Splx 3, detSlit n)) ∈
      (Manifold.toSChain 3 d).support := by
    show _ ∈ (Finsupp.mapDomain _ d).support
    have hinj : Function.Injective
        fun τ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 =>
          (⟨τ.1, τ.continuous⟩ : C(Splx 3, detSlit n)) :=
      fun _ _ h => Subtype.ext (congrArg (fun f : C(Splx 3, detSlit n) => ⇑f) h)
    rw [Finsupp.mapDomain_support_of_injective hinj]
    exact Finset.mem_image_of_mem _ hσ
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hd _ hmem
  let p : detSlit n → detSlit n := fun x =>
    ⟨(a : Matrix (Fin n) (Fin n) ℂ) * upperUnitPart ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * x.1), by
      show Matrix.det _ ∈ Complex.slitPlane
      rw [det_mul, a.2, det_upperUnitPart, one_mul]
      exact Complex.one_mem_slitPlane⟩
  have hp : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ p := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact (contDiff_const.mul
      (contDiff_upperUnitPart.comp (contDiff_const.mul contDiff_id))).comp_contMDiff
        contMDiff_subtype_val
  have hfix : σ.map hp = σ := by
    refine Subtype.ext (funext fun t => Subtype.ext ?_)
    have hmem' := ha ⟨t, rfl⟩
    show (a : Matrix (Fin n) (Fin n) ℂ) *
      upperUnitPart ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (σ.1 t).1) = (σ.1 t).1
    have e : upperUnitPart ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (σ.1 t).1) =
        (↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (σ.1 t).1 := by
      ext i j
      by_cases h : j ≤ i
      · simpa [upperUnitPart, h] using (hmem' i j h).symm
      · simp [upperUnitPart, h]
    rw [e, ← mul_assoc, show (a : Matrix (Fin n) (Fin n) ℂ) * (↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1
      from congrArg Subtype.val (mul_inv_cancel a), one_mul]
  rw [show single σ (d σ) = Manifold.pushChain hp 3 (single σ (d σ)) by
    rw [Manifold.pushChain_single, hfix], ← cubicPeriod_comap]
  let T : GaugeTransformation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) (specialLinearMker n) :=
    .ofDet (fun x => upperUnitPart ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * x.1))
      ((contDiff_upperUnitPart.comp (contDiff_const.mul contDiff_id)).comp_contMDiff
        contMDiff_subtype_val) fun x => det_upperUnitPart _
  let A : GaugeTransformation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) (specialLinearMker n) :=
    .ofDet (fun _ => (a : Matrix (Fin n) (Fin n) ℂ)) contMDiff_const fun _ => a.2
  refine Eq.trans (cubicPeriod_congr fun L => ?_)
    (cubicPeriod_of_blockTriangular Function.injective_id T (fun x i j hij => ?_) (single σ (d σ)))
  · rw [realCubicForm_congr L (maurerCartan_const_mulSL (a := A) (g := T)
      (b := (unitDet n).comap hp) (fun _ => rfl) fun x => ?_)]
    refine unitDet_apply_of_det_eq_one n ?_
    rw [det_mul, a.2, det_upperUnitPart, one_mul]
  · show upperUnitPart _ i j = 0
    simp [upperUnitPart, le_of_lt (show j < i from hij),
      Matrix.one_apply_ne (ne_of_gt (show j < i from hij))]

theorem coe_mul_mem_detSlit (a : SpecialLinearGroup (Fin n) ℂ) (x : detSlit n) :
    (a : Matrix (Fin n) (Fin n) ℂ) * x.1 ∈ detSlit n := by
  show Matrix.det _ ∈ Complex.slitPlane
  rw [det_mul, a.2, one_mul]
  exact x.2

/-- Left translation by a matrix of determinant one on the open set. -/
def slitLeftMul (a : SpecialLinearGroup (Fin n) ℂ) : C(detSlit n, detSlit n) :=
  ⟨fun x => ⟨(a : Matrix (Fin n) (Fin n) ℂ) * x.1, coe_mul_mem_detSlit a x⟩,
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩

theorem contMDiff_slitLeftMul (a : SpecialLinearGroup (Fin n) ℂ) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      (slitLeftMul a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (contDiff_const.mul contDiff_id).comp_contMDiff contMDiff_subtype_val

/-- Left translation carries small simplices to small ones. -/
theorem isSmall_slitLeftMul (a : SpecialLinearGroup (Fin n) ℂ) {σ : C(Splx q, detSlit n)}
    (h : IsSmall (hullCover n) σ) : IsSmall (hullCover n) ((slitLeftMul a).comp σ) := by
  obtain ⟨S, hS, hσ⟩ := h
  refine ⟨slitLeftMul a '' S, ?_, ?_⟩
  · have e : Subtype.val '' (slitLeftMul a '' S) =
        LinearMap.mulLeft ℝ (a : Matrix (Fin n) (Fin n) ℂ) '' (Subtype.val '' S) := by
      rw [Set.image_image, Set.image_image]
      rfl
    show convexHull ℝ _ ⊆ _
    rw [e, ← LinearMap.image_convexHull]
    rintro _ ⟨Y, hY, rfl⟩
    show (_ * Y).det ∈ Complex.slitPlane
    rw [det_mul, a.2, one_mul]
    exact hS hY
  · rintro _ ⟨t, rfl⟩
    exact ⟨σ t, hσ ⟨t, rfl⟩, rfl⟩

/-- Left translation does not change smallness. -/
theorem isSmall_slitLeftMul_iff (a : SpecialLinearGroup (Fin n) ℂ) (k : ℕ)
    (σ : C(Splx k, detSlit n)) :
    IsSmall (hullCover n) ((slitLeftMul a).comp σ) ↔ IsSmall (hullCover n) σ := by
  refine ⟨fun h => ?_, isSmall_slitLeftMul a⟩
  have h' := isSmall_slitLeftMul a⁻¹ h
  rwa [show (slitLeftMul a⁻¹).comp ((slitLeftMul a).comp σ) = σ from ContinuousMap.ext fun t =>
    Subtype.ext <| by
      show (↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * ((a : Matrix (Fin n) (Fin n) ℂ) * (σ t).1) = (σ t).1
      rw [← mul_assoc, show (↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (a : Matrix (Fin n) (Fin n) ℂ) = 1
        from congrArg Subtype.val (inv_mul_cancel a), one_mul]] at h'

/-- The straight homotopy commutes with left translations. -/
theorem straightPrism_slitLeftMul (a : SpecialLinearGroup (Fin n) ℂ) (σ : C(Splx q, detSlit n)) :
    straightPrism n q ((slitLeftMul a).comp σ) = (slitLeftMul a).comp (straightPrism n q σ) := by
  have hv : ∀ x, Manifold.straightValue Subtype.val ((slitLeftMul a).comp σ) x =
      (a : Matrix (Fin n) (Fin n) ℂ) * Manifold.straightValue Subtype.val σ x := fun x => by
    simp only [Manifold.straightValue, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum]
    rfl
  have hiff : (∀ x, Manifold.straightValue Subtype.val ((slitLeftMul a).comp σ) x ∈
      (detSlit n : Set (Matrix (Fin n) (Fin n) ℂ))) ↔
      ∀ x, Manifold.straightValue Subtype.val σ x ∈
        (detSlit n : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    refine forall_congr' fun x => ?_
    show Matrix.det _ ∈ Complex.slitPlane ↔ Matrix.det _ ∈ Complex.slitPlane
    rw [hv, det_mul, a.2, one_mul]
  by_cases hσ : ∀ x, Manifold.straightValue Subtype.val σ x ∈
      (detSlit n : Set (Matrix (Fin n) (Fin n) ℂ))
  · refine ContinuousMap.ext fun y => ?_
    simp only [straightPrism, Manifold.straight, dif_pos hσ, dif_pos (hiff.2 hσ),
      ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    refine Subtype.ext ?_
    rw [coe_intoDetSlit n (hiff.2 hσ _), hv]
    show _ = (a : Matrix (Fin n) (Fin n) ℂ) * (intoDetSlit n _).1
    rw [coe_intoDetSlit n (hσ _)]
  · simp only [straightPrism, Manifold.straight, dif_neg hσ, dif_neg (mt hiff.1 hσ)]
    rfl

/-- Straightening commutes with left translations. -/
theorem straighten_slitLeftMul (a : SpecialLinearGroup (Fin n) ℂ) (c : SChain (detSlit n) q) :
    straighten n q (push (slitLeftMul a) q c) =
      Manifold.pushChain (contMDiff_slitLeftMul a) q (straighten n q c) := by
  rw [straighten, LinearMap.comp_apply, LinearMap.comp_apply,
    ← push_toSmall _ (isSmall_slitLeftMul_iff a)]
  generalize toSmall (hullCover n) q c = d
  suffices h : affineChain n q ∘ₗ push (slitLeftMul a) q =
      Manifold.pushChain (contMDiff_slitLeftMul a) q ∘ₗ affineChain n q from
    LinearMap.congr_fun h d
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, push_single, affineChain, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Manifold.pushChain_single]
  refine congrArg (fun τ => single τ (1 : ℤ)) (Subtype.ext (funext fun t => ?_))
  exact DFunLike.congr_fun (straightPrism_slitLeftMul a σ) _

/-- The integral is invariant under left translations. -/
theorem cubicPeriod_unitDet_slitLeftMul (a : SpecialLinearGroup (Fin n) ℂ)
    (d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ) :
    cubicPeriod (unitDet n) (Manifold.pushChain (contMDiff_slitLeftMul a) 3 d) =
      cubicPeriod (unitDet n) d := by
  rw [← cubicPeriod_comap]
  refine cubicPeriod_congr fun L => ?_
  rw [realCubicForm_congr L (maurerCartan_const_mulSL
    (a := GaugeTransformation.ofDet (fun _ => (a : Matrix (Fin n) (Fin n) ℂ)) contMDiff_const
      fun _ => a.2) (g := unitDet n) (b := (unitDet n).comap (contMDiff_slitLeftMul a))
    (fun _ => rfl) fun x => ?_)]
  show Complex.exp (-Complex.log ((a : Matrix (Fin n) (Fin n) ℂ) * x.1).det / n) •
      ((a : Matrix (Fin n) (Fin n) ℂ) * x.1) =
    (a : Matrix (Fin n) (Fin n) ℂ) * (Complex.exp (-Complex.log x.1.det / n) • x.1)
  rw [det_mul, a.2, one_mul, Matrix.mul_smul]

variable (n) in
/-- The straightened integral of `-(1/6) trace (g⁻¹ dg)³` modulo `4π²`. -/
def chainCocycle : SChain (SpecialLinearGroup (Fin n) ℂ) 3 →+
    ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
  (QuotientAddGroup.mk' _).comp ((AddMonoidHom.mulLeft (-(1 / 6) : ℂ)).comp
    ((cubicPeriod (unitDet n)).comp
      (straighten n 3 ∘ₗ push (slInclusion n) 3).toAddMonoidHom))

theorem chainCocycle_apply (z : SChain (SpecialLinearGroup (Fin n) ℂ) 3) :
    chainCocycle n z =
      ((-(1 / 6) * cubicPeriod (unitDet n) (straighten n 3 (push (slInclusion n) 3 z)) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) := rfl

/-- The cocycle is invariant under left translations. -/
theorem chainCocycle_push_mulLeft (a : SpecialLinearGroup (Fin n) ℂ)
    (z : SChain (SpecialLinearGroup (Fin n) ℂ) 3) :
    chainCocycle n (push ⟨fun b => a * b, continuous_const_mul a⟩ 3 z) = chainCocycle n z := by
  rw [chainCocycle_apply, chainCocycle_apply, push_push,
    show (slInclusion n).comp ⟨fun b => a * b, continuous_const_mul a⟩ =
      (slitLeftMul a).comp (slInclusion n) from ContinuousMap.ext fun b => rfl,
    ← push_push, straighten_slitLeftMul, cubicPeriod_unitDet_slitLeftMul]

/-- The periods of the retraction vanish modulo `4π²` after the factor `-1/6`. -/
theorem coe_neg_sixth_cubicPeriod_eq_zero
    {d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ}
    (hd : Manifold.chainBoundary 2 d = 0) :
    ((-(1 / 6) * cubicPeriod (unitDet n) d : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) = 0 := by
  obtain ⟨k, hk⟩ := exists_cubicPeriod_eq (unitDet n) hd
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-k, by rw [hk, zsmul_eq_mul, Int.cast_neg]; ring⟩

/-- The cocycle vanishes on cycles. -/
theorem chainCocycle_eq_zero_of_cycle {z : SChain (SpecialLinearGroup (Fin n) ℂ) 3}
    (hz : sbdry _ 2 z = 0) : chainCocycle n z = 0 := by
  rw [chainCocycle_apply]
  exact coe_neg_sixth_cubicPeriod_eq_zero
    (exists_straighten_cycle n (by rw [← push_sbdry, hz, map_zero])).1

/-- The cocycle vanishes on a simplex in a coset. -/
theorem chainCocycle_single_eq_zero {σ : C(Splx 3, SpecialLinearGroup (Fin n) ℂ)}
    (a : SpecialLinearGroup (Fin n) ℂ) (h : ∀ t, a⁻¹ * σ t ∈ Ptolemy.unipotentSubgroup n) :
    chainCocycle n (single σ 1) = 0 := by
  have hσ := isSmall_cosetCover a h
  obtain ⟨S, hS, hr⟩ := hσ
  rw [chainCocycle_apply, straighten, LinearMap.comp_apply, push_single,
    toSmall_of_isSmall ⟨S, cosetCover_subset_hullCover hS, hr⟩, cubicPeriod_unitDet_eq_zero,
    mul_zero, QuotientAddGroup.mk_zero]
  rw [toSChain_affineChain]
  simp only [moveChain, Finsupp.linearCombination_single, one_smul]
  exact smallSupp_single ((isSmall_straightPrism ⟨S, hS, hr⟩).comp _) 1

end Gauge

end
