/-
The path of structures of the suspension is tamed.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Bend
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Isotropic

/-!
# The path of the suspension is tamed

At a point of the suspension the Kähler form of the fibre, pulled back by a complex linear
projection, and a large multiple of the standard form of the planes tame every member of the path of
structures.  The projection can be chosen so that the tangent vectors of the moving subset project
to those of its member in the fibre, up to the corners, where nothing moves.  Both subsets are
isotropic for this form.

## Main definitions

* `SeidelSmith.shearForm β c C`: the form.

## Main results

* `SeidelSmith.exists_shearForm_pos`: it tames a path that covers multiplication by `i`.
* `SeidelSmith.IsExactMotion.inducedForm_eq_zero`: the members of an exact motion are isotropic.
* `SeidelSmith.IsSheared.exists_shearForm_pos`: sheared structures are tamed.
* `SeidelSmith.IsSuspension.isTamedPath`: the path of the suspension.
-/

open Filter HeegaardFloer Set EmbeddedKahler FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- On a compact set a continuous function that is positive at the zeros of a non-negative one
becomes positive when a large multiple of the latter is added. -/
theorem exists_forall_pos_add_mul {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) {f q : X → ℝ} (hf : ContinuousOn f K) (hq : ContinuousOn q K)
    (hq0 : ∀ x ∈ K, 0 ≤ q x) (h : ∀ x ∈ K, q x = 0 → 0 < f x) :
    ∃ C > 0, ∀ x ∈ K, 0 < f x + C * q x := by
  obtain ⟨b, hb⟩ := hK.bddBelow_image hf
  have hZ : IsCompact (K ∩ f ⁻¹' Iic 0) := hK.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨μ, hμ, hμq⟩ : ∃ μ > 0, ∀ x ∈ K ∩ f ⁻¹' Iic 0, μ ≤ q x := by
    rcases (K ∩ f ⁻¹' Iic 0).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
    · obtain ⟨y, hy, hyq⟩ := hZ.exists_isMinOn h0 (hq.mono inter_subset_left)
      exact ⟨q y, (hq0 y hy.1).lt_of_ne' fun h1 => (h y hy.1 h1).not_ge hy.2, hyq⟩
  refine ⟨(|b| + 1) / μ, by positivity, fun x hx => ?_⟩
  rcases lt_or_ge 0 (f x) with h0 | h0
  · have := hq0 x hx
    positivity
  · have h1 : |b| + 1 ≤ (|b| + 1) / μ * q x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      exact mul_le_mul_of_nonneg_left (hμq x ⟨hx, h0⟩) (by positivity)
    linarith [hb (mem_image_of_mem f hx), neg_abs_le b]

variable {d n : ℕ}

/-- A complex linear map with given values, along one vector, on the vectors with real coordinates
in a complex basis. -/
theorem exists_correction (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (D : (Fin n → ℂ) →L[ℝ] ℝ) (X : Fin d → ℂ) : ∃ c : (Fin n → ℂ) →L[ℂ] Fin d → ℂ,
      (∀ x : Fin n → ℝ, c (fun j => x j * z j) = D (fun j => x j * z j) • X) ∧ (D = 0 → c = 0) := by
  refine ⟨∑ j, (ContinuousLinearMap.proj j).smulRight ((z j)⁻¹ • D (Pi.single j (z j)) • X),
    fun x => ?_, ?_⟩
  · have h1 : (fun j => (x j : ℂ) * z j) = ∑ j, x j • Pi.single j (z j) := by
      refine funext fun j => ?_
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : D (fun j => (x j : ℂ) * z j) = ∑ j, x j * D (Pi.single j (z j)) := by
      rw [h1, map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [h2, Finset.sum_smul]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hz j), mul_one, mul_smul]
    rfl
  · rintro rfl
    simp

/-- The form `β` pulled back by the projection that is the identity on the first factor and `c` on
the second one, plus `C` times the standard form of the second factor. -/
def shearForm (β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (c : (Fin n → ℂ) →L[ℂ] Fin d → ℂ)
    (C : ℝ) : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) →L[ℝ] ℝ :=
  let P : (Fin (d + n) → ℂ) →L[ℝ] (Fin d → ℂ) × (Fin n → ℂ) := (joinEquiv d n).symm
  let S := (ContinuousLinearMap.fst ℝ _ _ +
    (c.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ _ _)).comp P
  let T := (ContinuousLinearMap.snd ℝ _ _).comp P
  β.bilinearComp S S + C • (standardForm n).bilinearComp T T

/-- The value of the form. -/
theorem shearForm_apply (β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ)
    (c : (Fin n → ℂ) →L[ℂ] Fin d → ℂ) (C : ℝ) (V W : (Fin d → ℂ) × (Fin n → ℂ)) :
    shearForm β c C (joinEquiv d n V) (joinEquiv d n W) =
      β (V.1 + c V.2) (W.1 + c W.2) + C * standardForm n V.2 W.2 := by
  simp [shearForm]

/-- The form is a taming form. -/
theorem isTamingForm_shearForm {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (hβ : IsTamingForm β)
    (c : (Fin n → ℂ) →L[ℂ] Fin d → ℂ) {C : ℝ} (hC : 0 < C) : IsTamingForm (shearForm β c C) := by
  have hα := isTamingForm_standardForm n
  refine ⟨fun V W => ?_, fun V W => ?_, fun V hV => ?_⟩
  · obtain ⟨V, rfl⟩ := (joinEquiv d n).surjective V
    obtain ⟨W, rfl⟩ := (joinEquiv d n).surjective W
    rw [shearForm_apply, shearForm_apply, hβ.skew, hα.skew]
    ring
  · obtain ⟨V, rfl⟩ := (joinEquiv d n).surjective V
    obtain ⟨W, rfl⟩ := (joinEquiv d n).surjective W
    rw [← joinEquiv_smul, ← joinEquiv_smul, shearForm_apply, shearForm_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add, hβ.map_smul_I, hα.map_smul_I]
  · obtain ⟨V, rfl⟩ := (joinEquiv d n).surjective V
    rw [← joinEquiv_smul, shearForm_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add]
    have h1 : ∀ v, 0 ≤ β v (Complex.I • v) := fun v => by
      rcases eq_or_ne v 0 with rfl | h
      · simp
      · exact (hβ.pos v h).le
    rcases eq_or_ne V.2 0 with h | h
    · have h2 : V.1 ≠ 0 := fun h2 => hV (by rw [show V = 0 from Prod.ext h2 h, map_zero])
      simpa [h] using hβ.pos _ h2
    · exact add_pos_of_nonneg_of_pos (h1 _) (mul_pos hC (hα.pos _ h))

/-- **For a large factor the form tames a path of structures** that cover multiplication by `i` on
the second factor and are tamed on the first one. -/
theorem exists_shearForm_pos {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (c : (Fin n → ℂ) →L[ℂ] Fin d → ℂ) {A : ℝ → (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)}
    (hA : ContinuousOn A (Icc 0 1))
    (hAI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ V, ((joinEquiv d n).symm (A s (joinEquiv d n V))).2 =
      Complex.I • V.2)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ≠ 0,
      0 < β v ((joinEquiv d n).symm (A s (joinEquiv d n (v, 0)))).1) :
    ∃ C > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ V ≠ 0, 0 < shearForm β c C V (A s V) := by
  have hα := isTamingForm_standardForm n
  have hadd : ∀ C V W, shearForm β c C V W =
      shearForm β c 0 V W + C * shearForm (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) c 1 V W := by
    intro C V W
    obtain ⟨V, rfl⟩ := (joinEquiv d n).surjective V
    obtain ⟨W, rfl⟩ := (joinEquiv d n).surjective W
    simp [shearForm_apply]
  have hcont : ∀ B : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) →L[ℝ] ℝ,
      ContinuousOn (fun q : ℝ × (Fin (d + n) → ℂ) => B q.2 (A q.1 q.2))
        (Icc 0 1 ×ˢ Metric.sphere 0 1) := fun B =>
    (B.continuous.comp continuous_snd).continuousOn.clm_apply
      ((hA.comp continuousOn_fst fun q hq => hq.1).clm_apply continuousOn_snd)
  have hq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ V,
      shearForm (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) c 1 (joinEquiv d n V)
        (A s (joinEquiv d n V)) = standardForm n V.2 (Complex.I • V.2) := fun s hs V => by
    rw [← (joinEquiv d n).apply_symm_apply (A s _), shearForm_apply, hAI s hs]
    simp
  have h1 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin (d + n) → ℂ) 1,
      0 ≤ shearForm (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) c 1 q.2 (A q.1 q.2) ∧
      (shearForm (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) c 1 q.2 (A q.1 q.2) = 0 →
        0 < shearForm β c 0 q.2 (A q.1 q.2)) := by
    rintro ⟨s, V⟩ ⟨hs, hV⟩
    obtain ⟨V, rfl⟩ := (joinEquiv d n).surjective V
    rw [hq s hs]
    rcases eq_or_ne V.2 0 with h | h
    · obtain ⟨v, t⟩ := V
      obtain rfl : t = 0 := h
      refine ⟨by simp, fun _ => ?_⟩
      have hv : v ≠ 0 := by
        rintro rfl
        rw [show ((0, 0) : (Fin d → ℂ) × (Fin n → ℂ)) = 0 from rfl, map_zero] at hV
        simp at hV
      have h2 := hpos s hs v hv
      rw [← (joinEquiv d n).apply_symm_apply (A s _), shearForm_apply, hAI s hs]
      simpa using h2
    · exact ⟨(hα.pos _ h).le, fun h0 => absurd h0 (hα.pos _ h).ne'⟩
  obtain ⟨C, hC, h⟩ := exists_forall_pos_add_mul (isCompact_Icc.prod (isCompact_sphere 0 1))
    (hcont (shearForm β c 0)) (hcont (shearForm 0 c 1)) (fun q hq' => (h1 q hq').1)
    fun q hq' => (h1 q hq').2
  refine ⟨C, hC, fun s hs V hV => ?_⟩
  have h1 := h (s, ‖V‖⁻¹ • V) ⟨hs, by simp [norm_smul, hV]⟩
  rw [← hadd] at h1
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have h2 : 0 < ‖V‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hV)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2.le) h2.le

/-! ### The form at a point of the suspension -/

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Vectors with real coordinates in one complex basis are isotropic for the standard form. -/
theorem standardForm_eq_zero (x y : Fin n → ℝ) (e : Fin n → ℂ) :
    standardForm n (fun j => x j * e j) (fun j => y j * e j) = 0 := by
  simp only [standardForm, sum_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [Complex.inner]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {F F' : ℝ → M → M} {L₀ L₁ K : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- Over a pair of corners the time does not change. -/
theorem derivAt_bend_eq_zero {ζ : PlanePair} (h₁ : ζ.1 ∈ realLine ∩ unitCircle)
    (h₂ : ζ.2 ∈ realLine ∩ unitCircle) : derivAt (E := Fin (1 + 1) → ℂ) bend ζ = 0 := by
  have h : ∀ z ∈ realLine ∩ unitCircle, ∃ b, z = corner b := fun z hz => by
    rw [realLine_inter_unitCircle] at hz
    exact hz.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨b₁, hb₁⟩ := h _ h₁
  obtain ⟨b₂, hb₂⟩ := h _ h₂
  obtain rfl : ζ = corners (b₁, b₂) := Prod.ext hb₁ hb₂
  have h3 : bend =ᶠ[𝓝 (corners (b₁, b₂))] fun _ => _ := eventually_bend_eq (b₁, b₂)
  exact h3.mfderiv_eq.trans (mfderiv_const ..)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The members of an exact motion are isotropic. -/
theorem IsExactMotion.inducedForm_eq_zero {F F' : ℝ → M → M} {T : Set M}
    (hF : IsExactMotion (d := d) ι F F' T) (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hT : GLUB.IsFlattened (d := d) (F 0 '' T)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {x : M}
    (hx : x ∈ F r '' T) {v w : Fin d → ℂ} (hv : v ∈ tangentVectors (F r '' T) x)
    (hw : w ∈ tangentVectors (F r '' T) x) : inducedForm ι x v w = 0 := by
  have hFs : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F r) :=
    hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hFs' : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F' r) :=
    hF.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : ∀ z ∈ F r '' T, F' r z ∈ T := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hF.leftInverse r z]
  have h2 : ∀ u : Fin d → ℂ, derivAt (fun x => ι (F r x)) (F' r x)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (F' r) x u) = differentialAt ι x u := fun u => by
    refine (mfderiv_comp_apply (f := fun x => ι (F r x)) (hι.comp hFs) hFs' x u).symm.trans ?_
    simp only [hF.rightInverse r _]
    rfl
  have h3 := hF.symplecticForm_eq_zero hι hT hr (h1 x hx) (mfderiv_mem_tangentVectors hFs' h1 hv)
    (mfderiv_mem_tangentVectors hFs' h1 hw)
  rwa [h2, h2] at h3

/-- **Sheared structures are tamed at every point** by the form with a large factor. -/
theorem IsSheared.exists_shearForm_pos {B : Type*} [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × B)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} (hA : IsSheared J O A) (p : M × B)
    {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (c : (Fin n → ℂ) →L[ℂ] Fin d → ℂ)
    (hβ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ≠ 0, 0 < β v (GLUB.flatPath (J p.2) s p.1 v)) :
    ∃ C > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ V ≠ 0, 0 < shearForm β c C V (GLUB.flatPath A s p V) := by
  have hcont : ContinuousOn (fun s => GLUB.flatPath A s p) (Icc 0 1) := by
    have h1 := ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hA.isAlmostComplexPath).2
      p).continuousOn
    refine (h1.comp (f := fun s => (s, extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p p))
      (by fun_prop) fun s hs => ⟨hs, mem_extChartAt_target p⟩).congr fun s _ => ?_
    exact (coefficients_self A p s).symm
  have hshear : ∀ s ∈ Icc (0 : ℝ) 1, ∃ b : (Fin n → ℂ) →L[ℝ] Fin d → ℂ, ∀ V,
      (joinEquiv d n).symm (GLUB.flatPath A s p (joinEquiv d n V)) =
        (GLUB.flatPath (J p.2) s p.1 V.1 + b V.2, Complex.I • V.2) := fun s hs => by
    obtain ⟨b, hb⟩ := hA.exists_shear s hs p
    refine ⟨b, fun V => (joinEquiv d n).symm_apply_eq.2 ?_⟩
    exact (congrArg (fun L : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ => L (joinEquiv d n V))
      hb).trans (shearedMap_joinEquiv _ b V.1 V.2)
  refine SeidelSmith.exists_shearForm_pos c hcont (fun s hs V => ?_) fun s hs v hv => ?_
  · obtain ⟨b, hb⟩ := hshear s hs
    rw [hb]
  · obtain ⟨b, hb⟩ := hshear s hs
    rw [hb]
    simpa using hβ s hs v hv

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The resting subset is isotropic. -/
theorem shearForm_eq_zero_of_restingSet
    (h₀ : ∀ m ∈ L₀, ∀ v ∈ tangentVectors (d := d) L₀ m, ∀ w ∈ tangentVectors (d := d) L₀ m,
      inducedForm ι m v w = 0) (C : ℝ) {p : M × PlanePair} (hp : p ∈ restingSet L₀)
    {V W : Fin (d + (1 + 1)) → ℂ} (hV : V ∈ tangentVectors (restingSet L₀) p)
    (hW : W ∈ tangentVectors (restingSet L₀) p) :
    shearForm (kahlerForm (d := d) ι p.1) 0 C V W = 0 := by
  obtain ⟨v, hv, x, rfl⟩ := exists_of_mem_tangentVectors_restingSet hV
  obtain ⟨w, hw, y, rfl⟩ := exists_of_mem_tangentVectors_restingSet hW
  have h1 := standardForm_eq_zero x y 1
  simp only [Pi.one_apply, mul_one] at h1
  have h2 : kahlerForm ι p.1 v w = 0 := h₀ p.1 hp.1 v hv w hw
  rw [shearForm_apply, h1, mul_zero, add_zero]
  simpa using h2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The moving subset is isotropic for a projection that is the straight one where the time does not
change. -/
theorem exists_shearForm_eq_zero_of_movingSet (hι : IsKahlerEmbedding (d := d) ι)
    (hF : IsExactMotion (d := d) ι F F' L₁) (h₁ : GLUB.IsFlattened (d := d) (F 0 '' L₁))
    {p : M × PlanePair} (hp : p ∈ movingSet F L₁) :
    ∃ c : (Fin (1 + 1) → ℂ) →L[ℂ] Fin d → ℂ,
      (derivAt (E := Fin (1 + 1) → ℂ) bend p.2 = 0 → c = 0) ∧
      ∀ C, ∀ V ∈ tangentVectors (movingSet F L₁) p, ∀ W ∈ tangentVectors (movingSet F L₁) p,
        shearForm (kahlerForm (d := d) ι p.1) c C V W = 0 := by
  obtain ⟨m', ζ⟩ := p
  obtain ⟨hζ₁ : ‖ζ.1.1 0‖ = 1, hζ₂ : ‖ζ.2.1 0‖ = 1, m, hm, rfl : F (bend ζ) m = m'⟩ := hp
  have hz : ∀ j, Complex.I * joinEquiv 1 1 (ζ.1.1, ζ.2.1) j ≠ 0 := by
    refine Fin.addCases (fun j => ?_) fun j => ?_
    · rw [Subsingleton.elim j 0, joinEquiv_castAdd]
      exact mul_ne_zero Complex.I_ne_zero (norm_pos_iff.1 (hζ₁ ▸ one_pos))
    · rw [Subsingleton.elim j 0, joinEquiv_natAdd]
      exact mul_ne_zero Complex.I_ne_zero (norm_pos_iff.1 (hζ₂ ▸ one_pos))
  set D := motionDerivative (d := d) F (bend ζ) m
  obtain ⟨c, hc, hc0⟩ := exists_correction _ hz (derivAt bend ζ) (-D (1, 0))
  refine ⟨c, hc0, fun C V hV W hW => ?_⟩
  have h1 : ∀ V ∈ tangentVectors (movingSet F L₁) (F (bend ζ) m, ζ), ∃ u ∈ tangentVectors L₁ m,
      ∃ (x : Fin (1 + 1) → ℝ) (v : Fin d → ℂ),
        V = joinEquiv d (1 + 1) (v, fun j => x j * (Complex.I * joinEquiv 1 1 (ζ.1.1, ζ.2.1) j)) ∧
          v + c (fun j => x j * (Complex.I * joinEquiv 1 1 (ζ.1.1, ζ.2.1) j)) = D (0, u) := by
    intro V hV
    obtain ⟨u, hu, x, t, ht, rfl⟩ := exists_of_mem_tangentVectors_movingSet hF.contMDiff
      hF.contMDiff_inv hF.leftInverse hV
    obtain rfl : t = _ := funext ht
    refine ⟨u, hu, x, _, rfl, ?_⟩
    have h2 : ∀ a : ℝ, D (a, u) + a • -D (1, 0) = D (0, u) := fun a => by
      rw [smul_neg, ← map_smul, ← sub_eq_add_neg, ← map_sub]
      simp
    rw [hc]
    exact h2 _
  obtain ⟨u, hu, x, v, rfl, huv⟩ := h1 V hV
  obtain ⟨w, hw, y, v', rfl, hwv⟩ := h1 W hW
  rw [shearForm_apply, standardForm_eq_zero, mul_zero, add_zero]
  dsimp only
  rw [huv, hwv]
  have hFs : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F (bend ζ)) :=
    hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h2 : ∀ u : Fin d → ℂ, derivAt (fun m => ι (F (bend ζ) m)) m u =
      differentialAt ι (F (bend ζ) m) (D (0, u)) := fun u => by
    refine (mfderiv_comp_apply (f := ι) hι.1.contMDiff hFs m u).trans ?_
    rw [(hasMFDerivAt_motion hF.contMDiff (bend ζ) m).mfderiv]
    rfl
  have h3 := hF.symplecticForm_eq_zero hι.1.contMDiff h₁ (bend_mem ζ) hm hu hw
  rw [h2, h2] at h3
  exact h3

/-- **The path of the suspension is tamed.** -/
theorem IsSuspension.isTamedPath (hι : IsKahlerEmbedding (d := d) ι)
    (hF : IsExactMotion (d := d) ι F F' L₁) (hJ : IsTamedFamily ι K J) (hA : IsSuspension J O A)
    (h₀ : ∀ m ∈ L₀, ∀ v ∈ tangentVectors (d := d) L₀ m, ∀ w ∈ tangentVectors (d := d) L₀ m,
      inducedForm ι m v w = 0) (h₁ : GLUB.IsFlattened (d := d) (F 0 '' L₁)) :
    IsTamedPath (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁) A := by
  refine ⟨hA.isAlmostComplexPath, fun p => ?_⟩
  obtain ⟨c, hc₀, hc₁⟩ : ∃ c : (Fin (1 + 1) → ℂ) →L[ℂ] Fin d → ℂ,
      (p ∈ restingSet L₀ → c = 0) ∧ (p ∈ movingSet F L₁ → ∀ C,
        ∀ V ∈ tangentVectors (movingSet F L₁) p, ∀ W ∈ tangentVectors (movingSet F L₁) p,
          shearForm (kahlerForm (d := d) ι p.1) c C V W = 0) := by
    by_cases hp : p ∈ movingSet F L₁
    · obtain ⟨c, hc, h⟩ := exists_shearForm_eq_zero_of_movingSet hι hF h₁ hp
      exact ⟨c, fun hp' => hc (derivAt_bend_eq_zero ⟨hp'.2.1, hp.1⟩ ⟨hp'.2.2, hp.2.1⟩),
        fun _ => h⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h hp⟩
  obtain ⟨C, hC, hpos⟩ := hA.exists_shearForm_pos p (β := kahlerForm (d := d) ι p.1) c
    fun s hs v hv => (hJ.isTamedStructure (bend p.2)).pos s hs p.1 v hv
  refine ⟨_, isTamingForm_shearForm (isTamingForm_kahlerForm hι p.1) c hC, hpos,
    fun hp V hV W hW => ?_, fun hp V hV W hW => hc₁ hp C V hV W hW⟩
  rw [hc₀ hp]
  exact shearForm_eq_zero_of_restingSet h₀ C hp hV hW

end SeidelSmith
