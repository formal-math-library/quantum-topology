/-
Positive cubes showing a flat simple polyhedron from each of its sheets.
-/
import Canon.Lemmas.HandleCalculus.LineField.PlaneGerm
import Canon.Lemmas.FurtherTheory.RegionGleam.PositiveCube
import Canon.Lemmas.HandleCalculus.LineField.SideGeometry
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.SquareKinds

/-!
# Side patches

A side patch is a positive cube in which a polyhedron is one of the models seen from a sheet.  In
it a point of the sheet is a disc point exactly when it lies in the core.

## Main definitions

* `FurtherTheory.RegionGleam.IsSidePatch`: side patches.

## Main results

* `FurtherTheory.RegionGleam.IsSidePatch.mem_discPoints_iff`: the disc points of the sheet.
* `FurtherTheory.RegionGleam.exists_sidePatches`: at every point of a flat simple polyhedron side
  patches show all the sheets.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex SpineModel

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {g : (Fin 4 → ℝ) → E}
  {κ : Fin 3} {O : Set E}

/-- The positive cube `g` shows `X` as the model `κ` seen from a sheet, and the open set `O` meets
the manifold well inside its image. -/
structure IsSidePatch (ω : W.Orientation 4) (X : Set E) (g : (Fin 4 → ℝ) → E) (κ : Fin 3)
    (O : Set E) : Prop where
  isPositive : ω.IsPositiveCube g
  subset : X ⊆ W.space
  image_subset : g '' Icc (-1) 1 ⊆ W.space
  isOpen : IsOpen O
  inter_subset : O ∩ W.space ⊆ g '' closedBall 0 (1 / 4)
  mem_iff : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ q 3 = 0 ∧ spacePart q ∈ sideModel κ

/-- The coordinates of a point of a cube. -/
def cubeCoord (g : (Fin 4 → ℝ) → E) (e : E) : Fin 4 → ℝ :=
  Function.invFunOn g (Icc (-1) 1) e

/-- The closed unit ball is the cube. -/
theorem closedBall_zero_one_eq : closedBall (0 : Fin 4 → ℝ) 1 = Icc (-1) 1 := by
  ext q
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, mem_Icc, Pi.le_def,
    Pi.le_def, ← forall_and]
  exact forall_congr' fun i => abs_le

namespace IsSidePatch

/-- The coordinates of a point of a patch. -/
theorem coord_spec (h : IsSidePatch ω X g κ O) {e : E} (he : e ∈ O ∩ W.space) :
    g (cubeCoord g e) = e ∧ ‖cubeCoord g e‖ ≤ 1 / 4 ∧
      cubeCoord g e ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  obtain ⟨q, hq, rfl⟩ := h.inter_subset he
  have hqc : q ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    closedBall_zero_one_eq ▸ closedBall_subset_closedBall (by norm_num) hq
  rw [cubeCoord, h.isPositive.1.1.leftInvOn_invFunOn hqc]
  exact ⟨rfl, mem_closedBall_zero_iff.1 hq, hqc⟩

/-- The coordinates of the image of a point of the cube. -/
theorem coord_apply (h : IsSidePatch ω X g κ O) {q : Fin 4 → ℝ}
    (hq : q ∈ Icc (-1 : Fin 4 → ℝ) 1) : cubeCoord g (g q) = q :=
  h.isPositive.1.1.leftInvOn_invFunOn hq

/-- The coordinates are continuous. -/
theorem continuousOn_coord (h : IsSidePatch ω X g κ O) :
    ContinuousOn (cubeCoord g) (g '' Icc (-1) 1) :=
  h.isPositive.1.continuousOn_invFunOn isCompact_Icc

/-- The patch lies in the image of the cube. -/
theorem inter_subset_image (h : IsSidePatch ω X g κ O) : O ∩ W.space ⊆ g '' Icc (-1) 1 :=
  fun _ he => ⟨_, (h.coord_spec he).2.2, (h.coord_spec he).1⟩

/-- A smaller open set gives a side patch. -/
theorem mono (h : IsSidePatch ω X g κ O) {O' : Set E} (hO : IsOpen O') (hsub : O' ⊆ O) :
    IsSidePatch ω X g κ O' :=
  { h with isOpen := hO, inter_subset := (inter_subset_inter_left _ hsub).trans h.inter_subset }

/-- The points over a sheet lie in the polyhedron. -/
theorem graphPoint_mem (h : IsSidePatch ω X g κ O) {σ : ℝ} (hσ : |σ| = 1) {u : ℂ}
    (hu : graphPoint κ σ u ∈ Icc (-1 : Fin 4 → ℝ) 1) : g (graphPoint κ σ u) ∈ X :=
  (h.mem_iff _ hu).2 ⟨rfl, spacePart_graphPoint_mem κ hσ u⟩

/-- A graph restricted to the plane points over the open cube is an embedded plane. -/
theorem graph_spec (h : IsSidePatch ω X g κ O) {σ : ℝ} (hσ : |σ| = 1) :
    IsOpen (graphPoint κ σ ⁻¹' ball 0 1) ∧
      ContinuousOn (g ∘ graphPoint κ σ) (graphPoint κ σ ⁻¹' ball 0 1) ∧
        InjOn (g ∘ graphPoint κ σ) (graphPoint κ σ ⁻¹' ball 0 1) ∧
          MapsTo (g ∘ graphPoint κ σ) (graphPoint κ σ ⁻¹' ball 0 1) X := by
  have hc : MapsTo (graphPoint κ σ) (graphPoint κ σ ⁻¹' ball 0 1) (Icc (-1) 1) := fun u hu =>
    closedBall_zero_one_eq ▸ ball_subset_closedBall hu
  refine ⟨(continuous_graphPoint κ σ).isOpen_preimage _ isOpen_ball,
    h.isPositive.1.continuousOn.comp (continuous_graphPoint κ σ).continuousOn hc,
    fun u hu v hv e => ?_, fun u hu => h.graphPoint_mem hσ (hc hu)⟩
  rw [← planeCoord_graphPoint κ σ u, h.isPositive.1.1 (hc hu) (hc hv) e, planeCoord_graphPoint]

omit [DecidableEq E] in
/-- On the sheet the graphs and the plane agree. -/
theorem graphPoint_eq_sheetPoint {u : ℂ} (hu : sideFun κ u = 0) (σ : ℝ) :
    graphPoint κ σ u = sheetPoint u := by
  simp [graphPoint, sheetPoint, hu]

/-- The core consists of disc points and the edges of the sheet of other points. -/
theorem mem_discPoints_iff (h : IsSidePatch ω X g κ O) {u : ℂ} (hu : sideFun κ u = 0)
    (hq : ‖sheetPoint u‖ < 1) (hO : g (sheetPoint u) ∈ O) :
    g (sheetPoint u) ∈ discPoints X ↔ u ∈ sheetCore κ := by
  have hqc : sheetPoint u ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    closedBall_zero_one_eq ▸ mem_closedBall_zero_iff.2 hq.le
  have hgX : g (sheetPoint u) ∈ X := by
    rw [← graphPoint_eq_sheetPoint hu 1] at hqc ⊢
    exact h.graphPoint_mem abs_one hqc
  constructor
  · intro hp
    by_contra hn
    have hu1 : graphPoint κ 1 u = sheetPoint u := graphPoint_eq_sheetPoint hu 1
    obtain ⟨ho, hc, hi, hm⟩ := h.graph_spec (σ := 1) abs_one
    have himg := image_mem_nhdsWithin_of_mem_discPoints (Φ := g ∘ graphPoint κ 1) (u := u)
      (by simpa [hu1] using hp) ho (by simpa [hu1] using hq) hc hi hm
    obtain ⟨ho', hc', -, hm'⟩ := h.graph_spec (σ := -1) (by norm_num)
    let γ : ℝ → ℂ := fun t => u - ⟨t, t⟩
    have hγ : Continuous γ :=
      continuous_const.sub ((Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_id)).congr fun t => by apply Complex.ext <;> simp)
    have hγ0 : γ 0 = u := Complex.ext (by simp [γ]) (by simp [γ])
    have hum : u ∈ graphPoint κ (-1) ⁻¹' ball 0 1 := by
      rw [mem_preimage, graphPoint_eq_sheetPoint hu, mem_ball_zero_iff]
      exact hq
    have hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ graphPoint κ (-1) ⁻¹' ball 0 1 :=
      ((hγ.tendsto' 0 u hγ0).eventually_mem (ho'.mem_nhds hum)).filter_mono nhdsWithin_le_nhds
    have hlim : Tendsto (fun t => (g ∘ graphPoint κ (-1)) (γ t)) (𝓝[>] 0)
        (𝓝[X] (g ∘ graphPoint κ 1) u) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hdom.mono fun t ht => hm' ht⟩
      have := (hc'.continuousAt (ho'.mem_nhds hum)).tendsto.comp
        ((hγ.tendsto' 0 u hγ0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      simpa [Function.comp_def, graphPoint_eq_sheetPoint hu, hu1] using this
    obtain ⟨t, hmem, htd, ht⟩ := (hlim.eventually_mem himg |>.and
      (hdom.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)))).exists
    obtain ⟨v, hv, hve⟩ := hmem
    have hveq := h.isPositive.1.1 (closedBall_zero_one_eq ▸ ball_subset_closedBall hv)
      (closedBall_zero_one_eq ▸ ball_subset_closedBall htd) hve
    have hvu : v = γ t := by
      rw [← planeCoord_graphPoint κ 1 v, hveq, planeCoord_graphPoint]
    have h2 := congrFun hveq 2
    simp [graphPoint, hvu] at h2
    linarith [sideFun_sub_diagonal_neg hn (mem_Ioi.1 ht)]
  · intro hcore
    refine ⟨hgX, ?_⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
      ((eventually_eq_zero_of_mem_sheetCore hcore)) (isOpen_ball.mem_nhds
        (show sheetPoint u ∈ ball 0 1 from mem_ball_zero_iff.2 hq)))
    have hρ2 : (0 : ℝ) < ρ / 2 := half_pos hρ
    let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
      ((ρ / 2) • LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, 0, 0]).toAffineMap +
        AffineMap.const ℝ _ (sheetPoint u)
    have hA : ∀ x, A x = sheetPoint u + (ρ / 2) • ![x 0, x 1, 0, 0] := fun x => by
      ext i; fin_cases i <;> simp [A] <;> ring
    have hnear : ∀ x ∈ disc, A x ∈ ball (sheetPoint u) ρ := fun x hx => by
      rw [mem_ball_iff_norm, hA, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ2.le]
      have : ‖![x 0, x 1, (0 : ℝ), 0]‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        fin_cases i <;> simp [hx.2.1, hx.2.2]
      calc ρ / 2 * _ ≤ ρ / 2 * 1 := mul_le_mul_of_nonneg_left this hρ2.le
        _ < ρ := by linarith
    have hmaps : MapsTo A disc (Icc (-1 : Fin 4 → ℝ) 1) := fun x hx =>
      closedBall_zero_one_eq ▸ ball_subset_closedBall (hball (hnear x hx)).2
    have hinj : InjOn A disc := fun x hx y hy e => by
      rw [hA, hA] at e
      have e' := smul_right_injective _ hρ2.ne' (add_left_cancel e)
      ext i
      fin_cases i
      exacts [congrFun e' 0, congrFun e' 1, hx.1.trans hy.1.symm]
    have hA0 : A 0 = sheetPoint u := by
      rw [hA]
      ext i
      fin_cases i <;> simp
    refine ⟨g ∘ A, h.isPositive.1.comp (isPLEmbeddingOn_affine (disc_eq_Icc ▸
      isCompactPolyhedron_Icc _ _) A hinj) hmaps, by simp [hA0], ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hc3 : A x 3 = 0 := by simp [hA, sheetPoint]
      refine (h.mem_iff _ (hmaps hx)).2 ⟨hc3, Or.inl ?_⟩
      rw [planePart_spacePart, sideFun_eq_zero_of_mem_sheetCore (hball (hnear x hx)).1.1]
      simp [spacePart, hA, sheetPoint]
    · have hcont := h.continuousOn_coord (g (sheetPoint u)) (mem_image_of_mem g hqc)
      rw [ContinuousWithinAt, h.coord_apply hqc] at hcont
      have hpre : ∀ᶠ e in 𝓝[X] g (sheetPoint u),
          e ∈ O ∧ cubeCoord g e ∈ ball (sheetPoint u) (ρ / 2) := by
        have h1 : ∀ᶠ e in 𝓝[g '' Icc (-1) 1] g (sheetPoint u),
            cubeCoord g e ∈ ball (sheetPoint u) (ρ / 2) :=
          hcont.eventually_mem (ball_mem_nhds _ hρ2)
        have hin : g '' Icc (-1) 1 ∈ 𝓝[X] g (sheetPoint u) := mem_nhdsWithin.2
          ⟨O, h.isOpen, hO, fun e he => h.inter_subset_image ⟨he.1, h.subset he.2⟩⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hO),
          nhdsWithin_le_of_mem hin h1] with e he he'
        exact ⟨he, he'⟩
      filter_upwards [hpre, self_mem_nhdsWithin] with e ⟨heO, heb⟩ heX
      obtain ⟨heq, -, hec⟩ := h.coord_spec ⟨heO, h.subset heX⟩
      set q := cubeCoord g e
      rw [← heq] at heX
      obtain ⟨h3, hmodel⟩ := (h.mem_iff q hec).1 heX
      have h2 : q 2 = 0 :=
        (hball (ball_subset_ball (half_le_self hρ.le) heb)).1.2 hmodel
      refine ⟨![(q 0 - u.re) / (ρ / 2), (q 1 - u.im) / (ρ / 2), 0], ⟨rfl, ?_, ?_⟩, ?_⟩
      · have := (norm_le_pi_norm (q - sheetPoint u) 0).trans (mem_ball_iff_norm.1 heb).le
        simpa [sheetPoint, abs_div, abs_of_pos hρ2, div_le_one hρ2] using this
      · have := (norm_le_pi_norm (q - sheetPoint u) 1).trans (mem_ball_iff_norm.1 heb).le
        simpa [sheetPoint, abs_div, abs_of_pos hρ2, div_le_one hρ2] using this
      · rw [Function.comp_apply, hA, ← heq]
        congr 1
        ext i
        fin_cases i <;> simp [sheetPoint, h2, h3] <;> field_simp <;> ring

end IsSidePatch

/-- Near its centre each of the models consists of finitely many closed sheets, from each of which
it is seen as the same model. -/
theorem exists_model_sheets {m : Set (Fin 3 → ℝ)}
    (hm : m ∈ ({disc, tripleLine, vertexCone} : Set (Set (Fin 3 → ℝ)))) :
    ∃ (κ : Fin 3) (n : ℕ) (T : Fin n → (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ),
      (∀ i x, ‖T i x‖ < 1 → (T i x ∈ m ↔ x ∈ sideModel κ)) ∧
        ∀ p ∈ m, ‖p‖ < 1 → ∃ i u, sideFun κ u = 0 ∧ p = T i ![u.re, u.im, 0] := by
  have hlin : ∀ (T : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) (a b : ℝ),
      T ![a, b, 0] = a • T ![1, 0, 0] + b • T ![0, 1, 0] := fun T a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i; fin_cases i <;> simp
  rcases hm with rfl | rfl | rfl
  · refine ⟨0, 1, fun _ => LinearEquiv.refl ℝ _, fun i x hx => ?_, fun p hp _ => ?_⟩
    · rw [LinearEquiv.refl_apply] at hx ⊢
      rw [mem_sideModel_zero]
      exact ⟨fun h => h.1, fun h => ⟨h, (norm_le_pi_norm x 0).trans hx.le,
        (norm_le_pi_norm x 1).trans hx.le⟩⟩
    · refine ⟨0, ⟨p 0, p 1⟩, by simp [sideFun], ?_⟩
      ext i; fin_cases i <;> simp [hp.1]
  · choose T hT0 hT1 hT using exists_linearEquiv_tripleLine
    refine ⟨1, 3, T, fun i => hT i, fun p hp hp1 => ?_⟩
    obtain ⟨t, k, s, hs, rfl⟩ := (mem_tripleLine_iff_of_norm_lt hp1).1 hp
    refine ⟨k, ⟨s, t⟩, (sideFun_eq_zero_iff 1 _).2 (.inr (.inl ⟨rfl, hs⟩)), ?_⟩
    rw [hlin, hT0, hT1, add_comm]
  · let J := {a : Fin 4 × Fin 4 // a.1 ≠ a.2}
    have hJ : ∀ a : J, ∃ T : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ,
        T ![1, 0, 0] = tetrahedronCorner a.1.1 ∧ T ![0, 1, 0] = tetrahedronCorner a.1.2 ∧
          ∀ x, ‖T x‖ < 1 → (T x ∈ vertexCone ↔ x ∈ sideModel 2) :=
      fun a => exists_linearEquiv_vertexCone a.2
    choose T hT0 hT1 hT using hJ
    refine ⟨2, Fintype.card J, T ∘ (Fintype.equivFin J).symm, fun i => hT _, fun p hp hp1 => ?_⟩
    obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := (mem_vertexCone_iff_of_norm_lt hp1).1 hp
    refine ⟨Fintype.equivFin J ⟨(i, j), hij⟩, ⟨a, b⟩,
      (sideFun_eq_zero_iff 2 _).2 (.inr (.inr ⟨rfl, ha, hb⟩)), ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hlin, hT0, hT1]

/-- The linear map of the coordinates of four-space given by `T` on the first three. -/
def sideLinearMap (T : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ where
  toFun q := ![T (spacePart q) 0, T (spacePart q) 1, T (spacePart q) 2, q 3]
  map_add' p q := by
    have h : spacePart (p + q) = spacePart p + spacePart q := by
      ext i; fin_cases i <;> simp [spacePart]
    ext i; fin_cases i <;> simp [h]
  map_smul' t q := by
    have h : spacePart (t • q) = t • spacePart q := by
      ext i; fin_cases i <;> simp [spacePart]
    ext i; fin_cases i <;> simp [h]

/-- The linear map is injective. -/
theorem injective_sideLinearMap (T : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) :
    Function.Injective (sideLinearMap T) := fun p q e => by
  have h3 : p 3 = q 3 := congrFun e 3
  have h : spacePart p = spacePart q := T.injective (funext fun i => by
    fin_cases i
    exacts [congrFun e 0, congrFun e 1, congrFun e 2])
  ext i
  fin_cases i
  exacts [congrFun h 0, congrFun h 1, congrFun h 2, h3]

/-- The reflection of the last coordinate by a sign. -/
def lastSign (s : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
  Matrix.toLin' (Matrix.diagonal ![1, 1, 1, s])

/-- The values of the reflection. -/
theorem lastSign_apply (s : ℝ) (q : Fin 4 → ℝ) : lastSign s q = ![q 0, q 1, q 2, s * q 3] := by
  ext i
  rw [lastSign, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

/-- The determinant of the reflection. -/
theorem det_lastSign (s : ℝ) : LinearMap.det (lastSign s) = s := by
  rw [lastSign, LinearMap.det_toLin', Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- At every point of a flat simple polyhedron finitely many side patches with one centre show
all the sheets there. -/
theorem exists_sidePatches (ω : W.Orientation 4) (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) {x : E} (hx : x ∈ X) :
    ∃ (κ : Fin 3) (n : ℕ) (g : Fin n → (Fin 4 → ℝ) → E) (O : Set E), IsOpen O ∧ x ∈ O ∧
      (∀ i, IsSidePatch ω X (g i) κ O ∧ g i 0 = x) ∧
        ∀ e ∈ O ∩ X, ∃ i u, sideFun κ u = 0 ∧ cubeCoord (g i) e = sheetPoint u := by
  have hXW : X ⊆ W.space := fun y hy => by
    obtain ⟨h, -, -, -, hh0, hhW, -, -⟩ := hX.2 y hy
    exact hh0 ▸ hhW (mem_image_of_mem h (by simp))
  obtain ⟨g₀, m, hm, hg₀, hg₀0, hg₀W, hg₀n, hg₀X⟩ := hX.2 x hx
  obtain ⟨κ, n, T, hT, hcov⟩ := exists_model_sheets hm
  obtain ⟨ε, hε, δ₀, hδ₀, hpos⟩ := exists_sign_isPositiveCube (ω := ω) hW hg₀ hg₀W
  have key : ∀ i, ∃ (δ s : ℝ) (g : (Fin 4 → ℝ) → E) (O : Set E), 0 < δ ∧ (s = 1 ∨ s = -1) ∧
      IsSidePatch ω X g κ O ∧ x ∈ O ∧ g 0 = x ∧
        (∀ q, g q = g₀ (δ • sideLinearMap (T i) (lastSign s q))) ∧ MapsTo
          (fun q => δ • sideLinearMap (T i) (lastSign s q)) (Icc (-1) 1) (Icc (-1) 1) := by
    intro i
    set B := sideLinearMap (T i)
    have hB : LinearMap.det B ≠ 0 := fun h0 =>
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2
        (injective_sideLinearMap _))
    obtain ⟨s, hs, hsign⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < ε * (LinearMap.det B * s) := by
      rcases lt_or_gt_of_ne (mul_ne_zero (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num) hB)
        with h | h
      · exact ⟨-1, .inr rfl, by linarith⟩
      · exact ⟨1, .inl rfl, by linarith⟩
    set A₁ := B.comp (lastSign s)
    set A₂ := (T i).toLinearMap.toContinuousLinearMap
    set A₃ := A₁.toContinuousLinearMap
    set M : ℝ := max 1 (max ‖A₂‖ ‖A₃‖)
    obtain ⟨δ, hδ, hδM⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * M < min δ₀ 1 := by
      have hM : (0 : ℝ) < M := lt_max_of_lt_left one_pos
      obtain ⟨c, hc, hc'⟩ := exists_between (lt_min hδ₀ one_pos)
      exact ⟨c / M, div_pos hc hM, by rwa [div_mul_cancel₀ _ hM.ne']⟩
    have hb : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖δ • A₁ q‖ < min δ₀ 1 := fun q hq => by
      rw [← closedBall_zero_one_eq, mem_closedBall_zero_iff] at hq
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      have h1 : ‖A₁ q‖ ≤ ‖A₃‖ * ‖q‖ := A₃.le_opNorm q
      have h2 : ‖A₁ q‖ ≤ M := h1.trans ((mul_le_of_le_one_right (norm_nonneg A₃) hq).trans
        ((le_max_right ‖A₂‖ ‖A₃‖).trans (le_max_right 1 _)))
      exact (mul_le_mul_of_nonneg_left h2 hδ.le).trans_lt hδM
    set g := g₀ ∘ (δ • A₁ : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
    have hgp : ω.IsPositiveCube g := by
      refine hpos _ (fun q hq => mem_closedBall_zero_iff.2
        ((hb q hq).le.trans (min_le_left _ _))) ?_
      rw [LinearMap.det_smul, LinearMap.det_comp, det_lastSign, mul_left_comm]
      positivity
    have hcube : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, δ • A₁ q ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun q hq =>
      closedBall_zero_one_eq ▸ mem_closedBall_zero_iff.2 ((hb q hq).le.trans (min_le_right _ _))
    have hgW : g '' Icc (-1) 1 ⊆ W.space := by
      rintro _ ⟨q, hq, rfl⟩
      exact hg₀W (mem_image_of_mem _ (hcube q hq))
    -- the small cube still covers a neighbourhood of its centre
    have hsurj : Function.Surjective (δ • A₁ : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) := by
      refine LinearMap.injective_iff_surjective.1 fun p q e => ?_
      have e' := injective_sideLinearMap (T i) (smul_right_injective _ hδ.ne' e)
      rw [lastSign_apply, lastSign_apply] at e'
      have h3 : s * p 3 = s * q 3 := congrFun e' 3
      ext j
      fin_cases j
      exacts [congrFun e' 0, congrFun e' 1, congrFun e' 2,
        mul_left_cancel₀ (by rcases hs with rfl | rfl <;> norm_num) h3]
    have hsmall : (fun q => δ • A₁ q) '' closedBall (0 : Fin 4 → ℝ) (1 / 4) ∈
        𝓝[Icc (-1 : Fin 4 → ℝ) 1] (0 : Fin 4 → ℝ) := mem_nhdsWithin_of_mem_nhds (by
      have := (δ • A₁).isOpenMap_of_finiteDimensional hsurj |>.image_mem_nhds
        (closedBall_mem_nhds (0 : Fin 4 → ℝ) (show (0 : ℝ) < 1 / 4 by norm_num))
      simpa using this)
    have h0c : (0 : Fin 4 → ℝ) ∈ Icc (-1) 1 := by simp
    have hn := nhdsWithin_le_of_mem hg₀n
      (hg₀0 ▸ image_mem_nhdsWithin_image isCompact_Icc hg₀.continuousOn hg₀.1 h0c hsmall)
    obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.1 hn
    refine ⟨δ, s, g, O, hδ, hs, ⟨hgp, hXW, hgW, hO, fun e he => ?_, fun q hq => ?_⟩, hxO,
      by simp [g, hg₀0], fun q => rfl, hcube⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hOsub he
      exact ⟨q, hq, rfl⟩
    · have hq3 : s * q 3 = 0 ↔ q 3 = 0 := by rcases hs with rfl | rfl <;> simp
      show g₀ (δ • A₁ q) ∈ X ↔ _
      rw [hg₀X _ (hcube q hq)]
      have e3 : (δ • A₁ q) 3 = δ * (s * q 3) := by
        simp [A₁, B, sideLinearMap, lastSign_apply]
      have e : ![(δ • A₁ q) 0, (δ • A₁ q) 1, (δ • A₁ q) 2] = T i (δ • spacePart q) := by
        have : spacePart (lastSign s q) = spacePart q := by
          rw [lastSign_apply]; ext j; fin_cases j <;> simp [spacePart]
        rw [map_smul]
        ext j
        fin_cases j <;> simp [A₁, B, sideLinearMap, this]
      rw [e, e3, mul_eq_zero_iff_left hδ.ne', hq3, hT i, smul_mem_sideModel_iff hδ, and_comm]
      have hsp : ‖spacePart q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
        fin_cases j <;> exact abs_le.2 ⟨hq.1 _, hq.2 _⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg hδ.le]
      calc δ * ‖T i (spacePart q)‖ ≤ δ * M := mul_le_mul_of_nonneg_left
            ((A₂.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg A₂) hsp).trans
              ((le_max_left ‖A₂‖ ‖A₃‖).trans (le_max_right 1 _)))) hδ.le
        _ < 1 := hδM.trans_le (min_le_right _ _)
  choose δ s g O hδ hs hpatch hxO hg0 hgq hmaps using key
  -- the common neighbourhood, where the coordinates in the flat chart are small
  have h0c : (0 : Fin 4 → ℝ) ∈ Icc (-1) 1 := by simp
  have hn := nhdsWithin_le_of_mem hg₀n (hg₀0 ▸ image_mem_nhdsWithin_image isCompact_Icc
    hg₀.continuousOn hg₀.1 h0c (mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds (0 : Fin 4 → ℝ) (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨U, hU, hxU, hUsub⟩ := mem_nhdsWithin.1 hn
  refine ⟨κ, n, g, U ∩ ⋂ i, O i, hU.inter (isOpen_iInter_of_finite fun i => (hpatch i).isOpen),
    ⟨hxU, mem_iInter.2 hxO⟩, fun i => ⟨(hpatch i).mono
      (hU.inter (isOpen_iInter_of_finite fun i => (hpatch i).isOpen))
      (inter_subset_right.trans (iInter_subset O i)), hg0 i⟩, fun e he => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hUsub ⟨he.1.1, hXW he.2⟩
  rw [mem_closedBall_zero_iff] at hp
  have hpc : p ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    closedBall_zero_one_eq ▸ mem_closedBall_zero_iff.2 (hp.trans (by norm_num))
  obtain ⟨hpm, hp3⟩ := (hg₀X p hpc).1 he.2
  have hp' : ‖![p 0, p 1, p 2]‖ < 1 := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg p)).2 fun j => ?_)
      (lt_of_le_of_lt hp (by norm_num))
    fin_cases j <;> exact norm_le_pi_norm p _
  obtain ⟨i, v, hv, hpv⟩ := hcov _ hpm hp'
  obtain ⟨hqe, -, hqc⟩ := (hpatch i).coord_spec ⟨mem_iInter.1 he.1.2 i, hXW he.2⟩
  set q := cubeCoord (g i) (g₀ p)
  rw [hgq] at hqe
  have hpe := hg₀.1 (hmaps i hqc) hpc hqe
  have hsp : spacePart (lastSign (s i) q) = spacePart q := by
    rw [lastSign_apply]
    ext j
    fin_cases j <;> simp [spacePart]
  have hT' : T i (δ i • spacePart q) = T i ![v.re, v.im, 0] := by
    rw [← hpv, map_smul]
    ext j
    fin_cases j <;> simp [← hpe, sideLinearMap, hsp]
  have hq' := (T i).injective hT'
  have hq0 : δ i * q 0 = v.re := congrFun hq' 0
  have hq1 : δ i * q 1 = v.im := congrFun hq' 1
  have hq2 : δ i * q 2 = 0 := congrFun hq' 2
  have hq3 : δ i * (s i * q 3) = 0 := by
    have := congrFun hpe 3
    simpa [sideLinearMap, lastSign_apply, hp3] using this
  refine ⟨i, planeCoord q, ?_, ?_⟩
  · refine (sideFun_eq_zero_iff κ _).2 (((sideFun_eq_zero_iff κ v).1 hv).imp_right
      (Or.imp (And.imp_right fun h => ?_) (And.imp_right fun h => ⟨?_, ?_⟩)))
    exacts [(mul_nonneg_iff_of_pos_left (hδ i)).1 (hq0 ▸ h),
      (mul_nonneg_iff_of_pos_left (hδ i)).1 (hq0 ▸ h.1),
      (mul_nonneg_iff_of_pos_left (hδ i)).1 (hq1 ▸ h.2)]
  · have h2 : q 2 = 0 := by simpa [(hδ i).ne'] using hq2
    have h3 : q 3 = 0 := by
      rcases hs i with e | e <;> simpa [e, (hδ i).ne'] using hq3
    ext j
    show q j = _
    fin_cases j <;> simp [sheetPoint, planeCoord, h2, h3]

end FurtherTheory.RegionGleam

end
