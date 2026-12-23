/-
Horizontal sections of families of flat connections on a surface bundle and primitives of closed
variations.
-/
import Canon.Lemmas.Analysis.PrimitiveFamily
import Canon.Lemmas.ChernSimons.Variations
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatTransport
import Canon.Lemmas.Gauge.FlatLift
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Horizontal sections of flat connections

A smooth family of flat connections on a surface bundle has, near every point of the surface,
horizontal sections that are smooth in the parameter and the point together.  Along them the
pullbacks of closed variations are closed, so they have primitives on small discs, again smooth
in the parameter.

## Main results

* `ChernSimons.SurfaceBundle.IsHorizontalSection.exists_smul_eq`: two horizontal sections differ
  by a constant on a preconnected set.
* `ChernSimons.SurfaceBundle.exists_horizontalFamily`, `exists_isHorizontalSection`: horizontal
  sections of a family of flat connections and of one flat connection.
* `ChernSimons.SurfaceBundle.exists_primitiveFamily`, `exists_isPrimitiveAlong`: primitives of
  closed variations along horizontal sections.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G} {A : P.Connection}
  {U U' : Set P.surface.carrier} {s s' : P.surface.carrier → P.bundle.E}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A translate of a horizontal section is horizontal. -/
theorem IsHorizontalSection.smul (hs : P.IsHorizontalSection A U s) (h : G) :
    P.IsHorizontalSection A U fun y => op h • s y := by
  have hA : ContMDiff (P.IQ.prod I) P.IQ ∞ (fun z : P.bundle.E × G => op z.2 • z.1) :=
    P.isSmooth.contMDiff_smul
  refine ⟨hs.1, hA.comp_contMDiffOn (hs.2.1.prodMk contMDiffOn_const),
    fun y hy => by rw [P.bundle.proj_smul]; exact hs.2.2.1 y hy, fun y hy v => ?_⟩
  have e := A.2.apply_mfderiv_smul (h := fun _ : P.surface.carrier => h)
    ((hs.2.1.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp))
    mdifferentiableAt_const v
  rw [mfderiv_const, hs.2.2.2 y hy v] at e
  exact e.trans ((congrArg₂ (fun c d : E => c + d) (map_zero (LieGroup.adjoint I G h⁻¹))
    (map_zero _)).trans (add_zero _))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Two horizontal sections differ by a constant on a preconnected set. -/
theorem IsHorizontalSection.exists_smul_eq (hs : P.IsHorizontalSection A U s)
    (hs' : P.IsHorizontalSection A U' s') {W : Set P.surface.carrier} (hW : IsPreconnected W)
    (hWU : W ⊆ U ∩ U') : ∃ h : G, ∀ y ∈ W, s' y = op h • s y := by
  classical
  have hex : ∀ y ∈ U ∩ U', ∃ h : G, op h • s y = s' y := fun y hy =>
    P.bundle.exists_smul_eq ((hs.2.2.1 y hy.1).trans (hs'.2.2.1 y hy.2).symm)
  set g : P.surface.carrier → G := fun y => if h : y ∈ U ∩ U' then (hex y h).choose else 1
  have hg : ∀ y ∈ U ∩ U', op (g y) • s y = s' y := fun y hy => by
    simp only [g, dif_pos hy]
    exact (hex y hy).choose_spec
  rcases W.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, fun y hy => absurd hy (notMem_empty y)⟩
  have : PreconnectedSpace W := Subtype.preconnectedSpace hW
  have hlc : IsLocallyConstant fun y : W => g y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
      continuous_subtype_val.continuousAt.eventually (hs.eventually_eq hs' hg (hWU y.2))
  exact ⟨g y₀, fun y hy => ((congrArg (fun h => op h • s y)
    (hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨y₀, hy₀⟩)).symm.trans (hg y (hWU hy))).symm⟩

variable [FiniteDimensional ℝ V]

omit [IsTopologicalGroup G] in
/-- **Horizontal sections of a family.**  A smooth family of flat connections has near every
point a preconnected open set, the same for all parameters, with horizontal sections smooth in
the parameter and the point together, through any point of the fibre. -/
theorem exists_horizontalFamily [T2Space G] [CompactSpace G] {γ : V → P.Connection}
    (hγ : P.IsSmoothFamily γ)
    (hflat : ∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    (x₀ : P.surface.carrier) :
    ∃ U : Set P.surface.carrier, IsOpen U ∧ x₀ ∈ U ∧ IsPreconnected U ∧
      ∀ q₀, P.bundle.proj q₀ = x₀ → ∃ s : V × P.surface.carrier → P.bundle.E,
        ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ s (univ ×ˢ U) ∧ (∀ v, s (v, x₀) = q₀) ∧
          ∀ v, P.IsHorizontalSection (γ v) U fun y => s (v, y) := by
  obtain ⟨e, hxe, -, -, hesymm⟩ := P.isSmooth.exists_trivialization x₀
  set φ := extChartAt (𝓡 2) x₀ with hφ
  set c := φ x₀ with hc
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' e.baseSet) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      e.open_baseSet
  have hcO : c ∈ φ.target ∩ φ.symm ⁻¹' e.baseSet :=
    ⟨φ.map_source (mem_extChartAt_source x₀), by
      show φ.symm c ∈ e.baseSet
      rw [hc, φ.left_inv (mem_extChartAt_source x₀)]
      exact hxe⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO c hcO
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  set k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u => c + b u • u with hk
  have hks : ContDiff ℝ ∞ k := contDiff_const.add (b.contDiff.smul contDiff_id)
  have hkO : ∀ u, k u ∈ φ.target ∩ φ.symm ⁻¹' e.baseSet := by
    refine fun u => hball ?_
    rw [Metric.mem_ball, hk, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    by_cases hu : ‖u‖ < R
    · exact (mul_le_of_le_one_left (norm_nonneg u) b.le_one).trans_lt hu
    · have h0 : b u = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]
        show 3 * R / 4 ≤ ‖u‖
        linarith [not_lt.1 hu])
      rw [h0, zero_mul]
      exact hR
  have hk1 : ∀ u, ‖u‖ ≤ R / 2 → k u = c + u := fun u hu => by
    rw [hk]
    dsimp only
    rw [b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu),
      one_smul]
  set ψ : EuclideanSpace ℝ (Fin 2) → P.bundle.E :=
    fun u => e.toOpenPartialHomeomorph.symm (φ.symm (k u), 1) with hψdef
  have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ ∞ ψ :=
    hesymm.comp_contMDiff
      (((contMDiffOn_extChartAt_symm x₀).comp_contMDiff hks.contMDiff fun u => (hkO u).1).prodMk
        contMDiff_const) fun u => e.mem_target.2 (hkO u).2
  have hψp : ∀ u, P.bundle.proj (ψ u) = φ.symm (k u) := fun u => e.proj_symm_apply' (hkO u).2
  obtain ⟨g, hg, hg0, hgh⟩ := PrincipalBundle.exists_horizontal_gauge (hP := P.isSmooth)
    (Θ := fun v => (γ v).1) (fun v => (γ v).2) hγ (fun v => (hflat v).2) hψ
  have hA : ContMDiff (P.IQ.prod I) P.IQ ∞ (fun z : P.bundle.E × G => op z.2 • z.1) :=
    P.isSmooth.contMDiff_smul
  set U := φ.source ∩ φ ⁻¹' Metric.ball c (R / 2) with hU
  have hUo : IsOpen U := isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball
  have hUφ : ∀ y ∈ U, k (φ y - c) = φ y := fun y hy => by
    rw [hk1 _ (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy.2).le), add_sub_cancel]
  refine ⟨U, hUo, ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (half_pos hR)⟩, ?_,
    fun q₀ hq₀ => ?_⟩
  · have hsub : Metric.ball c (R / 2) ⊆ φ.target := fun z hz =>
      (hball (Metric.ball_subset_ball (by linarith) hz)).1
    have hUeq : U = φ.symm '' Metric.ball c (R / 2) := by
      rw [φ.symm_image_eq_source_inter_preimage hsub]
    rw [hUeq]
    exact (convex_ball c (R / 2)).isPreconnected.image _
      ((continuousOn_extChartAt_symm x₀).mono hsub)
  have hk0 : k 0 = c := by simp [hk]
  obtain ⟨d, hd⟩ := P.bundle.exists_smul_eq (p := ψ 0) (q := q₀) (by
    rw [hψp, hq₀, hk0, hc, φ.left_inv (mem_extChartAt_source x₀)])
  set σ : P.surface.carrier → EuclideanSpace ℝ (Fin 2) := fun y => φ y - c with hσ
  have hσs : ContMDiffOn (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ σ U :=
    ((contMDiffOn_extChartAt (I := 𝓡 2) (n := ∞) (x := x₀)).mono fun y hy => by
      rw [← extChartAt_source (𝓡 2)]; exact hy.1).sub contMDiffOn_const
  have hin : ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : V × P.surface.carrier => (z.1, σ z.2)) (univ ×ˢ U) :=
    contMDiffOn_fst.prodMk_space (hσs.comp contMDiffOn_snd fun z hz => hz.2)
  refine ⟨fun z => op d • (op (g (z.1, σ z.2)) • ψ (σ z.2)),
    hA.comp_contMDiffOn ((hA.comp_contMDiffOn
      ((hψ.comp_contMDiffOn (hσs.comp contMDiffOn_snd fun z hz => hz.2)).prodMk
        (hg.comp_contMDiffOn hin))).prodMk contMDiffOn_const), fun v => ?_, fun v => ?_⟩
  · simp only [hσ]
    rw [sub_self, hg0, op_one, one_smul, hd]
  · refine IsHorizontalSection.smul (s := fun y => op (g (v, σ y)) • ψ (σ y)) ?_ d
    have hS : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ ∞
        (fun u => op (g (v, u)) • ψ u) :=
      hA.comp (hψ.prodMk (hg.comp (contDiff_const.prodMk contDiff_id).contMDiff))
    refine ⟨hUo, hS.comp_contMDiffOn hσs, fun y hy => ?_, fun y hy w => ?_⟩
    · rw [P.bundle.proj_smul, hψp, hUφ y hy, φ.left_inv hy.1]
    · have e1 := mfderiv_comp_apply_of_eq (g := fun u => op (g (v, u)) • ψ u) (f := σ) y
        (hS.mdifferentiableAt (by simp))
        ((hσs.contMDiffAt (hUo.mem_nhds hy)).mdifferentiableAt (by simp)) rfl w
      exact (congrArg (fun p : P.EQ => (γ v).1 (op (g (v, σ y)) • ψ (σ y)) p) e1).trans
        (hgh v (σ y) _)

omit [IsTopologicalGroup G] in
/-- A flat connection has a horizontal section through every point of the total space. -/
theorem exists_isHorizontalSection [T2Space G] [CompactSpace G]
    (hA : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) (q₀ : P.bundle.E) :
    ∃ U s, P.IsHorizontalSection A U s ∧ P.bundle.proj q₀ ∈ U ∧ IsPreconnected U ∧
      s (P.bundle.proj q₀) = q₀ := by
  have hγ : P.IsSmoothFamily (fun _ : ℝ => A) := A.2.contMDiff.comp contMDiff_snd
  obtain ⟨U, -, hxU, hUc, hU⟩ :=
    exists_horizontalFamily hγ (fun _ => hA) (P.bundle.proj q₀)
  obtain ⟨s, -, hs0, hs⟩ := hU q₀ rfl
  exact ⟨U, fun y => s (0, y), hs 0, hxU, hUc, hs0 0⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ V] in
/-- The pullbacks of closed variations by a family of horizontal maps from an open set of the
plane are smooth in the parameter and the point, and closed. -/
theorem contDiffOn_pullback_symm {γ : V → P.Connection} {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hBo : IsOpen B) {T : V × EuclideanSpace ℝ (Fin 2) → P.bundle.E}
    (hT : ContMDiffOn 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) P.IQ ∞ T (univ ×ˢ B))
    (hhorT : ∀ (v : V), ∀ u ∈ B, ∀ w, (γ v).1 (T (v, u))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ (fun u' => T (v, u')) u w) = 0)
    {a : V → P.Variation} (ha : P.IsSmoothVariationFamily a)
    (hclosed : ∀ v, (a v).1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth (γ v).1) :
    let β : V × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] E := fun z =>
      ((a z.1).1 (T z) : P.EQ →L[ℝ] E) ∘L
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ (fun u => T (z.1, u)) z.2 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] P.EQ)
    ContDiffOn ℝ ∞ β (univ ×ˢ B) ∧ ∀ v, ∀ u ∈ B, ∀ x y,
      fderiv ℝ (fun u' => β (v, u')) u x y = fderiv ℝ (fun u' => β (v, u')) u y x := by
  intro β
  have hOo : IsOpen ((univ : Set V) ×ˢ B) := isOpen_univ.prod hBo
  have hβ : ContDiffOn ℝ ∞ β (univ ×ˢ B) := by
    refine contDiffOn_clm_apply.2 fun w => ?_
    have hmk : ContMDiff 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)).tangent ∞
        (fun z : V × EuclideanSpace ℝ (Fin 2) =>
          (⟨z, ((0 : V), w)⟩ : TangentBundle 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) _)) :=
      Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)))
        (M := V × EuclideanSpace ℝ (Fin 2)) (fun _ _ => rfl) contMDiff_id contMDiff_const
    have h1 := ha.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hT.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hOo.uniqueMDiffOn).comp
        hmk.contMDiffOn fun z hz => hz))
    refine contMDiffOn_iff_contDiffOn.1 (h1.congr fun z hz => ?_)
    have hTz : MDifferentiableAt 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) P.IQ T z :=
      (hT.contMDiffAt (hOo.mem_nhds hz)).mdifferentiableAt (by simp)
    have hi : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) (fun u => (z.1, u)) z.2 :=
      (contDiff_const.prodMk (contDiff_id (n := ∞))).contMDiff.mdifferentiableAt (by simp)
    have e1 := mfderiv_comp_apply_of_eq (g := T) (f := fun u => (z.1, u)) z.2 hTz hi rfl w
    have e2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2))
        (fun u => (z.1, u)) z.2 w : V × EuclideanSpace ℝ (Fin 2)) = ((0 : V), w) := by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2) => L w)
        ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)).fderiv
    rw [e2, ← mfderivWithin_of_isOpen hOo hz] at e1
    exact congrArg (fun p : P.EQ => @id E ((a z.1).1 (T z) p)) e1
  have hβd : ∀ v, DifferentiableOn ℝ (fun u => β (v, u)) B := fun v =>
    (hβ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun u hu => ⟨mem_univ _, hu⟩)).differentiableOn (by simp)
  refine ⟨hβ, fun v u hu x y => ?_⟩
  have hd : DifferentiableAt ℝ (fun u' => β (v, u')) u :=
    (hβd v).differentiableAt (hBo.mem_nhds hu)
  have hTu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ ∞ (fun u' => T (v, u')) u :=
    (hT.contMDiffAt (hOo.mem_nhds ⟨mem_univ _, hu⟩)).comp u
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have h := (hclosed v).2 (T (v, u))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ (fun u' => T (v, u')) u x)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ (fun u' => T (v, u')) u y)
  rw [PrincipalBundle.covariantExtDerivOneForm_mfderiv (γ v).1 (variation_contMDiff (a v)) hTu,
    hhorT v u hu x, hhorT v u hu y, zero_lie, zero_lie, sub_zero, add_zero] at h
  have hz : ∀ z, fderiv ℝ (fun u' => β (v, u') z) u =
      (fderiv ℝ (fun u' => β (v, u')) u).flip z := fun z =>
    ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const z u)).congr_fderiv (by
      ext t
      simp)).fderiv
  have h' := sub_eq_zero.1 h
  change fderiv ℝ (fun u' => β (v, u') y) u x = fderiv ℝ (fun u' => β (v, u') x) u y at h'
  rw [hz y, hz x] at h'
  exact h'

omit [IsTopologicalGroup G] in
/-- **Primitives along horizontal sections.**  For a smooth family of variations, closed at the
connections of a family of horizontal sections, every point of the surface has a preconnected
open set, the same for all parameters, with primitives smooth in the parameter and the point
together and zero at the point. -/
theorem exists_primitiveFamily {γ : V → P.Connection} {s : V × P.surface.carrier → P.bundle.E}
    (hs : ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ s (univ ×ˢ U))
    (hhor : ∀ v, P.IsHorizontalSection (γ v) U fun y => s (v, y))
    {a : V → P.Variation} (ha : P.IsSmoothVariationFamily a)
    (hclosed : ∀ v, (a v).1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth (γ v).1)
    {y₀ : P.surface.carrier} (hy₀ : y₀ ∈ U) :
    ∃ W, W ⊆ U ∧ IsOpen W ∧ y₀ ∈ W ∧ IsPreconnected W ∧
      ∃ f : V × P.surface.carrier → E,
        ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) 𝓘(ℝ, E) ∞ f (univ ×ˢ W) ∧ (∀ v, f (v, y₀) = 0) ∧
          ∀ v, P.IsPrimitiveAlong (a v) W (fun y => s (v, y)) fun y => f (v, y) := by
  set φ := extChartAt (𝓡 2) y₀ with hφ
  set c := φ y₀ with hc
  have hUo : IsOpen U := (hhor 0).1
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage (isOpen_extChartAt_target y₀) hUo
  have hcO : c ∈ φ.target ∩ φ.symm ⁻¹' U :=
    ⟨φ.map_source (mem_extChartAt_source y₀), by
      show φ.symm c ∈ U
      rw [hc, φ.left_inv (mem_extChartAt_source y₀)]
      exact hy₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO c hcO
  set B := Metric.ball c r with hB
  set O : Set (V × EuclideanSpace ℝ (Fin 2)) := univ ×ˢ B with hOdef
  have hOo : IsOpen O := isOpen_univ.prod Metric.isOpen_ball
  set T : V × EuclideanSpace ℝ (Fin 2) → P.bundle.E := fun z => s (z.1, φ.symm z.2) with hTdef
  have hT : ContMDiffOn 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) P.IQ ∞ T O :=
    hs.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm y₀).comp contDiff_snd.contMDiff.contMDiffOn
        fun z hz => (hball hz.2).1)) fun z hz => ⟨mem_univ _, (hball hz.2).2⟩
  have hTv : ∀ (v : V), ∀ u ∈ B,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ (fun u' => T (v, u')) u :=
    fun v u hu => by
      have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) (fun u' => (v, u')) u :=
        (contDiff_const.prodMk (contDiff_id (n := ∞))).contMDiff.mdifferentiableAt (by simp)
      have h3 : O ∈ 𝓝 (v, u) := hOo.mem_nhds (mk_mem_prod (mem_univ v) hu)
      have h2 : MDifferentiableAt 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) P.IQ T (v, u) :=
        (hT.contMDiffAt h3).mdifferentiableAt (by simp)
      exact MDifferentiableAt.comp (g := T) (f := fun u' => (v, u')) u h2 h1
  set β : V × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] E := fun z =>
    ((a z.1).1 (T z) : P.EQ →L[ℝ] E) ∘L
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ (fun u => T (z.1, u)) z.2 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] P.EQ) with hβdef
  have hhorT : ∀ (v : V), ∀ u ∈ B, ∀ w, (γ v).1 (T (v, u))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P.IQ (fun u' => T (v, u')) u w) = 0 := by
    intro v u hu w
    have hsd : MDifferentiableAt (𝓡 2) P.IQ (fun y => s (v, y)) (φ.symm u) :=
      ((hhor v).2.1.contMDiffAt (hUo.mem_nhds (hball hu).2)).mdifferentiableAt (by simp)
    have hφd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm u :=
      ((contMDiffOn_extChartAt_symm (n := ∞) y₀).contMDiffAt
        ((isOpen_extChartAt_target y₀).mem_nhds (hball hu).1)).mdifferentiableAt (by simp)
    have e1 := mfderiv_comp_apply_of_eq (g := fun y => s (v, y)) (f := φ.symm) u hsd hφd rfl w
    exact (congrArg (fun p : P.EQ => (γ v).1 (T (v, u)) p) e1).trans
      ((hhor v).2.2.2 _ (hball hu).2 _)
  obtain ⟨hβ, hsym⟩ := contDiffOn_pullback_symm Metric.isOpen_ball hT hhorT ha hclosed
  obtain ⟨f₀, hf₀s, hf₀0, hprim⟩ :=
    PrimitiveFamily.exists_of_ball hr hβ (fun v u hu x y => hsym v u hu x y)
  set W := φ.source ∩ φ ⁻¹' B with hW
  have hWo : IsOpen W := isOpen_extChartAt_preimage' y₀ Metric.isOpen_ball
  have hWU : W ⊆ U := fun y hy => by
    have h := (hball hy.2).2
    rwa [mem_preimage, φ.left_inv hy.1] at h
  have hφs : ContMDiffOn (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ W :=
    (contMDiffOn_extChartAt (I := 𝓡 2) (n := ∞) (x := y₀)).mono fun y hy => by
      rw [← extChartAt_source (𝓡 2)]; exact hy.1
  have hfs : ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) 𝓘(ℝ, E) ∞
      (fun z : V × P.surface.carrier => f₀ (z.1, φ z.2)) (univ ×ˢ W) :=
    hf₀s.contMDiffOn.comp (contMDiffOn_fst.prodMk_space
      (hφs.comp contMDiffOn_snd fun z hz => hz.2)) fun z hz => ⟨mem_univ _, hz.2.2⟩
  refine ⟨W, hWU, hWo, ⟨mem_extChartAt_source y₀, Metric.mem_ball_self hr⟩, ?_,
    fun z => f₀ (z.1, φ z.2), hfs, fun v => hf₀0 v, fun v => ⟨?_, ?_⟩⟩
  · have hsub : B ⊆ φ.target := fun z hz => (hball hz).1
    have hWeq : W = φ.symm '' B := by
      rw [φ.symm_image_eq_source_inter_preimage hsub]
    rw [hWeq]
    exact (convex_ball c r).isPreconnected.image _
      ((continuousOn_extChartAt_symm y₀).mono hsub)
  · exact hfs.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun y hy => ⟨mem_univ _, hy⟩
  · intro y hy w
    have hφd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ y :=
      (hφs.contMDiffAt (hWo.mem_nhds hy)).mdifferentiableAt (by simp)
    have e1 := mfderiv_comp_apply_of_eq (g := fun u => f₀ (v, u)) (f := φ) y
      (hprim v _ hy.2).differentiableAt.mdifferentiableAt hφd rfl w
    rw [mfderiv_eq_fderiv, (hprim v _ hy.2).fderiv] at e1
    have e2 := mfderiv_comp_apply_of_eq (g := fun u => T (v, u)) (f := φ) y
      (hTv v _ hy.2) hφd rfl w
    have e3 : ((fun u => T (v, u)) ∘ φ) =ᶠ[𝓝 y] fun y' => s (v, y') := by
      filter_upwards [hWo.mem_nhds hy] with y' hy'
      show s (v, φ.symm (φ y')) = s (v, y')
      rw [φ.left_inv hy'.1]
    rw [e3.mfderiv_eq] at e2
    have e4 : T (v, φ y) = s (v, y) := by
      show s (v, φ.symm (φ y)) = s (v, y)
      rw [φ.left_inv hy.1]
    exact e1.trans ((congrArg (fun p : P.EQ => ((a v).1 (T (v, φ y)) p : E)) e2.symm).trans
      (LieGroup.form_apply_foot_congr (I := I) (a v).1 e4 _))

omit [IsTopologicalGroup G] in
/-- A variation closed at `A` has near every point a primitive along a horizontal section. -/
theorem exists_isPrimitiveAlong {a : P.Variation}
    (ha : a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1)
    (hs : P.IsHorizontalSection A U s) {y₀ : P.surface.carrier} (hy₀ : y₀ ∈ U) :
    ∃ W f, W ⊆ U ∧ IsOpen W ∧ y₀ ∈ W ∧ IsPreconnected W ∧ P.IsPrimitiveAlong a W s f ∧
      f y₀ = 0 := by
  obtain ⟨W, hWU, hWo, hyW, hWc, f, -, hf0, hf⟩ := exists_primitiveFamily (V := ℝ)
    (γ := fun _ => A) (s := fun z => s z.2) (a := fun _ => a)
    (hs.2.1.comp contMDiffOn_snd fun z hz => hz.2) (fun _ => hs)
    ((variation_contMDiff a).comp contMDiff_snd) (fun _ => ha) hy₀
  exact ⟨W, fun y => f (0, y), hWU, hWo, hyW, hWc, hf 0, hf0 0⟩

end ChernSimons.SurfaceBundle
