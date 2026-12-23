/-
The edges of the cut by a slab about a good surface reach the boundary.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.Crossing
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightPoint
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.ModelEnds

/-!
# The edges reach the boundary

On the side `-(σ c)` of a slab, for a sign `σ`, every interior point whose height has the sign
`σ` is joined by its trajectory to one point of level zero of that side, which depends
continuously on it.  So the side points over one edge component form an open and closed set
among those points.  If the closure of the component stayed off the boundary, its limit points
on the boundary of the surface would fill a whole component of that boundary with heights of
sign `σ`, while the component of a good surface also reaches the opposite end.

## Main results

* `FarFloer.Sutured.eventually_eq_levelPoint`: the point of level zero is continuous.
* `FarFloer.Sutured.closure_slabEdge_inter_boundary_nonempty`: every component reaches the
  boundary.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured Manifold

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}
  {D : BalancedDiagram γ} {α β : ℝ}

/-- A point is reached from one point of level zero at most. -/
theorem eq_levelPoint {q q' y : M} {t t' : ℝ} (hq : D.height q = 0) (hq' : D.height q' = 0)
    (hr : CurveReaches D.field q t y) (hr' : CurveReaches D.field q' t' y) : q = q' :=
  (BalancedDiagram.eq_of_reaches_level hq hq'
    (hr.trans D.isGradientLike.1 hr'.symm)).2

/-- A map that gives the point of level zero of every point that has one is continuous at such a
point of a height that is not extreme. -/
theorem eventually_eq_levelPoint {e : M → M}
    (he : ∀ {q : M} {t : ℝ} {y : M}, D.height q = 0 → CurveReaches D.field q t y → e y = q)
    {q y : M} {t : ℝ} (hy : |D.height y| < 1) (hq : D.height q = 0)
    (hr : CurveReaches D.field q t y) : ContinuousAt e y := by
  obtain ⟨k, τ, hk, -, hev⟩ := BalancedDiagram.eventually_reaches_level hy hq hr
  have heq : e =ᶠ[𝓝 y] k := hev.mono fun z hz => he hz.1 hz.2
  show Tendsto e (𝓝 y) (𝓝 (e y))
  rw [he hq hr]
  exact hk.congr' heq.symm

/-- An interior point of the side `-(σ c)` with a height of sign `σ` is reached from level
zero. -/
theorem exists_levelPoint_side (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : S.Surface} (hx : x ∈ (𝓡∂ 2).interior S.Surface)
    (h0 : 0 < σ * D.height (S.tube (x, -(σ * c)))) :
    ∃ q t, D.height q = 0 ∧ CurveReaches D.field q t (S.tube (x, -(σ * c))) := by
  have hgl := D.isGradientLike
  have hc := hs.pos
  have hfc := hgl.2.1.continuous
  set y := S.tube (x, -(σ * c))
  have hyi : y ∈ (𝓡∂ 3).interior M := DecomposingSurface.tube_mem_interior hx _
  have hmem : ∀ {d : ℝ}, (d = c ∨ d = -c) → ∀ {x' : S.Surface}, S.tube (x', d) ∈
      S.tube '' {p | p.2 ∈ Icc (-c) c} := fun {d} hd {x'} =>
    ⟨(x', d), by rcases hd with rfl | rfl <;> constructor <;> linarith, rfl⟩
  have hd : -(σ * c) = c ∨ -(σ * c) = -c := by rcases hσ with rfl | rfl <;> simp
  have hzero : ∀ x', D.field (S.tube (x', -(σ * c))) = 0 →
      σ * D.height (S.tube (x', -(σ * c))) < 0 := fun x' hz => by
    obtain ⟨z, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := zero_of_mem_slab hs heq hlev hα hβ (hmem hd) hz
    all_goals
      have h3 := congrArg Prod.snd (S.isDecomposingTube.2.1.injective h1)
      simp only at h3
      rw [h2]
      rcases hσ with rfl | rfl <;> nlinarith
  have hne : D.field y ≠ 0 := fun hz => absurd (hzero x hz) h0.le.not_gt
  rcases hσ with rfl | rfl
  · rcases hgl.exists_backward D.tori_eq_empty hyi hne with
      ⟨cu, p, hcu, hc0, hp, -, hlim⟩ | ⟨cu, T, hT, hcu, hc0, -, hfT⟩
    · obtain ⟨x', rfl⟩ := limit_mem_side hs heq isPreconnected_Iic self_mem_Iic hcu hd hc0
        (Iic_mem_atBot 0) hlim
      obtain ⟨T, hT, hfT⟩ := ((eventually_le_atBot (0 : ℝ)).and
        (((hfc.tendsto _).comp hlim).eventually_lt_const (by simpa using hzero x' hp))).exists
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT
        (hfc.comp_continuousOn (hcu.continuousOn.mono fun u hu => hu.2))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hfT.le, by simpa [hc0] using h0.le⟩)
      refine ⟨cu t, 0 - t, hft, ?_⟩
      rw [← hc0]
      exact CurveReaches.of_curve hcu ordConnected_Iic ht.2 self_mem_Iic
    · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT.le (hfc.comp_continuousOn hcu.continuousOn)
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by simp [hfT], by simpa [hc0] using h0.le⟩)
      refine ⟨cu t, 0 - t, hft, ?_⟩
      rw [← hc0]
      exact CurveReaches.of_curve hcu ordConnected_Icc ht (right_mem_Icc.2 hT.le)
  · rcases hgl.exists_forward D.tori_eq_empty hyi hne with
      ⟨cu, p, hcu, hc0, hp, -, hlim⟩ | ⟨cu, T, hT, hcu, hc0, -, hfT⟩
    · obtain ⟨x', rfl⟩ := limit_mem_side hs heq isPreconnected_Ici self_mem_Ici hcu hd hc0
        (Ici_mem_atTop 0) hlim
      obtain ⟨T, hT, hfT⟩ := ((eventually_ge_atTop (0 : ℝ)).and
        (((hfc.tendsto _).comp hlim).eventually_const_lt (by simpa using hzero x' hp))).exists
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT
        (hfc.comp_continuousOn (hcu.continuousOn.mono fun u hu => hu.1))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_lt (by simpa [hc0] using h0), hfT.le⟩)
      refine ⟨cu t, 0 - t, hft, ?_⟩
      rw [← hc0]
      exact CurveReaches.of_curve hcu ordConnected_Ici ht.1 self_mem_Ici
    · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT.le (hfc.comp_continuousOn hcu.continuousOn)
        (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_lt (by simpa [hc0] using h0), by simp [hfT]⟩)
      refine ⟨cu t, 0 - t, hft, ?_⟩
      rw [← hc0]
      exact CurveReaches.of_curve hcu ordConnected_Icc ht (left_mem_Icc.2 hT.le)

/-- **The edges reach the boundary.**  For a good surface the closure of every component of an
edge of the cut by a slab meets the boundary. -/
theorem closure_slabEdge_inter_boundary_nonempty (hs : S.IsSlab c g w V a h X U Z)
    (hS : S.IsGood) (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {E : Set D.Surface}
    (hE : ∀ p, p ∈ E ↔ ∃ x, S.tube (x, -(σ * c)) = D.inclusion p) {p : D.Surface} (hp : p ∈ E) :
    (closure (D.inclusion '' connectedComponentIn E p) ∩ (𝓡∂ 3).boundary M).Nonempty := by
  classical
  have hgl := D.isGradientLike
  obtain ⟨-, hrm, hrp, -⟩ := hgl.2.2.2.2.2.2.1
  have hc := hs.pos
  have hfc := hgl.2.1.continuous
  set d := -(σ * c) with hddef
  have hdc : d = c ∨ d = -c := by rcases hσ with rfl | rfl <;> simp [hddef]
  set E₀ := D.inclusion '' connectedComponentIn E p
  let ψ : S.Surface → M := fun x => S.tube (x, d)
  have hψc : Continuous ψ := S.isDecomposingTube.1.continuous.comp (Continuous.prodMk_left d)
  have hψi : Topology.IsInducing ψ :=
    S.isDecomposingTube.2.1.isInducing.comp (isEmbedding_prodMkLeft d).isInducing
  have hψint : ∀ x, ψ x ∈ (𝓡∂ 3).interior M ↔ x ∈ (𝓡∂ 2).interior S.Surface := fun x => by
    rw [← ModelWithCorners.compl_boundary, ← ModelWithCorners.compl_boundary, mem_compl_iff,
      mem_compl_iff, S.isDecomposingTube.2.2.2.1]
  have hside : ∀ {q y : M} {t : ℝ}, CurveReaches D.field q t y → (∃ x, ψ x = q) → ∃ x, ψ x = y :=
    fun {q y t} hr ⟨x, hx⟩ => by
      obtain ⟨cu, hcu, rfl, rfl⟩ := hr
      have hP : ({d} : Set ℝ) = Icc (-c) c ∨ ({d} : Set ℝ) = {c} ∨ ({d} : Set ℝ) = {-c} ∨
          ({d} : Set ℝ) = Ioo (-c) c :=
        hdc.elim (fun e => Or.inr (Or.inl (e ▸ rfl))) fun e => Or.inr (Or.inr (Or.inl (e ▸ rfl)))
      obtain ⟨r, hr, hrt⟩ := mem_slab_of_curve hs heq (Set.ordConnected_uIcc).isPreconnected hcu
        left_mem_uIcc hP ⟨(x, d), rfl, hx⟩ right_mem_uIcc
      exact ⟨r.1, (congrArg S.tube (show (r.1, d) = r from
        Prod.ext rfl (mem_singleton_iff.1 hr).symm)).trans hrt⟩
  let e : M → M := fun y =>
    if hy : ∃ q, D.height q = 0 ∧ ∃ t, CurveReaches D.field q t y then hy.choose else y
  have he : ∀ {q : M} {t : ℝ} {y : M}, D.height q = 0 → CurveReaches D.field q t y → e y = q := by
    intro q t y hq hr
    have hy : ∃ q, D.height q = 0 ∧ ∃ t, CurveReaches D.field q t y := ⟨q, hq, t, hr⟩
    simp only [e, dif_pos hy]
    obtain ⟨h1, t', h2⟩ := hy.choose_spec
    exact eq_levelPoint h1 hq h2 hr
  have habs : ∀ {y : M}, y ∈ (𝓡∂ 3).interior M → |D.height y| < 1 :=
    hgl.abs_lt_one_of_interior (fun _ => hgl.abs_lt_one_of_zero)
  set O : Set S.Surface := {x | x ∈ (𝓡∂ 2).interior S.Surface ∧ 0 < σ * D.height (ψ x)}
  have hO : ∀ x ∈ O, ∃ p', D.inclusion p' = e (ψ x) ∧ p' ∈ E ∧ ContinuousAt e (ψ x) := by
    intro x hx
    obtain ⟨q, t, hq, hr⟩ := exists_levelPoint_side hs heq hlev hα hβ hσ hx.1 hx.2
    obtain ⟨x', hx'⟩ := hside hr.symm ⟨x, rfl⟩
    have hxi := (hψint x).2 hx.1
    have hqi : q ∈ (𝓡∂ 3).interior M :=
      (BalancedDiagram.mem_interior_iff_of_reaches hr (by simp [hq]) (habs hxi)).2 hxi
    obtain ⟨p', rfl⟩ := D.range_inclusion.superset ⟨hqi, hq⟩
    exact ⟨p', (he hq hr).symm, (hE p').2 ⟨x', hx'⟩,
      eventually_eq_levelPoint he (habs hxi) hq hr⟩
  set W : Set S.Surface := {x | x ∈ O ∧ e (ψ x) ∈ E₀}
  have hloc : ∀ {B : Set S.Surface}, IsPreconnected B → B ⊆ O → (B ∩ W).Nonempty → B ⊆ W := by
    intro B hB hBO ⟨x₁, hx₁B, hx₁W⟩
    set P := D.inclusion ⁻¹' ((fun x => e (ψ x)) '' B)
    have hP : D.inclusion '' P = (fun x => e (ψ x)) '' B := image_preimage_eq_of_subset (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p', hp', -⟩ := hO x (hBO hx)
      exact ⟨p', hp'⟩)
    have hPc : IsPreconnected P := by
      rw [← D.isEmbedding.isInducing.isPreconnected_image, hP]
      refine hB.image _ fun x hx => ?_
      obtain ⟨-, -, -, hcx⟩ := hO x (hBO hx)
      exact (hcx.comp hψc.continuousAt).continuousWithinAt
    have hPE : P ⊆ E := by
      rintro p' ⟨x, hx, hxp⟩
      obtain ⟨p'', h1, h2, -⟩ := hO x (hBO hx)
      rwa [← D.isEmbedding.injective (h1.trans hxp)]
    obtain ⟨p₁, hp₁, hp₁e⟩ := hx₁W.2
    have hsub : P ⊆ connectedComponentIn E p := by
      rw [connectedComponentIn_eq hp₁]
      exact hPc.subset_connectedComponentIn ⟨x₁, hx₁B, hp₁e.symm⟩ hPE
    intro x hx
    refine ⟨hBO hx, image_mono hsub ?_⟩
    rw [hP]
    exact ⟨x, hx, rfl⟩
  by_contra hcon
  set A : Set S.Surface := (𝓡∂ 2).boundary S.Surface ∩ closure W
  have hApos : ∀ x ∈ A, 0 < σ * D.height (ψ x) := by
    intro x ⟨hxb, hxW⟩
    have hge : 0 ≤ σ * D.height (ψ x) :=
      closure_minimal (fun x' hx' => (hx'.1.2.le : 0 ≤ σ * D.height (ψ x')))
        (isClosed_le continuous_const (continuous_const.mul (hfc.comp hψc))) hxW
    refine hge.lt_of_ne fun hz => hcon ?_
    have h0 : D.height (ψ x) = 0 :=
      (mul_eq_zero.1 hz.symm).resolve_left (by rcases hσ with rfl | rfl <;> norm_num)
    have hb : ψ x ∈ (𝓡∂ 3).boundary M := (S.isDecomposingTube.2.2.2.1 (x, d)).2 hxb
    obtain ⟨q, t, hq, hr⟩ := BalancedDiagram.exists_reaches_level_of_boundary D hb (by simp [h0])
    have hqx : q = ψ x := (BalancedDiagram.eq_of_reaches_level hq h0 hr).2
    refine ⟨ψ x, ?_, hb⟩
    have h1 := ContinuousWithinAt.mem_closure_image (f := fun x' => e (ψ x')) (s := W) (x := x)
      ((ContinuousAt.comp (g := e) (eventually_eq_levelPoint he (by simp [h0]) hq hr)
        hψc.continuousAt).continuousWithinAt) hxW
    rw [he hq hr, hqx] at h1
    exact closure_mono (image_subset_iff.2 fun x' hx' => hx'.2) h1
  have hAopen : ∀ x ∈ A, ∃ B, IsOpen B ∧ x ∈ B ∧ B ∩ (𝓡∂ 2).boundary S.Surface ⊆ A := by
    intro x hx
    obtain ⟨B, hBo, hxB, hBsub, hBc⟩ :=
      Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) x
        ((continuous_const.mul (hfc.comp hψc)).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (hApos x hx)))
    refine ⟨B, hBo, hxB, fun z hz => ⟨hz.2, ?_⟩⟩
    obtain ⟨x₁, hx₁B, hx₁W⟩ := mem_closure_iff.1 hx.2 B hBo hxB
    have hsub : B ∩ (𝓡∂ 2).interior S.Surface ⊆ W :=
      hloc hBc (fun x' hx' => ⟨hx'.2, hBsub hx'.1⟩) ⟨x₁, ⟨hx₁B, hx₁W.1.1⟩, hx₁W⟩
    have : IsManifold (𝓡∂ 2) 1 S.Surface := IsManifold.of_le (n := ∞) (by simp)
    exact closure_mono hsub (((𝓡∂ 2).dense_interior).open_subset_closure_inter hBo hz.1)
  -- the trajectory of the edge point leads to a point of the set
  obtain ⟨x, hxA⟩ : A.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (hE p).1 hp
    obtain ⟨⟨T, y⟩, hr, hT, hyb, hfy⟩ : ∃ b ∈ D.trajectory p, 0 < σ * b.1 ∧
        b.2 ∈ (𝓡∂ 3).boundary M ∧ σ * D.height b.2 = 1 := by
      rcases hσ with rfl | rfl
      · obtain ⟨b, hb, hb0, -, hbR⟩ := exists_end_edgeA hs heq hlev hα hβ
          (x := x₀) (by simpa [hddef] using hx₀)
        exact ⟨b, hb, by simpa using hb0, γ.boundary_eq.ge (Or.inl (Or.inl (Or.inl hbR))), by simp [hrp _ hbR]⟩
      · obtain ⟨b, hb, hb0, -, hbR⟩ := exists_begin_edgeB hs heq hlev hα hβ
          (x := x₀) (by simpa [hddef] using hx₀)
        exact ⟨b, hb, by simpa using hb0, γ.boundary_eq.ge (Or.inl (Or.inl (Or.inr hbR))), by simp [hrm _ hbR]⟩
    obtain ⟨hpi, hp0⟩ := D.inclusion_mem_level p
    have hne := BalancedDiagram.field_ne_zero_of_height_eq_zero hp0
    obtain ⟨cu, hcu, hc0, hcT⟩ := hr
    change IsMIntegralCurveOn cu D.field (uIcc 0 T) at hcu
    change cu T = y at hcT
    obtain ⟨xT, hxT⟩ := hside ⟨cu, hcu, hc0, hcT⟩ ⟨x₀, hx₀⟩
    refine ⟨xT, (S.isDecomposingTube.2.2.2.1 (xT, d)).1 (show ψ xT ∈ (𝓡∂ 3).boundary M from hxT.symm ▸ hyb), ?_⟩
    rw [hψi.closure_eq_preimage_closure_image, mem_preimage, hxT, ← hcT]
    have hseg : ∀ r ∈ Ioo (0 : ℝ) 1, cu (r * T) ∈ ψ '' W := by
      intro r hr
      have hT' : T ≠ 0 := fun h => by simp [h] at hT
      have hm : r * T ∈ uIcc 0 T := by
        rcases lt_or_gt_of_ne hT' with h | h
        · rw [uIcc_of_ge h.le]; constructor <;> nlinarith [hr.1, hr.2]
        · rw [uIcc_of_le h.le]; constructor <;> nlinarith [hr.1, hr.2]
      have hr₁ : CurveReaches D.field (D.inclusion p) (r * T) (cu (r * T)) :=
        ⟨cu, hcu.mono (uIcc_subset_uIcc_left hm), hc0, rfl⟩
      have hr₂ : CurveReaches D.field (D.inclusion p) T y := ⟨cu, hcu, hc0, hcT⟩
      have hr₀ : CurveReaches D.field (D.inclusion p) 0 (D.inclusion p) :=
        ⟨cu, hcu.mono (by simp), hc0, hc0⟩
      have hlt : 0 < σ * D.height (cu (r * T)) ∧ σ * D.height (cu (r * T)) < 1 := by
        rcases hσ with rfl | rfl
        · have h1 := BalancedDiagram.height_lt_of_reaches_of_lt hne
            (show 0 < r * T by nlinarith [hr.1]) hr₀ hr₁
          have h2 := BalancedDiagram.height_lt_of_reaches_of_lt hne
            (show r * T < T by nlinarith [hr.2]) hr₁ hr₂
          constructor <;> linarith
        · have h1 := BalancedDiagram.height_lt_of_reaches_of_lt hne
            (show r * T < 0 by nlinarith [hr.1]) hr₁ hr₀
          have h2 := BalancedDiagram.height_lt_of_reaches_of_lt hne
            (show T < r * T by nlinarith [hr.2]) hr₂ hr₁
          constructor <;> linarith
      have hint : cu (r * T) ∈ (𝓡∂ 3).interior M :=
        (BalancedDiagram.mem_interior_iff_of_reaches hr₁ (by simp [hp0]) (by
          rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith)).1 hpi
      obtain ⟨xr, hxr⟩ := hside hr₁ ⟨x₀, hx₀⟩
      refine ⟨xr, ⟨⟨(hψint xr).1 (hxr ▸ hint), hxr ▸ hlt.1⟩, ?_⟩, hxr⟩
      rw [hxr, he hp0 hr₁]
      exact ⟨p, mem_connectedComponentIn hp, rfl⟩
    have hk : ContinuousWithinAt (fun r : ℝ => cu (r * T)) (Ioo 0 1) 1 :=
      ContinuousWithinAt.comp (g := cu) (t := uIcc 0 T)
        (by simpa using hcu.continuousOn T right_mem_uIcc)
        (continuous_id.mul continuous_const).continuousWithinAt fun r hr => by
          rcases le_total 0 T with h | h
          · rw [uIcc_of_le h]; constructor <;> nlinarith [hr.1, hr.2]
          · rw [uIcc_of_ge h]; constructor <;> nlinarith [hr.1, hr.2]
    have h1 := hk.mem_closure_image (s := Ioo (0 : ℝ) 1)
      (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
    rw [one_mul] at h1
    exact closure_mono (by rintro _ ⟨r, hr, rfl⟩; exact hseg r hr) h1
  -- the component of the boundary of the surface
  choose B hBo hxB hBA using hAopen
  have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S.Surface) x ⊆ A := by
    intro z hz
    by_contra hzA
    have hz' : z ∉ closure W := fun h' => hzA ⟨connectedComponentIn_subset _ _ hz, h'⟩
    obtain ⟨u, hu, huB, huW⟩ := isPreconnected_connectedComponentIn
      (⋃ (x' : S.Surface) (hx' : x' ∈ A), B x' hx') (closure W)ᶜ
      (isOpen_iUnion fun x' => isOpen_iUnion fun hx' => hBo x' hx')
      isClosed_closure.isOpen_compl
      (fun u hu => (em (u ∈ closure W)).imp (fun h' => mem_iUnion₂.2
        ⟨u, ⟨connectedComponentIn_subset _ _ hu, h'⟩,
          hxB u ⟨connectedComponentIn_subset _ _ hu, h'⟩⟩) id)
      ⟨x, mem_connectedComponentIn hxA.1, mem_iUnion₂.2 ⟨x, hxA, hxB x hxA⟩⟩ ⟨z, hz, hz'⟩
    obtain ⟨x', hx', hux'⟩ := mem_iUnion₂.1 huB
    exact huW (hBA x' hx' ⟨hux', connectedComponentIn_subset _ _ hu⟩).2
  have hd1 : d ∈ Icc (-1 : ℝ) 1 := by
    have := hs.lt_half
    rcases hdc with h | h <;> rw [h] <;> constructor <;> linarith
  rcases hσ with rfl | rfl
  · obtain ⟨y, hy, hyR⟩ := hS.meets_rMinus x hxA.1
    have hyR' : ψ y ∈ γ.rMinus := ((S.isDecomposingTube.2.2.2.2.2.1 y
      (connectedComponentIn_subset _ _ hy) d hd1).2.1).2 hyR
    have := hApos y (hcomp hy)
    rw [hrm _ hyR'] at this
    linarith
  · obtain ⟨y, hy, hyR⟩ := hS.meets_rPlus x hxA.1
    have hyR' : ψ y ∈ γ.rPlus := ((S.isDecomposingTube.2.2.2.2.2.1 y
      (connectedComponentIn_subset _ _ hy) d hd1).1).2 hyR
    have := hApos y (hcomp hy)
    rw [hrp _ hyR'] at this
    linarith

end FarFloer.Sutured
