/-
The boundary points with one vanishing coordinate are points of faces.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceLimit
import Canon.Lemmas.Jacobi.Invariance.KnotChart

/-!
# The walls of the compactified configurations

At a point of the compactified configurations with one vanishing coordinate some vertex is at
infinity, or exactly one set of vertices has run together and the point is a point of the faces of
this set.

## Main results

* `Jacobi.Invariance.exists_wall_cluster`
* `Jacobi.Invariance.exists_face_point`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)
open Compactification (Ambient BlowupSpace LocalCoord Clusters bigSet clusterSet mem_clusterSet
  direction axes Allowed pole contDiff_stereoInv)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- Increments in coordinates about a point of space are increments in space, along the curve for
a leg. -/
theorem exists_screen_vector {B : Finset (Option (Fin t ⊕ Fin s))} {p : Space}
    (L : LocalCoord (Γ.curve u₀) B (Knot.stereoInv p : Ambient)) {v : Fin t ⊕ Fin s}
    (hv : some v ∈ B) {x : Space} (hx : ∀ k, k ∉ axes (some v) → x k = 0) :
    ∃ w : Space, Face.sphereIncr (p, p) w = L.dφ (0, 0) x ∧
      ∀ l θ, v = Sum.inr l → Γ.curve u₀ θ = p → ∃ τ : ℝ, w = τ • deriv (Γ.curve u₀) θ := by
  have hline : HasDerivAt (fun τ : ℝ => L.φ (τ • x)) (L.dφ (0, 0) x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : Continuous fun τ : ℝ => L.dφ (τ • x, 0) x :=
      (L.contDiff_dφ.continuous.comp
        ((continuous_id.smul continuous_const).prodMk continuous_const)).clm_apply continuous_const
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    rw [zero_smul] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
    have h := L.dφ_sub (τ • x) 0
    rw [sub_zero, map_smul] at h
    rw [slope_def_module, zero_smul, sub_zero, ← h, inv_smul_smul₀ hτ]
  set g : ℝ → Space := fun τ => Knot.stereoProj (L.φ (τ • x)) with hg
  have hg0 : g 0 = p := by simp [g, L.φ_center, Knot.stereoProj_stereoInv]
  have hφ0 : L.φ ((0 : ℝ) • x) = (Knot.stereoInv p : Ambient) := by rw [zero_smul, L.φ_center]
  have hopen : IsOpen {q : Ambient | q 3 ≠ 1} :=
    isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const
  have hmem : L.φ ((0 : ℝ) • x) ∈ {q : Ambient | q 3 ≠ 1} := by
    rw [hφ0]
    exact Knot.stereoInv_apply_three_ne_one p
  have hgd : HasDerivAt g (deriv g 0) 0 := by
    refine DifferentiableAt.hasDerivAt
      (DifferentiableAt.comp (g := Knot.stereoProj) (0 : ℝ) ?_ hline.differentiableAt)
    exact (Compactification.contDiffOn_stereoProj.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by simp)
  have hall : ∀ᶠ τ in 𝓝 (0 : ℝ),
      Allowed (Γ.curve u₀) (some v) (L.φ (τ • x)) ∧ L.φ (τ • x) 3 ≠ 1 := by
    have hX : ∀ᶠ τ in 𝓝 (0 : ℝ), τ • x ∈ L.X :=
      ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (L.isOpen_X.mem_nhds (by simpa using L.zero_mem))
    filter_upwards [hX, hline.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with τ h1 h2
    exact ⟨(L.φ_mem _ h1).2.2 _ hv fun k hk => by simp [hx k hk], h2⟩
  refine ⟨deriv g 0, ?_, ?_⟩
  · have he : (fun τ => L.φ (τ • x)) =ᶠ[𝓝 0] fun τ => (Knot.stereoInv (g τ) : Ambient) := by
      filter_upwards [hall] with τ hτ
      exact (Knot.stereoInv_stereoProj (Compactification.norm_eq_one_of_allowed hτ.1) hτ.2).symm
    have hS : HasFDerivAt (fun y : Space => (Knot.stereoInv y : Ambient))
        (Face.sphereIncr (p, p)) (g 0) := by
      rw [hg0, Face.sphereIncr_self]
      exact (contDiff_stereoInv.differentiable (by simp) p).hasFDerivAt
    exact (hS.comp_hasDerivAt (0 : ℝ) hgd).unique (hline.congr_of_eventuallyEq he.symm)
  · rintro l θ rfl hθ
    obtain ⟨ψ, W, hW, hpW, -, hψ, hψe⟩ := Γ.exists_leftInverse u₀ θ
    rw [hθ] at hpW
    have he : g =ᶠ[𝓝 0] Γ.curve u₀ ∘ (ψ ∘ g) := by
      filter_upwards [hall, hgd.continuousAt.preimage_mem_nhds
        (hW.mem_nhds (show g 0 ∈ W by rwa [hg0]))] with τ hτ hτW
      obtain ⟨u, hu⟩ := hτ.1
      have hu' : g τ = Γ.curve u₀ u := by simp only [g, hu, Knot.stereoProj_stereoInv]
      rw [mem_preimage, hu'] at hτW
      simp only [Function.comp_apply, hu']
      exact (hψe u hτW).symm
    have hψd : DifferentiableAt ℝ ψ (g 0) :=
      (hψ.contDiffAt (hW.mem_nhds (by rwa [hg0]))).differentiableAt (by simp)
    have hd : HasDerivAt g (fderiv ℝ ψ (g 0) (deriv g 0) • deriv (Γ.curve u₀) (ψ (g 0))) 0 :=
      ((((Γ.contDiff_curve u₀).differentiable (by simp) (ψ (g 0))).hasDerivAt).scomp (0 : ℝ)
        (hψd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hgd)).congr_of_eventuallyEq he
    have hψθ : Γ.curve u₀ (ψ (g 0)) = Γ.curve u₀ θ := by
      have h := hψe θ (show Γ.curve u₀ θ ∈ W by rwa [hθ])
      rwa [hθ, ← hg0] at h ⊢
    obtain ⟨k, hk⟩ := Γ.embedded u₀ _ _ hψθ
    refine ⟨fderiv ℝ ψ (g 0) (deriv g 0), ?_⟩
    conv_lhs => rw [hgd.unique hd]
    rw [show ψ (g 0) = θ + k * (2 * Real.pi) by linarith, deriv_curve_add_periods]

/-- The cluster of a point with one vanishing coordinate, all of whose vertices stay at one place
along the wall. -/
theorem exists_wall_cluster (K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s))
    {x : HalfEdge (Fin t) (Fin s) → ℝ} (hx : x ∈ K.U)
    (hxp : x ∈ orthant (HalfEdge (Fin t) (Fin s)))
    (h1 : (Finset.univ.filter fun h => x h = 0).card = 1) :
    ∃ (C₀ : Clusters (Γ.curve u₀) (K.e x)) (r : {r // r ∈ bigSet C₀.anc}),
      (∀ r', r' = r) ∧ (∀ j ∈ (C₀.cone r).boundary, 0 < C₀.restrict r C₀.center j) ∧
      (∀ i j, i ≠ j → (K.e x).1 i = (K.e x).1 j → i ∈ clusterSet C₀.anc r.1) ∧
      ∀ᶠ y in 𝓝 x, y ∈ orthant (HalfEdge (Fin t) (Fin s)) → (∃ h, y h = 0) →
        ∀ i ∈ clusterSet C₀.anc r.1, ∀ j ∈ clusterSet C₀.anc r.1,
          (K.e y).1 i = (K.e y).1 j := by
  have hC := (K.e_mem x hx hxp).1.1
  have hninj : ¬Function.Injective (K.e x).1 := fun h => by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < _ by rw [h1]; exact one_pos)
    exact ((chart_interior_iff K hx hxp).2 h i).ne' (Finset.mem_filter.1 hi).2
  set z := K.e x with hz
  have hγ := Γ.contDiff_curve u₀
  have hper := Γ.periodic u₀
  obtain ⟨C₀⟩ := Compactification.nonempty_clusters hγ hper (Γ.immersion u₀) (Γ.embedded u₀) hC
  -- at most one scale vanishes
  obtain ⟨S, idx, hS, hSO, hSr⟩ := C₀.exists_slice hγ hper hC
  obtain ⟨L, hzL, hLO, hL⟩ := CornerChart.exists_chart hC S Diagram.halfEdgeIndex
  have hone : ∀ j ∈ C₀.boundary, ∀ j' ∈ C₀.boundary,
      C₀.center j = 0 → C₀.center j' = 0 → j = j' := by
    intro j hj j' hj' h h'
    have hcard := (K.card_zero_eq L hx hxp hzL).trans h1
    have hmem : ∀ i ∈ C₀.boundary, C₀.center i = 0 →
        Diagram.halfEdgeIndex.symm (idx i) ∈ Finset.univ.filter fun e => K.transition L x e = 0 :=
      fun i hi h0 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, CornerChart.transition, ← hz,
          hL, Equiv.apply_symm_apply, hS, if_pos hi, h0]
    exact idx.injective (Diagram.halfEdgeIndex.symm.injective
      (Finset.card_le_one.1 hcard.le _ (hmem j hj h) _ (hmem j' hj' h')))
  -- there is one cluster of several vertices
  obtain ⟨i₀, j₀, hij₀, hne₀⟩ : ∃ i j, z.1 i = z.1 j ∧ i ≠ j := by
    simpa [Function.Injective] using hninj
  set r : {r // r ∈ bigSet C₀.anc} := ⟨C₀.anc i₀, C₀.anc_mem_bigSet hne₀ (C₀.anc_congr _ _ hij₀)⟩
  have huniq : ∀ r' : {r // r ∈ bigSet C₀.anc}, r' = r := fun r' => by
    have := hone (Sum.inr ⟨r', none⟩) trivial (Sum.inr ⟨r, none⟩) trivial (C₀.center_scale r')
      (C₀.center_scale r)
    exact congrArg Sigma.fst (Sum.inr_injective this)
  have hfib : ∀ i j, i ≠ j → z.1 i = z.1 j → i ∈ clusterSet C₀.anc r.1 := fun i j hne h =>
    mem_clusterSet.2 (congrArg Subtype.val
      (huniq ⟨C₀.anc i, C₀.anc_mem_bigSet hne (C₀.anc_congr _ _ h)⟩))
  obtain ⟨-, hnn⟩ := C₀.param_read_of_closure hper hC
    ⟨C₀.mem_source hγ hper hC, C₀.center_mem_domain⟩
  refine ⟨C₀, r, huniq, fun j hj => lt_of_le_of_ne (hnn (Sum.inr ⟨r, some j⟩) hj) fun h => ?_,
    hfib, ?_⟩
  · have := hone (Sum.inr ⟨r, some j⟩) hj (Sum.inr ⟨r, none⟩) trivial h.symm (C₀.center_scale r)
    simp at this
  -- near the point the scale is the coordinate that vanishes
  set j₀ : C₀.Coord := Sum.inr ⟨r, none⟩
  set e₀ := Diagram.halfEdgeIndex.symm (idx j₀) with he₀
  have hzero : K.transition L x e₀ = 0 := by
    simp only [CornerChart.transition, ← hz, hL, he₀, Equiv.apply_symm_apply, hS,
      show j₀ ∈ C₀.boundary from trivial, if_true, j₀, C₀.center_scale]
  have hpos : ∀ e, e ≠ e₀ → 0 < K.transition L x e := fun e he =>
    ((K.transition_facts L hx hxp hzL).2.2.1 e).lt_of_ne fun h => he
      (Finset.card_le_one.1 ((K.card_zero_eq L hx hxp hzL).trans h1).le e
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩) e₀
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hzero⟩))
  have hopen : IsOpen (K.U ∩ K.e ⁻¹' L.O) :=
    K.contDiffOn_e.continuousOn.isOpen_inter_preimage K.isOpen_U L.isOpen_O
  have hcont : ContinuousAt (K.transition L) x :=
    (K.transition_facts L hx hxp hzL).1.continuousAt
  have hev : ∀ᶠ y in 𝓝 x, ∀ e, e ≠ e₀ → 0 < K.transition L y e :=
    eventually_all.2 fun e => eventually_imp_distrib_left.2 fun he =>
      ((continuous_apply e).continuousAt.comp hcont).eventually (isOpen_Ioi.mem_nhds (hpos e he))
  filter_upwards [hev, hopen.mem_nhds ⟨hx, hzL⟩] with y hy hyU hyp ⟨k, hk⟩ i hi i' hi'
  obtain ⟨e, he⟩ := Finset.card_pos.1
    (show 0 < (Finset.univ.filter fun e => K.transition L y e = 0).card by
      rw [K.card_zero_eq L hyU.1 hyp hyU.2]
      exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩)
  have hy₀ : C₀.read (K.e y) j₀ = 0 := by
    have he' : K.transition L y e = 0 := (Finset.mem_filter.1 he).2
    obtain rfl : e = e₀ := by_contra fun hne => (hy e hne).ne' he'
    rw [← hSr (K.e y) j₀ trivial]
    simpa [CornerChart.transition, hL, he₀] using he'
  obtain ⟨hback, -⟩ := C₀.param_read_of_closure hper (K.e_mem y hyU.1 hyp).1.1 (hSO (hLO hyU.2))
  have hplace : ∀ i ∈ clusterSet C₀.anc r.1,
      (K.e y).1 i = (C₀.coord r.1).φ (C₀.base (C₀.read (K.e y)) r.1) := fun i hi => by
    rw [← congrFun (congrArg Prod.fst hback) i]
    have hloc : C₀.local' (C₀.read (K.e y)) i = C₀.base (C₀.read (K.e y)) r.1 := by
      have hr : C₀.anc i ∈ bigSet C₀.anc := (mem_clusterSet.1 hi).symm ▸ r.2
      have hscale : ∀ r', C₀.read (K.e y) (Sum.inr ⟨r', none⟩) = 0 := fun r' => huniq r' ▸ hy₀
      simp only [Clusters.local', dif_pos hr, hscale, zero_smul, ite_self, add_zero]
      rw [mem_clusterSet.1 hi]
    simp only [Clusters.param, Clusters.place, hloc]
    exact congrArg (fun a => (C₀.coord a).φ _) (mem_clusterSet.1 hi)
  rw [hplace i hi, hplace i' hi']

/-- Along a wall the directions inside the cluster are those of distinct points. -/
theorem wall_directions {z : BlowupSpace t s} (hz : z ∈ compactified Γ u₀ t s)
    (C₀ : Clusters (Γ.curve u₀) z) (r : {r // r ∈ bigSet C₀.anc}) (huniq : ∀ r', r' = r)
    (hpos : ∀ j ∈ (C₀.cone r).boundary, 0 < C₀.restrict r C₀.center j) :
    ∃ y : Option (Fin t ⊕ Fin s) → Space,
      Compactification.Adapted axes (clusterSet C₀.anc r.1) r.1 y ∧
      ∀ C ⊆ clusterSet C₀.anc r.1, 2 ≤ C.card →
        z.2 C = direction C fun i => (C₀.coord r.1).dφ (0, 0) (y i) := by
  have hγ := Γ.contDiff_curve u₀
  have hper := Γ.periodic u₀
  have hcen := C₀.center_mem_domain
  obtain ⟨hparam, -⟩ := C₀.param_read_of_closure hper hz ⟨C₀.mem_source hγ hper hz, hcen⟩
  obtain ⟨hy, -, -, hey⟩ := (C₀.cone r).of_pos _
    (C₀.restrict_mem (C₀.domain_subDomain hcen) r) hpos
  refine ⟨_, hy, fun C hCA h2 => ?_⟩
  have hx' : ¬∃ i ∈ C, ∃ j ∈ C, C₀.anc i ≠ C₀.anc j := fun ⟨i, hi, j, hj, hne⟩ =>
    hne ((mem_clusterSet.1 (hCA hi)).trans (mem_clusterSet.1 (hCA hj)).symm)
  have h := congrFun (congrArg Prod.snd hparam) C
  simp only [Clusters.param, if_neg (by omega : ¬C.card ≤ 1), if_neg hx',
    dif_pos (C₀.exists_cluster h2 hx'), huniq (C₀.exists_cluster h2 hx').choose] at h
  rw [← h]
  refine Compactification.direction_eq_of_sub
    (inv_pos.2 (Compactification.spread_pos (hy.exists_ne hCA h2))) fun i hi j hj => ?_
  simp only [Clusters.pushed, LocalCoord.pushDiff, show C₀.local' (C₀.read z) =
    fun _ => (0 : Space) from funext C₀.local'_center]
  rw [← map_sub, sub_sub_sub_cancel_right,
    show C₀.restrict r (C₀.read z) = C₀.restrict r C₀.center from rfl, hey C hCA h2,
    Compactification.direction_sub hi hj, map_smul, map_sub]

/-- **The walls are faces.** -/
theorem exists_face_point (K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s))
    {x : HalfEdge (Fin t) (Fin s) → ℝ} (hx : x ∈ K.U)
    (hxp : x ∈ orthant (HalfEdge (Fin t) (Fin s)))
    (h1 : (Finset.univ.filter fun h => x h = 0).card = 1) :
    (∃ v, (K.e x).1 (some v) = pole) ∨
      ∃ A : Finset (Fin t ⊕ Fin s), 2 ≤ A.card ∧
        (∀ v w, (K.e x).1 (some v) = (K.e x).1 (some w) ↔ v = w ∨ (v ∈ A ∧ w ∈ A)) ∧
        ∀ F : Face t s, F.A = A →
          ∃ c ∈ F.domain (Γ.curve u₀), F.point Γ u₀ (0, c) = K.e x := by
  have hC := (K.e_mem x hx hxp).1.1
  set z := K.e x with hz
  have hγ := Γ.contDiff_curve u₀
  have hper := Γ.periodic u₀
  obtain ⟨hall, hsmall, -, hdir⟩ := Compactification.closure_facts hγ hper hC
  obtain ⟨C₀, r, huniq, hpos, hfib, -⟩ := exists_wall_cluster K hx hxp h1
  have hnone : z.1 none = pole := hall none
  by_cases hN : (none : Option (Fin t ⊕ Fin s)) ∈ clusterSet C₀.anc r.1
  · obtain ⟨i, hi, hine⟩ := Finset.exists_mem_ne (Finset.mem_filter.1 r.2).2 none
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hine
    exact Or.inl ⟨v, by rw [C₀.place_eq hi, ← C₀.place_eq hN, hnone]⟩
  right
  have hpole : ∀ v, z.1 (some v) ≠ pole := fun v h =>
    hN (hfib none (some v) (Option.some_ne_none v).symm (hnone.trans h.symm))
  have hS' : ∀ v, (Knot.stereoInv (Knot.stereoProj (z.1 (some v))) : Ambient) = z.1 (some v) :=
    fun v => Knot.stereoInv_stereoProj (Compactification.norm_eq_one_of_allowed (hall (some v)))
      fun h => hpole v
        ((Compactification.apply_three_eq_one_iff
          (Compactification.norm_eq_one_of_allowed (hall (some v)))).1 h)
  set A : Finset (Fin t ⊕ Fin s) := Finset.univ.filter fun v => some v ∈ clusterSet C₀.anc r.1
  have hA : ∀ v, v ∈ A ↔ some v ∈ clusterSet C₀.anc r.1 := fun v => by simp [A]
  have hA' : A.image some = clusterSet C₀.anc r.1 := Finset.ext fun i => by
    rcases i with _ | v
    · simpa using hN
    · simp [hA]
  have hA2 : 2 ≤ A.card := by
    have h := (Finset.mem_filter.1 r.2).2
    rwa [← hA', Finset.card_image_of_injective _ (Option.some_injective _)] at h
  have hfibre : ∀ v w, z.1 (some v) = z.1 (some w) ↔ v = w ∨ (v ∈ A ∧ w ∈ A) := by
    refine fun v w => ⟨fun h => or_iff_not_imp_left.2 fun hne => ?_, ?_⟩
    · exact ⟨(hA v).2 (hfib _ _ (by simpa using hne) h),
        (hA w).2 (hfib _ _ (by simpa [eq_comm] using hne) h.symm)⟩
    · rintro (rfl | ⟨hv, hw⟩)
      · rfl
      · rw [C₀.place_eq ((hA v).1 hv), C₀.place_eq ((hA w).1 hw)]
  refine ⟨A, hA2, hfibre, fun F hF => ?_⟩
  -- the directions inside the cluster
  obtain ⟨y, hy, hey⟩ := wall_directions hC C₀ r huniq hpos
  set Lz := (C₀.coord r.1).dφ (0, 0) with hLz
  have hz2 : ∀ C ⊆ A.image some, 2 ≤ C.card → z.2 C = direction C fun i => Lz (y i) :=
    fun C hC => hey C (hA' ▸ hC)
  -- the parameters and places
  have hleg : ∀ l, ∃ u, z.1 (some (Sum.inr l)) = (Knot.stereoInv (Γ.curve u₀ u) : Ambient) :=
    fun l => hall (some (Sum.inr l))
  choose u hu using hleg
  set c₀ : Config t s := (u, fun i => Knot.stereoProj (z.1 (some (Sum.inl i))))
  have hc₀ : ∀ v, Diagram.knotPosition (Γ.curve u₀) c₀ v = Knot.stereoProj (z.1 (some v)) := by
    rintro (i | l)
    · rfl
    · rw [hu, Knot.stereoProj_stereoInv]
      rfl
  have haA : F.a ∈ A := hF ▸ F.a_mem
  set p := F.basePoint (Γ.curve u₀) c₀ with hp
  have hq : z.1 r.1 = (Knot.stereoInv p : Ambient) := by
    rw [hp, Face.basePoint, hc₀, hS', C₀.place_eq ((hA _).1 haA)]
  obtain ⟨Lp, hLp⟩ : ∃ Lp : LocalCoord (Γ.curve u₀) (clusterSet C₀.anc r.1)
      (Knot.stereoInv p : Ambient), Lp.dφ = (C₀.coord r.1).dφ := by
    rw [← hq]
    exact ⟨_, rfl⟩
  have hvec : ∀ v ∈ A, ∃ w : Space,
      Face.sphereIncr (p, p) w = Lz (y (some v) - y (some F.a)) ∧
      ∀ l, v = Sum.inr l → ∃ τ : ℝ, w = τ • deriv (Γ.curve u₀) (F.baseParam c₀) := by
    intro v hv
    have hsup : ∀ k, k ∉ axes (some v) → (y (some v) - y (some F.a)) k = 0 := by
      intro k hk
      rw [PiLp.sub_apply, hy.support _ ((hA v).1 hv) k hk,
        hy.support _ ((hA _).1 haA) k (fun h => hk ?_), sub_zero]
      rcases v with i | l
      · simp [axes]
      · obtain ⟨l', hl'⟩ := F.anchor_leg l (hF ▸ hv)
        simpa [axes, hl'] using h
    obtain ⟨w, hw, hwl⟩ := exists_screen_vector Lp ((hA v).1 hv) hsup
    refine ⟨w, hw.trans (by rw [hLp]), fun l hl => hwl l _ hl ?_⟩
    obtain ⟨l', hl'⟩ := F.anchor_leg l (hF ▸ hl ▸ hv)
    simp [hp, Face.basePoint, Face.baseParam, hl', Diagram.knotPosition]
  choose W hW hWl using hvec
  have hτ : ∀ l, ∃ τ : ℝ, ∀ hl : Sum.inr l ∈ A,
      W _ hl = τ • deriv (Γ.curve u₀) (F.baseParam c₀) := fun l => by
    by_cases hl : Sum.inr l ∈ A
    · obtain ⟨τ, h⟩ := hWl _ hl l rfl
      exact ⟨τ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose τ hτ using hτ
  set c : Config t s := (fun l => if Sum.inr l ∈ F.moving then τ l else u l,
    fun i => if h : Sum.inl i ∈ F.moving then W _ (hF ▸ (F.mem_moving.1 h).1) else c₀.2 i) with hc
  have hc0 : F.scale 0 c = F.scale 0 c₀ :=
    Prod.ext (funext fun l => by by_cases h : Sum.inr l ∈ F.moving <;> simp [Face.scale, c, c₀, h])
      (funext fun i => by by_cases h : Sum.inl i ∈ F.moving <;> simp [Face.scale, c, c₀, h])
  have hbp : F.basePoint (Γ.curve u₀) c = p := by
    rw [hp, ← F.basePoint_scale (Γ.curve u₀) 0 c, hc0, F.basePoint_scale]
  have hθ : F.baseParam c = F.baseParam c₀ := by
    rw [← F.baseParam_scale 0 c, hc0, F.baseParam_scale]
  have hcol : ∀ v, (Knot.stereoInv (F.collapsed (Γ.curve u₀) c v) : Ambient) = z.1 (some v) := by
    intro v
    by_cases hv : v ∈ F.A
    · rw [Face.collapsed, if_pos hv, hbp, ← hq, C₀.place_eq ((hA v).1 (hF ▸ hv))]
    · rw [Face.collapsed, if_neg hv, ← F.position_scale (Γ.curve u₀) 0 c
        (fun h => hv (F.mem_moving.1 h).1), hc0,
        F.position_scale (Γ.curve u₀) 0 c₀ (fun h => hv (F.mem_moving.1 h).1), hc₀, hS']
  have hscr : ∀ v (hv : v ∈ A),
      Face.sphereIncr (p, p) (F.screen (Γ.curve u₀) c v) = Lz (y (some v)) - Lz (y (some F.a)) := by
    intro v hv
    rw [← map_sub, ← hW v hv]
    refine congrArg _ ?_
    by_cases hm : v ∈ F.moving
    · rcases v with i | l
      · simp [Face.screen, c, hm]
      · simp only [Face.screen, if_pos hm, Sum.elim_inr, hθ, hτ l hv, c]
    · obtain rfl : v = F.a := by_contra fun hne => hm (F.mem_moving.2 ⟨hF ▸ hv, hne⟩)
      refine (Face.injective_sphereIncr_self p ?_).symm
      rw [hW _ hv, sub_self, map_zero, Face.screen, if_neg hm, map_zero]
  refine ⟨c, ⟨fun v hv w hw h => ?_, fun v w h => ?_⟩, ?_⟩
  · have hv' : v ∈ A := hF ▸ hv
    have hw' : w ∈ A := hF ▸ hw
    have e := congrArg (Face.sphereIncr (p, p)) h
    rw [hscr v hv', hscr w hw', sub_left_inj] at e
    have e' := congrArg ((C₀.coord r.1).dψ (z.1 r.1, z.1 r.1)) e
    rw [hLz, (C₀.coord r.1).dψ_comp_dφ, (C₀.coord r.1).dψ_comp_dφ] at e'
    exact Option.some_injective _ (hy.injOn ((hA v).1 hv') ((hA w).1 hw') e')
  · rw [hF]
    refine (hfibre v w).1 ?_
    rw [← hcol, ← hcol, h]
  · have hfst : spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) 0 c) = z.1 := funext fun o => by
      rcases o with _ | v
      · exact hnone.symm
      · simp only [spherePosition, F.position_config_zero Γ u₀, hcol]
    refine Prod.ext hfst (funext fun C => ?_)
    simp only [Face.point, hfst, hF]
    rcases le_or_gt C.card 1 with hcard | hcard
    · simp [Compactification.direction_of_card_le_one hcard, hsmall C hcard]
    split_ifs with hCA
    · rw [hz2 C hCA hcard]
      refine Compactification.direction_eq_of_sub one_pos fun i hi j hj => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hCA hi)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hCA hj)
      rw [F.sphereQuotient_zero Γ u₀ c (hF ▸ hv), F.sphereQuotient_zero Γ u₀ c (hF ▸ hw), hbp,
        hscr v hv, hscr w hw, one_smul, sub_sub_sub_cancel_right]
    · refine (hdir C ?_).symm
      obtain ⟨i, hi, hiA⟩ := Finset.not_subset.1 hCA
      obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne hcard i
      exact ⟨i, hi, j, hj, fun h => hiA (by rw [hA']; exact hfib i j hne.symm h)⟩

end Jacobi.Invariance
