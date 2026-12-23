/-
Classes of paths on a surface assembled from pieces in coordinate discs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Paths assembled from small pieces

A property of paths between the points of a dense set that is kept by homotopies and by
composition and holds for paths in small sets holds for all of them.  On a surface this moves a
path off a finite set and makes its range nowhere dense.

## Main results

* `FloerTheory.AbsoluteGrading.forall_path_of_cover`: the induction.
* `FloerTheory.AbsoluteGrading.homotopic_of_forall_mem_disc`: paths in one coordinate disc.
* `FloerTheory.AbsoluteGrading.exists_homotopic_avoiding`: paths moved off finite sets.
* `FloerTheory.AbsoluteGrading.exists_homotopic_thin`: paths with nowhere dense range.
-/

open Set Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace FloerTheory.AbsoluteGrading

section General

variable {X : Type*} [TopologicalSpace X]

/-- The range of a composition stays in a set that holds both ranges. -/
theorem range_trans_subset {a b c : X} {γ : Path a b} {γ' : Path b c} {N : Set X}
    (h : range γ ⊆ N) (h' : range γ' ⊆ N) : range (γ.trans γ') ⊆ N := by
  rw [Path.trans_range]
  exact union_subset h h'

/-- **Induction along paths.**  A property of paths with both ends in a dense set that is kept by
homotopies and compositions, and holds for the paths in a neighbourhood of each point, holds for
every path. -/
theorem forall_path_of_cover [LocallyPathConnectedSpace X] {V : Set X} (hV : Dense V)
    (P : ∀ ⦃a b : X⦄, Path a b → Prop)
    (hhom : ∀ ⦃a b : X⦄ (γ γ' : Path a b), γ.Homotopic γ' → P γ → P γ')
    (htrans : ∀ ⦃a b c : X⦄ (γ : Path a b) (γ' : Path b c), a ∈ V → b ∈ V → c ∈ V → P γ → P γ' →
      P (γ.trans γ'))
    (hcov : ∀ q : X, ∃ N : Set X, IsOpen N ∧ q ∈ N ∧
      ∀ ⦃a b : X⦄ (γ : Path a b), range γ ⊆ N → a ∈ V → b ∈ V → P γ)
    {a b : X} (γ : Path a b) (ha : a ∈ V) (hb : b ∈ V) : P γ := by
  choose N hNo hqN hN using hcov
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun q : X => γ ⁻¹' N q) (fun q => (hNo q).preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨γ s, hqN _⟩
  choose q hq using htc
  let G : ∀ k, Path a (γ (t k)) := fun k =>
    (γ.subpath (t 0) (t k)).cast (by rw [ht0]; simp) rfl
  -- every initial piece, continued by a short path to a point of `V`
  have key : ∀ (k : ℕ) (W : Set X), IsOpen W → γ (t k) ∈ W →
      ∃ v, v ∈ V ∧ ∃ μ : Path (γ (t k)) v, range μ ⊆ W ∧ P ((G k).trans μ) := by
    intro k
    induction k with
    | zero =>
      intro W hW hmem
      have h0 : γ (t 0) = a := by rw [ht0]; simp
      refine ⟨a, ha, (Path.refl a).cast h0 rfl, ?_, ?_⟩
      · rintro _ ⟨s, rfl⟩
        exact (show a ∈ W from h0 ▸ hmem)
      · refine hN a _ ?_ ha ha
        refine range_trans_subset ?_ ?_
        · rintro _ ⟨s, rfl⟩
          simpa [G, h0] using hqN a
        · rintro _ ⟨s, rfl⟩
          exact hqN a
    | succ k ih =>
      intro W hW hmem
      have hI : ∀ s ∈ Icc (t k) (t (k + 1)), γ s ∈ N (q k) := fun s hs => hq k hs
      obtain ⟨v, hv, μ, hμW, hP⟩ := ih (N (q k)) (hNo _)
        (hI _ ⟨le_rfl, htm k.le_succ⟩)
      -- a short path from the next point to a point of `V`
      have hWo : IsOpen (W ∩ N (q k)) := hW.inter (hNo _)
      have hmem' : γ (t (k + 1)) ∈ W ∩ N (q k) := ⟨hmem, hI _ ⟨htm k.le_succ, le_rfl⟩⟩
      obtain ⟨U, ⟨hU, hUc⟩, hUW⟩ := (path_connected_basis _).mem_iff.1 (hWo.mem_nhds hmem')
      obtain ⟨w, hwU, hwV⟩ := hV.inter_nhds_nonempty hU
      obtain ⟨ν, hν⟩ := hUc.joinedIn _ (mem_of_mem_nhds hU) w hwV
      have hνW : range ν ⊆ W ∩ N (q k) := range_subset_iff.2 fun s => hUW (hν s)
      refine ⟨w, hwU, ν, fun x hx => (hνW hx).1, ?_⟩
      have hsub : range (γ.subpath (t k) (t (k + 1))) ⊆ N (q k) := by
        rw [Path.range_subpath_of_le _ _ _ (htm k.le_succ)]
        exact image_subset_iff.2 fun s hs => hI s hs
      refine hhom _ _ ?_ (htrans _ _ ha hv hwU hP
        (hN (q k) (μ.symm.trans ((γ.subpath (t k) (t (k + 1))).trans ν))
          (range_trans_subset (by rwa [Path.symm_range])
            (range_trans_subset hsub fun x hx => (hνW hx).2)) hv hwU))
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk μ),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc]
      congr 1
      rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
      exact ⟨(Path.Homotopy.subpathTransSubpath γ (t 0) (t k) (t (k + 1))).pathCast
        (by rw [ht0]; simp) rfl⟩
  obtain ⟨v, hv, μ, hμ, hP⟩ := key n (N b) (hNo b) (by rw [hn n le_rfl]; simpa using hqN b)
  have hb' : γ (t n) = b := by rw [hn n le_rfl]; simp
  refine hhom _ _ ?_ (htrans _ _ ha hv hb hP (hN b (μ.symm.cast rfl hb'.symm)
    (by simpa using hμ) hv hb))
  have aux : ∀ (x : X) (hx : x = b) (δ : Path a x) (μ : Path x v), δ = γ.cast rfl hx →
      ((δ.trans μ).trans (μ.symm.cast rfl hx.symm)).Homotopic γ := by
    rintro x rfl δ μ rfl
    rw [← Path.Homotopic.Quotient.eq]
    simp
  refine aux _ hb' _ μ ?_
  ext s
  simp [G, Path.subpath, ht0, hn n le_rfl]

end General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- An open disc of a chart whose closed disc lies in the chart. -/
structure Disc (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] where
  /-- The point whose chart it is. -/
  base : S
  /-- The centre. -/
  centre : ℂ
  /-- The radius. -/
  radius : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The closed disc lies in the chart. -/
  closedBall_subset : closedBall centre radius ⊆ (chartAt ℂ base).target

/-- The points of a disc. -/
def Disc.set (D : Disc S) : Set S := (chartAt ℂ D.base).symm '' ball D.centre D.radius

/-- The coordinate of a point of a disc is in the ball. -/
theorem Disc.mem_set_iff (D : Disc S) {p : S} :
    p ∈ D.set ↔ p ∈ (chartAt ℂ D.base).source ∧ chartAt ℂ D.base p ∈ ball D.centre D.radius := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have ht := D.closedBall_subset (ball_subset_closedBall hw)
    exact ⟨(chartAt ℂ D.base).map_target ht, by rwa [(chartAt ℂ D.base).right_inv ht]⟩
  · rintro ⟨hp, hw⟩
    exact ⟨_, hw, (chartAt ℂ D.base).left_inv hp⟩

/-- A disc is open. -/
theorem Disc.isOpen_set (D : Disc S) : IsOpen D.set :=
  (chartAt ℂ D.base).symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans D.closedBall_subset)

/-- Every point has arbitrarily small discs. -/
theorem exists_disc {q : S} {U : Set S} (hU : U ∈ 𝓝 q) : ∃ D : Disc S, q ∈ D.set ∧ D.set ⊆ U := by
  have hq := mem_chart_source ℂ q
  have h : (chartAt ℂ q).symm ⁻¹' U ∩ (chartAt ℂ q).target ∈ 𝓝 (chartAt ℂ q q) :=
    inter_mem (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds
      (by rwa [(chartAt ℂ q).left_inv hq])) ((chartAt ℂ q).open_target.mem_nhds
        (mem_chart_target ℂ q))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h
  refine ⟨⟨q, chartAt ℂ q q, r, hr, hsub.trans inter_subset_right⟩,
    ⟨_, mem_ball_self hr, (chartAt ℂ q).left_inv hq⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hsub (ball_subset_closedBall hw)).1

/-- Two paths in one disc with the same ends are homotopic in it. -/
theorem exists_homotopy_in_disc (D : Disc S) {a b : S} {γ γ' : Path a b} (h : range γ ⊆ D.set)
    (h' : range γ' ⊆ D.set) : ∃ H : Path.Homotopy γ γ', ∀ z, H z ∈ D.set := by
  set φ := chartAt ℂ D.base
  have hm : ∀ {δ : Path a b}, range δ ⊆ D.set → ∀ t,
      δ t ∈ φ.source ∧ φ (δ t) ∈ ball D.centre D.radius := fun hδ t =>
    D.mem_set_iff.1 (hδ (mem_range_self t))
  let L : I × I → ℂ := fun z => (1 - (z.1 : ℝ)) • φ (γ z.2) + (z.1 : ℝ) • φ (γ' z.2)
  have hL : ∀ z, L z ∈ ball D.centre D.radius := fun z =>
    convex_ball _ _ (hm h z.2).2 (hm h' z.2).2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _)
  have hc : ∀ {δ : Path a b}, range δ ⊆ D.set → Continuous fun t => φ (δ t) := fun hδ =>
    φ.continuousOn.comp_continuous (Path.continuous _) fun t => (hm hδ t).1
  have hLc : Continuous L :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((hc h).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul ((hc h').comp continuous_snd))
  refine ⟨⟨⟨⟨fun z => φ.symm (L z), φ.continuousOn_symm.comp_continuous hLc fun z =>
      D.closedBall_subset (ball_subset_closedBall (hL z))⟩, fun t => ?_, fun t => ?_⟩,
    fun r t ht => ?_⟩, fun z => ⟨_, hL z, rfl⟩⟩
  · simp [L, φ.left_inv (hm h t).1]
  · simp [L, φ.left_inv (hm h' t).1]
  · rcases ht with rfl | rfl
    · show φ.symm (L (r, 0)) = γ 0
      simp only [L, Path.source, ← add_smul, sub_add_cancel, one_smul]
      exact φ.left_inv (by simpa using (hm h 0).1)
    · show φ.symm (L (r, 1)) = γ 1
      simp only [L, Path.target, ← add_smul, sub_add_cancel, one_smul]
      exact φ.left_inv (by simpa using (hm h 1).1)

/-- Two paths in one disc with the same ends are homotopic. -/
theorem homotopic_of_forall_mem_disc (D : Disc S) {a b : S} {γ γ' : Path a b}
    (h : range γ ⊆ D.set) (h' : range γ' ⊆ D.set) : γ.Homotopic γ' :=
  (exists_homotopy_in_disc D h h').elim fun H _ => ⟨H⟩

/-- Two points of a disc off a finite set are joined in it off the set. -/
theorem exists_path_in_disc_avoiding (D : Disc S) {E : Set S} (hE : E.Finite) {a b : S}
    (ha : a ∈ D.set) (hb : b ∈ D.set) (haE : a ∉ E) (hbE : b ∉ E) :
    ∃ γ : Path a b, range γ ⊆ D.set \ E := by
  set φ := chartAt ℂ D.base
  set B := OpenPartialHomeomorph.univBall D.centre D.radius
  have htarget : B.target = ball D.centre D.radius :=
    OpenPartialHomeomorph.univBall_target D.centre D.radius_pos
  have hsource : B.source = univ := OpenPartialHomeomorph.univBall_source _ _
  let f : ℂ → S := fun w => φ.symm (B w)
  have hBm : ∀ w, B w ∈ ball D.centre D.radius := fun w =>
    htarget ▸ B.map_source (hsource ▸ mem_univ w)
  have hf : Continuous f := φ.continuousOn_symm.comp_continuous
    (continuousOn_univ.1 (hsource ▸ B.continuousOn)) fun w =>
      D.closedBall_subset (ball_subset_closedBall (hBm w))
  have hinj : Function.Injective f := fun w w' h => B.injOn (hsource ▸ mem_univ w)
    (hsource ▸ mem_univ w') (φ.symm.injOn (D.closedBall_subset (ball_subset_closedBall (hBm w)))
      (D.closedBall_subset (ball_subset_closedBall (hBm w'))) h)
  have hsurj : ∀ {p}, p ∈ D.set → ∃ w, f w = p := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨B.symm w, congrArg φ.symm (B.right_inv (htarget ▸ hw))⟩
  obtain ⟨wa, rfl⟩ := hsurj ha
  obtain ⟨wb, rfl⟩ := hsurj hb
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  obtain ⟨γ, hγ⟩ := ((hE.preimage hinj.injOn).countable.isPathConnected_compl_of_one_lt_rank
    hrank).joinedIn wa haE wb hbE
  refine ⟨γ.map hf, range_subset_iff.2 fun t => ⟨⟨_, hBm _, rfl⟩, hγ t⟩⟩

/-- A segment of the plane has empty interior. -/
theorem interior_segment (p q : ℂ) : interior (segment ℝ p q) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
  rcases eq_or_ne p q with rfl | hpq
  · rw [segment_same, interior_singleton] at hw
    exact hw
  have hcont : Tendsto (fun ε : ℝ => w + ε * (Complex.I * (q - p))) (𝓝[≠] 0) (𝓝 w) :=
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp))).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_map.1 (hcont (mem_interior_iff_mem_nhds.1 hw))) self_mem_nhdsWithin)
  simp only [segment_eq_image', mem_image, mem_preimage] at hε
  obtain ⟨θ, -, hθ⟩ := hε
  have hw' := interior_subset hw
  rw [segment_eq_image'] at hw'
  obtain ⟨θ₀, -, rfl⟩ := hw'
  simp only [Complex.real_smul] at hθ
  have h1 : ((θ : ℂ) - θ₀) = ε * Complex.I :=
    mul_right_cancel₀ (sub_ne_zero.2 hpq.symm) (by linear_combination hθ)
  exact hε0 (by simpa using (congrArg Complex.im h1).symm)

/-- The set has empty interior and is closed. -/
def IsThin (A : Set S) : Prop := IsClosed A ∧ interior A = ∅

omit [ChartedSpace ℂ S] in
/-- Two thin sets make a thin set. -/
theorem IsThin.union {A B : Set S} (hA : IsThin A) (hB : IsThin B) : IsThin (A ∪ B) :=
  ⟨hA.1.union hB.1, by rw [interior_union_isClosed_of_interior_empty hA.1 hB.2, hA.2]⟩

/-- The complement of a finite set of a surface is open and locally path connected. -/
theorem locallyPathConnectedSpace_compl [T1Space S] {E : Set S} (hE : E.Finite) :
    LocallyPathConnectedSpace ↥Eᶜ := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  exact hE.isClosed.isOpen_compl.locallyPathConnectedSpace

/-- **Paths off finite sets.**  A path with ends off a finite set is homotopic to one off the
set. -/
theorem exists_homotopic_avoiding [T1Space S] {E : Set S} (hE : E.Finite) {a b : S} (γ : Path a b)
    (ha : a ∉ E) (hb : b ∉ E) : ∃ γ' : Path a b, γ.Homotopic γ' ∧ Disjoint (range γ') E := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hnt : ∀ x : S, (𝓝[≠] x).NeBot := fun x => by
    refine ⟨fun h0 => ?_⟩
    have ho := (isOpen_singleton_iff_punctured_nhds x).2 h0
    have := (chartAt ℂ x).isOpen_image_of_subset_source ho
      (singleton_subset_iff.2 (mem_chart_source ℂ x))
    rw [image_singleton] at this
    exact not_isOpen_singleton _ this
  refine forall_path_of_cover (V := Eᶜ) (Dense.sdiff_finite dense_univ hE |>.mono (by simp))
    (fun a b γ => ∃ γ' : Path a b, γ.Homotopic γ' ∧ Disjoint (range γ') E)
    (fun a b γ γ' h ⟨δ, hδ, hd⟩ => ⟨δ, h.symm.trans hδ, hd⟩)
    (fun a b c γ γ' _ _ _ ⟨δ, hδ, hd⟩ ⟨δ', hδ', hd'⟩ => ⟨δ.trans δ', hδ.hcomp hδ', by
      rw [Path.trans_range, disjoint_union_left]; exact ⟨hd, hd'⟩⟩)
    (fun q => ?_) γ ha hb
  obtain ⟨D, hq, -⟩ := exists_disc (univ_mem : univ ∈ 𝓝 q)
  refine ⟨D.set, D.isOpen_set, hq, fun a b γ hγ haE hbE => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_path_in_disc_avoiding D hE (hγ ⟨0, γ.source⟩) (hγ ⟨1, γ.target⟩) haE hbE
  exact ⟨δ, homotopic_of_forall_mem_disc D hγ (hδ.trans sdiff_subset),
    disjoint_left.2 fun x hx => (hδ hx).2⟩

/-- **Thin paths.**  A path off a finite set is homotopic off the set to one with thin range. -/
theorem exists_homotopic_thin [T2Space S] {E : Set S} (hE : E.Finite) {a b : ↥Eᶜ}
    (γ : Path a b) : ∃ γ' : Path a b, γ.Homotopic γ' ∧ IsThin (range fun t => (γ' t : S)) := by
  have := locallyPathConnectedSpace_compl hE
  refine forall_path_of_cover (X := ↥Eᶜ) (V := univ) dense_univ
    (fun a b γ => ∃ γ' : Path a b, γ.Homotopic γ' ∧ IsThin (range fun t => (γ' t : S)))
    (fun a b γ γ' h ⟨δ, hδ, hd⟩ => ⟨δ, h.symm.trans hδ, hd⟩)
    (fun a b c γ γ' _ _ _ ⟨δ, hδ, hd⟩ ⟨δ', hδ', hd'⟩ => ⟨δ.trans δ', hδ.hcomp hδ', by
      have e : (range fun t => ((δ.trans δ') t : S)) =
          (range fun t => (δ t : S)) ∪ range fun t => (δ' t : S) := by
        show range (Subtype.val ∘ ⇑(δ.trans δ')) = range (Subtype.val ∘ ⇑δ) ∪ range (Subtype.val ∘ ⇑δ')
        simp only [range_comp, Path.trans_range, image_union]
      rw [e]; exact hd.union hd'⟩)
    (fun q => ?_) γ (mem_univ _) (mem_univ _)
  obtain ⟨D, hq, hD⟩ := exists_disc (hE.isClosed.isOpen_compl.mem_nhds q.2)
  set φ := chartAt ℂ D.base
  refine ⟨Subtype.val ⁻¹' D.set, D.isOpen_set.preimage continuous_subtype_val, hq,
    fun a b γ hγ _ _ => ?_⟩
  have hγ' : range (γ.map continuous_subtype_val) ⊆ D.set :=
    range_subset_iff.2 fun t => hγ (mem_range_self t)
  obtain ⟨ha₁, ha₂⟩ := D.mem_set_iff.1 (show (a : S) ∈ D.set from hγ ⟨0, γ.source⟩)
  obtain ⟨hb₁, hb₂⟩ := D.mem_set_iff.1 (show (b : S) ∈ D.set from hγ ⟨1, γ.target⟩)
  let ρ : Path (φ (a : S)) (φ (b : S)) := Path.segment (φ (a : S)) (φ (b : S))
  have hρ : range ρ ⊆ ball D.centre D.radius := by
    rw [Path.range_segment]
    exact (convex_ball _ _).segment_subset ha₂ hb₂
  have hρt : range ρ ⊆ φ.target := (hρ.trans ball_subset_closedBall).trans D.closedBall_subset
  let τ : Path (a : S) (b : S) :=
    { toFun := fun t => φ.symm (ρ t)
      continuous_toFun := φ.continuousOn_symm.comp_continuous ρ.continuous fun t =>
        hρt (mem_range_self t)
      source' := by simp [φ.left_inv ha₁]
      target' := by simp [φ.left_inv hb₁] }
  have hτ : range τ ⊆ D.set := range_subset_iff.2 fun t => ⟨_, hρ (mem_range_self t), rfl⟩
  obtain ⟨H, hH⟩ := exists_homotopy_in_disc D hγ' hτ
  let δ : Path a b :=
    { toFun := fun t => ⟨τ t, hD (hτ (mem_range_self t))⟩
      continuous_toFun := τ.continuous.subtype_mk _
      source' := Subtype.ext τ.source
      target' := Subtype.ext τ.target }
  refine ⟨δ, ⟨⟨⟨⟨fun z => ⟨H z, hD (hH z)⟩, H.continuous.subtype_mk _⟩,
    fun t => Subtype.ext (H.apply_zero t), fun t => Subtype.ext (H.apply_one t)⟩,
    fun r t ht => Subtype.ext (H.eq_fst r ht)⟩⟩, ?_⟩
  have hrange : (range fun t => (δ t : S)) = φ.symm '' segment ℝ (φ (a : S)) (φ (b : S)) := by
    rw [← Path.range_segment, ← range_comp]
    rfl
  refine ⟨(isCompact_range τ.continuous).isClosed, ?_⟩
  rw [hrange]
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have hsrc : φ.symm '' segment ℝ (φ (a : S)) (φ (b : S)) ⊆ φ.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact φ.map_target (hρt (by rwa [Path.range_segment]))
  have hopen := φ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hsrc)
  have : φ '' interior (φ.symm '' segment ℝ (φ (a : S)) (φ (b : S))) ⊆
      segment ℝ (φ (a : S)) (φ (b : S)) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := interior_subset hy
    rwa [φ.right_inv (hρt (by rwa [Path.range_segment]))]
  exact (interior_segment _ _).le (interior_maximal this hopen (mem_image_of_mem φ hx))

end FloerTheory.AbsoluteGrading
