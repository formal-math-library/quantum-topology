/-
Cocycles, loops and paths of a surface capped along circles.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.CappedDisc
import Canon.Bridge.Proofs.Sutured.Moves.Slides.ExchangeChart
import Canon.Lemmas.Sutured.Slides.PotentialExtension
import Mathlib.Topology.Subpath

/-!
# Loops of the capped surface

A local cocycle with potentials on the circles of a capping descends to the capped surface.  In
a surface paths can be pushed off finitely many points and off a disc with smooth rim.

## Main results

* `Sutured.Slides.Capping.exists_descended`
* `Sutured.Slides.exists_homotopic_off_finite`, `Sutured.Slides.exists_homotopic_off_disc`
-/

open Set Filter Topology Metric Function Canon FloerAnalysis
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Sutured.Slides

/-- A cocycle with potentials on the circles descends, after a change by a potential, to the
capped surface. -/
theorem Capping.exists_descended {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    [RegularSpace X] {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    {G : Type} [Group G] {φ : X → X → G} (hφ : IsLocalCocycle φ)
    (hγ : ∀ i, Killed φ (range (γ i))) :
    ∃ (φ' : C.Surface → C.Surface → G) (u : X → G), IsLocalCocycle φ' ∧
      ∀ x ∉ ⋃ i, range (γ i), ∀ᶠ y in 𝓝 x,
        φ' (C.incl x) (C.incl y) = (u x)⁻¹ * φ x y * u y := by
  classical
  obtain ⟨N, hN, hKN, u, hu⟩ := (Killed.iUnion (fun i => (C.isCompact_circle i).isClosed) hd
    hγ).exists_isOpen hφ (isCompact_iUnion C.isCompact_circle)
  set K := ⋃ i, range (γ i)
  set ψ : X → X → G := fun x y => (u x)⁻¹ * φ x y * u y
  set φ' : C.Surface → C.Surface → G := fun z w =>
    if h : z ∈ C.incl '' Kᶜ ∧ w ∈ C.incl '' Kᶜ then ψ h.1.choose h.2.choose else 1
  have heq : ∀ x ∉ K, ∀ y ∉ K, φ' (C.incl x) (C.incl y) = ψ x y := fun x hx y hy => by
    have hh : C.incl x ∈ C.incl '' Kᶜ ∧ C.incl y ∈ C.incl '' Kᶜ := ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    simp only [φ', dif_pos hh]
    rw [C.injOn_incl hh.1.choose_spec.1 hx hh.1.choose_spec.2,
      C.injOn_incl hh.2.choose_spec.1 hy hh.2.choose_spec.2]
  have hout : ∀ z w, z ∉ C.incl '' Kᶜ → φ' z w = 1 ∧ φ' w z = 1 := fun z w hz =>
    ⟨dif_neg fun h => hz h.1, dif_neg fun h => hz h.2⟩
  have hK : IsClosed K := C.isClosed_circles
  refine ⟨φ', u, ⟨fun z => ?_, fun z => ?_⟩, fun x hx => ?_⟩
  · by_cases hz : z ∈ C.incl '' Kᶜ
    · obtain ⟨x, hx, rfl⟩ := hz
      simp [heq x hx x hx, ψ, hφ.self]
    · exact (hout z z hz).1
  · by_cases hz : z ∈ C.incl '' Kᶜ
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [← C.map_incl_nhds hx, eventually_map]
      filter_upwards [hφ.trans x, hK.isOpen_compl.mem_nhds hx] with y hy hyK
      rw [← C.map_incl_nhds hyK, eventually_map]
      filter_upwards [hy, hK.isOpen_compl.mem_nhds hyK] with w hw hwK
      rw [heq x hx y hyK, heq y hyK w hwK, heq x hx w hwK]
      simp [ψ, hw, mul_assoc]
    · obtain ⟨⟨i, b⟩, hp⟩ : ∃ p, C.cap p 0 = z := by
        have h : z ∈ ((range fun p => C.cap p 0)ᶜ)ᶜ := by
          rw [← C.image_incl]
          exact hz
        exact notMem_compl_iff.1 h
      obtain ⟨δ, hδ, hband⟩ : ∃ δ > 0, ∀ r, |r| < δ → ∀ t ∈ Icc (-1 : ℝ) 1,
          C.band i (t, r) ∈ N := by
        have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, C.band i (t, r) ∈ N := by
          refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
          refine
            ((C.contMDiff_band i).continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
            (hN.mem_nhds (hKN (mem_iUnion.2 ⟨i, ?_⟩)))
          exact (C.band_mem_circle_iff i).2 rfl
        obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
        exact ⟨δ, hδ, fun r hr => h (by rwa [Real.dist_eq, sub_zero])⟩
      have hV : C.cap (i, b) '' ball 0 δ ∈ 𝓝 z := hp ▸
        ((C.isOpenEmbedding_cap (i, b)).isOpenMap _ isOpen_ball).mem_nhds
          ⟨0, mem_ball_self hδ, rfl⟩
      filter_upwards [hV] with y hy
      rw [(hout z y hz).1]
      by_cases hyi : y ∈ C.incl '' Kᶜ
      swap
      · exact Eventually.of_forall fun w => by simp [(hout z w hz).1, (hout y w hyi).1]
      obtain ⟨x, hx, hxy⟩ := hyi
      have hxN : x ∈ N := by
        obtain ⟨w, hw, hwy⟩ := hy
        have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => hz ⟨x, hx, by rw [hxy, ← hwy, h, hp]⟩
        set t := Complex.arg w / (2 * Real.pi)
        have hbx : C.band i (t, bif b then ‖w‖ else -‖w‖) = x := by
          refine C.injOn_incl (C.band_notMem i ?_) hx ?_
          · cases b <;> simp [hw0.ne']
          · rw [C.incl_band i b t _ hw0, capPolar_arg, hwy, hxy]
        rw [← hbx]
        refine hband _ ?_ t ⟨?_, ?_⟩
        · cases b <;> simpa using mem_ball_zero_iff.1 hw
        · rw [le_div_iff₀ (by positivity)]
          linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
        · rw [div_le_iff₀ (by positivity)]
          linarith [Complex.arg_le_pi w, Real.pi_pos]
      rw [← hxy, ← C.map_incl_nhds hx, eventually_map]
      filter_upwards [hu x hxN, hK.isOpen_compl.mem_nhds hx] with v hv hvK
      rw [(hout z _ hz).1, heq x hx v hvK]
      simp [ψ, mul_assoc, ← hv]
  · filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact heq x hx y hy

/-- In a surface paths between points off a finite set can be pushed off it. -/
theorem exists_homotopic_off_finite {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (hY : HasPlaneCharts Y) {S : Set Y} (hS : S.Finite) {a b : Y} (ha : a ∉ S) (hb : b ∉ S)
    (p : Path a b) : ∃ q : Path a b, p.Homotopic q ∧ ∀ t, q t ∉ S := by
  classical
  -- a disc about a point that meets the set only there
  have hdisc : ∀ z, ∃ W ∈ 𝓝 z,
      (∀ (x y : Y) (f g : Path x y), range f ⊆ W → range g ⊆ W → f.Homotopic g) ∧
      W ∩ (S \ {z}) = ∅ ∧ IsPathConnected (W \ {z}) ∧
      ∃ (v : Y) (f : Path v z), v ≠ z ∧ range f ⊆ W := by
    intro z
    obtain ⟨e, he⟩ := hY z
    have hc : IsClosed (S \ {z}) := (hS.subset sdiff_subset).isClosed
    set O := e.target ∩ e.symm ⁻¹' (S \ {z})ᶜ
    have hO : IsOpen O := e.isOpen_inter_preimage_symm hc.isOpen_compl
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (e z)
      ⟨e.map_source he, by rw [mem_preimage, e.left_inv he]; exact fun h => h.2 rfl⟩
    set B := ball (e z) r
    have hBt : B ⊆ e.target := hrO.trans inter_subset_left
    have hmem : ∀ x ∈ e.symm '' B, x ∈ e.source ∧ e x ∈ B := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨e.map_target (hBt hw), by rwa [e.right_inv (hBt hw)]⟩
    refine ⟨e.symm '' B, ?_, fun x y f g hf hg => ?_, ?_, ?_, ?_⟩
    · exact (e.isOpen_image_symm_of_subset_target isOpen_ball hBt).mem_nhds
        ⟨e z, mem_ball_self hr, e.left_inv he⟩
    · have hcf : Continuous fun t => e (f t) := e.continuousOn.comp_continuous f.continuous
        fun t => (hmem _ (hf (mem_range_self t))).1
      have hcg : Continuous fun t => e (g t) := e.continuousOn.comp_continuous g.continuous
        fun t => (hmem _ (hg (mem_range_self t))).1
      have hl : ∀ q : I × I, AffineMap.lineMap (e (f q.2)) (e (g q.2)) (q.1 : ℝ) ∈ B := fun q =>
        (convex_ball _ _).lineMap_mem (hmem _ (hf (mem_range_self _))).2
          (hmem _ (hg (mem_range_self _))).2 q.1.2
      refine ⟨⟨⟨⟨fun q => e.symm (AffineMap.lineMap (e (f q.2)) (e (g q.2)) (q.1 : ℝ)), ?_⟩,
        fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
      · refine e.continuousOn_symm.comp_continuous ?_ fun q => hBt (hl q)
        simp only [AffineMap.lineMap_apply_module]
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hcf.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
          (hcg.comp continuous_snd))
      · simp [e.left_inv (hmem _ (hf (mem_range_self t))).1]
      · simp [e.left_inv (hmem _ (hg (mem_range_self t))).1]
      · have h : g t = f t := by rcases ht with rfl | rfl <;> simp
        simp [h, e.left_inv (hmem _ (hf (mem_range_self t))).1]
    · refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨w, hw, rfl⟩, h⟩
      exact (hrO hw).2 h
    · set ρ := OpenPartialHomeomorph.univBall (e z) r
      have hρs : ρ.source = univ := OpenPartialHomeomorph.univBall_source _ _
      have hρt : ρ.target = B := OpenPartialHomeomorph.univBall_target _ hr
      have hρ0 : ρ 0 = e z := OpenPartialHomeomorph.univBall_apply_zero _ _
      have hρB : ∀ w, ρ w ∈ B := fun w => hρt ▸ ρ.map_source (hρs ▸ mem_univ w)
      have hcont : Continuous fun w => e.symm (ρ w) := e.continuousOn_symm.comp_continuous
        (OpenPartialHomeomorph.continuous_univBall _ _) fun w => hBt (hρB w)
      have himg : (fun w => e.symm (ρ w)) '' {0}ᶜ = e.symm '' B \ {z} := by
        ext x
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨⟨_, hρB w, rfl⟩, fun h => hw ?_⟩
          rw [mem_singleton_iff] at h
          exact ρ.injOn (hρs ▸ mem_univ w) (hρs ▸ mem_univ 0)
            ((e.symm.injOn (hBt (hρB w)) (e.map_source he) (h.trans (e.left_inv he).symm)).trans
              hρ0.symm)
        · rintro ⟨⟨w, hw, rfl⟩, hne⟩
          refine ⟨ρ.symm w, fun h => hne ?_, by simp [ρ.right_inv (hρt.symm ▸ hw)]⟩
          rw [mem_singleton_iff] at h ⊢
          rw [← ρ.right_inv (x := w) (hρt.symm ▸ hw), h, hρ0, e.left_inv he]
      rw [← himg]
      exact (isPathConnected_compl_singleton_of_one_lt_rank
        (by simp [Complex.rank_real_complex]) 0).image hcont
    · set w : ℂ := e z + (r / 2 : ℝ)
      have hw : w ∈ B := by
        simp [B, w, Complex.norm_real, abs_of_pos hr]
        linarith
      refine ⟨e.symm w, ⟨⟨fun t => e.symm (AffineMap.lineMap w (e z) (t : ℝ)), ?_⟩, by simp,
        by simp [e.left_inv he]⟩, fun h => ?_, ?_⟩
      · exact e.continuousOn_symm.comp_continuous (by fun_prop) fun t =>
          hBt ((convex_ball _ _).lineMap_mem hw (mem_ball_self hr) t.2)
      · have h1 : w = e z := e.symm.injOn (hBt hw) (e.map_source he)
          (h.trans (e.left_inv he).symm)
        simp [w, hr.ne'] at h1
      · rintro _ ⟨t, rfl⟩
        exact ⟨_, (convex_ball _ _).lineMap_mem hw (mem_ball_self hr) t.2, rfl⟩
  choose W hW hhom hWS hWc v f hv hf using hdisc
  have hstart : ∀ x, ∃ (u : Y) (τ : Path u x), u ∉ S ∧
      (x ∈ S → range τ ⊆ W x) ∧ (x ∉ S → range τ ⊆ {x}) := fun x => by
    by_cases hx : x ∈ S
    · refine ⟨v x, f x, fun h => ?_, fun _ => hf x, fun h => absurd hx h⟩
      exact (hWS x).subset ⟨hf x ⟨0, (f x).source⟩, h, hv x⟩
    · exact ⟨x, Path.refl x, hx, fun h => absurd h hx, fun _ => by simp⟩
  choose u τ hu hτin hτout using hstart
  set U : Y → Set Y := fun z => if z ∈ S then W z else Sᶜ
  have hU : ∀ z, U z ∈ 𝓝 z := fun z => by
    simp only [U]
    split_ifs with hz
    · exact hW z
    · exact hS.isClosed.isOpen_compl.mem_nhds hz
  -- a short path from the chosen start of its first point to that of its last one
  have hshort : ∀ z {x y : Y} (g : Path x y), range g ⊆ U z → ∃ r : Path (u x) (u y),
      (∀ s, r s ∉ S) ∧ (r.trans (τ y)).Homotopic ((τ x).trans g) := by
    intro z x y g hg
    simp only [U] at hg
    split_ifs at hg with hzS
    · have hτW : ∀ w ∈ range g, range (τ w) ⊆ W z := fun w hw => by
        by_cases hwS : w ∈ S
        · obtain rfl : w = z := by_contra fun hne => (hWS z).subset ⟨hg hw, hwS, hne⟩
          exact hτin _ hwS
        · exact (hτout w hwS).trans (singleton_subset_iff.2 (hg hw))
      have hxW := hτW x ⟨0, g.source⟩
      have hyW := hτW y ⟨1, g.target⟩
      have hux : u x ∈ W z \ {z} :=
        ⟨hxW ⟨0, (τ x).source⟩, fun h => hu x (by rw [mem_singleton_iff.1 h]; exact hzS)⟩
      have huy : u y ∈ W z \ {z} :=
        ⟨hyW ⟨0, (τ y).source⟩, fun h => hu y (by rw [mem_singleton_iff.1 h]; exact hzS)⟩
      obtain ⟨r, hr⟩ := (hWc z).joinedIn _ hux _ huy
      refine ⟨r, fun s hs => (hWS z).subset ⟨(hr s).1, hs, (hr s).2⟩, hhom z _ _ _ _ ?_ ?_⟩
      · rw [Path.trans_range]
        exact union_subset (range_subset_iff.2 fun s => (hr s).1) hyW
      · rw [Path.trans_range]
        exact union_subset hxW hg
    · refine ⟨((τ x).trans g).trans (τ y).symm, fun s => ?_, ?_⟩
      · have h : (((τ x).trans g).trans (τ y).symm) s ∈
            range (((τ x).trans g).trans (τ y).symm) := mem_range_self s
        simp only [Path.trans_range, Path.symm_range] at h
        rcases h with (h | h) | h
        · rw [mem_singleton_iff.1 (hτout x (hg ⟨0, g.source⟩) h)]
          exact hg ⟨0, g.source⟩
        · exact hg h
        · rw [mem_singleton_iff.1 (hτout y (hg ⟨1, g.target⟩) h)]
          exact hg ⟨1, g.target⟩
      · refine Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩ ?_
        exact (Path.Homotopic.hcomp (Path.Homotopic.refl _)
          ⟨(Path.Homotopy.reflSymmTrans (τ y)).symm⟩).trans ⟨Path.Homotopy.transRefl _⟩
  obtain ⟨t, ht₀, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z => p ⁻¹' interior (U z)) (fun z => isOpen_interior.preimage p.continuous)
    fun s _ => mem_iUnion.2 ⟨p s, mem_interior_iff_mem_nhds.2 (hU _)⟩
  have hstart : p (t 0) ∉ S := by simpa [ht₀] using ha
  -- the pieces are joined up from the beginning
  have key : ∀ j, ∃ q : Path (p (t 0)) (u (p (t j))), (∀ s, q s ∉ S) ∧
      (q.trans (τ _)).Homotopic (p.subpath (t 0) (t j)) := fun j => by
    induction j with
    | zero =>
      refine ⟨(τ _).symm, fun s => ?_, ?_⟩
      · have h : (τ (p (t 0))).symm s ∈ range (τ (p (t 0))) :=
          (Path.symm_range _).subset (mem_range_self s)
        rw [mem_singleton_iff.1 (hτout _ hstart h)]
        exact hstart
      · rw [Path.subpath_self]
        exact ⟨(Path.Homotopy.reflSymmTrans _).symm⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := hsub j
      obtain ⟨r, hr, hrg⟩ := hshort z (p.subpath (t j) (t (j + 1))) fun w hw => by
        rw [Path.range_subpath_of_le p _ _ (hmono (Nat.le_succ j))] at hw
        obtain ⟨s, hs, rfl⟩ := hw
        exact interior_subset (s := U z) (hz hs)
      obtain ⟨q, hq, hqp⟩ := ih
      refine ⟨q.trans r, fun s => ?_, ?_⟩
      · rcases (Path.trans_range q r).subset (mem_range_self s) with ⟨s', hs'⟩ | ⟨s', hs'⟩
        · exact hs' ▸ hq s'
        · exact hs' ▸ hr s'
      · exact (((Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
          (Path.Homotopic.hcomp (Path.Homotopic.refl q) hrg)).trans
          ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩).trans
          (Path.Homotopic.hcomp hqp (Path.Homotopic.refl _))).trans
          ⟨Path.Homotopy.subpathTransSubpath p _ _ _⟩
  obtain ⟨r, hr, hrp⟩ : ∃ r : Path (p (t 0)) (p (t m)), (∀ s, r s ∉ S) ∧
      r.Homotopic (p.subpath (t 0) (t m)) := by
    obtain ⟨q, hq, hqp⟩ := key m
    refine ⟨_, fun s => ?_, hqp⟩
    rcases (Path.trans_range q (τ (p (t m)))).subset (mem_range_self s) with ⟨s', hs'⟩ | h
    · exact hs' ▸ hq s'
    · have he : p (t m) ∉ S := by simpa [hm m le_rfl] using hb
      rw [mem_singleton_iff.1 (hτout _ he h)]
      exact he
  revert r
  rw [ht₀, hm m le_rfl, Path.subpath_zero_one]
  intro r hr hrp
  refine ⟨r.cast p.source.symm p.target.symm, ?_, fun s => hr s⟩
  have he : (p.cast p.source p.target).cast p.source.symm p.target.symm = p := by
    ext
    rfl
  have h := hrp.symm.pathCast p.source.symm p.target.symm
  rwa [he] at h

/-- Paths can be pushed off a disc with smooth rim and off finitely many points. -/
theorem exists_homotopic_off_disc {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℝ, ℂ) ∞ Y] [T2Space Y] [SecondCountableTopology Y] {g : ℂ → Y}
    (hg : IsDiscMap g) {c : Circle → Y} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hr : g '' sphere 0 1 = range c) {S : Set Y} (hS : S.Finite)
    (hSc : Disjoint S (range c)) {a b : Y} (p : Path a b)
    (ha : a ∉ g '' closedBall 0 1 ∪ S) (hb : b ∉ g '' closedBall 0 1 ∪ S) :
    ∃ q : Path a b, p.Homotopic q ∧ ∀ t, q t ∉ g '' closedBall 0 1 ∪ S := by
  classical
  obtain ⟨Ψ, hsrc, -, -, hcl, hsp, -⟩ := exists_discChart hg hc hr
  simp only [← hcl] at ha hb ⊢
  rw [← hsp] at hSc
  -- an annulus free of the set and of the ends
  obtain ⟨R, hR, hRsrc, hRS⟩ : ∃ R > 1, closedBall (0 : ℂ) R ⊆ Ψ.source ∧
      ∀ z ∈ closedBall (0 : ℂ) R, Ψ z ∈ S ∪ {a, b} → ‖z‖ < 1 := by
    have hT : IsClosed (S ∪ {a, b}) := (hS.union (toFinite _)).isClosed
    have hO : IsOpen (ball (0 : ℂ) 1 ∪ Ψ.source ∩ Ψ ⁻¹' (S ∪ {a, b})ᶜ) :=
      isOpen_ball.union (Ψ.isOpen_inter_preimage hT.isOpen_compl)
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hO
      fun z hz => by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h | h
        · exact Or.inl (mem_ball_zero_iff.2 h)
        refine Or.inr ⟨hsrc hz, ?_⟩
        rintro (hzS | hzS | hzS)
        · exact disjoint_left.1 hSc hzS ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
        · exact ha (Or.inl ⟨z, hz, hzS⟩)
        · exact hb (Or.inl ⟨z, hz, hzS⟩)
    rw [cthickening_closedBall hδ.le zero_le_one] at hsub
    refine ⟨δ + 1, by linarith, fun z hz => ?_, fun z hz hzS => ?_⟩
    · rcases hsub hz with h | h
      · exact hsrc (ball_subset_closedBall h)
      · exact h.1
    · rcases hsub hz with h | h
      · exact mem_ball_zero_iff.1 h
      · exact absurd hzS h.2
  have h0 : Ψ 0 ∈ Ψ '' closedBall 0 1 := mem_image_of_mem _ (by simp)
  obtain ⟨p', hp, hp'⟩ := exists_homotopic_off_finite
    (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) (hS.insert (Ψ 0))
    (by rintro (rfl | h); exacts [ha (Or.inl h0), ha (Or.inr h)])
    (by rintro (rfl | h); exacts [hb (Or.inl h0), hb (Or.inr h)]) p
  set A := Ψ '' closedBall 0 R
  set m := (1 + R) / 2 with hm
  have hm1 : 1 < m := by linarith
  set F : I × I → Y := fun s => if p' s.2 ∈ A then
      Ψ ((1 + (s.1 : ℝ) * m * (‖Ψ.symm (p' s.2)‖⁻¹ - R⁻¹)) • Ψ.symm (p' s.2)) else p' s.2
  have hnear : ∀ s : I × I, p' s.2 ∈ A → ∃ z, z ≠ 0 ∧ ‖z‖ ≤ R ∧ Ψ z = p' s.2 ∧
      Ψ.symm (p' s.2) = z := by
    intro s hs
    obtain ⟨z, hz, hze⟩ := hs
    refine ⟨z, fun h => hp' s.2 (Or.inl ?_), mem_closedBall_zero_iff.1 hz, hze, ?_⟩
    · rw [← hze, h]
    · rw [← hze, Ψ.left_inv (hRsrc hz)]
  have hpush : ∀ (s : I × I) (z : ℂ), z ≠ 0 → ‖z‖ ≤ R →
      ‖(1 + (s.1 : ℝ) * m * (‖z‖⁻¹ - R⁻¹)) • z‖ = ‖z‖ + s.1 * (m * (1 - ‖z‖ / R)) ∧
      0 ≤ (s.1 : ℝ) * (m * (1 - ‖z‖ / R)) ∧ ‖z‖ + s.1 * (m * (1 - ‖z‖ / R)) ≤ R := by
    intro s z hz hzR
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hq : 0 ≤ 1 - ‖z‖ / R := sub_nonneg.2 ((div_le_one (by linarith)).2 hzR)
    have hn : 0 ≤ (s.1 : ℝ) * (m * (1 - ‖z‖ / R)) := mul_nonneg s.1.2.1 (by positivity)
    refine ⟨?_, hn, ?_⟩
    · have hid : (1 + (s.1 : ℝ) * m * (‖z‖⁻¹ - R⁻¹)) =
          (‖z‖ + s.1 * (m * (1 - ‖z‖ / R))) / ‖z‖ := by field_simp
      rw [hid, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzp.ne']
    · have h1 : (s.1 : ℝ) * (m * (1 - ‖z‖ / R)) ≤ R * (1 - ‖z‖ / R) :=
        (mul_le_of_le_one_left (by positivity) s.1.2.2).trans
          (mul_le_mul_of_nonneg_right (by linarith) hq)
      have h2 : R * (1 - ‖z‖ / R) = R - ‖z‖ := by field_simp
      linarith
  have hF : Continuous F := by
    have hA : IsClosed {s : I × I | p' s.2 ∈ A} :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (Ψ.continuousOn.mono hRsrc)).isClosed.preimage (p'.continuous.comp continuous_snd)
    have hB : IsClosed {s : I × I | p' s.2 ∉ Ψ '' ball 0 R} :=
      (Ψ.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans hRsrc)).isClosed_compl.preimage
        (p'.continuous.comp continuous_snd)
    rw [← continuousOn_univ, show (univ : Set (I × I)) =
        {s | p' s.2 ∈ A} ∪ {s | p' s.2 ∉ Ψ '' ball 0 R} from (eq_univ_of_forall fun s => by
      by_cases h : p' s.2 ∈ Ψ '' ball 0 R
      · exact Or.inl (image_mono ball_subset_closedBall h)
      · exact Or.inr h).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · refine ContinuousOn.congr ?_ fun s hs => if_pos hs
      have hz : ContinuousOn (fun s : I × I => Ψ.symm (p' s.2)) {s | p' s.2 ∈ A} :=
        Ψ.continuousOn_symm.comp (p'.continuous.comp continuous_snd).continuousOn fun s hs => by
          obtain ⟨z, -, hzR, he, -⟩ := hnear s hs
          exact he ▸ Ψ.map_source (hRsrc (mem_closedBall_zero_iff.2 hzR))
      refine Ψ.continuousOn.comp (((continuousOn_const.add
        (((continuous_subtype_val.comp continuous_fst).continuousOn.mul continuousOn_const).mul
          ((hz.norm.inv₀ fun s hs => ?_).sub continuousOn_const))).smul hz)) fun s hs => ?_
      · obtain ⟨z, hz0, -, -, hze⟩ := hnear s hs
        rw [hze]
        exact norm_ne_zero_iff.2 hz0
      · obtain ⟨z, hz0, hzR, -, hze⟩ := hnear s hs
        obtain ⟨h1, -, h2⟩ := hpush s z hz0 hzR
        refine hRsrc (mem_closedBall_zero_iff.2 ?_)
        simp only [hze]
        exact h1.trans_le h2
    · refine ContinuousOn.congr (p'.continuous.comp continuous_snd).continuousOn fun s hs => ?_
      by_cases h : p' s.2 ∈ A
      · obtain ⟨z, -, hzR, he, hze⟩ := hnear s h
        have hzn : ‖z‖ = R := le_antisymm hzR
          (not_lt.1 fun h' => hs ⟨z, mem_ball_zero_iff.2 h', he⟩)
        simp [F, h, hze, hzn, he]
      · exact if_neg h
  have hend : ∀ (s : I) {t : I}, p' t ∈ ({a, b} : Set Y) → F (s, t) = p' t := fun s t ht =>
    if_neg fun h => by
      obtain ⟨z, hz, hze⟩ := h
      have hz1 : ‖z‖ < 1 := hRS z hz (Or.inr (hze ▸ ht))
      have hmem : p' t ∈ Ψ '' closedBall 0 1 := ⟨z, mem_closedBall_zero_iff.2 hz1.le, hze⟩
      rcases ht with h | h
      · exact ha (Or.inl (h ▸ hmem))
      · exact hb (Or.inl (mem_singleton_iff.1 h ▸ hmem))
  let q : Path a b := ⟨⟨fun t => F (1, t), hF.comp (by fun_prop)⟩,
    (hend 1 (by simp)).trans p'.source, (hend 1 (by simp)).trans p'.target⟩
  refine ⟨q, hp.trans ⟨⟨⟨⟨F, hF⟩, fun t => ?_, fun t => rfl⟩, fun s t ht => ?_⟩⟩, fun t => ?_⟩
  · by_cases h : p' t ∈ A
    · obtain ⟨z, -, -, he, hze⟩ := hnear (0, t) h
      simp [F, h, hze, he]
    · exact if_neg h
  · rcases ht with rfl | rfl <;> exact hend s (by simp)
  · change F (1, t) ∉ _
    by_cases h : p' t ∈ A
    · obtain ⟨z, hz0, hzR, -, hze⟩ := hnear (1, t) h
      obtain ⟨h1, -, h2⟩ := hpush (1, t) z hz0 hzR
      set w := (1 + ((1 : I) : ℝ) * m * (‖z‖⁻¹ - R⁻¹)) • z
      have hFw : F (1, t) = Ψ w := by simp [F, h, hze, w]
      have hw1 : 1 < ‖w‖ := by
        have hq : ‖z‖ / R ≤ 1 := (div_le_one (by linarith)).2 hzR
        have hid : ‖z‖ + m * (1 - ‖z‖ / R) = ‖z‖ / R * R + (1 - ‖z‖ / R) * m := by
          field_simp
        rw [show ‖w‖ = ‖z‖ + m * (1 - ‖z‖ / R) by simpa using h1, hid]
        have h0' : 0 < ‖z‖ / R := div_pos (norm_pos_iff.2 hz0) (by linarith)
        nlinarith
      have hwR : w ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 (h1.trans_le h2)
      rw [hFw]
      rintro (⟨v, hv, hve⟩ | hS')
      · rw [Ψ.injOn (hsrc hv) (hRsrc hwR) hve, mem_closedBall_zero_iff] at hv
        linarith
      · linarith [hRS w hwR (Or.inl hS')]
    · rw [show F (1, t) = p' t from if_neg h]
      rintro (h' | h')
      · exact h (image_mono (closedBall_subset_closedBall hR.le) h')
      · exact hp' t (Or.inr h')

end Sutured.Slides


end
