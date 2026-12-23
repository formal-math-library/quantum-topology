/-
A body cut into a ball is a weak compression body.
-/
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.BallCut
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.SubgroupCover
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Weak
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# A body cut into a ball is a weak compression body

The loops of a body cut into a ball come from its surface: the covering of the subgroup of these
loops has a section over the collar by the lifting criterion, hence, by lifting homotopies, one
over the annuli, the discs and the plane over the torus, and the section extends over the ball.

## Main results

* `FloerTheory.BorderedUniqueness.IsBallCut.surjective_map`: the loops come from the surface.
* `FloerTheory.BorderedUniqueness.IsBallCut.isWeakCompressionBody`: the weak compression body.
-/

open Set Metric Topology Function BorderedFloer
open scoped Real unitInterval

noncomputable section

namespace FloerTheory.BorderedUniqueness.IsBallCut

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {bd : Set M} {φ : ℝ × ℝ → M}
  {W S B : Set M} {a : Fin n → Circle → M} {l : Fin 2 → Circle → M}
  {K : C(↥S × Icc (0 : ℝ) 1, M)} {D : Fin n → C(closedBall (0 : ℂ) 1, M)}
  {G : Fin 2 → C(Circle × Icc (0 : ℝ) 1, M)}

/-- **The loops come from the surface.** -/
theorem surjective_map (h : IsBallCut bd φ W S B a l K D G) [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (hW : TopManifold.IsTopologicalManifold 3 W) [ConnectedSpace W]
    (hφc : Continuous φ) (hφr : range φ = bd)
    (hφi : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)))
    (ha : ∀ i, Continuous (a i) ∧ range (a i) ⊆ S) (hl : ∀ s, Continuous (l s) ∧ range (l s) ⊆ S)
    (hl1 : l 1 1 = l 0 1) (x₀ : S) :
    Surjective
      (FundamentalGroup.map
        (⟨inclusion h.subset, continuous_inclusion h.subset⟩ : C(S, W)) x₀) := by
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  let ι : C(S, W) := ⟨inclusion h.subset, continuous_inclusion h.subset⟩
  obtain ⟨X, _, p, hp, e, hfix⟩ := exists_isCoveringMap_monodromy_eq_iff
    hW.semilocallySimplyConnected (ι x₀) (FundamentalGroup.map ι x₀).range
  -- over the surface
  obtain ⟨f₀, ⟨hf₀, hf⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts_of_range_le (f := ι) e.2
      fun γ hγ => (hp.mem_range_mapOfEq_iff e γ).2 ((hfix γ).2 hγ)
  -- over the collar
  let HK : C(I × S, W) := ⟨fun q => ⟨K (q.2, unitInterval.symm q.1), (h.mem_sdiff.1 _).1⟩,
    by fun_prop⟩
  have hHK0 : ∀ x, HK (0, x) = p (f₀ x) := fun x => by
    refine Eq.trans (Subtype.ext ?_) (congrFun hf x).symm
    show K (x, unitInterval.symm 0) = x
    rw [unitInterval.symm_zero]
    exact h.collar_one x
  let fK : C(↥S × Icc (0 : ℝ) 1, X) :=
    ⟨fun q => hp.liftHomotopy HK f₀ hHK0 (unitInterval.symm q.2, q.1), by fun_prop⟩
  have hfK : ∀ q, (p (fK q) : M) = K q := fun q => by
    refine (congrArg Subtype.val
      (congrFun (hp.liftHomotopy_lifts HK f₀ hHK0) (unitInterval.symm q.2, q.1))).trans ?_
    show K (q.1, unitInterval.symm (unitInterval.symm q.2)) = K q
    rw [unitInterval.symm_symm]
  have hfK1 : ∀ x, fK (x, 1) = f₀ x := fun x => by
    show hp.liftHomotopy HK f₀ hHK0 (unitInterval.symm 1, x) = f₀ x
    rw [unitInterval.symm_one]
    exact hp.liftHomotopy_zero HK f₀ hHK0 x
  -- over the annuli
  let lS : ∀ s, C(Circle, S) := fun s =>
    ⟨fun u => ⟨l s u, (hl s).2 (mem_range_self u)⟩, (hl s).1.subtype_mk _⟩
  let HG : ∀ s, C(I × Circle, W) := fun s =>
    ⟨fun q => ⟨G s (q.2, q.1), (h.mem_sdiff.2.2.2 s _).1⟩, by fun_prop⟩
  let gs : ∀ s, C(Circle, X) := fun s => fK.comp ((lS s).prodMk (.const _ 0))
  have hgs : ∀ s u, HG s (0, u) = p (gs s u) := fun s u => Subtype.ext
    ((h.annulus_zero s u (lS s u) rfl).trans (hfK (lS s u, 0)).symm)
  let fG : Fin 2 → C(Circle × Icc (0 : ℝ) 1, X) := fun s =>
    (hp.liftHomotopy (HG s) (gs s) (hgs s)).comp ⟨Prod.swap, continuous_swap⟩
  have hfG : ∀ s q, (p (fG s q) : M) = G s q := fun s q =>
    congrArg Subtype.val (congrFun (hp.liftHomotopy_lifts (HG s) (gs s) (hgs s)) q.swap)
  have hfG0 : ∀ s u, fG s (u, 0) = fK (lS s u, 0) := fun s u =>
    hp.liftHomotopy_zero (HG s) (gs s) (hgs s) u
  have hfG' : ∀ r, fG 0 (1, r) = fG 1 (1, r) := congrFun <| hp.eq_of_comp_eq
    ((fG 0).continuous.comp (by fun_prop : Continuous fun r : I => ((1 : Circle), r)))
    ((fG 1).continuous.comp (by fun_prop : Continuous fun r : I => ((1 : Circle), r)))
    (funext fun r => Subtype.ext ((hfG 0 (1, r)).trans
      (((h.annulus_meet (1, r) (1, r)).2 ⟨rfl, rfl, rfl⟩).trans (hfG 1 (1, r)).symm))) 0
    (by
      show fG 0 (1, 0) = fG 1 (1, 0)
      rw [hfG0, hfG0, show lS 0 1 = lS 1 1 from Subtype.ext hl1.symm])
  -- over the plane
  let φW : C(ℝ × ℝ, W) := ⟨fun x => ⟨φ x, (h.mem_sdiff.2.1 (hφr ▸ mem_range_self x)).1⟩,
    hφc.subtype_mk _⟩
  have hexp : Circle.exp (2 * π * (0 : ℝ)) = 1 := by simp
  have hexp' : Circle.exp (2 * π * (1 : ℝ)) = 1 := by simp
  have hax : ∀ s : Fin 2, axisPoint s 0 = 0 := fun s => by
    simp only [axisPoint]; split_ifs <;> rfl
  obtain ⟨fB, ⟨hfB0, hfB⟩, -⟩ := hp.existsUnique_continuousMap_lifts φW 0 (fG 0 (1, 1))
    (Subtype.ext ((hfG 0 (1, 1)).trans (by
      have := h.annulus_one 0 0
      rw [hexp, hax] at this
      exact this)))
  have haxis : ∀ s (t : ℝ), fG s (Circle.exp (2 * π * t), 1) = fB (axisPoint s t) := fun s =>
    congrFun <| hp.eq_of_comp_eq
      ((fG s).continuous.comp (by fun_prop : Continuous fun t : ℝ =>
        (Circle.exp (2 * π * t), (1 : I))))
      (fB.continuous.comp (show Continuous (axisPoint s) by
        unfold axisPoint; split_ifs <;> fun_prop))
      (funext fun t => Subtype.ext ((hfG s _).trans ((h.annulus_one s t).trans
        (congrArg Subtype.val (congrFun hfB (axisPoint s t))).symm))) 0
      (by
        show fG s (Circle.exp (2 * π * 0), 1) = fB (axisPoint s 0)
        rw [hexp, hax, hfB0]
        fin_cases s
        · rfl
        · exact (hfG' 1).symm)
  have htrans : ∀ v, (∀ x, φ (x + v) = φ x) → fB v = fB 0 → ∀ x, fB (x + v) = fB x :=
    fun v hv hv0 => congrFun <| hp.eq_of_comp_eq (by fun_prop) fB.continuous
      (funext fun x => ((congrFun hfB (x + v)).trans (Subtype.ext (hv x))).trans
        (congrFun hfB x).symm) 0 (by simpa using hv0)
  have hper : ∀ x y, φ x = φ y → fB x = fB y := by
    let P : AddSubgroup (ℝ × ℝ) :=
      { carrier := {v | ∀ x, fB (x + v) = fB x}
        zero_mem' := fun x => by rw [add_zero]
        add_mem' := fun {v w} hv hw x => by rw [← add_assoc, hw, hv]
        neg_mem' := fun {v} hv x => by
          have := hv (x + -v)
          rw [neg_add_cancel_right] at this
          exact this.symm }
    have hgen : ∀ s : Fin 2, axisPoint s 1 ∈ P := fun s => htrans _
      (fun x => (hφi _ _).2 (by
        fin_cases s
        · exact ⟨0, 1, by simp [axisPoint]⟩
        · exact ⟨1, 0, by simp [axisPoint]⟩))
      (by
        rw [← haxis, hexp', hfB0]
        fin_cases s
        · rfl
        · exact (hfG' 1).symm)
    intro x y hxy
    obtain ⟨i, j, rfl⟩ := (hφi x y).1 hxy
    have hv : ((i : ℝ), (j : ℝ)) = i • axisPoint 1 1 + j • axisPoint 0 1 := by
      simp [axisPoint]
    rw [hv]
    exact P.add_mem (P.zsmul_mem (hgen 1) i) (P.zsmul_mem (hgen 0) j) y
  -- over the discs
  have hc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := hc.contractibleSpace ⟨0, by simp⟩
  have := Convex.locallyPathConnectedSpace ℂ hc
  let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  let aS : ∀ i, C(Circle, S) := fun i =>
    ⟨fun u => ⟨a i u, (ha i).2 (mem_range_self u)⟩, (ha i).1.subtype_mk _⟩
  let DW : ∀ i, C(closedBall (0 : ℂ) 1, W) := fun i =>
    ⟨fun z => ⟨D i z, (h.mem_sdiff.2.2.1 i z).1⟩, by fun_prop⟩
  choose fD hfD using fun i => (hp.existsUnique_continuousMap_lifts (DW i) z₁ (fK (aS i 1, 0))
    (Subtype.ext ((hfK (aS i 1, 0)).trans (h.disc_boundary i z₁ 1 rfl (aS i 1) rfl).symm))).exists
  let sph : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hrim : ∀ i u, fD i (sph u) = fK (aS i u, 0) := fun i => congrFun <| hp.eq_of_comp_eq
    ((fD i).continuous.comp (by fun_prop : Continuous sph))
    (fK.continuous.comp ((aS i).continuous.prodMk continuous_const))
    (funext fun u => Subtype.ext ((congrArg Subtype.val (congrFun (hfD i).2 (sph u))).trans
      ((h.disc_boundary i (sph u) u rfl (aS i u) rfl).trans (hfK (aS i u, 0)).symm))) 1
    ((congrArg (fD i) (Subtype.ext rfl : sph 1 = z₁)).trans (hfD i).1)
  -- the section
  obtain ⟨F, hFK, hFD, hFG, hFB⟩ := h.exists_glue hφc hφr hφi (fun i => (ha i).2)
    (fun s => (hl s).2) fK fB hper fD
    (fun i z u hzu x hx => by
      obtain rfl : z = sph u := Subtype.ext hzu
      obtain rfl : x = aS i u := Subtype.ext hx
      exact hrim i u)
    fG
    (fun s u x hx => by
      obtain rfl : x = lS s u := Subtype.ext hx
      exact hfG0 s u)
    haxis hfG'
  have hsec : ∀ y, (p (F y) : M) = y := by
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [h.sdiff_eq, ← hφr] at hy'
    rcases hy' with ((⟨q, rfl⟩ | ⟨x, rfl⟩) | hy') | hy'
    · rw [hFK]; exact hfK q
    · rw [hFB]; exact congrArg Subtype.val (congrFun hfB x)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy'
      rw [hFD]
      exact congrArg Subtype.val (congrFun (hfD i).2 z)
    · obtain ⟨s, q, rfl⟩ := mem_iUnion.1 hy'
      rw [hFG]
      exact hfG s q
  have : CompactSpace W := isCompact_iff_compactSpace.1 h.isCompact
  let eB : (Subtype.val ⁻¹' B : Set W) ≃ₜ B :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, h.ball_subset y.2⟩, y.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨τ, hτ, hτF⟩ := exists_section_extension_over_ball h.isOpen_ball
    (h.nonempty_homeomorph.map eB.trans) hp (F.comp ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, by fun_prop⟩)
    fun x => Subtype.ext (hsec ⟨x.1.1, x.1.2, x.2⟩)
  have hτ₀ : τ (ι x₀) = e := by
    have hx := h.mem_sdiff.1 (x₀, 1)
    have hK1 : K (x₀, 1) = x₀ := h.collar_one x₀
    refine (hτF ⟨ι x₀, by
      show (x₀ : M) ∉ B
      rw [← hK1]; exact hx.2⟩).trans ?_
    have hx' : (x₀ : M) ∈ W \ B := hK1 ▸ hx
    exact (congrArg F (Subtype.ext hK1.symm : (⟨(x₀ : M), hx'⟩ : ↥(W \ B)) = ⟨K (x₀, 1), hx⟩)).trans
      ((hFK (x₀, 1)).trans ((hfK1 x₀).trans hf₀))
  -- every loop lifts to a loop
  intro γ
  rw [← MonoidHom.mem_range, ← hfix]
  induction γ using Path.Homotopic.Quotient.ind with
  | mk c =>
    refine Subtype.ext ?_
    show hp.liftPath c e _ 1 = e
    rw [← show (τ.comp (c : C(I, W))) = hp.liftPath c e _ from
      (hp.eq_liftPath_iff' _).2 ⟨funext fun t => hτ (c t), (congrArg τ c.source).trans hτ₀⟩]
    show τ (c 1) = e
    rw [c.target, hτ₀]

/-- The body is connected. -/
theorem isConnected (h : IsBallCut bd φ W S B a l K D G) [ConnectedSpace S]
    (hφc : Continuous φ) (hφr : range φ = bd) (ha : ∀ i, range (a i) ⊆ S)
    (hl : ∀ s, range (l s) ⊆ S) : IsConnected W := by
  have hK : IsConnected (range K) := isConnected_range K.continuous
  obtain ⟨x₁⟩ : Nonempty S := inferInstance
  let P : Option (Fin n) ⊕ Option (Fin 2) → Set M := Sum.elim
    (fun i => i.elim (range K) fun i => range (D i) ∪ range K)
    fun s => s.elim (range (G 0) ∪ bd ∪ range K) fun s => range (G s) ∪ range K
  have hG0 : ∀ s, (range (G s) ∩ range K).Nonempty := fun s =>
    ⟨_, mem_range_self ((1 : Circle), (0 : I)),
      ⟨_, (h.annulus_zero s 1 ⟨l s 1, hl s (mem_range_self 1)⟩ rfl).symm⟩⟩
  have hP : ∀ k, IsPreconnected (P k) := by
    rintro ((_ | i) | (_ | s))
    · exact hK.isPreconnected
    · have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
      refine IsPreconnected.union' ?_ (isPreconnected_range (D i).continuous) hK.isPreconnected
      exact ⟨_, mem_range_self ⟨1, by simp⟩,
        ⟨_, (h.disc_boundary i ⟨1, by simp⟩ 1 rfl ⟨a i 1, ha i (mem_range_self 1)⟩ rfl).symm⟩⟩
    · refine IsPreconnected.union' ?_ (IsPreconnected.union' ⟨G 0 (1, 1), mem_range_self _,
        (h.annulus_boundary_iff 0 1 1).2 rfl⟩ (isPreconnected_range (G 0).continuous)
        (hφr ▸ isPreconnected_range hφc)) hK.isPreconnected
      exact (hG0 0).mono (inter_subset_inter_left _ subset_union_left)
    · exact IsPreconnected.union' (hG0 s) (isPreconnected_range (G s).continuous) hK.isPreconnected
  have hA : IsPreconnected (W \ B) := by
    have : W \ B = ⋃ k, P k := by
      rw [h.sdiff_eq]
      ext y
      simp only [mem_union, mem_iUnion, P, Sum.exists, Option.exists, Sum.elim_inl, Sum.elim_inr,
        Option.elim]
      tauto
    rw [this]
    refine isPreconnected_iUnion ⟨K (x₁, 0), mem_iInter.2 ?_⟩ hP
    rintro ((_ | i) | (_ | s)) <;> simp [P]
  have hB : IsPreconnected B := by
    obtain ⟨e⟩ := h.nonempty_homeomorph
    have : PreconnectedSpace (ball (0 : ℂ × ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball 0 1).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.2
      ⟨e.symm.surjective.range_eq ▸ isPreconnected_range e.symm.continuous⟩
  have hne : (closure B ∩ (W \ B)).Nonempty := by
    by_contra hne
    have hsub : closure B ⊆ B := fun y hy => by_contra fun hyB => hne
      ⟨y, hy, closure_minimal h.ball_subset h.isCompact.isClosed hy, hyB⟩
    have hBc : IsCompact B := h.isCompact.of_isClosed_subset (closure_subset_iff_isClosed.1 hsub)
      h.ball_subset
    obtain ⟨e⟩ := h.nonempty_homeomorph
    have := isCompact_iff_compactSpace.1 hBc
    have := e.compactSpace
    have hb : IsCompact (ball (0 : ℂ × ℝ) 1) := isCompact_iff_compactSpace.2 this
    have h1 := hb.isClosed.closure_eq
    rw [closure_ball _ one_ne_zero] at h1
    exact absurd (h1 ▸ (show ((1 : ℂ), (0 : ℝ)) ∈ closedBall (0 : ℂ × ℝ) 1 by simp)) (by simp)
  have hunion : closure B ∪ W \ B = W := by
    refine Subset.antisymm (union_subset (closure_minimal h.ball_subset h.isCompact.isClosed)
      sdiff_subset) fun y hy => ?_
    by_cases hyB : y ∈ B
    · exact .inl (subset_closure hyB)
    · exact .inr ⟨hy, hyB⟩
  exact ⟨⟨_, h.mem_sdiff.1 (x₁, 0) |>.1⟩, hunion ▸ IsPreconnected.union' hne hB.closure hA⟩

/-- **A body cut into a ball is a weak compression body.** -/
theorem isWeakCompressionBody (h : IsBallCut bd φ W S B a l K D G)
    (hφc : Continuous φ) (hφr : range φ = bd)
    (hφi : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)))
    (hW : TopManifold.IsTopologicalManifold 3 W)
    (hbW : Subtype.val '' TopManifold.boundary 3 W = S ∪ bd)
    (hS : Surface.IsOfType S (n + 1) 0 0)
    (hcurve : (∀ i, IsEmbedding (a i) ∧ range (a i) ⊆ S) ∧
      ∀ s, IsEmbedding (l s) ∧ range (l s) ⊆ S)
    (hdisj : (Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))) ∧
      (∀ i s, Disjoint (range (a i)) (range (l s))) ∧ range (l 0) ∩ range (l 1) = {l 0 1} ∧
      l 1 1 = l 0 1)
    (hcross : ∃ c, Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) (l 0 1) c) :
    IsWeakCompressionBody bd φ n W S a l := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have hconn := h.isConnected hφc hφr (fun i => (hcurve.1 i).2) fun s => (hcurve.2 s).2
  have := isConnected_iff_connectedSpace.1 hconn
  refine
    { isCompact := h.isCompact
      isConnected := hconn
      isTopologicalManifold := hW
      boundary_eq := hbW
      disjoint_boundary := disjoint_left.2 fun x hx => disjoint_left.1 h.collar_boundary
        ⟨(⟨x, hx⟩, 1), h.collar_one ⟨x, hx⟩⟩
      subset := h.subset
      isOfType := hS
      curve_isEmbedding := hcurve
      curve_disjoint := hdisj
      crossing := hcross
      exists_disc := fun i => ?_
      exists_annuli := ?_
      surjective := h.surjective_map hW hφc hφr hφi
        (fun i => ⟨(hcurve.1 i).1.continuous, (hcurve.1 i).2⟩)
        (fun s => ⟨(hcurve.2 s).1.continuous, (hcurve.2 s).2⟩) hdisj.2.2.2
      exists_extension := h.exists_circle_extension hφc hφr hφi (fun i => (hcurve.1 i).2)
        (fun s => (hcurve.2 s).2) (fun s => (hcurve.2 s).1.continuous) hdisj.2.2.2 }
  · -- the disc continued along the collar
    have hd₀ : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(z : ℂ)‖ →
        (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z hz => by
      show _ ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
        div_self (by linarith)]
    let d : closedBall (0 : ℂ) 1 → Circle := fun z =>
      if hz : 1 / 2 ≤ ‖(z : ℂ)‖ then ⟨_, hd₀ z hz⟩ else 1
    have hd : ∀ z (hz : 1 / 2 ≤ ‖((z : closedBall (0 : ℂ) 1) : ℂ)‖), d z = ⟨_, hd₀ z hz⟩ :=
      fun z hz => dif_pos hz
    have hw : ∀ z : closedBall (0 : ℂ) 1,
        (z : ℂ) / ((max ‖(z : ℂ)‖ (1 / 2) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by
      have h0 : (0 : ℝ) < max ‖(z : ℂ)‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
        div_le_one h0]
      exact le_max_left _ _
    let aS : C(Circle, S) :=
      ⟨fun u => ⟨a i u, (hcurve.1 i).2 (mem_range_self u)⟩,
        (hcurve.1 i).1.continuous.subtype_mk _⟩
    let r : closedBall (0 : ℂ) 1 → I := fun z => projIcc 0 1 zero_le_one (2 * ‖(z : ℂ)‖ - 1)
    let D' : closedBall (0 : ℂ) 1 → M := fun z =>
      if ‖(z : ℂ)‖ ≤ 1 / 2 then D i ⟨_, hw z⟩ else K (aS (d z), r z)
    have hD' : Continuous D' := by
      refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ ?_
      · refine (Continuous.comp (D i).continuous (Continuous.subtype_mk ?_ _)).continuousOn
        refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
        exact Complex.ofReal_ne_zero.2 (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne'
      · rw [continuousOn_iff_continuous_domRestrict]
        refine (K.continuous.comp ((aS.continuous.comp (Continuous.subtype_mk ?_
          fun z : {z : closedBall (0 : ℂ) 1 | 1 / 2 ≤ ‖(z : ℂ)‖} => hd₀ z z.2)).prodMk
          (by fun_prop : Continuous fun z : {z : closedBall (0 : ℂ) 1 | 1 / 2 ≤ ‖(z : ℂ)‖} =>
            r z))).congr fun z => ?_
        · refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
          exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (by norm_num) z.2).ne'
        · obtain ⟨z, hz⟩ := z
          exact congrArg (fun u => K (aS u, r z))
            (hd z hz).symm
      · intro z hz
        show D i ⟨_, hw z⟩ = K (aS (d z), r z)
        rw [show r z = 0 from (congrArg (projIcc 0 1 zero_le_one) (by rw [hz]; norm_num)).trans
          (projIcc_left _)]
        refine h.disc_boundary i _ (d z) ?_ (aS (d z)) rfl
        rw [hd z hz.ge]
        show (z : ℂ) / ((max ‖(z : ℂ)‖ (1 / 2) : ℝ) : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
        rw [max_eq_left hz.ge]
    refine ⟨⟨D', hD'⟩, ?_, fun z u hzu => ?_⟩
    · rintro _ ⟨z, rfl⟩
      show D' z ∈ W
      simp only [D']
      split_ifs
      · exact (h.mem_sdiff.2.2.1 i _).1
      · exact (h.mem_sdiff.1 _).1
    · have h1 : ‖(z : ℂ)‖ = 1 := hzu ▸ Circle.norm_coe u
      show D' z = a i u
      simp only [D']
      rw [if_neg (by rw [h1]; norm_num), show r z = 1 from
        (congrArg (projIcc 0 1 zero_le_one) (by rw [h1]; norm_num)).trans (projIcc_right _),
        show d z = u by
          rw [hd z (by rw [h1]; norm_num)]
          exact Subtype.ext (show (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (u : ℂ) by
            rw [h1, Complex.ofReal_one, div_one, hzu])]
      exact h.collar_one (aS u)
  · let lS : ∀ s, C(Circle, S) := fun s =>
      ⟨fun u => ⟨l s u, (hcurve.2 s).2 (mem_range_self u)⟩, (hcurve.2 s).1.continuous.subtype_mk _⟩
    let p : Icc (0 : ℝ) 1 → I := fun r => projIcc 0 1 zero_le_one (1 - 2 * r)
    let q : Icc (0 : ℝ) 1 → I := fun r => projIcc 0 1 zero_le_one (2 * r - 1)
    let G' : Fin 2 → Circle × Icc (0 : ℝ) 1 → M := fun s x =>
      if (x.2 : ℝ) ≤ 1 / 2 then K (lS s x.1, p x.2) else G s (x.1, q x.2)
    have hG' : ∀ s, Continuous (G' s) := fun s => by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
      intro x hx
      show K (lS s x.1, p x.2) = G s (x.1, q x.2)
      rw [show p x.2 = 0 from (congrArg (projIcc 0 1 zero_le_one) (by rw [hx]; norm_num)).trans
          (projIcc_left _),
        show q x.2 = 0 from (congrArg (projIcc 0 1 zero_le_one) (by rw [hx]; norm_num)).trans
          (projIcc_left _)]
      exact (h.annulus_zero s x.1 (lS s x.1) rfl).symm
    refine ⟨fun s => ⟨G' s, hG' s⟩, fun s => ⟨?_, fun u => ?_, fun t => ?_⟩, fun r => ?_⟩
    · rintro _ ⟨x, rfl⟩
      show G' s x ∈ W
      simp only [G']
      split_ifs
      · exact (h.mem_sdiff.1 _).1
      · exact (h.mem_sdiff.2.2.2 s _).1
    · show G' s (u, 0) = l s u
      simp only [G']
      rw [if_pos (by norm_num), show p 0 = 1 from
        (congrArg (projIcc 0 1 zero_le_one) (by norm_num)).trans (projIcc_right _)]
      exact h.collar_one (lS s u)
    · show G' s (Circle.exp (2 * π * t), 1) = φ (axisPoint s t)
      simp only [G']
      rw [if_neg (by norm_num), show q 1 = 1 from
        (congrArg (projIcc 0 1 zero_le_one) (by norm_num)).trans (projIcc_right _)]
      exact h.annulus_one s t
    · show G' 0 (1, r) = G' 1 (1, r)
      simp only [G']
      rw [show lS 0 1 = lS 1 1 from Subtype.ext hdisj.2.2.2.symm]
      split_ifs
      · rfl
      · exact (h.annulus_meet _ _).2 ⟨rfl, rfl, rfl⟩

end FloerTheory.BorderedUniqueness.IsBallCut

end
