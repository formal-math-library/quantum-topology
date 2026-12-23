/-
The Heegaard diagram of a surgery on a framed zero-sphere.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedMoves
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.HandleLevel
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.MirrorBalls
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.NeckSides
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.NeckSplitting
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.NeckSurface
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.PlacedSplitting

/-!
# The diagram of a one-handle

The surgery on a framed zero-sphere is done at two balls next to a point of a Heegaard surface, one
half of each on either side.  The surface of the result is the connected sum with a torus, and the
two new circles are the equator of the neck, moved off itself.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_isNearHandle_isBasedDiagramOf`: the result of the
  surgery has the diagram of a one-handle.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InvolutiveCobordism

open Canon Canon.BirthModel Bridge Bridge.Stable FloerAnalysis FloerAnalysis.MOV RibbonDiagrams
open FloerAnalysis.Stab FloerAnalysis.OneHandle

/-- Joined systems on a surface in a set bound discs in that set together. -/
theorem boundsDiscIn_of_systemsJoined {M : Canon.ClosedOrientedManifold 3} {A : Set M.carrier}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
    {e : S → M.carrier} (he : IsEmbedding e) (heA : ∀ x, e x ∈ A) {avoid : Set S}
    {γ γ' : Fin n → Circle → S} (h : SystemsJoined avoid γ γ')
    (hd : ∀ i, BoundsDiscIn A (e ∘ γ i)) : ∀ i, BoundsDiscIn A (e ∘ γ' i) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  induction h with
  | refl => exact hd
  | @tail b c hb hs ih =>
    intro j
    rcases hs.2.2 with hi | ⟨σ, i, l, hil, hl, W, P, hW, hsub, hinj, hP, hdd, -, hdis, hbd⟩
    · exact exists_disc_of_isSmoothCircleIsotopy he (fun x _ => heA x)
        (fun i => (hs.1.isSmoothEmbedding i).isEmbedding)
        (fun i => (hs.2.1.isSmoothEmbedding i).isEmbedding.continuous) hi ih j
    · have key := (BP.discs_and_shadows_of_handleslide (R := (∅ : Set M.carrier)) isClosed_empty
        he heA (fun i => (hs.1.isSmoothEmbedding i).isEmbedding)
        (fun i => (hs.2.1.isSmoothEmbedding i).isEmbedding.continuous)
        ⟨σ, i, l, hil, hl, W, P, hW, hsub, hinj, hP, hdd, by simp, hdis, hbd⟩
        (fun i => by rw [sdiff_empty]; exact ih i)).1 j
      rw [sdiff_empty] at key
      exact key

/-- **The diagram of a one-handle.**  The result of a surgery on a framed zero-sphere in a connected
manifold has the diagram of a one-handle on each diagram of the manifold. -/
theorem exists_isNearHandle_isBasedDiagramOf {M N : BordismB.ClosedOrientedManifold 3}
    (h : IsOneHandleSurgery M N) {D : PointedDiagram} (hD : IsBasedDiagramOf M D) :
    ∃ E, IsNearHandle D E ∧ IsBasedDiagramOf N E := by
  have hk := hD.2.1
  have : ConnectedSpace M.carrier := hD.1
  have : ConnectedSpace N.carrier := h.1
  have : ConnectedSpace M.toOther.carrier := hD.1
  have : ConnectedSpace N.toOther.carrier := h.1
  have := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  obtain ⟨c, hc, hdis, -, hm⟩ := exists_nearCoordinates D (⟨0, by omega⟩ : Fin D.k)
    isClosed_empty (empty_disjoint _)
  rw [union_empty] at hm
  obtain ⟨f, k, X, c₀, a₀, j, e, hf, hs, hgen, hpl, hflat, he, hqe, heq, ha₀, hlin⟩ :=
    exists_isPlaced_isSplitting hD (c.point 0)
  -- the chart off the circles and the basepoint
  set T : Set D.Surface := Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w
    with hT
  have hTc : IsCompact T := ((isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
    (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)).union
      (finite_range D.w).isClosed |>.isCompact
  have hqT : c.point 0 ∉ T := disjoint_left.1 hdis (c.point_mem 0)
  have hjT : IsClosed (j '' T) := (hTc.image hpl.contMDiff.continuous).isClosed
  set e₁ := e.restrOpen (j '' T)ᶜ hjT.isOpen_compl
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.toOther.carrier :=
    e₁.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
  have hqe₁ : j (c.point 0) ∈ e₁.source :=
    ⟨hqe, fun ⟨x, hx, hxq⟩ => hqT (hpl.isEmbedding.injective hxq ▸ hx)⟩
  have heq₁ : e₁ (j (c.point 0)) = 0 := heq
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (e₁.open_target.mem_nhds (heq₁ ▸ e₁.map_source hqe₁))
  set d : ℝ := r / 4 with hd
  have hd0 : 0 < d := by linarith
  have ht : closedBall 0 (4 * d) ⊆ e₁.target := by rwa [hd, mul_div_cancel₀ r (by norm_num)]
  obtain ⟨ρ, hρ, i, G, hneck, hor⟩ := exists_isNeck_mirrorBalls h (e := e₁) he₁ hd0
    ((closedBall_subset_closedBall (by linarith)).trans ht)
  -- the side with half of the neck
  have hbs : ∀ b, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      mirrorBalls e₁ d ρ b y ∈ e₁.source ∧ e₁ (mirrorBalls e₁ d ρ b y) 0 = ρ * y 0 :=
    fun b y hy => by
      set v : EuclideanSpace ℝ (Fin 3) :=
        !₂[ρ * y 0, bif b then d + ρ * y 1 else -(d + ρ * y 1), ρ * y 2] with hv
      have hvt : v ∈ e₁.target := ht (mem_closedBall_zero_iff.2 ?_)
      · refine ⟨e₁.map_target hvt, ?_⟩
        show e₁ (e₁.symm v) 0 = _
        rw [e₁.right_inv hvt]
        rfl
      · have h1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
        have h2 : ‖y‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg y) h1 two_ne_zero
        have h3 : |y 1| ≤ 1 := (PiLp.norm_apply_le y 1).trans h1.le
        have h4 : ‖v‖ ^ 2 = ρ ^ 2 * ‖y‖ ^ 2 + d ^ 2 + 2 * d * ρ * y 1 := by
          rw [hv, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          cases b <;> simp [Fin.sum_univ_three] <;> ring
        refine le_of_sq_le_sq ?_ (by linarith)
        have h5 : ρ * y 1 ≤ ρ := by nlinarith [(abs_le.1 h3).2, hρ.1]
        have h6 : ρ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hρ.1.le (by linarith [hρ.2]) 2
        nlinarith [hρ.1, hρ.2, mul_le_mul_of_nonneg_left h5 hd0.le]
  have hb : ∀ b, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f (mirrorBalls e₁ d ρ b y) = a₀ * ρ * y 0 + c₀ ∧
        k (mirrorBalls e₁ d ρ b y) = a₀ * ρ * y 0 := fun b y hy => by
    obtain ⟨hb1, hb0⟩ := hbs b y hy
    obtain ⟨h1, h2⟩ := hlin _ hb1.1
    have h3 : e (mirrorBalls e₁ d ρ b y) 0 = ρ * y 0 := hb0
    exact ⟨by rw [h1, h3]; ring, by rw [h2, h3]; ring⟩
  obtain ⟨f', hf', hgen', hV⟩ := exists_isSplittingSet_of_isNeck hneck (mul_pos ha₀ hρ.1) hf hs hb
  set V : Set N.toOther.carrier := {x | (x ∉ G '' ({0} ×ˢ univ) ∧ k (i x) < 0) ∨
    ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x = G (0, v) ∧ v.1 0 < 0} with hVdef
  obtain ⟨H, m, hm', hHg⟩ := IsSplittingSet.exists_middleSurface (M := N.toOther) hf' hV
  set N' : SplittingNode N.toOther := ⟨H, m⟩
  have hVN : IsFlowMovable 3 N'.middle.lowSide V := IsFlowMovable.symm hm'
  have hside : IsSide V := ⟨N', hVN⟩
  obtain ⟨S, i₁, i₂, i₃, i₄, j', hS, hemb, hsm, himm, hr', hor'⟩ := exists_surface hVN
  have := hS.compactSpace
  have heU : ∀ x ∈ e₁.source, x ∈ {x | k x < 0} ↔ e₁ x 0 < 0 := fun x hx => by
    rw [mem_ofPred_eq, (hlin x hx.1).2]
    show a₀ * e x 0 < 0 ↔ e x 0 < 0
    constructor <;> intro h <;> nlinarith
  obtain ⟨q, φ, a, b, x₀, hq, hsrc, htgt, hφ, hφ', hφo, hae, hbe, haG, hab, hX, hba, hfix⟩ :=
    exists_neckIdentification hflat he₁ heU hd0 hρ ht hneck hor hpl.isEmbedding
      hpl.contMDiff hpl.injective_mfderiv hpl.range_eq hpl.oriented hemb hsm himm rfl hr' hor'
  obtain rfl : q = c.point 0 := hpl.isEmbedding.injective (by
    rw [hq, ← heq₁]
    exact e₁.left_inv hqe₁)
  have hsrc' : ∀ x, x ≠ c.point 0 → x ∈ φ.source := fun x hx => hsrc ▸ hx
  have hTq : ∀ x ∈ T, x ≠ c.point 0 := fun x hx h => hqT (h ▸ hx)
  have hlq : ∀ i u, D.lower i u ≠ c.point 0 := fun i u =>
    hTq _ (.inl (.inl (mem_iUnion.2 ⟨i, u, rfl⟩)))
  have huq : ∀ i u, D.upper i u ≠ c.point 0 := fun i u =>
    hTq _ (.inl (.inr (mem_iUnion.2 ⟨i, u, rfl⟩)))
  have hwq : ∀ m, D.w m ≠ c.point 0 := fun m => hTq _ (.inr ⟨m, rfl⟩)
  have hqc : c.point 0 ∉
      (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w := by
    simp only [mem_union, mem_iUnion, mem_range, not_or, not_exists]
    exact ⟨⟨hlq, huq⟩, hwq⟩
  -- the stabilised diagram on the surface
  have := hemb.t2Space
  let lo : Fin (D.d + 1) → Circle → S := Fin.cons a fun i => φ ∘ D.lower i
  let up : Fin (D.d + 1) → Circle → S := Fin.cons b fun j => φ ∘ D.upper j
  have hlo : INV.IsPointedFamily (φ ∘ D.w) lo := isPointedFamily_stabilised hφ hφo hsrc htgt hae
    hba (INV.isPointedFamily_lower D) (fun hm => hqc (.inl (.inl hm))) hwq
  have hup : INV.IsPointedFamily (φ ∘ D.w) up := isPointedFamily_stabilised hφ hφo hsrc
    (B := range a) (by rw [htgt, union_comm]) hbe
    (by
      rw [htgt, union_comm]
      exact sdiff_subset_closure_compl hae.contMDiff
        (isCompact_range hbe.contMDiff.continuous).isClosed)
    (INV.isPointedFamily_upper D) (fun hm => hqc (.inl (.inr hm))) hwq
  let Q : PointedDiagram :=
    { genus := D.genus + 1
      k := D.k
      d := D.d + 1
      d_add_one := by have := D.d_add_one; omega
      d_pos := Nat.succ_pos _
      Surface := S
      isOfType := by
        have h1 : (N'.genus : ℤ) = H.toLinearZeroFlow.genus := SplittingNode.coe_genus _
        have h2 : N'.genus = D.genus + 1 := by omega
        rw [← h2]
        exact hS
      lower := lo
      upper := up
      w := φ ∘ D.w
      lower_isSmoothEmbedding := hlo.isSmoothEmbedding
      upper_isSmoothEmbedding := hup.isSmoothEmbedding
      lower_disjoint := hlo.disjoint
      upper_disjoint := hup.disjoint
      transverse := crosses_stabilised hφ hφo htgt hX
        (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
        (fun j => (D.upper_isSmoothEmbedding j).contMDiff) (fun i u => hsrc' _ (hlq i u))
        (fun j u => hsrc' _ (huq j u)) D.transverse
      w_injective := fun m m' hmm =>
        D.w_injective (φ.injOn (hsrc' _ (hwq m)) (hsrc' _ (hwq m')) hmm)
      w_notMem := fun m h => h.elim (hlo.notMem m) (hup.notMem m)
      lower_component := hlo.component
      upper_component := hup.component }
  have hlor : range (range ∘ lo) = insert (range a) (range fun i => range (φ ∘ D.lower i)) := by
    rw [Fin.comp_cons]
    exact Fin.range_cons _ _
  have hupr : range (range ∘ up) = insert (range b) (range fun j => range (φ ∘ D.upper j)) := by
    rw [Fin.comp_cons]
    exact Fin.range_cons _ _
  have hmap : D.IsStabilisationMap Q (c.point 0) φ :=
    ⟨0, 0, x₀, hqc, hab, hsrc, htgt, hφ, hφ', hφo, hlor, hupr⟩
  obtain ⟨Φ, hΦ, hΦold⟩ := exists_isPointedDiffeomorphism_modelDiagram (hc := hc) (hdis := hdis)
    hmap (range_comp φ D.w).symm _ hm hm
  have hkE : (oneHandleDiagram D c hc hdis).k = 1 := hk
  have hkQ : Q.k = 1 := hk
  have hwΦ : Φ '' range (oneHandleDiagram D c hc hdis).w = range Q.w := hΦ.2.2.2
  let E : PointedDiagram := RibbonDiagrams.carriedDiagram (D := oneHandleDiagram D c hc hdis)
    (D' := Q) hkE hkQ rfl Φ hwΦ
  have hlevel : AreLevel (oneHandleDiagram D c hc hdis) E :=
    areLevel_of_isPointedDiffeomorphism hkE hkQ (φ := Φ) ⟨hΦ.1, rfl, rfl, hwΦ⟩
  -- the circles bound discs
  have hVA : ∀ x, j' x ∈ closure V := fun x => frontier_subset_closure (hr' ▸ mem_range_self x)
  have hVo : IsOpen V := by
    obtain ⟨X', h', hs', hh'⟩ := hV
    rw [← hh']
    exact isOpen_lt hs'.cut.contMDiff.continuous continuous_const
  have hVB : ∀ x, j' x ∈ Vᶜ := fun x hx =>
    (hr' ▸ mem_range_self x : j' x ∈ frontier V).2 (hVo.interior_eq.symm ▸ hx)
  have hneckV := fun (γ : Circle → D.Surface) (hγ : range γ ⊆ T) =>
    boundsDiscIn_neck (γ := j ∘ γ) (γ' := j' ∘ φ ∘ γ) hneck hs.cut.contMDiff.continuous
      (mul_pos ha₀ hρ.1) (fun b y hy => (hb b y hy).2) (fun x => mem_closure_of_isSplitting hs)
      (V := V) (fun x => Iff.rfl) (fun u b hu => by
        obtain ⟨y, hy, hyu⟩ := hu
        have hs : j (γ u) ∈ e₁.source := by
          rw [show j (γ u) = mirrorBalls e₁ d ρ b y from hyu.symm]
          exact (hbs b y hy).1
        exact hs.2 ⟨γ u, hγ ⟨u, rfl⟩, rfl⟩)
      fun u => (hfix (γ u) fun hu => absurd ⟨γ u, hγ ⟨u, rfl⟩, rfl⟩ hu.2).2
  have hΦT : ∀ x ∈ T, Φ (oldMap c x) = φ x := fun x hx => by
    have h1 : x ∉ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ
        (D.w ⟨0, by omega⟩) \ range D.w := fun h1 => hx.elim
      (fun h2 => connectedComponentIn_subset _ _ h1.1 (iUnion_union_distrib _ _ ▸ h2)) h1.2
    exact hΦold x h1
  have hlT : ∀ i, range (D.lower i) ⊆ T := fun i x hx => .inl (.inl (mem_iUnion.2 ⟨i, hx⟩))
  have huT : ∀ i, range (D.upper i) ⊆ T := fun i x hx => .inl (.inr (mem_iUnion.2 ⟨i, hx⟩))
  -- the new lower circle is the equator
  have hlast : (modelDiagram D c hc hdis).lower (Fin.last D.d) = newMap c ∘ torusLower :=
    Fin.snoc_last (n := D.d) (α := fun _ => Circle → ModelSurface c) (newMap c ∘ torusLower)
      fun i => oldMap c ∘ D.lower i
  have hnew : range (Φ ∘ newMap c ∘ torusLower) = range a := by
    have h1 : range (Φ ∘ newMap c ∘ torusLower) ∈ range (range ∘ lo) := by
      rw [← hΦ.2.1]
      exact ⟨Fin.last D.d, congrArg (fun g => range (Φ ∘ g)) hlast⟩
    rw [hlor] at h1
    refine h1.resolve_right ?_
    rintro ⟨i, hi⟩
    have h2 : Disjoint (range ((modelDiagram D c hc hdis).lower i.castSucc))
        (range ((modelDiagram D c hc hdis).lower (Fin.last D.d))) :=
      (modelDiagram D c hc hdis).lower_disjoint (Fin.castSucc_lt_last i).ne
    have h3 : (modelDiagram D c hc hdis).lower i.castSucc = oldMap c ∘ D.lower i :=
      Fin.snoc_castSucc (n := D.d) (α := fun _ => Circle → ModelSurface c) (newMap c ∘ torusLower)
        (fun i => oldMap c ∘ D.lower i) i
    rw [h3, hlast] at h2
    obtain ⟨u, hu⟩ := hi.le (mem_range_self (1 : Circle))
    refine disjoint_left.1 h2 ⟨1, rfl⟩ ⟨u, Φ.injective ?_⟩
    exact hu.trans (hΦT _ (hlT i ⟨1, rfl⟩)).symm
  have hdisc : ∀ (A : Set N.toOther.carrier), BoundsDiscIn A (j' ∘ a) →
      ∀ γ : Fin D.d → Circle → D.Surface, (∀ i, range (γ i) ⊆ T) →
      (∀ i, BoundsDiscIn A (j' ∘ φ ∘ γ i)) →
      ∀ i, BoundsDiscIn A (j' ∘ Φ ∘ modelCircles D c γ torusLower i) := by
    intro A ha γ hγ hd i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [show modelCircles D c γ torusLower (Fin.last D.d) = newMap c ∘ torusLower from
        Fin.snoc_last (α := fun _ => Circle → ModelSurface c) _ _]
      refine exists_disc_of_range_eq (hemb.comp hae.isEmbedding) ?_ ?_ ha
      · have h1 := ((modelDiagram D c hc hdis).lower_isSmoothEmbedding
          (Fin.last D.d)).contMDiff.continuous
        rw [hlast] at h1
        exact hsm.continuous.comp (Φ.continuous.comp h1)
      · rw [range_comp j' a, ← hnew, ← range_comp]
        exact subset_rfl
    · rw [show modelCircles D c γ torusLower i.castSucc = oldMap c ∘ γ i from
        Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) _ _ _]
      have h1 : (fun u => j' (Φ (oldMap c (γ i u)))) = j' ∘ φ ∘ γ i :=
        funext fun u => congrArg j' (hΦT _ (hγ i ⟨u, rfl⟩))
      exact (congrArg (MOV.BoundsDiscIn A) h1).mpr (hd i)
  -- it bounds the half spheres
  have hcirc : ∀ u : Circle, ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      v.1 = !₂[0, (u : ℂ).re, (u : ℂ).im] := fun u => ⟨⟨_, by
    have h1 : ‖(u : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_three, sq] using h1⟩, rfl⟩
  have hequator : ∀ σ : ℝ, σ ^ 2 = 1 → ∃ F : C(closedBall (0 : ℂ) 1, N.toOther.carrier),
      (∀ ζ, ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F ζ = G (0, v) ∧ 0 ≤ σ * v.1 0 ∧
        (‖(ζ : ℂ)‖ < 1 → 0 < σ * v.1 0)) ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = j' (a u) := by
    intro σ hσ
    obtain ⟨F, h1, h2⟩ := exists_disc_equator hneck hσ
    refine ⟨F, h1, fun ζ u hu => ?_⟩
    obtain ⟨v, hv⟩ := hcirc u
    exact (h2 ζ v (hu ▸ hv)).trans (haG u v hv).symm
  have haA : BoundsDiscIn (closure V) (j' ∘ a) := by
    obtain ⟨F, h1, h2⟩ := hequator (-1) (by norm_num)
    refine ⟨F, range_subset_iff.2 fun ζ => ?_, h2⟩
    rcases (mem_closedBall_zero_iff.1 ζ.2).lt_or_eq with h3 | h3
    · obtain ⟨v, hv, -, hv0⟩ := h1 ζ
      exact subset_closure (.inr ⟨v, hv, by linarith [hv0 h3]⟩)
    · rw [h2 ζ ⟨ζ, mem_sphere_zero_iff_norm.2 h3⟩ rfl]
      exact hVA _
  have haB : BoundsDiscIn Vᶜ (j' ∘ a) := by
    obtain ⟨F, h1, h2⟩ := hequator 1 (by norm_num)
    refine ⟨F, range_subset_iff.2 fun ζ => ?_, h2⟩
    obtain ⟨v, hv, hv0, -⟩ := h1 ζ
    rintro (⟨h3, -⟩ | ⟨v', h3, h4⟩)
    · exact h3 ⟨(0, v), ⟨rfl, trivial⟩, hv.symm⟩
    · have h5 := hneck.injOn_neck (show ((0 : ℝ), v) ∈ Ioo (-1 : ℝ) 1 ×ˢ univ from
        ⟨by norm_num, trivial⟩) (show ((0 : ℝ), v') ∈ Ioo (-1 : ℝ) 1 ×ˢ univ from
        ⟨by norm_num, trivial⟩) (hv.symm.trans h3)
      have h6 : v = v' := congrArg Prod.snd h5
      rw [h6] at hv0
      linarith
  have hplE : IsPlaced (M := N.toOther) E ∅ V j' :=
    { isEmbedding := hemb
      contMDiff := hsm
      injective_mfderiv := himm
      range_eq := hr'
      oriented := hor'
      lower_null := fun i => by
        rw [sdiff_empty]
        exact hdisc _ haA D.lower hlT (fun i => (hneckV _ (hlT i)).1 (by
          have := hpl.lower_null i
          rwa [sdiff_empty] at this)) i
      upper_null := fun i => by
        rw [sdiff_empty]
        have h1 := hdisc _ haB D.upper huT fun i => (hneckV _ (huT i)).2 (by
          have := hpl.upper_null i
          rwa [sdiff_empty] at this)
        have h2 := (systemsJoined_handleUpper (D := D) hk hc
          (hdis.mono_right subset_union_right).symm (isSystem_upper hk fun i =>
            disjoint_left.2 fun x hx hc => disjoint_left.1 hdis hc (huT i hx))).map Φ
        exact boundsDiscIn_of_systemsJoined hemb hVB h2 h1 i }
  exact ⟨E, ⟨c, hc, hdis, _, hm, hlevel⟩, isBasedDiagramOf_diagram (M := N)
    { diagram := E, k_eq_one := hkQ, side := V, isOpen_side := hVo, map := j', placed := hplE }
    hside⟩

end FurtherProofs.InvolutiveCobordism
