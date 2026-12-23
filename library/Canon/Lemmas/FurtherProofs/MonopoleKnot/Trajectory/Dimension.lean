/-
The dimension of the moduli space at a flow line without obstructions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Variations

/-!
# The dimension of the moduli space at a flow line

At a flow line between non-degenerate monopoles without obstructions the moduli space has a
dimension: the spectral flow of the extended Hessians from one end to the other.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowLine.hasDimension_iff`: the theorem.
* `FurtherProofs.MonopoleKnot.IsFlowLine.boundedFlow_pos`: the dimension is positive if the flow
  line moves.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Filter Module
open FarTopology.InstantonClosed (FrameFields boundedFlow diracL isFrameChange_one)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- **The length of a basis modulo a subspace** of a set of vectors is the dimension of its span. -/
theorem finrank_span_mkQ_image {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Submodule ℝ V}
    {W : Set V} {n : ℕ} {v : Fin n → V} (hv : ∀ i, v i ∈ W)
    (h : ∀ w ∈ W, ∃! a : Fin n → ℝ, w - ∑ i, a i • v i ∈ G) :
    finrank ℝ (Submodule.span ℝ (G.mkQ '' W)) = n := by
  have h1 : ∀ a : Fin n → ℝ, G.mkQ (∑ i, a i • v i) = ∑ i, a i • G.mkQ (v i) := fun a => by
    simp only [map_sum, map_smul]
  have h2 : Submodule.span ℝ (range fun i => G.mkQ (v i)) = Submodule.span ℝ (G.mkQ '' W) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact mem_image_of_mem _ (hv i)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, ha, -⟩ := h w hw
      have h3 : G.mkQ w = _ := ((Submodule.Quotient.eq G).2 ha).trans (h1 a)
      rw [SetLike.mem_coe, h3]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : LinearIndependent ℝ fun i => G.mkQ (v i) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h3 : ∑ i, c i • v i ∈ G := (Submodule.Quotient.mk_eq_zero G).1 ((h1 c).trans hc)
    have h4 := (h _ (hv i)).unique (y₁ := Pi.single i 1) (y₂ := Pi.single i 1 - c) ?_ ?_
    · exact congrFun (sub_eq_self.1 h4.symm) i
    · simp [Pi.single_apply]
    · simpa [Pi.single_apply, sub_smul] using h3
  rw [← h2, finrank_span_eq_card h3, Fintype.card_fin]

/-- Linear combinations of solutions of a homogeneous equation on paths. -/
theorem solvesPath_sum_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {K : ℝ → End ℝ S} {n : ℕ} {b : Fin n → ℝ → S}
    (h : ∀ i, InstantonKnot.SolvesPath T K 0 (b i)) (a : Fin n → ℝ) :
    InstantonKnot.SolvesPath T K 0 (∑ i, a i • b i) :=
  Finset.sum_induction _ (InstantonKnot.SolvesPath T K 0)
    (fun _ _ h h' => by simpa only [add_zero] using h.add h')
    (fun t => by
      simp only [Pi.zero_apply, map_zero, add_zero, sub_zero]
      exact hasDerivAt_const t _)
    fun i _ => by simpa only [smul_zero] using (h i).smul (a i)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A path of pairs without velocity is constant. -/
theorem eq_of_timeDeriv_eq_zero {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (h : ∀ t, timeDeriv 1 z t = 0) (t : ℝ) : z t = z 0 := by
  have h1 := fun s y => hasDerivAt_timeDeriv hz s y
  simp only [h] at h1
  exact Prod.ext
    (funext fun y => is_const_of_deriv_eq_zero (fun s => (h1 s y).1.differentiableAt)
      (fun s => (h1 s y).1.deriv) t 0)
    (funext fun y => is_const_of_deriv_eq_zero (fun s => (h1 s y).2.differentiableAt)
      (fun s => (h1 s y).2.deriv) t 0)

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}

variable (e u) in
/-- The variation at the pair `x` of a section and a function. -/
def variationMap (x : MonopoleFloer.Field Y) :
    FrameFields e.isFrame SpinorPair × FrameFields e.isFrame ℝ →ₗ[ℝ] MonopoleFloer.Field Y where
  toFun p := (extendedSection.symm ⇑p.1).2 + orbitDirection e.isFrame u x ⇑p.2
  map_add' p p' := by
    have h := orbitDirection_add_smul (e := e) (u := u) (x := x) p.2.contMDiff p'.2.contMDiff 1
    rw [one_smul, one_smul] at h
    rw [Prod.fst_add, Prod.snd_add, FrameFields.coe_add, FrameFields.coe_add, h, map_add,
      Prod.snd_add]
    abel
  map_smul' c p := by
    have h := orbitDirection_add_smul (e := e) (u := u) (x := x)
      (0 : FrameFields e.isFrame ℝ).contMDiff p.2.contMDiff c
    rw [FrameFields.coe_zero, zero_add, orbitDirection_zero, zero_add] at h
    rw [Prod.smul_fst, Prod.smul_snd, FrameFields.coe_smul, FrameFields.coe_smul, h, map_smul,
      Prod.smul_snd, RingHom.id_apply, smul_add]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The variation of a function is its gauge direction. -/
theorem variationMap_zero (x : MonopoleFloer.Field Y) (g : FrameFields e.isFrame ℝ) :
    variationMap e u x (0, g) = orbitDirection e.isFrame u x g :=
  (congrArg (· + _) (congrArg Prod.snd (map_zero extendedSection.symm))).trans (zero_add _)

variable [T2Space Y] [ConnectedSpace Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
  (hz : IsFlowLine e.isFrame u q x y z)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hq : IsTame e.isFrame u q)
  (hx : IsMonopole e.isFrame u q x ∧ IsNondegenerate e.isFrame u q (blowUp e.toFun x))
  (hy : IsMonopole e.isFrame u q y ∧ IsNondegenerate e.isFrame u q (blowUp e.toFun y))
include hu hu0 hx hy

/-- **A basis of the solutions** of the extended equation gives the dimension of the moduli
space. -/
theorem IsFlowLine.hasDimension_of_basis {n : ℕ} {b : Fin n → ℝ → FrameFields e.isFrame SpinorPair}
    {r : ℝ} (hr : 0 < r) (hb : ∀ i, b i ∈ InstantonKnot.weightedPaths hT (-r) r ∧
      InstantonKnot.SolvesPath (freeOperator hn) (fun t => pairTerm hn hq.isSmoothMap
        (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) 0 (b i))
    (hb' : ∀ r > 0, ∀ v ∈ InstantonKnot.weightedPaths hT (-r) r,
      InstantonKnot.SolvesPath (freeOperator hn) (fun t => pairTerm hn hq.isSmoothMap
        (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) 0 v →
          ∃! a : Fin n → ℝ, v = ∑ i, a i • b i) :
    HasDimension e.isFrame u q (fun t => blowUp e.toFun (z t)) n := by
  have h00 : extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair) = 0 := map_zero _
  choose F hF hFd hFdec hFflow using fun i =>
    exists_decaysBetween_of_solvesPath hu hu0 hq hx.1 hy.1 hz hr (hb i).1 (hb i).2
  set f : Fin n → ℝ → FrameFields e.isFrame ℝ := fun i t =>
    .mk e.isFrame (F i t) (FarTopology.InstantonClosed.contMDiff_slice (hF i) t)
  rw [MonopoleKnot.hasDimension_iff hu hu0 hq hz hx.1 hy.1]
  refine ⟨fun i t => variationMap e u (z t) (b i t, f i t), fun i => ⟨hFdec i, (hFflow i).trans
    (funext fun t => congrArg Prod.snd h00)⟩, fun w hw hw0 => ?_⟩
  obtain ⟨r', hr', v, hv, hs, G, hG, hGd, hwv⟩ :=
    hz.exists_solution hu hu0 (hT := hT) hq hx hy hw hw0
  obtain ⟨a, ha, -⟩ := hb' r' hr' v hv hs
  -- linear combinations
  let ev (y : Y) : FrameFields e.isFrame ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g => g y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ξ (y : Y) : FrameFields e.isFrame SpinorPair →ₗ[ℝ] ℝ :=
    { toFun := fun v => (extendedSection.symm ⇑v).1 y
      map_add' := fun v w => congrFun (congrArg Prod.fst (map_add extendedSection.symm ⇑v ⇑w)) y
      map_smul' := fun c v => congrFun (congrArg Prod.fst (map_smul extendedSection.symm c ⇑v)) y }
  have hsum : ∀ (c : Fin n → ℝ) (g : FrameFields e.isFrame ℝ) (t : ℝ),
      ∑ i, c i • variationMap e u (z t) (b i t, f i t) + orbitDirection e.isFrame u (z t) g =
        variationMap e u (z t) ((∑ i, c i • b i) t, ∑ i, c i • f i t + g) := fun c g t => by
    have h1 : ((∑ i, c i • b i) t, ∑ i, c i • f i t + g) = ∑ i, c i • (b i t, f i t) + (0, g) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    rw [h1, map_add, map_sum, variationMap_zero]
    simp only [map_smul]
  have hval : ∀ (c : Fin n → ℝ) (g : FrameFields e.isFrame ℝ) (t : ℝ) (y : Y),
      (∑ i, c i • f i t + g) y = ∑ i, c i * F i t y + g y := fun c g t y => by
    refine (map_add (ev y) _ g).trans (congrArg (· + g y) ?_)
    simp only [map_sum, map_smul]
    rfl
  have hprim : ∀ (c : Fin n → ℝ) (g : FrameFields e.isFrame ℝ) (t : ℝ) (y : Y),
      HasDerivAt (fun s => (∑ i, c i • f i s + g) y) (ξ y ((∑ i, c i • b i) t)) t :=
    fun c g t y => by
      have h1 := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (hFd i t y).const_mul (c i)).add_const (g y)
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => hval c g s y)
      simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
      rfl
  set g₀ : FrameFields e.isFrame ℝ :=
    .mk e.isFrame (G 0) (FarTopology.InstantonClosed.contMDiff_slice hG 0) - ∑ i, a i • f i 0
  have hG0 : ∀ t, ⇑(∑ i, a i • f i t + g₀) = G t := fun t => funext fun y => by
    have h1 : ∀ s, HasDerivAt (fun s => (∑ i, a i • f i s + g₀) y - G s y) 0 s := fun s => by
      refine ((hprim a g₀ s y).sub (hGd s y)).congr_deriv ?_
      rw [← ha]
      exact sub_self _
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv)
      t 0
    refine sub_eq_zero.1 (h2.trans ?_)
    simp only [g₀, add_sub_cancel]
    exact sub_self _
  have hwa : ∀ t, w t = ∑ i, a i • variationMap e u (z t) (b i t, f i t) +
      orbitDirection e.isFrame u (z t) g₀ := fun t => by
    rw [hsum, ← ha, hwv, ← hG0]
    rfl
  refine ⟨a, ⟨g₀, g₀.contMDiff, hwa⟩, fun a' ⟨g', hg', ha'⟩ => ?_⟩
  set g₁ : FrameFields e.isFrame ℝ := .mk e.isFrame g' hg' - g₀
  have h1 : ∀ t, variationMap e u (z t)
      ((∑ i, (a' - a) i • b i) t, ∑ i, (a' - a) i • f i t + g₁) = 0 := fun t => by
    have h2 : ((∑ i, (a' - a) i • b i) t, ∑ i, (a' - a) i • f i t + g₁) =
        ((∑ i, a' i • b i) t, ∑ i, a' i • f i t + .mk e.isFrame g' hg') -
          ((∑ i, a i • b i) t, ∑ i, a i • f i t + g₀) :=
      Prod.ext (by simp [sub_smul]) (by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Prod.snd_sub, g₁]
        abel)
    rw [h2, map_sub, ← hsum, ← hsum, ← hwa]
    exact sub_eq_zero.2 (ha' t).symm
  have h2 : ∑ i, (a' - a) i • b i = 0 := hz.eq_zero_of_add_orbitDirection_eq_zero hu hu0 hq hx.1
    hy.1 hr (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i).1)
    (solvesPath_sum_smul (fun i => (hb i).2) _) (F := fun t => ∑ i, (a' - a) i • f i t + g₁)
    (((contMDiff_finsetSum fun i _ => contMDiff_const.mul (hF i)).add
      (g₁.contMDiff.comp contMDiff_snd)).congr fun p => hval _ g₁ p.1 p.2) (hprim _ _) h1
        fun t => by simp
  have h3 := (hb' r hr 0 (zero_mem _) (by
    simpa using solvesPath_sum_smul (fun i => (hb i).2) 0)).unique h2.symm (y₂ := 0) (by simp)
  exact sub_eq_zero.1 h3

omit [ConnectedSpace Y] in
include hz hq in
/-- The dimension of the moduli space is unique. -/
theorem IsFlowLine.hasDimension_unique {n m : ℕ}
    (hn : HasDimension e.isFrame u q (fun t => blowUp e.toFun (z t)) n)
    (hm : HasDimension e.isFrame u q (fun t => blowUp e.toFun (z t)) m) : n = m := by
  set W : Set (ℝ → MonopoleFloer.Field Y) :=
    {w | DecaysBetween e.isFrame u x y w ∧ pairFlow e.isFrame u q z w = 0}
  set G : Submodule ℝ (ℝ → MonopoleFloer.Field Y) := LinearMap.range (LinearMap.pi fun t =>
    variationMap e u (z t) ∘ₗ LinearMap.inr ℝ (FrameFields e.isFrame SpinorPair) _)
  have key : ∀ {n : ℕ}, HasDimension e.isFrame u q (fun t => blowUp e.toFun (z t)) n →
      finrank ℝ (Submodule.span ℝ (G.mkQ '' W)) = n := fun {n} h => by
    obtain ⟨v, hv, h1⟩ := (MonopoleKnot.hasDimension_iff hu hu0 hq hz hx.1 hy.1 n).1 h
    refine finrank_span_mkQ_image hv fun w hw => (existsUnique_congr fun a => ?_).1 (h1 w hw.1 hw.2)
    have h2 : ∀ {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f),
        (∀ t, w t = ∑ i, a i • v i t + orbitDirection e.isFrame u (z t) f) ↔
          (LinearMap.pi fun t => variationMap e u (z t) ∘ₗ LinearMap.inr ℝ
            (FrameFields e.isFrame SpinorPair) _) (.mk e.isFrame f hf) = w - ∑ i, a i • v i :=
      fun {f} hf => by
        rw [funext_iff]
        refine forall_congr' fun t => ?_
        rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.inr_apply, variationMap_zero,
          Pi.sub_apply, Finset.sum_apply, eq_sub_iff_add_eq', eq_comm]
        rfl
    exact ⟨fun ⟨f, hf, h⟩ => ⟨_, (h2 hf).1 h⟩, fun ⟨g, hg⟩ => ⟨g, g.contMDiff, (h2 _).2 hg⟩⟩
  exact (key hn).symm.trans (key hm)

omit hu hu0 hx hy in
/-- **The dimension of the moduli space** at a flow line without obstructions is the flow of the
extended Hessians. -/
theorem IsFlowLine.hasDimension_iff {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hz : IsFlowLine he u q x y z)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} (hq : IsTame he u q)
    (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y))
    (h0 : ∀ k, IsObstruction he u q z k → k = 0)
    {X X' : Lp SpinorPair 2 (frameVolume e) →L[ℝ] Lp SpinorPair 2 (frameVolume e)}
    (hX : IsZeroPart sliceSymbol X (sliceOperator hn hq.isSmoothMap hx.1.smooth))
    (hX' : IsZeroPart sliceSymbol X' (sliceOperator hn hq.isSmoothMap hy.1.smooth)) {n : ℕ} :
    HasDimension he u q (fun t => blowUp e (z t)) n ↔ (n : ℤ) =
      boundedFlow (SeibergWitten.jetValue he SpinorPair)
        (diracL he sliceSymbol _ isFrameChange_one) X X' := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨m, b, ⟨r, hr, hb⟩, hb', hm⟩ := hz.exists_basis hu hu0 hT hq hx.1 hy.1 hx.2 hy.2 h0 hX hX'
  have h1 := hz.hasDimension_of_basis hu hu0 hq hx hy hr hb hb'
  rw [← hm, Nat.cast_inj]
  exact ⟨fun h => hz.hasDimension_unique hu hu0 hq hx hy h h1, fun h => h ▸ h1⟩

omit hu hu0 hx hy in
/-- **Flow lines that move** have moduli spaces of positive dimension. -/
theorem IsFlowLine.boundedFlow_pos {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hz : IsFlowLine he u q x y z)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} (hq : IsTame he u q)
    (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y))
    (h0 : ∀ k, IsObstruction he u q z k → k = 0) (h : ∃ t, z t ≠ z 0)
    {X X' : Lp SpinorPair 2 (frameVolume e) →L[ℝ] Lp SpinorPair 2 (frameVolume e)}
    (hX : IsZeroPart sliceSymbol X (sliceOperator hn hq.isSmoothMap hx.1.smooth))
    (hX' : IsZeroPart sliceSymbol X' (sliceOperator hn hq.isSmoothMap hy.1.smooth)) :
    0 < boundedFlow (SeibergWitten.jetValue he SpinorPair)
      (diracL he sliceSymbol _ isFrameChange_one) X X' := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨m, b, -, hb', hm⟩ := hz.exists_basis hu hu0 hT hq hx.1 hy.1 hx.2 hy.2 h0 hX hX'
  rw [← hm, Nat.cast_pos, Nat.pos_iff_ne_zero]
  rintro rfl
  obtain ⟨δ, hδ, hv⟩ := hz.exists_velocity_mem hu hu0 hq hx hy hT
  obtain ⟨_, h1, -⟩ := hb' δ hδ _ hv fun t => by
    have h1 := hasDerivAt_velocity hu hu0 hT hq hz.smooth hz.flow 0 t
    rw [Pi.zero_apply, zero_add, ← LinearMap.sub_apply, freeOperator_sub_pairTerm,
      LinearMap.neg_apply]
    simpa only [SolvableOperator.embed_zero] using h1
  have h2 : ∀ t, timeDeriv 1 z t = 0 := fun t => by
    have h2 := congrArg DFunLike.coe (congrFun h1 t)
    have h3 := extendedSection.injective (h2.trans (map_zero extendedSection).symm)
    exact congrArg Prod.snd h3
  exact h.elim fun t ht => ht (eq_of_timeDeriv_eq_zero hz.smooth h2 t)

end FurtherProofs.MonopoleKnot
