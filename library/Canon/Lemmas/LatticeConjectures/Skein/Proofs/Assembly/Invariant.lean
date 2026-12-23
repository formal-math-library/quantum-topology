/-
The invariant of all ribbon graphs of a cellulated manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Extension
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Reach
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.SlabMeridian
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.States
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushImage

/-!
# The invariant of all graphs of a cellulated manifold

The classes of the configurations give an invariant of the graphs of the core: a graph is
expanded in the states. Pulled back along the compression, the chart and the push of the slabs it
is an invariant of the thin part off the axes of the slabs, where a loop round a slab acts as its
dimension by the loop relation and the ground relations. So it extends across the axes and, after
the push of the balls, across the centres, to an invariant of all graphs.

## Main results

* `LatticeConjectures.Skein.exists_coreValue`: the invariant of the core.
* `LatticeConjectures.Skein.IsCellSystem.exists_offAxes`: the invariant off the axes.
* `LatticeConjectures.Skein.IsCellSystem.map_unionGraph_slabLoop`: loops act as dimensions.
* `LatticeConjectures.Skein.IsCellSystem.exists_invariant`: the invariant of all graphs.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph TensorCat
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (T : FusionTheory M)
  (b : {dir : E → D // Γ.IsBranching dir})
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {θ : 𝟭 C ≅ 𝟭 C}
  {st : ((x : E ⊕ V) → T.SiteBasis Γ x) → InManifold C spaceManifoldOrientation}
  {coef : InManifold C spaceManifoldOrientation → ((x : E ⊕ V) → T.SiteBasis Γ x) → ℂ}
  {P : Type*} (L : PlaquetteCurves Γ P) (B : T.Braiding) {G : ThickGraph Γ}

/-- A loop on a configuration and the dimension of its label differ by a ground relation. -/
theorem sum_loopOp_sub_mem_groundRelations (c : (x : E ⊕ V) → T.SiteBasis Γ x) (p : P) (s : M) :
    (∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' •
        (EuclideanSpace.single c' 1 : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))) -
      (T.qdim s : ℂ) • EuclideanSpace.single c 1 ∈ groundRelations L T B b := by
  classical
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem s
    ⟨EuclideanSpace.single c 1, ?_⟩))
  ext c'
  simp [Pi.single_apply]

/-- **The invariant of the core**: there are invariants of the core that detect the states, so
the classes of the configurations are the values of one invariant on the states. -/
theorem exists_coreValue
    (hdet : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
      ∃ e : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ G.core e ∧
        ∀ c', (∀ v, T.IsAdmissibleAt Γ b.1 c' v) → e (st c') = if c' = c then 1 else 0) :
    ∃ q : InManifold C spaceManifoldOrientation →
        EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b,
      IsRegionInvariant ℂ θ G.core q ∧ ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
        q (st c) = Submodule.Quotient.mk (EuclideanSpace.single c 1) := by
  classical
  have hall : ∀ c, ∃ e : InManifold C spaceManifoldOrientation → ℂ,
      IsRegionInvariant ℂ θ G.core e ∧ ∀ c', (∀ v, T.IsAdmissibleAt Γ b.1 c' v) →
        e (st c') = if c' = c then 1 else 0 := fun c => by
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · exact hdet c hc
    · exact ⟨0, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩, fun c' hc' =>
        (if_neg fun h : c' = c => hc (h ▸ hc')).symm⟩
  choose e he hst using hall
  have hvec : IsRegionInvariant ℂ θ G.core fun K c => e c K :=
    ⟨fun K K' h => funext fun c => (he c).map_move K K' h,
      fun n a K β A B' D hD hK hβ => funext fun c => by
        simpa using (he c).map_relation n a K β A B' D hD hK hβ⟩
  refine ⟨_, hvec.map_linear ((groundRelations L T B b).mkQ ∘ₗ
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap), fun c hc => ?_⟩
  refine congrArg (groundRelations L T B b).mkQ ?_
  ext c'
  simp [hst c' c hc, eq_comm]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {o : Manifold.Orientation I Y} {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
  {chart : ℝ × ℝ × ℝ → Y} {slab : P → ℝ × ℝ × ℝ → Y} {ι : Type*}
  {ball : ι → ℝ × ℝ × ℝ → Y} {κ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X : Type*} [AddCommGroup X] [Module ℂ X]
  {q : InManifold C spaceManifoldOrientation → X}

namespace IsCellSystem

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The invariant off the axes**: an invariant of the core, pulled back along the compression,
the chart and the push of the slabs. It keeps the value of every graph of the chart that the
push leaves in place. -/
theorem exists_offAxes [Finite P] (hs : IsCellSystem o G tube Ω chart slab ball)
    (hq : IsRegionInvariant ℂ θ G.core q) (hκ : IsEmbeddingFamily spaceManifoldOrientation Ω κ)
    (hκ1 : MapsTo (κ 1) Ω G.core) :
    ∃ g : InManifold C o → X,
      IsRegionInvariant ℂ θ (thinPart chart Ω slab \ slabAxes slab) g ∧
      ∀ K : InManifold C spaceManifoldOrientation, K.support ⊆ Ω →
        (∀ x ∈ K.support, ∀ p, ∀ z ∈ slabDom, slab p z = chart x → 2 ≤ planarNorm z) →
        g (pushGraph chart K) = q (pushGraph (κ 1) K) := by
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hg₁ : IsRegionInvariant ℂ θ Ω fun K => q (pushGraph (κ 1) K) :=
    hq.comp_pushGraph (hκ.isRegionEmbedding hone) hκ1
  have hinv := hs.chart_isSpaceChart.isRegionEmbedding_invFunOn
  have hg₂ : IsRegionInvariant ℂ θ (chart '' Ω) fun K : InManifold C o =>
      q (pushGraph (κ 1) (pushGraph (o' := spaceManifoldOrientation) (invFunOn chart Ω) K)) :=
    hg₁.comp_pushGraph hinv fun y hy => invFunOn_mem hy
  have hF := isEmbeddingFamily_chartPush hs.slab_family isPush_slabPush
    hs.isOpen_thinPart_diff_slabAxes fun y hy => hy.2
  refine ⟨_, hg₂.comp_pushGraph (hF.isRegionEmbedding hone) hs.mapsTo_slabPush, fun K hK hfix => ?_⟩
  have hchart := hs.chart_isSpaceChart.isRegionEmbedding
  have hsupp : (pushGraph (o' := o) chart K).support ⊆ chart '' Ω :=
    (hchart.support_pushGraph hK).trans_subset (image_mono hK)
  refine (hF.map_pushGraph_of_fixed hg₂ (hsupp.trans hs.image_subset_thinPart_diff) hsupp
    fun t _ y hy => ?_).trans ?_
  · obtain ⟨x, hx, rfl⟩ := (hchart.support_pushGraph hK).subset hy
    by_cases hex : ∃ p, chart x ∈ slab p '' slabDom
    · obtain ⟨p, z, hz, hzx⟩ := hex
      rw [← hzx, chartPush_apply hs.slab_family _ p hz,
        slabPush_of_two_le t (hfix x hx p z hz hzx)]
    · exact chartPush_of_notMem fun p hp => hex ⟨p, hp⟩
  · show q (pushGraph (κ 1) _) = _
    rw [hchart.pushGraph_pushGraph_of_leftInvOn hinv (mapsTo_image chart Ω)
      hs.chart_isSpaceChart.injOn.leftInvOn_invFunOn hK]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [FiniteDimensional ℝ E'] [T2Space Y] in
/-- The compression and the push of the slabs keep the value of a graph of the core. -/
theorem map_pushGraph_core (hs : IsCellSystem o G tube Ω chart slab ball)
    (hq : IsRegionInvariant ℂ θ G.core q) (hκ : IsEmbeddingFamily spaceManifoldOrientation Ω κ)
    (hκcore : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (κ t) G.core G.core)
    {g : InManifold C o → X}
    (hg : ∀ K : InManifold C spaceManifoldOrientation, K.support ⊆ Ω →
      (∀ x ∈ K.support, ∀ p, ∀ z ∈ slabDom, slab p z = chart x → 2 ≤ planarNorm z) →
      g (pushGraph chart K) = q (pushGraph (κ 1) K))
    {K : InManifold C spaceManifoldOrientation} (hK : K.support ⊆ G.core) :
    g (pushGraph chart K) = q K := by
  rw [hg K (hK.trans hs.core_subset) fun x hx p z hz e => absurd (mem_image_of_mem chart (hK hx))
    (disjoint_left.1 (hs.slab_disjoint_core p) ⟨z, hz, e⟩)]
  exact (hq.map_isotopic (hκ.isLooseIsotopic_pushGraph (hK.trans hs.core_subset) fun t ht =>
    ((hκcore t ht).mono_left hK).image_subset)).symm

end IsCellSystem

variable {T b}

/-- A loop beside a state counts with the dimension of its colour, for an invariant with values in
the quotient by the ground relations that takes the classes of the configurations on the states. -/
theorem map_unionGraph_state {g₁ : InManifold C spaceManifoldOrientation →
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b}
    (hg₁ : IsRegionInvariant ℂ θ Ω g₁)
    (hgst : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
      g₁ (st c) = Submodule.Quotient.mk (EuclideanSpace.single c 1))
    {p : P} {i : SimpleClass C} {R : InManifold C spaceManifoldOrientation}
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    (hloop : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ Ω f →
      ∃ s, ribbonScalarDim ℂ θ i.out = (T.qdim s : ℂ) ∧ f (unionGraph (st c) R) =
        ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • stateValue T b st f c') :
    g₁ (unionGraph (st c) R) = ribbonScalarDim ℂ θ i.out • g₁ (st c) := by
  classical
  have key : ∀ φ : Module.Dual ℂ
      (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b),
      φ (g₁ (unionGraph (st c) R)) = φ (ribbonScalarDim ℂ θ i.out • g₁ (st c)) := by
    intro φ
    obtain ⟨s, hs', he⟩ := hloop (φ ∘ g₁) (hg₁.map_linear φ)
    refine he.trans ?_
    have hmk : ∀ c', stateValue T b st g₁ c' =
        Submodule.Quotient.mk (EuclideanSpace.single c' 1) := fun c' => by
      by_cases h : ∀ v, T.IsAdmissibleAt Γ b.1 c' v
      · rw [stateValue, if_pos h, hgst c' h]
      · rw [stateValue, if_neg h, eq_comm, Submodule.Quotient.mk_eq_zero]
        exact single_mem_groundRelations T b L B h
    have hφ : ∀ c', stateValue T b st (φ ∘ g₁) c' = φ (stateValue T b st g₁ c') := fun c' => by
      simp only [stateValue, apply_ite φ, map_zero, comp_apply]
    simp only [hφ, hmk, ← map_smul, ← map_sum, ← Submodule.mkQ_apply]
    congr 1
    rw [hs', hgst c hc, ← Submodule.mkQ_apply, ← map_smul, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact sum_loopOp_sub_mem_groundRelations T b L B c p s
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun φ => by
    rw [map_sub, key φ, sub_self]) |> sub_eq_zero.1

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Linear ℂ C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [T2Space Y] in
/-- A loop round a slab is the image of a loop of the chart with the figure of the ring in the
tube, whose points lie on the middle circle of the slab. -/
theorem IsCellSystem.exists_chartLoop (hs : IsCellSystem o G tube Ω chart slab ball) {p : P}
    {i : SimpleClass C} {d : Bool} {R : InManifold C o}
    (hfig : R.figure = Figure.image I (slab p) (shapeFigure (slabRing i.out d 2 0))) :
    ∃ R' : InManifold C spaceManifoldOrientation,
      pushGraph (o' := o) chart R' = R ∧ R'.support ⊆ Ω ∧
      R'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing i.out d 2 0)) ∧
      ∀ x ∈ R'.support, ∃ z, planarNorm z = 2 ∧ z ∈ slabDom ∧ slab p z = chart x := by
  have hc := hs.chart_isSpaceChart
  have hinv := hc.isRegionEmbedding_invFunOn
  have hchart := hc.isRegionEmbedding
  have hleft : LeftInvOn chart (invFunOn chart Ω) (chart '' Ω) := fun y hy => invFunOn_eq hy
  have hinvM : MapsTo (invFunOn chart Ω) (chart '' Ω) Ω := fun y hy => invFunOn_mem hy
  have hring : ∀ z ∈ shapePoints (slabRing (i.out : C) d 2 0),
      z ∈ slabDom ∧ planarNorm z = 2 ∧ z ∈ {z ∈ slabDom | 1 < planarNorm z} := fun z hz => by
    rw [shapePoints_framedRing _ _ two_pos] at hz
    obtain ⟨h2, h0⟩ : planarNorm z = 2 ∧ z.2.2 = 0 := hz
    have hz' : z ∈ slabDom := ⟨by rw [h2]; norm_num, by rw [h0]; norm_num⟩
    exact ⟨hz', h2, hz', by rw [h2]; norm_num⟩
  have hAopen : IsOpen {z ∈ slabDom | 1 < planarNorm z} :=
    isOpen_slabDom.inter (isOpen_lt continuous_const continuous_planarNorm)
  have hRsupp : R.support = slab p '' shapePoints (slabRing (i.out : C) d 2 0) :=
    support_of_figure_eq hfig
  have hRΩ : R.support ⊆ chart '' Ω := by
    rw [hRsupp]
    rintro _ ⟨z, hz, rfl⟩
    exact hs.slab_mem_chart p (hring z hz).1 (hring z hz).2.2.2
  set R' := pushGraph (o' := spaceManifoldOrientation) (invFunOn chart Ω) R with hR'def
  have hRR : pushGraph (o' := o) chart R' = R :=
    hinv.pushGraph_pushGraph_of_leftInvOn hchart hinvM hleft hRΩ
  have hR'Ω : R'.support ⊆ Ω := by
    rw [hR'def, hinv.support_pushGraph hRΩ]
    exact (hinvM.mono_left hRΩ).image_subset
  have hR'fig : R'.figure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing i.out d 2 0)) := by
    rw [hR'def, hinv.figure_pushGraph (hs.slab_family.isSpaceChart p) (fun z hz => (hring z hz).1)
      (hRsupp ▸ hRΩ) hfig]
    refine image_eq_of_eventuallyEq fun z hz => ?_
    rw [← shapePoints_eq_figure] at hz
    refine Filter.eventually_of_mem (hAopen.mem_nhds (hring z hz).2.2) fun w hw => ?_
    obtain ⟨hmem, he⟩ := hs.slab_annulus p w hw.1 hw.2
    rw [comp_apply, he, hc.injOn.leftInvOn_invFunOn hmem]
  have hR'mem : ∀ x ∈ R'.support, ∃ z, planarNorm z = 2 ∧ z ∈ slabDom ∧ slab p z = chart x :=
    fun x hx => by
      have h : chart x ∈ R.support := by
        rw [← hRR, hchart.support_pushGraph hR'Ω]
        exact mem_image_of_mem chart hx
      rw [hRsupp] at h
      obtain ⟨z, hz, e⟩ := h
      exact ⟨z, (hring z hz).2.1, (hring z hz).1, e⟩
  exact ⟨R', hRR, hR'Ω, hR'fig, hR'mem⟩

/-- **Loops act as dimensions.** In the quotient by the ground relations a loop round a slab
beside a graph of the core counts with the dimension of its colour. -/
theorem IsCellSystem.map_unionGraph_slabLoop (hs : IsCellSystem o G tube Ω chart slab ball)
    {q : InManifold C spaceManifoldOrientation →
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b}
    (hq : IsRegionInvariant ℂ θ G.core q)
    (hqst : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
      q (st c) = Submodule.Quotient.mk (EuclideanSpace.single c 1))
    (hκ : IsEmbeddingFamily spaceManifoldOrientation Ω κ) (hκ1 : MapsTo (κ 1) Ω G.core)
    (hκcore : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (κ t) G.core G.core)
    (hst : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → (st c).support ⊆ G.core)
    (hspan : ∀ f : InManifold C spaceManifoldOrientation → ℂ,
      IsRegionInvariant ℂ θ G.core f → ∀ K, K.support ⊆ G.core →
        f K = ∑ c, coef K c • stateValue T b st f c)
    (hloop : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ Ω f →
      ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ p (i : SimpleClass C) (d : Bool)
        (K : InManifold C spaceManifoldOrientation),
        K.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing i.out d 2 0)) →
        ∃ s, ribbonScalarDim ℂ θ i.out = (T.qdim s : ℂ) ∧ f (unionGraph (st c) K) =
          ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • stateValue T b st f c')
    {g : InManifold C o →
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b}
    (hg : ∀ K : InManifold C spaceManifoldOrientation, K.support ⊆ Ω →
      (∀ x ∈ K.support, ∀ p, ∀ z ∈ slabDom, slab p z = chart x → 2 ≤ planarNorm z) →
      g (pushGraph chart K) = q (pushGraph (κ 1) K))
    {T₀ : InManifold C o} (hT₀ : T₀.support ⊆ chart '' G.core) {p : P} {i : SimpleClass C}
    {R : InManifold C o} (hR : R ∈ slabLoops o slab p i) :
    g (unionGraph T₀ R) = ribbonScalarDim ℂ θ i.out • g T₀ := by
  classical
  obtain ⟨d, hfig⟩ := hR
  have hc := hs.chart_isSpaceChart
  have hinv := hc.isRegionEmbedding_invFunOn
  have hchart := hc.isRegionEmbedding
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hleft : LeftInvOn chart (invFunOn chart Ω) (chart '' Ω) := fun y hy => invFunOn_eq hy
  have hinvM : MapsTo (invFunOn chart Ω) (chart '' Ω) Ω := fun y hy => invFunOn_mem hy
  -- both graphs in the chart
  obtain ⟨R', hRR, hR'Ω, hR'fig, hR'mem⟩ := hs.exists_chartLoop hfig
  set K := pushGraph (o' := spaceManifoldOrientation) (invFunOn chart Ω) T₀ with hKdef
  have hT₀Ω : T₀.support ⊆ chart '' Ω := hT₀.trans (image_mono hs.core_subset)
  have hK : K.support ⊆ G.core := by
    rw [hKdef, hinv.support_pushGraph hT₀Ω]
    rintro _ ⟨_, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hT₀ hy
    rwa [hc.injOn.leftInvOn_invFunOn (hs.core_subset hx)]
  have hTK : pushGraph (o' := o) chart K = T₀ :=
    hinv.pushGraph_pushGraph_of_leftInvOn hchart hinvM hleft hT₀Ω
  have hdisj : Disjoint G.core R'.support := disjoint_right.2 fun x hx hxc => by
    obtain ⟨z, -, hz, e⟩ := hR'mem x hx
    exact disjoint_left.1 (hs.slab_disjoint_core p) ⟨z, hz, e⟩ (mem_image_of_mem chart hxc)
  have hKR : Disjoint K.support R'.support := hdisj.mono_left hK
  -- the pulled back invariant and the loop beside a state
  let g₁ : InManifold C spaceManifoldOrientation →
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b :=
    fun K => q (pushGraph (κ 1) K)
  have hg₁ : IsRegionInvariant ℂ θ Ω g₁ := hq.comp_pushGraph (hκ.isRegionEmbedding hone) hκ1
  have hcore₁ : ∀ K : InManifold C spaceManifoldOrientation, K.support ⊆ G.core → g₁ K = q K :=
    fun K hK => (hq.map_isotopic (hκ.isLooseIsotopic_pushGraph (hK.trans hs.core_subset)
      fun t ht => ((hκcore t ht).mono_left hK).image_subset)).symm
  have hval : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
      g₁ (unionGraph (st c) R') = ribbonScalarDim ℂ θ i.out • q (st c) := fun c hc' => by
    rw [← hcore₁ _ (hst c hc')]
    exact map_unionGraph_state L B hg₁ (fun c h => (hcore₁ _ (hst c h)).trans (hqst c h)) hc'
      fun f hf => hloop f hf c hc' p i d R' hR'fig
  have hspanK : ∀ f : InManifold C spaceManifoldOrientation →
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b,
      IsRegionInvariant ℂ θ G.core f → f K = ∑ c, coef K c • stateValue T b st f c :=
    fun f hf => eq_sum_stateValue T b hspan hf hK
  have hunion : g₁ (unionGraph K R') = ribbonScalarDim ℂ θ i.out • q K := by
    rw [hspanK _ (hg₁.comp_unionGraph hR'Ω hs.core_subset hdisj), hspanK q hq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · rw [stateValue, if_pos h, stateValue, if_pos h, hval c h, smul_comm]
    · rw [stateValue, if_neg h, stateValue, if_neg h, smul_zero, smul_zero]
  have hfixR : ∀ x ∈ (unionGraph K R').support, ∀ p', ∀ z ∈ slabDom, slab p' z = chart x →
      2 ≤ planarNorm z := by
    intro x hx p' z hz e
    rw [support_unionGraph hKR] at hx
    rcases hx with hx | hx
    · exact absurd (mem_image_of_mem chart (hK hx))
        (disjoint_left.1 (hs.slab_disjoint_core p') ⟨z, hz, e⟩)
    · obtain ⟨z', h2, hz', e'⟩ := hR'mem x hx
      obtain rfl : p' = p := by
        by_contra hne
        exact disjoint_left.1 (hs.slab_family.disjoint hne) ⟨z, hz, e⟩ ⟨z', hz', e'⟩
      exact ((hs.slab_family.isSpaceChart p').injOn hz hz' (e.trans e'.symm) ▸ h2.ge)
  rw [← hTK, ← hRR, ← hchart.pushGraph_unionGraph (hK.trans hs.core_subset) hR'Ω hKR,
    hg _ (by rw [support_unionGraph hKR]; exact union_subset (hK.trans hs.core_subset) hR'Ω) hfixR,
    hs.map_pushGraph_core hq hκ hκcore hg hK]
  exact hunion

variable (T b)

open scoped Classical in
/-- **The invariant of all graphs.** Given a cell system, invariants that detect the states,
spanning, the loop relation and passages that are invisible where meridians act as scalars, some
invariant of all graphs takes the classes of the configurations on the states. -/
theorem IsCellSystem.exists_invariant [Finite P] [Finite ι] [Fintype (SimpleClass C)]
    (hs : IsCellSystem o G tube Ω chart slab ball)
    (hκ : IsEmbeddingFamily spaceManifoldOrientation Ω κ) (hκ1 : MapsTo (κ 1) Ω G.core)
    (hκΩ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (κ t) Ω Ω)
    (hκcore : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (κ t) G.core G.core)
    (hst : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → (st c).support ⊆ G.core)
    (hdet : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
      ∃ e : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ G.core e ∧
        ∀ c', (∀ v, T.IsAdmissibleAt Γ b.1 c' v) → e (st c') = if c' = c then 1 else 0)
    (hspan : ∀ f : InManifold C spaceManifoldOrientation → ℂ,
      IsRegionInvariant ℂ θ G.core f → ∀ K, K.support ⊆ G.core →
        f K = ∑ c, coef K c • stateValue T b st f c)
    (hloop : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ Ω f →
      ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ p (i : SimpleClass C) (d : Bool)
        (K : InManifold C spaceManifoldOrientation),
        K.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing i.out d 2 0)) →
        ∃ s, ribbonScalarDim ℂ θ i.out = (T.qdim s : ℂ) ∧ f (unionGraph (st c) K) =
          ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • stateValue T b st f c')
    (hslide : ∀ g : InManifold C o →
        EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b,
      IsRegionInvariant ℂ θ (thinPart chart Ω slab \ slabAxes slab) g →
      IsMeridianScalar ℂ θ (thinPart chart Ω slab) (slabAxes slab) g →
      ∀ K K', Removal.IsPassage (thinPart chart Ω slab) (slabAxes slab) K K' → g K = g K') :
    ∃ f : InManifold C o →
        EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b,
      IsRegionInvariant ℂ θ univ f ∧ ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
        f (pushGraph chart (st c)) = Submodule.Quotient.mk (EuclideanSpace.single c 1) := by
  obtain ⟨q, hq, hqst⟩ := exists_coreValue T b L B hdet
  obtain ⟨g, hg, hgv⟩ := hs.exists_offAxes hq hκ hκ1
  have hmer := hs.isMeridianScalar_slabLoops hg
    (fun K hK => hs.exists_isLooseIsotopic_core hκ hκΩ hκ1 K hK)
    fun K₀ hK₀ p i R hR => hs.map_unionGraph_slabLoop L B hq hqst hκ hκ1 hκcore hst hspan hloop
      hgv hK₀ hR
  obtain ⟨g', hg', hg'v⟩ := hs.exists_extension_thinPart hg (hslide g hg hmer)
  -- the balls
  have hball := isEmbeddingFamily_chartPush hs.ball_family isPush_ballPush
    (isOpen_compl_ballCentres ball) Subset.rfl
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hh := hg'.comp_pushGraph (hball.isRegionEmbedding hone) hs.mapsTo_ballPush
  obtain ⟨f, hf, hfv⟩ := Removal.exists_isRegionInvariant_extension_points isOpen_univ
    (show (ballCentres ball).Finite from
      finite_iUnion fun _ => ((finite_singleton (0 : ℝ × ℝ × ℝ)).subset
        fun z hz => (spaceNorm_eq_zero_iff z).1 hz.2).image _) (hh.mono fun y hy => hy.2)
  refine ⟨f, hf, fun c hc => ?_⟩
  have hsupp : (pushGraph (o' := o) chart (st c)).support ⊆ chart '' G.core :=
    (hs.chart_isSpaceChart.isRegionEmbedding.support_pushGraph
      ((hst c hc).trans hs.core_subset)).trans_subset (image_mono (hst c hc))
  have hthin : chart '' G.core ⊆ thinPart chart Ω slab \ slabAxes slab :=
    (image_mono hs.core_subset).trans hs.image_subset_thinPart_diff
  have hnb : ∀ y ∈ chart '' G.core, ∀ i, y ∉ ball i '' univ := fun y hy i hi =>
    disjoint_left.1 (hs.ball_core i) (image_univ ▸ hi) hy
  have hC : chart '' G.core ⊆ (ballCentres ball)ᶜ := fun y hy hi => by
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hi
    exact hnb _ hy i (mem_image_of_mem _ hz.1)
  rw [hfv _ fun y hy => ⟨mem_univ y, hC (hsupp hy)⟩,
    hball.map_pushGraph_of_fixed hg' (hsupp.trans hC) (hsupp.trans (hthin.trans sdiff_subset))
      fun t _ y hy => chartPush_of_notMem (hnb y (hsupp hy)),
    hg'v _ (hsupp.trans hthin), hs.map_pushGraph_core hq hκ hκcore hgv (hst c hc), hqst c hc]

end LatticeConjectures.Skein
