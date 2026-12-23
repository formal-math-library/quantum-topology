/-
The part of a four-manifold over a disc as an oriented surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.PlaneEnd
import Canon.Lemmas.Manifold.OrientedLevel

/-!
# The surface over a disc

Let a map of closed oriented four-manifolds be regular over a disc.  The part of its source over the
disc is an oriented surface.  If the map is standard at the end of the disc and the surface is
connected of Euler characteristic one, it is a disc.

## Main definitions

* `HandleCalculus.Gompf.IsRegularFibre`: a map which is regular over a cell.

## Main results

* `HandleCalculus.Gompf.IsRegularFibre.exists_surface`: the surface.
* `HandleCalculus.Gompf.IsRegularFibre.exists_isOfType`: its type.
* `HandleCalculus.Gompf.IsRegularFibre.exists_isDiscFibre`: the disc.
-/

open Set Function Filter Topology AlgebraicTopology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A continuous map to an immersed manifold is smooth where its composite with the immersion is
smooth. -/
theorem contMDiffAt_of_comp_immersion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {F : Type*}
    [TopologicalSpace F] [ChartedSpace V F] [IsManifold 𝓘(ℝ, V) ∞ F] {ι : F → M}
    (hι : ContMDiff 𝓘(ℝ, V) I ∞ ι) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace H' Y] {c : Y → F} {x : Y} (hc : ContinuousAt c x)
    (hx : I.IsInteriorPoint (ι (c x)))
    (hd : Injective (mfderiv 𝓘(ℝ, V) I ι (c x))) (h : ContMDiffAt J I ∞ (ι ∘ c) x) :
    ContMDiffAt J 𝓘(ℝ, V) ∞ c x := by
  let χ := extChartAt 𝓘(ℝ, V) (c x)
  have hχ : ∀ᶠ u in 𝓝 (χ (c x)), ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ χ.symm u := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, V)) (c x)] with u hu
    exact (contMDiffOn_extChartAt_symm (c x)).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, V)) (c x)).mem_nhds hu)
  have hχx : χ.symm (χ (c x)) = c x := extChartAt_to_inv (c x)
  have hσ : ∀ᶠ u in 𝓝 (χ (c x)), ContMDiffAt 𝓘(ℝ, V) I ∞ (ι ∘ χ.symm) u :=
    hχ.mono fun u hu => (hι _).comp u hu
  obtain ⟨g, U, hU, hg, hgσ⟩ := exists_contMDiffOn_leftInverse_near (I := I)
    (by rwa [comp_apply, hχx]) hσ (by
      have h1 : mfderiv 𝓘(ℝ, V) I ((ι ∘ χ.symm) ∘ χ) (c x) = mfderiv 𝓘(ℝ, V) I ι (c x) :=
        EventuallyEq.mfderiv_eq (by
          filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, V)) (c x)] with y hy
          exact congrArg ι (χ.left_inv hy))
      rw [mfderiv_comp _ (hσ.self_of_nhds.mdifferentiableAt (by simp))
        ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)),
        mfderiv_extChartAt_self] at h1
      intro v w hvw
      refine hd ?_
      rw [← h1]
      exact hvw)
  have h1 : c =ᶠ[𝓝 x] χ.symm ∘ g ∘ ι ∘ c := by
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, V)) (c x)),
      hc.eventually ((continuousAt_extChartAt (I := 𝓘(ℝ, V)) (c x)).eventually hgσ)] with y hy hy'
    have h2 : ι (χ.symm (χ (c y))) = ι (c y) := congrArg ι (χ.left_inv hy)
    rw [comp_apply, h2] at hy'
    show c y = χ.symm (g (ι (c y)))
    rw [hy', χ.left_inv hy]
  have h2 : g (ι (c x)) = χ (c x) := by
    have h3 := hgσ.self_of_nhds
    rwa [comp_apply, hχx] at h3
  rw [comp_apply, hχx] at hU
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  exact ContMDiffAt.comp x (by rw [comp_apply, comp_apply, h2]; exact hχ.self_of_nhds)
    ((hg.contMDiffAt hU).comp x h)

variable {M N : ClosedFour} {k l : ℕ}

/-- The map `f` is regular over the cell of the tube `φ`: at each point over the cell it is smooth
and its normal coordinate is regular. -/
def IsRegularFibre (f : M.carrier → N.carrier) (φ : CellModel k l → N.carrier) : Prop :=
  ∀ y, f y ∈ φ '' {p | p.2 = 0} → (∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z) ∧
    Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun z => (invFun φ (f z)).2) y)

variable {f : C(M.carrier, N.carrier)} {φ : CellModel 2 2 → N.carrier}

/-- **The surface over a disc.** -/
theorem IsRegularFibre.exists_surface (h : IsRegularFibre f φ) (hφ : IsCellTube N φ) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (_ : Manifold.Orientation (𝓡 2) F) (ι : F → M.carrier),
      IsEmbedding ι ∧ range ι = f ⁻¹' (φ '' {p | p.2 = 0}) ∧ ContMDiff (𝓡 2) (𝓡∂ 4) ∞ ι ∧
      ∀ y, Injective (mfderiv (𝓡 2) (𝓡∂ 4) ι y) := by
  let O : TopologicalSpace.Opens M.carrier :=
    ⟨{y | ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z} ∩ f ⁻¹' range φ,
      isOpen_setOfPred_eventually_nhds.inter (hφ.isOpen_range.preimage f.continuous)⟩
  have hval : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val : O → M.carrier) := contMDiff_subtype_val
  have : BoundarylessManifold (𝓡∂ 4) O :=
    ⟨fun y => (Wall.isInteriorPoint (y : M.carrier) : (𝓡∂ 4).IsInteriorPoint (y : M.carrier))⟩
  let u : M.carrier → EuclideanSpace ℝ (Fin 2) := fun y => (invFun φ (f y)).2
  have hu : ∀ y ∈ O, ContMDiffAt (𝓡∂ 4) (𝓡 2) ∞ u y := fun y ⟨hy, p, hp⟩ => by
    have h1 := (hφ.isLocalDiffeomorphAt_invFun p).contMDiffAt
    rw [hp] at h1
    exact contMDiffAt_snd.comp y (h1.comp y hy.self_of_nhds)
  have hO : ∀ y ∈ O, u y = 0 → f y ∈ φ '' {p | p.2 = 0} := fun y ⟨_, p, hp⟩ h0 =>
    ⟨p, by rwa [← leftInverse_invFun hφ.injective p, hp], hp⟩
  let π : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun l => EuclideanSpace.proj l
  have hd : ∀ l (y : O), HasMFDerivAt (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun y : O => u y l) y
      ((π l).comp (mfderiv (𝓡∂ 4) (𝓡 2) u y)) := fun l y => by
    have h1 := (hval.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
    rw [Manifold.mfderiv_opens_subtype_val] at h1
    exact (π l).hasMFDerivAt.comp y
      (((hu y y.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp y h1)
  obtain ⟨F, h1, h2, h3, o, ι, hι, hr, hs, hd⟩ := Manifold.exists_orientedLevel_two (k := 2)
    (M.orientation.restrictOpens O) (g := fun l y => u y l)
    (fun l y => (π l).contMDiff.contMDiffAt.comp y ((hu y y.2).comp y (hval y)))
    (fun y hy w => by
      obtain ⟨v, hv⟩ := (h y (hO y y.2 (PiLp.ext hy))).2 (WithLp.toLp 2 w)
      refine ⟨v, fun l => ?_⟩
      rw [(hd l y).mfderiv]
      exact congrArg (π l) hv) (by simp)
  refine ⟨F, h1, h2, h3, o, Subtype.val ∘ ι, IsEmbedding.subtypeVal.comp hι, ?_, hval.comp hs,
    fun y => ?_⟩
  · rw [range_comp, hr]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hO z z.2 (PiLp.ext hz)
    · intro hy
      obtain ⟨p, hp, he⟩ := id hy
      refine ⟨⟨y, (h y hy).1, p, he⟩, fun l => ?_, rfl⟩
      show (invFun φ (f y)).2 l = 0
      rw [← he, leftInverse_invFun hφ.injective p, show p.2 = 0 from hp]
      rfl
  · rw [mfderiv_comp y (hval.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
      Manifold.mfderiv_opens_subtype_val]
    exact hd y

/-- The end of the surface over a disc near whose end the map is standard. -/
theorem IsRegularFibre.exists_end (h : IsRegularFibre f φ) (hφ : IsCellTube N φ)
    (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0})) {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Nonempty F]
    {ι : F → M.carrier} (hι : IsEmbedding ι) (hr' : range ι = f ⁻¹' (φ '' {p | p.2 = 0}))
    (hιs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ ι) (hιd : ∀ y, Injective (mfderiv (𝓡 2) (𝓡∂ 4) ι y)) :
    ∃ s : EuclideanSpace ℝ (Fin 2) → F,
      (∀ x, 1 < ‖x‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ s x) ∧ InjOn s {x | 1 < ‖x‖} ∧
      (∀ r, 1 < r → IsClosed (s '' {x | r ≤ ‖x‖})) ∧
      (∀ r, 1 < r → IsCompact (s '' {x | r < ‖x‖})ᶜ) ∧ (∀ x, 1 < ‖x‖ → f (ι (s x)) = φ (x, 0)) ∧
      ∀ S : Set (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ S, 1 < ‖x‖) →
        ι '' (s '' S)ᶜ = f ⁻¹' (φ '' {p | p.1 ∉ S ∧ p.2 = 0}) := by
  have : Nonempty M.carrier := ⟨ι (Classical.arbitrary F)⟩
  obtain ⟨U, hU, hUs, hfU⟩ := hs.exists_isOpen f.continuous
  obtain ⟨g, hfg, hgf, hg⟩ := hfU.exists_inverse hU
  -- the coordinate along the disc
  let ρ : F → EuclideanSpace ℝ (Fin 2) := fun z => (invFun φ (f (ι z))).1
  have hρ : ∀ z, f (ι z) = φ (ρ z, 0) := fun z => by
    obtain ⟨p, hp, he⟩ := hr'.subset (mem_range_self z)
    simp only [ρ, ← he, leftInverse_invFun hφ.injective p]
    rw [← show p.2 = 0 from hp]
  have hρc : Continuous ρ := continuous_fst.comp (hφ.continuousOn_invFun.comp_continuous
    (f.continuous.comp hι.continuous) fun z => ⟨_, (hρ z).symm⟩)
  let s : EuclideanSpace ℝ (Fin 2) → F := fun x => invFun ι (g (φ (x, 0)))
  have hsι : ∀ x, φ (x, 0) ∈ U → ι (s x) = g (φ (x, 0)) := fun x hx => invFun_eq
    (hr'.superset (show f (g (φ (x, 0))) ∈ φ '' {p | p.2 = 0} from ⟨(x, 0), rfl, (hfg _ hx).symm⟩))
  have hxU : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖x‖ → φ (x, 0) ∈ U := fun x hx =>
    hUs ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  have hsρ : ∀ z, 1 ≤ ‖ρ z‖ → s (ρ z) = z := fun z hz => hι.injective (by
    rw [hsι _ (hxU _ hz), ← hρ]
    exact hgf _ (hρ z ▸ hxU _ hz))
  have hρs : ∀ x, φ (x, 0) ∈ U → ρ (s x) = x := fun x hx => by
    simp only [ρ, hsι x hx, hfg _ hx, leftInverse_invFun hφ.injective (x, 0)]
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ S, 1 < ‖x‖) → s '' S = ρ ⁻¹' S :=
    fun S hS => by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [mem_preimage, hρs x (hxU x (hS x hx).le)]
    · exact fun hz => ⟨ρ z, hz, hsρ z (hS _ hz).le⟩
  have hpre : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ S, 1 < ‖x‖) →
      ι '' (s '' S)ᶜ = f ⁻¹' (φ '' {p | p.1 ∉ S ∧ p.2 = 0}) := fun S hS => by
    rw [himg S hS]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(ρ z, 0), ⟨hz, rfl⟩, (hρ z).symm⟩
    · rintro ⟨⟨x, v⟩, ⟨hx, rfl : v = 0⟩, he⟩
      obtain ⟨z, rfl⟩ := hr'.superset (show f y ∈ φ '' {p | p.2 = 0} from ⟨(x, 0), rfl, he⟩)
      rw [hρ, hφ.injective.eq_iff] at he
      obtain rfl : x = ρ z := congrArg Prod.fst he
      exact ⟨z, hx, rfl⟩
  refine ⟨s, fun x hx => ?_, fun x hx y hy hxy => ?_, fun r hr => ?_, fun r hr => ?_,
    fun x hx => by rw [hρ, hρs x (hxU x hx.le)], hpre⟩
  · have hW : IsOpen {y : EuclideanSpace ℝ (Fin 2) | φ (y, 0) ∈ U} :=
      hU.preimage (hφ.isLocalDiffeomorph.contMDiff.continuous.comp (.prodMk_left _))
    have h4 : ∀ y, φ (y, 0) ∈ U → ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ (ι ∘ s) y := fun y hy =>
      ((hg _ hy).1.contMDiffAt.comp y ((hφ.isLocalDiffeomorph.contMDiff (y, 0)).comp y
        (contMDiffAt_id.prodMk contMDiffAt_const))).congr_of_eventuallyEq
          (eventually_of_mem (hW.mem_nhds hy) hsι)
    have h5 : ∀ y, φ (y, 0) ∈ U → ContMDiffAt (𝓡 2) (𝓡 2) ∞ s y := fun y hy =>
      contMDiffAt_of_comp_immersion hιs (hι.isInducing.continuousAt_iff.2 (h4 y hy).continuousAt)
        (Wall.isInteriorPoint _) (hιd _) (h4 y hy)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hW.mem_nhds (hxU x (le_of_lt hx))) h5) ?_
    have hρd : MDifferentiableAt (𝓡 2) (𝓡 2) ρ (s x) := by
      have h6 := (h _ (hr'.subset (mem_range_self (s x)))).1.self_of_nhds
      have h7 := (hφ.isLocalDiffeomorphAt_invFun (ρ (s x), 0)).contMDiffAt
      rw [← hρ] at h7
      exact (contMDiffAt_fst.comp _ ((h7.comp _ h6).comp _ (hιs _))).mdifferentiableAt (by simp)
    have h8 : Injective (mfderiv (𝓡 2) (𝓡 2) s x) := by
      have h6 : mfderiv (𝓡 2) (𝓡 2) (ρ ∘ s) x = mfderiv (𝓡 2) (𝓡 2) id x :=
        EventuallyEq.mfderiv_eq (eventually_of_mem (hW.mem_nhds (hxU x (le_of_lt hx))) hρs)
      rw [mfderiv_comp x hρd ((h5 x (hxU x (le_of_lt hx))).mdifferentiableAt (by simp)),
        mfderiv_id] at h6
      exact LeftInverse.injective (g := mfderiv (𝓡 2) (𝓡 2) ρ (s x)) fun v =>
        DFunLike.congr_fun h6 v
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡 2) (𝓡 2) s x).toLinearMap
    exact ⟨h8, LinearMap.injective_iff_surjective (f := L).1 h8⟩
  · rw [← hρs x (hxU x (le_of_lt hx)), hxy, hρs y (hxU y (le_of_lt hy))]
  · rw [himg {x | r ≤ ‖x‖} fun x hx => hr.trans_le hx]
    exact (isClosed_le continuous_const continuous_norm).preimage hρc
  · rw [hι.isCompact_iff, hpre {x | r < ‖x‖} fun x hx => hr.trans hx]
    convert (((((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).prod
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2))))).image
        hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed.preimage f.continuous).isCompact)
    ext p
    exact and_congr_left fun _ => not_lt.trans mem_closedBall_zero_iff.symm

/-- **The type of the surface over a disc** near whose end the map is standard. -/
theorem IsRegularFibre.exists_isOfType (h : IsRegularFibre f φ) (hφ : IsCellTube N φ)
    (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}))
    (hc : IsConnected (f ⁻¹' (φ '' {p | p.2 = 0}))) : ∃ g, ∀ r, 1 < r →
      Surface.IsOfType ↥(f ⁻¹' (φ '' {p | ‖p.1‖ ≤ r ∧ p.2 = 0})) g 1 0 ∧
      Surface.IsOfType ↥(f ⁻¹' (φ '' {p | ‖p.1‖ < r ∧ p.2 = 0})) g 0 1 := by
  obtain ⟨F, h1, h2, h3, o, ι, hι, hr', hιs, hιd⟩ := h.exists_surface hφ
  have := hι.t2Space
  let e : F ≃ₜ ↥(f ⁻¹' (φ '' {p | p.2 = 0})) := hι.toHomeomorph.trans (.setCongr hr')
  have : ConnectedSpace ↥(f ⁻¹' (φ '' {p | p.2 = 0})) := isConnected_iff_connectedSpace.1 hc
  have : ConnectedSpace F := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨s, hsd, hsi, hcl, hc, -, hS⟩ := h.exists_end hφ hs hι hr' hιs hιd
  obtain ⟨g, hg⟩ := exists_isOfType_of_end o one_pos hsd hsi hcl hc
  refine ⟨g, fun r hr => ⟨(hg r hr).1.of_homeomorph ((hι.homeomorphImage _).trans (.setCongr ?_)),
    (hg r hr).2.of_homeomorph ((hι.homeomorphImage _).trans (.setCongr ?_))⟩⟩
  · rw [hS {x | r < ‖x‖} fun x hx => hr.trans hx]
    simp only [mem_ofPred_eq, not_lt]
  · rw [hS {x | r ≤ ‖x‖} fun x hx => hr.trans_le hx]
    simp only [mem_ofPred_eq, not_le]

/-- **A disc is recognised by its end and its Euler characteristic.** -/
theorem IsRegularFibre.exists_isDiscFibre (h : IsRegularFibre f φ) (hφ : IsCellTube N φ)
    (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}))
    (hc : IsConnected (f ⁻¹' (φ '' {p | p.2 = 0})))
    (hχ : eulerCharacteristic ↥(f ⁻¹' (φ '' {p | p.2 = 0})) = 1) : ∃ σ, IsDiscFibre f φ σ := by
  obtain ⟨F, h1, h2, h3, o, ι, hι, hr', hιs, hιd⟩ := h.exists_surface hφ
  have := hι.t2Space
  let e : F ≃ₜ ↥(f ⁻¹' (φ '' {p | p.2 = 0})) := hι.toHomeomorph.trans (.setCongr hr')
  have : ConnectedSpace ↥(f ⁻¹' (φ '' {p | p.2 = 0})) := isConnected_iff_connectedSpace.1 hc
  have : ConnectedSpace F := e.symm.surjective.connectedSpace e.symm.continuous
  rw [← eulerCharacteristic_congr e] at hχ
  obtain ⟨s, hsd, hsi, hcl, hc, hsf, -⟩ := h.exists_end hφ hs hι hr' hιs hιd
  obtain ⟨σ, hσd, hσb, hσs⟩ := exists_plane_parametrisation o one_pos hsd hsi hcl hc hχ
  refine ⟨ι ∘ σ, hιs.comp hσd.contMDiff, hι.injective.comp hσb.1, fun x => ?_, ?_, fun x => ?_,
    fun x => ?_, 3, fun x hx => ?_⟩
  · rw [mfderiv_comp x (hιs.mdifferentiableAt (by simp)) ((hσd x).mdifferentiableAt (by simp))]
    exact (hιd _).comp ((hσd x).mfderivToContinuousLinearEquiv (by simp)).injective
  · rw [hσb.2.range_comp, hr']
  · exact (h _ (hr'.subset (mem_range_self _))).1
  · exact (h _ (hr'.subset (mem_range_self _))).2
  · rw [comp_apply, hσs x (by linarith), hsf x (by linarith)]

end HandleCalculus.Gompf
