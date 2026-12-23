/-
The loops of the boundary of a handlebody generate those of the handlebody.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The loops of the boundary of a handlebody

The standard handlebody lies between two sheets over a planar domain, so it is pushed vertically
onto its upper sheet. Hence the fundamental group of the boundary surface of every bordism which
realises an embedded handlebody maps onto that of the bordism.

## Main results

* `FusionFieldTheory.surjective_map_of_homotopy`: subspaces onto which the space is pushed.
* `FusionFieldTheory.exists_homeomorph_of_isSmoothHandlebody`: such a bordism and its boundary
  are the standard handlebody and its surface.
* `FusionFieldTheory.loopsGenerate_of_isSmoothHandlebody`: **the handlebody.**
-/

open scoped Manifold ContDiff Topology
open Set Function Filter CategoryTheory BordismB Manifold3

noncomputable section

namespace FusionFieldTheory

section Spaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- If the identity of a space is homotopic to a map which factors through a path-connected one,
the loops of the latter generate those of the space. -/
theorem surjective_map_of_homotopy [PathConnectedSpace Y] (ι : C(Y, X)) (r : C(X, Y))
    (F : (ι.comp r).Homotopy (ContinuousMap.id X)) (y : Y) :
    Surjective (FundamentalGroup.map ι y) := by
  let x := ι y
  let q : Path y (r x) := PathConnectedSpace.somePath y (r x)
  let Q : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk (r x) := Path.Homotopic.Quotient.mk q
  let Φ := FundamentalGroupoid.map ι
  let T : Φ.obj (FundamentalGroupoid.mk (r x)) ⟶ FundamentalGroupoid.mk x :=
    Path.Homotopic.Quotient.mk (F.evalAt x)
  let C : FundamentalGroup X x := FundamentalGroup.fromArrow (Φ.map Q ≫ T)
  -- every loop is conjugate to the image of a loop of the subspace
  have key : ∀ a : FundamentalGroup X x, ∃ h : FundamentalGroup Y y,
      a = C * FundamentalGroup.map ι y h * C⁻¹ := by
    intro a
    induction a using Quotient.inductionOn with
    | _ p =>
      let R : FundamentalGroupoid.mk (r x) ⟶ FundamentalGroupoid.mk (r x) :=
        Path.Homotopic.Quotient.mk (p.map r.continuous)
      let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x :=
        Path.Homotopic.Quotient.mk p
      have e : Φ.map R ≫ T = T ≫ P := by
        have h := Path.Homotopic.map_trans_evalAt F p
        have hid : p.map (map_continuous (ContinuousMap.id X)) = p := Path.ext rfl
        rw [hid] at h
        exact Quotient.sound h
      refine ⟨FundamentalGroup.fromArrow (Q ≫ R ≫ Groupoid.inv Q), ?_⟩
      change P = Groupoid.inv (Φ.map Q ≫ T) ≫ Φ.map (Q ≫ R ≫ Groupoid.inv Q) ≫ (Φ.map Q ≫ T)
      simp [Groupoid.inv_eq_inv, e]
  intro b
  obtain ⟨h, hh⟩ := key (C * b * C⁻¹)
  exact ⟨h, (mul_left_cancel (mul_right_cancel hh)).symm⟩

end Spaces

/-- The outgoing end of a region lies in its frontier: past the end the bicollar leaves the
region. -/
theorem outEnd_mem_frontier {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P : Set X} {L : ClosedOrientedManifold m}
    {W : BordismB (ClosedOrientedManifold.empty m) L} {j : W.carrier → X}
    (h : IsOutgoingRegion o P W j) (y : L.carrier) : j (W.outEnd y) ∈ frontier P := by
  refine ⟨subset_closure (h.range_eq ▸ mem_range_self _), fun hint => ?_⟩
  obtain ⟨β, ⟨Φ, hyΦ, heq⟩, hev⟩ := h.exists_bicollar y
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hβ0 : j (W.outEnd y) = β (0, y) := by
    have e := hev.self_of_nhds
    rw [h0] at e
    exact e
  have hcoord : Continuous fun p : EuclideanHalfSpace 1 × L.carrier =>
      (Manifold.halfLineCoord p.1, p.2) := IsOutgoingRegion.contMDiff_coordMap.continuous
  have hU : ∀ᶠ p in 𝓝 ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier),
      j (W.outCollar p) = β (Manifold.halfLineCoord p.1, p.2) ∧
        (Manifold.halfLineCoord p.1, p.2) ∈ Φ.source :=
    hev.and (hcoord.continuousAt.eventually (Φ.open_source.mem_nhds (show (_, _) ∈ _ by rwa [h0])))
  have hT := W.isOpenEmbedding_outCollar.isOpenMap.image_mem_nhds hU
  rw [h.isClosedEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at hT
  obtain ⟨V, hV, hVT⟩ := hT
  have hVP : V ∩ interior P ∈ 𝓝 (j (W.outEnd y)) :=
    inter_mem hV (isOpen_interior.mem_nhds hint)
  have hβc : ContinuousAt β (0, y) :=
    (Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds hyΦ)).congr
      (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hyΦ) heq.symm)
  have hpath : ContinuousAt (fun t : ℝ => ((-t, y) : ℝ × L.carrier)) 0 :=
    (continuous_neg.prodMk continuous_const).continuousAt
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ),
      β (-t, y) ∈ V ∩ interior P ∧ ((-t, y) : ℝ × L.carrier) ∈ Φ.source := by
    refine (hpath.eventually (p := fun z => β z ∈ V ∩ interior P) ?_).and
      (hpath.eventually (p := fun z => z ∈ Φ.source) ?_)
    · simp only [neg_zero]
      exact hβc.eventually_mem (hβ0 ▸ hVP)
    · simp only [neg_zero]
      exact Φ.open_source.mem_nhds hyΦ
  obtain ⟨t, ⟨⟨htV, htP⟩, htΦ⟩, ht⟩ := ((hneg.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨w, hw⟩ : β (-t, y) ∈ range j := h.range_eq ▸ interior_subset htP
  obtain ⟨p, ⟨hp, hpΦ⟩, rfl⟩ := hVT (show j w ∈ V from hw ▸ htV)
  have e : (Manifold.halfLineCoord p.1, p.2) = (-t, y) :=
    Φ.toPartialEquiv.injOn hpΦ htΦ ((heq hpΦ).symm.trans ((hp.symm.trans hw).trans (heq htΦ)))
  have := (congrArg Prod.fst e).symm.trans_ge (Manifold.halfLineCoord_nonneg p.1)
  exact absurd ht (not_lt.2 (neg_nonneg.1 this))

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of a vertical segment over the point `q`, from its height to the upper sheet. -/
private def lift (g : ℕ) (t : ℝ) (q : E3) : E3 :=
  !₂[q 0, q 1, (1 - t) * √(Surface.StandardModel.profile g (q 0) (q 1)) + t * q 2]

/-- Vertical segments from the handlebody to the upper sheet stay in the handlebody, and the upper
sheet is in the surface. -/
private theorem lift_spec (g : ℕ) {q : E3} (hq : q ∈ smoothHandlebody g) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : lift g t q ∈ smoothHandlebody g ∧
      lift g 0 q ∈ Surface.StandardModel.carrier g := by
  set P := Surface.StandardModel.profile g (q 0) (q 1) with hP
  have hq' : q 2 ^ 2 ≤ P := hq
  have hP0 : 0 ≤ P := (sq_nonneg _).trans hq'
  have habs : |q 2| ≤ √P := Real.abs_le_sqrt hq'
  constructor
  · show ((1 - t) * √P + t * q 2) ^ 2 ≤ P
    have hle : |(1 - t) * √P + t * q 2| ≤ √P := by
      rw [abs_le]
      obtain ⟨ha, hb⟩ := abs_le.1 habs
      constructor <;> nlinarith [Real.sqrt_nonneg P]
    calc ((1 - t) * √P + t * q 2) ^ 2 = |(1 - t) * √P + t * q 2| ^ 2 := (sq_abs _).symm
      _ ≤ √P ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = P := Real.sq_sqrt hP0
  · show ((1 - 0) * √P + 0 * q 2) ^ 2 = P
    simp [Real.sq_sqrt hP0]

/-- A bordism which realises an embedded handlebody is the standard one, and its outgoing end the
standard surface, by homeomorphisms through the embedding. -/
theorem exists_homeomorph_of_isSmoothHandlebody {M : ClosedOrientedManifold 3} {g : ℕ}
    {K : Set M.carrier} (hK : IsSmoothHandlebody g K)
    {o : Manifold.Orientation (𝓡∂ 3) M.toBordism.carrier} {L : ClosedOrientedManifold 2}
    {W : BordismB (ClosedOrientedManifold.empty 2) L} {j : W.carrier → M.toBordism.carrier}
    (hW : IsOutgoingRegion o K W j) :
    ∃ (f : E3 → M.carrier) (e : smoothHandlebody g ≃ₜ W.carrier)
      (s : Surface.StandardModel.carrier g ≃ₜ L.carrier),
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g) ∧ f '' smoothHandlebody g = K ∧
        (∀ q, j (e q) = (f q : M.toBordism.carrier)) ∧
        ∀ q : Surface.StandardModel.carrier g, W.outEnd (s q) = e ⟨q, le_of_eq q.2⟩ := by
  obtain ⟨f, hf, hinj, rfl⟩ := hK
  have : CompactSpace (smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  -- the bordism is the standard handlebody
  have hex : ∀ q : smoothHandlebody g, ∃ w, j w = (f q : M.toBordism.carrier) := fun q => by
    have h : (f q : M.toBordism.carrier) ∈ range j := by
      rw [hW.range_eq]
      exact mem_image_of_mem f q.2
    exact h
  choose h hh using hex
  have hcont : Continuous h := by
    rw [hW.isClosedEmbedding.isInducing.continuous_iff]
    rw [show j ∘ h = fun q : smoothHandlebody g => (f q : M.toBordism.carrier) from funext hh]
    exact hf.contMDiffOn.continuousOn.domRestrict
  have hbij : Bijective h := by
    refine ⟨fun a b hab => Subtype.ext (hinj a.2 b.2 ?_), fun w => ?_⟩
    · exact (hh a).symm.trans ((congrArg j hab).trans (hh b))
    · have hw : j w ∈ f '' smoothHandlebody g := hW.range_eq ▸ mem_range_self w
      obtain ⟨q, hq, hqw⟩ := hw
      exact ⟨⟨q, hq⟩, hW.injective ((hh ⟨q, hq⟩).trans hqw)⟩
  let e : smoothHandlebody g ≃ₜ W.carrier :=
    hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hbij)
  have hfront : frontier (f '' smoothHandlebody g) = f '' Surface.StandardModel.carrier g :=
    IsSmoothHandlebody.frontier_eq hf hinj
  -- the outgoing end is the standard surface
  have hend : ∀ q : smoothHandlebody g,
      (q : E3) ∈ Surface.StandardModel.carrier g ↔ ∃ y, W.outEnd y = e q := by
    intro q
    constructor
    · intro hq
      by_contra hne
      have hw : e q ∉ W.outCollar '' {p | p.1.1 0 = 0} := fun hw => by
        obtain ⟨y, hy⟩ := IsOutgoingRegion.exists_eq_outCollar_zero hw
        exact hne ⟨y, hy.symm⟩
      have hmem : range j ∈ 𝓝 (j (e q)) := by
        obtain ⟨Φ, hwΦ, heq⟩ := hW.isLocalDiffeomorphAt _ hw
        rw [heq hwΦ]
        refine Filter.mem_of_superset
          ((Φ.open_target).mem_nhds (Φ.toPartialEquiv.map_source hwΦ)) fun z hz => ?_
        exact ⟨_, (heq (Φ.toPartialEquiv.map_target hz)).trans (Φ.toPartialEquiv.right_inv hz)⟩
      have hint : j (e q) ∈ interior (f '' smoothHandlebody g) :=
        mem_interior_iff_mem_nhds.2 (hW.range_eq ▸ hmem)
      have hfrq : j (e q) ∈ frontier (f '' smoothHandlebody g) := by
        rw [show j (e q) = f q from hh q, hfront]
        exact mem_image_of_mem f hq
      exact hfrq.2 hint
    · rintro ⟨y, hy⟩
      have h1 : (f q : M.toBordism.carrier) ∈ frontier (f '' smoothHandlebody g) := by
        rw [← show j (e q) = f q from hh q, ← hy]
        exact outEnd_mem_frontier hW y
      rw [hfront] at h1
      obtain ⟨q', hq', hqq⟩ := h1
      have hsub : Surface.StandardModel.carrier g ⊆ smoothHandlebody g := fun z hz => le_of_eq hz
      rwa [← hinj (hsub hq') q.2 hqq]
  have hendInj : Injective W.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_outCollar hab)).2
  have : CompactSpace (Surface.StandardModel.carrier g) :=
    isCompact_iff_compactSpace.1 (frontier_smoothHandlebody g ▸
      (isCompact_smoothHandlebody g).of_isClosed_subset isClosed_frontier
        (isClosed_smoothHandlebody g).frontier_subset)
  -- the surface is the outgoing end
  let incl : Surface.StandardModel.carrier g → smoothHandlebody g :=
    fun q => ⟨q, le_of_eq q.2⟩
  have hs : ∀ q : Surface.StandardModel.carrier g, ∃ y, W.outEnd y = e (incl q) :=
    fun q => (hend (incl q)).1 q.2
  choose s hs using hs
  have hemb : Topology.IsClosedEmbedding W.outEnd := W.outEnd.continuous.isClosedEmbedding hendInj
  have hscont : Continuous s := by
    rw [hemb.isInducing.continuous_iff]
    rw [show W.outEnd ∘ s = fun q => e (incl q) from funext hs]
    exact e.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hssurj : Surjective s := fun y => by
    obtain ⟨q, hq⟩ := e.surjective (W.outEnd y)
    exact ⟨⟨q, (hend q).2 ⟨y, hq.symm⟩⟩, hendInj ((hs _).trans hq)⟩
  have hsinj : Injective s := fun a b hab => by
    have h' : incl a = incl b := e.injective ((hs a).symm.trans ((congrArg W.outEnd hab).trans
      (hs b)))
    exact Subtype.ext (congrArg (fun q : smoothHandlebody g => (q : E3)) h' :)
  exact ⟨f, e, hscont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective s ⟨hsinj, hssurj⟩), hf, rfl,
    hh, hs⟩

/-- **The handlebody.** The boundary of a bordism which realises an embedded handlebody is
connected, so is the bordism, and the loops of the boundary generate those of the bordism. -/
theorem loopsGenerate_of_isSmoothHandlebody {M : ClosedOrientedManifold 3} {g : ℕ}
    {K : Set M.carrier} (hK : IsSmoothHandlebody g K)
    {o : Manifold.Orientation (𝓡∂ 3) M.toBordism.carrier} {L : ClosedOrientedManifold 2}
    {W : BordismB (ClosedOrientedManifold.empty 2) L} {j : W.carrier → M.toBordism.carrier}
    (hW : IsOutgoingRegion o K W j) :
    PathConnectedSpace W.carrier ∧ PathConnectedSpace L.carrier ∧
      ∀ y, Surjective (FundamentalGroup.map W.outEnd y) := by
  obtain ⟨f, e, s, -, -, -, hs⟩ := exists_homeomorph_of_isSmoothHandlebody hK hW
  have hWc : PathConnectedSpace W.carrier :=
    have : PathConnectedSpace (smoothHandlebody g) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_smoothHandlebody g)
    e.surjective.pathConnectedSpace e.continuous
  have hLc : PathConnectedSpace L.carrier :=
    have : PathConnectedSpace (Surface.StandardModel.carrier g) :=
      isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
    s.surjective.pathConnectedSpace s.continuous
  refine ⟨hWc, hLc, fun y => ?_⟩
  -- push the handlebody onto the upper sheet
  have hP : Continuous fun q : E3 => Surface.StandardModel.profile g (q 0) (q 1) := by
    unfold Surface.StandardModel.profile
    fun_prop
  have hlift : Continuous fun p : ℝ × E3 => lift g p.1 p.2 := by
    have hsq : Continuous fun p : ℝ × E3 =>
        √(Surface.StandardModel.profile g (p.2 0) (p.2 1)) :=
      Real.continuous_sqrt.comp (hP.comp continuous_snd)
    unfold lift
    fun_prop
  let top : C(smoothHandlebody g, Surface.StandardModel.carrier g) :=
    ⟨fun q => ⟨lift g 0 q, (lift_spec g q.2 le_rfl zero_le_one).2⟩,
      (hlift.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let r : C(W.carrier, L.carrier) :=
    ⟨fun w => s (top (e.symm w)), s.continuous.comp (top.continuous.comp e.symm.continuous)⟩
  let H : C(unitInterval × W.carrier, W.carrier) :=
    ⟨fun p => e ⟨lift g p.1 (e.symm p.2), (lift_spec g (e.symm p.2).2 p.1.2.1 p.1.2.2).1⟩,
      e.continuous.comp ((hlift.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd)))).subtype_mk _)⟩
  refine surjective_map_of_homotopy W.outEnd r
    ⟨H, fun w => ?_, fun w => ?_⟩ y
  · exact (hs (top (e.symm w))).symm
  · have hz : lift g 1 (e.symm w) = (e.symm w : E3) := by
      ext i
      fin_cases i <;> simp [lift]
    change e ⟨lift g 1 (e.symm w), _⟩ = w
    simp [hz]

end FusionFieldTheory
