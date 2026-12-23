/-
Bifold connections are bifold bundles with a connection in orbifold frames.
-/
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.FromFrames
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.ToFrames

/-!
# Bifold connections in frames

The library gives a bifold connection by a bifold bundle `InstantonWeb.BifoldBundle`, its changes of
frames between the charts, and `InstantonWeb.BifoldBundle.IsConnection`, its components in the
frames.  The source has an oriented bundle of rank three with an `SO(3)` connection over the regular
part, whose pull-backs by the charts extend.  Here these two notions are shown to be the same, with
their isomorphisms.

## Main results

* `InstantonWeb.SO3Connection.IsFramed.exists_isBundleIso`: an isomorphism of bifold connections is
  given by rotations of the frames.
* `InstantonWeb.SO3Connection.IsFramed.exists_isPullback`: rotations of the frames give an
  isomorphism.
* `InstantonWeb.SO3Connection.bifoldConnection_frames`: the comparison.
-/

open scoped Manifold ContDiff Topology
open Bundle Set TopologicalSpace FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.SO3Connection

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S}
  {P P' : BifoldBundle A} {B B' : FrameOneForm A} {hB : P.IsConnection B}
  {hB' : P'.IsConnection B'} {V V' : SO3Connection I A.regularPart}
  {Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)}
  {Ψ' : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V'.Fibre (A.regularChart i x)}
  {F : ∀ p, V.Fibre p ≃ₗᵢ[ℝ] V'.Fibre p}

/-- An isomorphism in frames at the free points of a chart. -/
def frameMap
    (Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x))
    (Ψ' : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V'.Fibre (A.regularChart i x))
    (F : ∀ p, V.Fibre p ≃ₗᵢ[ℝ] V'.Fibre p) (i : A.Index) (x : A.freePart i) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Ψ i x).trans ((F (A.regularChart i x)).trans (Ψ' i x).symm)

/-- The isomorphism in frames. -/
theorem apply_frameMap (i : A.Index) (x : A.freePart i) (u : EuclideanSpace ℝ (Fin 3)) :
    Ψ' i x (frameMap Ψ Ψ' F i x u) = F (A.regularChart i x) (Ψ i x u) :=
  (Ψ' i x).apply_symm_apply _

/-- In frames an isomorphism is a change of frames which respects the connections. -/
theorem IsFramed.pullsBackAt_frameMap (h : V.IsFramed hB Ψ) (h' : V'.IsFramed hB' Ψ')
    (hF : V.IsPullback V' id F) (i : A.Index) (x : A.freePart i) :
    (frameProduct hB i).PullsBackAt (frameProduct hB' i) id (frameMap Ψ Ψ' F i) x := by
  have h1 : (frameProduct hB i).PullsBackAt V' (A.regularChart i)
      (fun x => (Ψ i x).trans (F (A.regularChart i x))) x :=
    PullsBackAt.comp (hF.pullsBackAt (A.regularChart i x)) ((h.isPullback i).pullsBackAt x)
      contMDiffAt_id (contMDiff_regularChart i x) fun _ _ => rfl
  exact PullsBackAt.factor ((h'.isPullback i).pullsBackAt x) h1 (contMDiff_regularChart i x)
    contMDiffAt_id fun z u => congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _)
      (apply_frameMap i z u)

/-- In frames an isomorphism extends smoothly to the whole charts. -/
theorem IsFramed.exists_extension (h : V.IsFramed hB Ψ) (h' : V'.IsFramed hB' Ψ')
    (hF : V.IsPullback V' id F) (i : A.Index) : ∃ t : Coord n → End3,
      ContDiffOn ℝ ∞ t (A.domain i) ∧
      (∀ x : A.freePart i, t x = (frameMap Ψ Ψ' F i x : End3)) ∧
      ∀ r, A.IsRegularPoint i r → ∀ v,
        fderiv ℝ t r v = t r * formOf (B i) r v - formOf (B' i) r v * t r := by
  classical
  let g (r : Coord n) : End3 :=
    if hr : A.IsRegularPoint i r then (frameMap Ψ Ψ' F i ⟨r, hr⟩ : End3) else 0
  have hg (x : A.freePart i) : g x = (frameMap Ψ Ψ' F i x : End3) := dif_pos x.2
  have h1 : ∀ r, A.IsRegularPoint i r → ContDiffAt ℝ ∞ g r ∧
      ∀ v, fderiv ℝ g r v = g r * formOf (B i) r v - formOf (B' i) r v * g r := fun r hr => by
    have h2 := (pullsBackAt_chartProduct_iff_fderiv (ψ := id) (g := g) (fun _ => rfl)
      contDiffAt_id fun y u => DFunLike.congr_fun (hg y) u).1
        (h.pullsBackAt_frameMap h' hF i ⟨r, hr⟩)
    simpa only [fderiv_id, id, ContinuousLinearMap.id_apply] using h2
  obtain ⟨t, ht, htg⟩ := exists_contDiffOn_of_fderiv (T := A.axes i) (A.isOpen_domain i)
    (contDiffOn_formOf (hB.1 i)) (contDiffOn_formOf (hB'.1 i)) fun r hr hf => h1 r ⟨hr, hf⟩
  refine ⟨t, ht, fun x => (htg x x.2.1 x.2.2).trans (hg x), fun r hr v => ?_⟩
  have h2 : t =ᶠ[𝓝 r] g := by
    filter_upwards [(GaugeAnalysis.isOpen_isRegularPoint A i).mem_nhds hr] with y hy
      using htg y hy.1 hy.2
  rw [h2.fderiv_eq, (h1 r hr).2, h2.self_of_nhds]

/-- **Isomorphisms in frames.**  An isomorphism of bifold connections is given by rotations of the
frames. -/
theorem IsFramed.exists_isBundleIso (h : V.IsFramed hB Ψ) (h' : V'.IsFramed hB' Ψ')
    (hF : V.IsPullback V' id F) : ∃ τ : FrameZeroForm A, P.IsBundleIso P' τ ∧ Carries τ B B' ∧
      ∀ i (x : A.freePart i) u, F (A.regularChart i x) (Ψ i x u) = Ψ' i x (τ i x u) := by
  choose τ hτ hτF hτd using h.exists_extension h' hF
  have hR (i : A.Index) (x : A.freePart i) : IsRotation (τ i x) := by
    rw [hτF]
    exact isRotation_of_map_eq _ (map_trans_eq ((h.isPullback i).map_orientation x)
      (map_trans_eq (hF.map_orientation _) (map_symm_eq ((h'.isPullback i).map_orientation x))))
  have hF' (i : A.Index) (x : A.freePart i) (u : EuclideanSpace ℝ (Fin 3)) :
      F (A.regularChart i x) (Ψ i x u) = Ψ' i x (τ i x u) := by
    rw [hτF]
    exact (apply_frameMap i x u).symm
  refine ⟨τ, ⟨hτ, fun i x hx => ⟨?_, ?_⟩, fun i j x y hx hy hxy => ?_⟩, fun i x hx μ => ?_, hF'⟩
  · have hc : ContinuousOn (fun r => star (τ i r) * τ i r) (A.domain i) :=
      ((starL' ℝ : End3 ≃L[ℝ] End3).continuous.comp_continuousOn (hτ i).continuousOn).mul
        (hτ i).continuousOn
    exact eqOn_of_isFree (A.isOpen_domain i) hc continuousOn_const
      (fun r hr hf => (hR i ⟨r, hr, hf⟩).1) hx
  · exact eqOn_of_isFree (A.isOpen_domain i)
      (ContinuousLinearMap.continuous_det.comp_continuousOn (hτ i).continuousOn) continuousOn_const
      (fun r hr hf => (hR i ⟨r, hr, hf⟩).2) hx
  · let G (z : TotalSpace (EuclideanSpace ℝ (Fin 3)) V.Fibre) :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) V'.Fibre := ⟨z.proj, F z.proj z.2⟩
    refine ContinuousLinearMap.ext fun u => frame_injective (Ψ := Ψ') (x := ⟨y, hy⟩) ?_
    have h1 := h'.transition_eq i j ⟨x, hx⟩ ⟨y, hy⟩ hxy (τ i x u)
    have h2 := congrArg G (h.transition_eq i j ⟨x, hx⟩ ⟨y, hy⟩ hxy u)
    simp only [G] at h2
    exact h1.trans ((congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _)
      (hF' i ⟨x, hx⟩ u).symm).trans
      (h2.symm.trans (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) (hF' j ⟨y, hy⟩ _))))
  · refine eqOn_of_isFree (T := A.axes i) (f := fun r => B' i r μ * τ i r)
      (g := fun r => τ i r * B i r μ - pderiv μ (τ i) r) (A.isOpen_domain i)
      ((hB'.1 i μ).continuousOn.mul (hτ i).continuousOn)
      (((hτ i).continuousOn.mul (hB.1 i μ).continuousOn).sub (((hτ i).continuousOn_fderiv_of_isOpen
        (A.isOpen_domain i) (by simp)).clm_apply continuousOn_const)) (fun r hr hf => ?_) hx
    have h1 := hτd i r ⟨hr, hf⟩ (EuclideanSpace.single μ 1)
    rw [formOf_single, formOf_single] at h1
    rw [pderiv, h1, sub_sub_cancel]

section Converse

variable {τ : FrameZeroForm A}

/-- The rotation of the frame at a free point. -/
def turnFrame (hτ : P.IsBundleIso P' τ) (i : A.Index) (x : A.freePart i) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (hτ.2.1 i x x.2.1).toIsometry

/-- Rotations of the frames that respect the changes of frames give the same map at all points of
charts over one point. -/
theorem IsFramed.turnFrame_eq (h : V.IsFramed hB Ψ) (h' : V'.IsFramed hB' Ψ')
    (hτ : P.IsBundleIso P' τ) {i j : A.Index} (x : A.freePart i) (y : A.freePart j)
    (e : A.regularChart j y = A.regularChart i x) (u : EuclideanSpace ℝ (Fin 3)) :
    V'.fibreCast e (Ψ' j y (turnFrame hτ j y ((Ψ j y).symm (V.fibreCast e.symm (Ψ i x u))))) =
      Ψ' i x (τ i x u) := by
  have hxy : A.chart i x = A.chart j y := congrArg Subtype.val e.symm
  have h1 : (Ψ j y).symm (V.fibreCast e.symm (Ψ i x u)) = P.transition i j x y u := by
    refine frame_injective (Ψ := Ψ) (x := y) ?_
    rw [h.transition_eq i j x y hxy u, LinearIsometryEquiv.apply_symm_apply]
    exact V.mk_fibreCast e.symm (Ψ i x u)
  have h2 : turnFrame hτ j y (P.transition i j x y u) = P'.transition i j x y (τ i x u) :=
    congrArg (fun a : End3 => a u) (hτ.2.2 i j x y x.2 y.2 hxy).symm
  rw [h1, h2]
  have h3 := (V'.mk_fibreCast e _).trans (h'.transition_eq i j x y hxy (τ i x u))
  exact eq_of_heq (TotalSpace.mk.inj h3).2

/-- Rotations of the frames that respect the changes of frames define a map of the bundles. -/
theorem IsFramed.exists_map (h : V.IsFramed hB Ψ) (h' : V'.IsFramed hB' Ψ')
    (hτ : P.IsBundleIso P' τ) : ∃ F : ∀ p, V.Fibre p ≃ₗᵢ[ℝ] V'.Fibre p,
      ∀ i (x : A.freePart i) u, F (A.regularChart i x) (Ψ i x u) = Ψ' i x (τ i x u) := by
  have h0 (p : A.regularPart) : ∃ i, ∃ x : A.freePart i, A.regularChart i x = p := by
    obtain ⟨i, x, hx, hp⟩ := GaugeAnalysis.exists_isRegularPoint A p.2
    exact ⟨i, ⟨x, hx⟩, Subtype.ext hp⟩
  choose l z hz using h0
  exact ⟨fun p => (V.fibreCast (hz p).symm).trans ((Ψ _ (z p)).symm.trans
    ((turnFrame hτ _ (z p)).trans ((Ψ' _ (z p)).trans (V'.fibreCast (hz p))))), fun i x u =>
      h.turnFrame_eq h' hτ x _ (hz _) u⟩

/-- The chart has a smooth inverse near a free point. -/
theorem exists_inverse {i : A.Index} (x : A.freePart i) : ∃ g : A.regularPart → A.freePart i,
    ContMDiffAt I 𝓘(ℝ, Coord n) ∞ g (A.regularChart i x) ∧ g (A.regularChart i x) = x ∧
      ∀ᶠ q in 𝓝 (A.regularChart i x), A.regularChart i (g q) = q := by
  classical
  obtain ⟨O, t, hO, hxO, hOr, hO', ht, hts⟩ := GaugeAnalysis.exists_chartInverse A x.2
  let g (q : A.regularPart) : A.freePart i := if h : A.IsRegularPoint i (t q) then ⟨t q, h⟩ else x
  have hg : ∀ q : A.regularPart, (q : M) ∈ A.chart i '' O →
      (g q : Coord n) = t q ∧ A.regularChart i (g q) = q := by
    rintro q ⟨r, hr, hrq⟩
    have h1 : t q = r := by rw [← hrq, ht r hr]
    have h2 : g q = ⟨t q, h1 ▸ hOr hr⟩ := dif_pos _
    rw [h2]
    exact ⟨rfl, Subtype.ext ((congrArg (A.chart i) h1).trans hrq)⟩
  have hN : ∀ᶠ q : A.regularPart in 𝓝 (A.regularChart i x), (q : M) ∈ A.chart i '' O :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hO'.mem_nhds ⟨x, hxO, rfl⟩)
  refine ⟨g, (ContMDiffAt.subtypeVal_comp_iff (A.freePart i) g _).1 ?_, Subtype.ext
    ((hg _ hN.self_of_nhds).1.trans (ht x hxO)), hN.mono fun q hq => (hg q hq).2⟩
  exact ((hts.contMDiffAt (hO'.mem_nhds ⟨x, hxO, rfl⟩)).comp (A.regularChart i x)
    (contMDiff_subtype_val _)).congr_of_eventuallyEq (hN.mono fun q hq => (hg q hq).1)

omit [IsManifold I ∞ M] in
/-- Rotations of the frames which respect the connections give pull-backs. -/
theorem pullsBackAt_turnFrame (hτ : P.IsBundleIso P' τ) (hC : Carries τ B B') (i : A.Index)
    (x : A.freePart i) :
    (frameProduct hB i).PullsBackAt (frameProduct hB' i) id (turnFrame hτ i) x := by
  refine (pullsBackAt_chartProduct_iff_fderiv (ψ := id) (g := τ i) (fun _ => rfl) contDiffAt_id
    fun y u => rfl).2 ⟨(hτ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds x.2.1), fun v => ?_⟩
  rw [fderiv_id]
  refine apply_eq_of_single (fun μ => ?_) v
  rw [formOf_single, id, formOf_single]
  exact eq_sub_iff_add_eq'.2 (add_eq_of_eq_sub (hC i x x.2.1 μ))

/-- **Isomorphisms from frames.**  Rotations of the frames which respect the changes of frames and
the connections are an isomorphism of bifold connections. -/
theorem IsFramed.exists_isPullback (h : V.IsFramed hB Ψ) (h' : V'.IsFramed hB' Ψ')
    (hτ : P.IsBundleIso P' τ) (hC : Carries τ B B') : ∃ F : ∀ p, V.Fibre p ≃ₗᵢ[ℝ] V'.Fibre p,
      V.IsPullback V' id F ∧
        ∀ i (x : A.freePart i) u, F (A.regularChart i x) (Ψ i x u) = Ψ' i x (τ i x u) := by
  obtain ⟨F, hF⟩ := h.exists_map h' hτ
  have h0 (p : A.regularPart) : ∃ i, ∃ x : A.freePart i, A.regularChart i x = p := by
    obtain ⟨i, x, hx, hp⟩ := GaugeAnalysis.exists_isRegularPoint A p.2
    exact ⟨i, ⟨x, hx⟩, Subtype.ext hp⟩
  refine ⟨F, ⟨contMDiff_id, fun p => ?_, fun p => ?_⟩, hF⟩ <;> obtain ⟨i, x, rfl⟩ := h0 p
  · have h1 : (Ψ i x).trans (F (A.regularChart i x)) =
        (hτ.2.1 i x x.2.1).toIsometry.trans (Ψ' i x) := LinearIsometryEquiv.ext fun u => hF i x u
    have h2 := map_trans_eq (hτ.2.1 i x x.2.1).map_toIsometry ((h'.isPullback i).map_orientation x)
    rw [← h1] at h2
    exact (congrArg (Orientation.map (Fin 3) (F (A.regularChart i x)).toLinearEquiv)
      ((h.isPullback i).map_orientation x).symm).trans ((map_trans_eq rfl rfl).symm.trans h2)
  · have h1 : (frameProduct hB i).PullsBackAt V' (A.regularChart i)
        (fun x => (turnFrame hτ i x).trans (Ψ' i x)) x :=
      PullsBackAt.comp ((h'.isPullback i).pullsBackAt x) (pullsBackAt_turnFrame hτ hC i x)
        (contMDiff_regularChart i x) contMDiffAt_id fun _ _ => rfl
    obtain ⟨g, hg, hgx, hfg⟩ := exists_inverse x
    exact PullsBackAt.descend ((h.isPullback i).pullsBackAt x) h1 (hF i)
      (contMDiff_regularChart i x) hg hgx hfg

end Converse

/-- **Bifold connections in frames.**  Over convex charts the bundles with connection on the regular
part that are bifold connections are those which are given by frames, that is by a bifold bundle and
a connection on it.  Every such pair gives a bifold connection, and two bifold connections are
isomorphic exactly if the pairs are. -/
theorem bifoldConnection_frames [FiniteDimensional ℝ E] (A : BifoldAtlas n I M S)
    (hA : ∀ i, Convex ℝ (A.domain i)) :
    (∀ V : SO3Connection I A.regularPart, V.IsBifoldConnection ↔
      ∃ (P : BifoldBundle A) (B : FrameOneForm A) (hB : P.IsConnection B)
        (Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)),
        V.IsFramed hB Ψ) ∧
    (∀ (P : BifoldBundle A) (B : FrameOneForm A) (hB : P.IsConnection B),
      ∃ (V : SO3Connection I A.regularPart)
        (Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)),
        V.IsFramed hB Ψ) ∧
    ∀ (V V' : SO3Connection I A.regularPart) (P P' : BifoldBundle A) (B B' : FrameOneForm A)
      (hB : P.IsConnection B) (hB' : P'.IsConnection B')
      (Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x))
      (Ψ' : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V'.Fibre (A.regularChart i x)),
      V.IsFramed hB Ψ → V'.IsFramed hB' Ψ' →
        ((∃ F, V.IsPullback V' id F) ↔ ∃ τ, P.IsBundleIso P' τ ∧ Carries τ B B') :=
  ⟨fun _ => ⟨fun hV => hV.exists_isFramed hA, fun ⟨_, _, _, _, h⟩ => h.isBifoldConnection⟩,
    fun _ _ hB => ⟨ofFrames hB, chartFrame hB, isFramed_ofFrames hB⟩,
    fun _ _ _ _ _ _ _ _ _ _ h h' =>
      ⟨fun ⟨_, hF⟩ => (h.exists_isBundleIso h' hF).imp fun _ hτ => ⟨hτ.1, hτ.2.1⟩,
        fun ⟨_, hτ, hC⟩ => (h.exists_isPullback h' hτ hC).imp fun _ hF => hF.1⟩⟩

end InstantonWeb.SO3Connection

end
