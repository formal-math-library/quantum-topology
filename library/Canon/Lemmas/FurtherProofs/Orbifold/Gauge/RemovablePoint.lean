/-
Isomorphisms of bundles over an orbifold extend over finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RemovablePoint
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet

/-!
# Isomorphisms of bundles over an orbifold near removable points

Let two bundles of quaternion algebras over an orbifold of dimension at least two be isomorphic
outside finitely many points.  If the isomorphism carries a connection which is smooth everywhere to
another such connection, then it extends over the points, up to its values at the singular points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isBundleMap_of_isClosed`: closed
  sets over which the isomorphism extends on the manifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isBundleMap_of_finite`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs

/-- The difference of the connections is the reference connection of the first bundle. -/
private theorem InstantonKnot.QuaternionBundle.IsBundleMap.recentre_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {T' : InstantonKnot.MetricFrame I' N n}
    {F : InstantonKnot.QuaternionBundle T} {F' : InstantonKnot.QuaternionBundle T'}
    {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : N → Matrix (Fin n) (Fin n) ℝ}
    {a b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b)
    (ha : F'.forms.IsSmooth a) (hb : ∀ x ∈ j.source, b x = a x) :
    (F'.recentre ha).IsBundleMap F j U B 0 where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mfderiv_frame := h.mfderiv_frame
  map_mul := h.map_mul
  isCovered := h.isCovered
  re_eq_zero _ _ := rfl
  deriv_comp {x φ} i hx hφ := by
    rw [InstantonKnot.QuaternionBundle.deriv_recentre, h.deriv_comp i hx hφ, hb x hx]
    simp [Ring.lie_def]

namespace Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T T₁ : MetricFrame I X n}
  {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {O : Set X} {hO : IsOpen O}
  {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X → Matrix (Fin n) (Fin n) ℝ}
  {b A A₁ : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- An isomorphism which keeps the connections is given near each point over the identity of the
manifold. -/
theorem QuaternionBundle.IsBundleMap.exists_isBundleMap_ofSet
    (h : F₁.IsBundleMap F ((OpenPartialHomeomorph.refl X).restrOpen O hO) U B b)
    (hA : F.IsConnection A) (hA₁ : F₁.IsConnection A₁)
    (hb : ∀ x ∈ O, formMap (B x) (U x).symm (A x) + b x = A₁ x) {y : Cover I X} (hy : proj y ∈ O) :
    ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (C : Cover I X → Matrix (Fin n) (Fin n) ℝ), y ∈ s ∧
        (F₁.recentre hA₁.1).onCover.IsBundleMap (F.recentre hA.1).onCover (.ofSet s hs) W C 0 ∧
          ∀ z ∈ s, z ∈ regular → W z = U (proj z) := by
  have h1 := h.recentre hA
  obtain ⟨e, W, C, c, he⟩ := h1.exists_lift ⟨mem_univ _, hy⟩
  obtain ⟨s, hs, hso, hys⟩ := eventually_nhds_iff.1 ((h1.shift_eventuallyEq he).and
    (e.open_source.mem_nhds he.lift_mem_source))
  have h2 := (he.isBundleMap.restrOpen hso).recentre_left (isConnection_comp_proj_iff.2 hA₁).1
    fun z hz => (hs z hz.2).1.symm.trans ((add_comm _ _).trans (hb _ (he.proj_mem_source hz.1).2))
  -- the moves keep the connections
  set m := base y
  have hm : IsMove I (proj : Cover I X → X) (move m) :=
    ⟨contMDiffOn_move m, contMDiffOn_move_symm m, proj_move m⟩
  set e' := e.restrOpen s hso
  have hd : IsMove I (proj : Cover I X → X) ((move m).symm.trans e') := hm.symm.trans
    ⟨h2.contMDiffOn, h2.contMDiffOn_symm, fun hz => he.proj_apply hz.1⟩
  set d := (move m).symm.trans e'
  obtain ⟨U₁, B₁, h3, hU₁⟩ := InstantonKnot.QuaternionBundle.exists_isBundleMap_of_dense
    (F := (F₁.recentre hA₁.1).onCover) (F' := (F₁.recentre hA₁.1).onCover) dense_regular
      ((F₁.recentre hA₁.1).isIdentificationOn_of_isMove hm.symm)
  obtain ⟨U₂, B₂, h4, hU₂⟩ := InstantonKnot.QuaternionBundle.exists_isBundleMap_of_dense
    (F := (F.recentre hA.1).onCover) (F' := (F.recentre hA.1).onCover) dense_regular
      ((F.recentre hA.1).isIdentificationOn_of_isMove hd.symm)
  have h5 := ((h3.trans h2).trans h4).congr (Setoid.symm d.self_trans_symm)
  have hmy : (move m).symm y = lift (proj y) := by
    rw [← move_base y, (move m).left_inv (lift_mem_source y), proj_move m (lift_mem_source y),
      proj_lift]
  simp only [Pi.zero_apply, map_zero, add_zero] at h5
  refine ⟨d.source, d.open_source, _, _, ⟨?_, ?_⟩, h5, fun z hz hr => ?_⟩
  · exact move_base y ▸ (move m).map_source (lift_mem_source y)
  · show (move m).symm y ∈ e'.source
    rw [hmy]
    exact ⟨he.lift_mem_source, hys⟩
  · have h6 : (move m).symm z ∈ regular := (move_mem_regular_iff m ((move m).map_target hz.1)).1
      (by rwa [(move m).right_inv hz.1])
    have h7 : e ((move m).symm z) ∈ regular := (he.mem_regular_iff hz.2.1).2 h6
    have h8 : W ((move m).symm z) = U (proj z) :=
      (he.apply_eq hz.2.1 (.inr h6)).1.trans (congrArg U (hm.symm.proj_apply hz.1))
    rw [hU₁ z ⟨hz.1, hr⟩, hU₂ _ ⟨d.map_source hz, h7⟩, h8]
    rfl

omit [I.Boundaryless] in
/-- The points near a given one do not lie over finitely many points. -/
private theorem eventually_proj_notMem [T1Space X] {S : Set X} (hS : S.Finite) (y : Cover I X) :
    ∀ᶠ z in 𝓝[≠] y, proj z ∉ S := by
  obtain ⟨W, s, hyW, -, hW, hs⟩ := exists_isUniformized_centred (univ_mem (f := 𝓝 y))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.isOpen.mem_nhds hyW),
    mem_nhdsWithin_of_mem_nhds (((hS.sdiff (t := {proj y})).isClosed.isOpen_compl.preimage
      continuous_proj).mem_nhds fun h => h.2 rfl)] with z hz hzW hzS hzS'
  obtain ⟨m, hm, rfl⟩ := hW.surjOn hyW ⟨hzW, not_not.1 fun h => hzS ⟨hzS', h⟩⟩
  exact hz (hs m hm)

/-- The points of the manifold are not isolated. -/
private theorem neBot_nhdsNE [Nontrivial E] (y : Cover I X) : (𝓝[≠] y).NeBot := by
  refine ⟨fun h => ?_⟩
  have h1 := extChartAt_image_nhds_mem_nhds_of_boundaryless (I := I)
    (((isOpen_singleton_iff_punctured_nhds y).2 h).mem_nhds rfl)
  have := Module.punctured_nhds_neBot ℝ E (extChartAt I y y)
  rw [image_singleton, ← mem_interior_iff_mem_nhds, interior_singleton] at h1
  exact h1

omit [I.Boundaryless] in
/-- A smooth section which vanishes on a dense set. -/
private theorem MetricBundle.IsSmooth.eq_zero_of_dense {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : MetricBundle T V} {s : X → V} (h : F.IsSmooth s) {D : Set X}
    (hD : Dense (proj ⁻¹' D : Set (Cover I X))) (h0 : ∀ x ∈ D, s x = 0) : s = 0 := by
  funext x
  have h1 := tendsto_nhds_unique_of_frequently_eq (h.isSmoothAt x).continuousAt
    (continuousAt_const (y := 0)) ((mem_closure_iff_frequently.1 (hD (lift x))).mono fun y hy => by
      rw [InstantonKnot.MetricBundle.read, Function.comp_apply, h0 _ hy, map_zero])
  rw [InstantonKnot.MetricBundle.read, Function.comp_apply, proj_lift] at h1
  exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h1

/-- **Isomorphisms which keep the connections** extend over a closed set if they do so on the
manifold near each of its points. -/
theorem QuaternionBundle.IsBundleMap.exists_isBundleMap_of_isClosed [T2Space X]
    (hT : T₁.IsIdentification T (.refl X)) {S : Set X} (hS : IsClosed S)
    (hSd : Dense (proj ⁻¹' Sᶜ : Set (Cover I X)))
    (h : F₁.IsBundleMap F ((OpenPartialHomeomorph.refl X).restrOpen Sᶜ hS.isOpen_compl) U B b)
    (hA : F.IsConnection A) (hA₁ : F₁.IsConnection A₁)
    (hb : ∀ x ∉ S, formMap (B x) (U x).symm (A x) + b x = A₁ x)
    (hx : ∀ x ∈ S, ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      lift x ∈ s ∧ F₁.cover.IsCovered F.cover (.ofSet s hs) W ∧
        ∀ y ∈ s, proj y ∉ S → y ∈ regular → W y = U (proj y)) :
    ∃ V c, F₁.IsBundleMap F (.refl X) V (fun _ => 1) c ∧
      (∀ x, formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + c x = A₁ x) ∧
        ∀ x ∉ S, lift x ∈ (regular : Set (Cover I X)) → V x = U x := by
  set D := {x : X | x ∉ S ∧ lift x ∈ (regular : Set (Cover I X))}
  have hD : Dense (proj ⁻¹' D : Set (Cover I X)) :=
    (hSd.inter_of_isOpen_right dense_regular isOpen_regular).mono fun y hy =>
      ⟨hy.1, lift_mem_regular_iff.2 hy.2⟩
  have h1 (x : X) (s : Set (Cover I X)) (hs : IsOpen s) (hx : lift x ∈ s) :
      OrbifoldSpace.IsLift (.refl X) x (.ofSet s hs) :=
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, hx, rfl, fun _ => mem_univ _,
      fun _ => rfl, fun _ => Iff.rfl⟩
  obtain ⟨U', hU', h2⟩ := MetricBundle.exists_isCovered_of_dense (F := F.toMetricBundle)
    (F' := F₁.toMetricBundle) (j := .refl X) (U := U) hD fun x _ => by
      by_cases hxS : x ∈ S
      · obtain ⟨s, hs, W, hxs, hW, h2⟩ := hx x hxS
        exact ⟨_, W, h1 x s hs hxs, hW, fun y hy hyD =>
          h2 y hy hyD.1 (lift_mem_regular_iff.1 hyD.2)⟩
      · obtain ⟨s, hs, W, C, hxs, hW, h2⟩ := h.exists_isBundleMap_ofSet hA hA₁ hb (y := lift x)
          (by rwa [proj_lift])
        exact ⟨_, W, h1 x s hs hxs, hW.isCovered, fun y hy hyD =>
          h2 y hy (lift_mem_regular_iff.1 hyD.2)⟩
  obtain ⟨V, c, hV, hVU⟩ := hT.exists_isBundleMap (F := F) (F' := F₁) (U := U') (fun x =>
    map_mul_of_dense hD h2 (fun x hx hxD p q => by rw [hU' x hx hxD, h.map_mul]) (mem_univ x)) h2
  have h3 {x : X} (hx : x ∉ S) (hr : lift x ∈ (regular : Set (Cover I X))) : V x = U x :=
    (hVU x (mem_univ x) hr).trans (hU' x (mem_univ x) ⟨hx, hr⟩)
  refine ⟨V, c, hV, fun x => ?_, fun x => h3⟩
  refine sub_eq_zero.1 (congrFun (((hV.isConnection rfl hA).1.sub hA₁.1).eq_zero_of_dense hD
    fun x hx => sub_eq_zero.2 ?_) x)
  obtain ⟨h4, h5⟩ := (hV.restrOpen hS.isOpen_compl).eq_of_regular ⟨mem_univ x, hx.1⟩ h hx.2
    fun y hy => h3 hy.2
  rw [← hb x hx.1, ← h4, ← h5, ← h3 hx.1 hx.2]
  rfl

/-- **Isomorphisms which keep the connections** extend over finitely many points. -/
theorem QuaternionBundle.IsBundleMap.exists_isBundleMap_of_finite [T2Space X] (hn : 1 < n)
    (hT : T₁.IsIdentification T (.refl X)) {S : Set X} (hS : S.Finite)
    (h : F₁.IsBundleMap F
      ((OpenPartialHomeomorph.refl X).restrOpen Sᶜ hS.isClosed.isOpen_compl) U B b)
    (hA : F.IsConnection A) (hA₁ : F₁.IsConnection A₁)
    (hb : ∀ x ∉ S, formMap (B x) (U x).symm (A x) + b x = A₁ x) :
    ∃ V c, F₁.IsBundleMap F (.refl X) V (fun _ => 1) c ∧
      (∀ x, formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + c x = A₁ x) ∧
        ∀ x ∉ S, lift x ∈ (regular : Set (Cover I X)) → V x = U x := by
  have hE (y : Cover I X) : 1 < Module.finrank ℝ E := by
    have : Nonempty X := ⟨proj y⟩
    rwa [T.finrank_eq]
  refine h.exists_isBundleMap_of_isClosed hT hS.isClosed (fun y => ?_) hA hA₁ hb fun x hx => ?_
  · have := Module.nontrivial_of_finrank_pos (R := ℝ) (zero_lt_one.trans (hE y))
    have := neBot_nhdsNE y
    exact mem_closure_iff_frequently.2
      ((eventually_proj_notMem hS y).frequently.filter_mono nhdsWithin_le_nhds)
  · obtain ⟨s, hs, W, hxs, hW, h2⟩ :=
      InstantonKnot.QuaternionBundle.exists_isCovered_of_ne (F := (F.recentre hA.1).onCover)
        (F₁ := (F₁.recentre hA₁.1).onCover) (hE (lift x)) dense_regular
        (V := fun z => U (proj z)) (c := lift x)
        ((eventually_proj_notMem hS (lift x)).mono fun y hy =>
          h.exists_isBundleMap_ofSet hA hA₁ hb hy)
    exact ⟨s, hs, W, hxs, hW, fun y hy hyS hr =>
      h2 y hy (fun h3 => hyS (by rwa [h3, proj_lift])) hr⟩

end Orbifold

end FurtherProofs
