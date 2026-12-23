/-
Bundles over the orbifold of a cobordism which are changed near points of the surface.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedAtPoints
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.NearbyCombinations
import Canon.Lemmas.FurtherProofs.SingularCobordism.GluedModel
import Canon.Lemmas.FurtherProofs.SingularCobordism.MarkedCobordism
import Canon.Lemmas.FurtherProofs.SingularCobordism.ParallelSections
import Canon.Lemmas.FurtherProofs.SingularCobordism.SectionChanges
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear

/-!
# Bundles which are changed near points of the surface

The bundle of a model connection over `ℝ × S³` is changed between the ends.  If the connection is
reducible near a point of each closed component of the surface, then the new bundle is that of
another model connection, which is changed near these points only.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isSingularModelAlong_add`: model connections which are
  changed by a section of the bundle.
* `FurtherProofs.Orbifold.IsCobordism.exists_isSingularModelAlong`: **the model connections of
  changed bundles**.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Set SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component component_add readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open ConeManifold QuaternionBundle

variable {S P : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {A : PairPath}

/-- Connections which are reducible over smaller sets. -/
private theorem mono {U U' : Set (ℝ × ℍ[ℝ])} {n : ℝ → ℍ[ℝ] → ℍ[ℝ]} (h : IsReducedOn S P U A n)
    (hU : U' ⊆ U) : IsReducedOn S P U' A n := by
  obtain ⟨h1, E, β, h2, h3⟩ := h
  exact ⟨h1.mono fun q hq => ⟨hU hq.1, hq.2⟩, E, β, fun k => ⟨(h2 k).1.mono fun q hq =>
    ⟨hq.1, hU hq.2⟩, (h2 k).2.mono fun q hq => ⟨hq.1, hU hq.2⟩⟩, fun t x hx hxU =>
      h3 t x hx (hU hxU)⟩

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T T' : MetricFrame I X 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {r : X → ℝ × ℍ[ℝ]}

/-- The connection over the complement is a smooth section. -/
private theorem isSmoothSection_restrict {W : ℝ → Set ℍ[ℝ]} (h : IsCobordism W G A R F r) :
    IsSmoothSection W fun t => restrict (W t) (A t) := by
  have h1 (μ : Fin 4) : IsSmoothOver W (component (fun t => restrict (W t) (A t)) μ) :=
    (h.isSmoothOver μ).congr fun p (hp : ‖p.2‖⁻¹ • p.2 ∈ W p.1) =>
      μ.cases (indicator_of_mem hp _) fun _ => indicator_of_mem hp _
  have h2 (μ : Fin 4) (t : ℝ) (q : ℍ[ℝ]) :
      (component (fun t => restrict (W t) (A t)) μ t q).re = 0 ∧
        (q ∉ W t → component (fun t => restrict (W t) (A t)) μ t q = 0) := by
    have h3 (hq : q ∉ W t) : component (fun t => restrict (W t) (A t)) μ t q = 0 :=
      μ.cases (indicator_of_notMem hq _) fun _ => indicator_of_notMem hq _
    refine ⟨?_, h3⟩
    by_cases hq : q ∈ W t
    · refine Eq.trans (congrArg _ ?_) (h.re_eq_zero μ hq)
      exact μ.cases (indicator_of_mem hq _) fun _ => indicator_of_mem hq _
    · rw [h3 hq, Quaternion.re_zero]
  exact ⟨h1 0, fun k => h1 k.succ, fun t q => ⟨(h2 0 t q).1, (h2 0 t q).2, fun k => h2 k.succ t q⟩⟩

/-- The sum of a connection and a form over the orbifold where the form vanishes. -/
private theorem component_add_ofPath {W : ℝ → Set ℍ[ℝ]} (h : IsCobordism W G A R F r)
    {a : X → FormSpace} {t : ℝ} {q : ℍ[ℝ]} (ha : ∀ x, r x = (t, q) → a x = 0) (μ : Fin 4) :
    component (A + ofPath W R r a) μ t q = component A μ t q := by
  refine (component_add ..).trans (add_eq_left.2 ?_)
  by_cases hq : q ∈ W t
  · obtain ⟨x, hx⟩ := h.mem_range hq
    have h1 := h.component_ofPath (a := a) (x := x) (by rwa [hx]) μ
    rw [ha x hx, hx] at h1
    simpa using h1
  · exact μ.cases (indicator_of_notMem hq _) fun _ => indicator_of_notMem hq _

variable [I.Boundaryless]

/-- **Model connections which are changed by a section**: the sum with a multiple of a gauge
transform of zero.  Near the surface and the sheet the multiple is zero, or the connection is
reducible there and the multiple is one or the section is a combination of one and a parallel
section. -/
theorem IsCobordism.isSingularModelAlong_add (h : IsCobordism (sliceComplement S P) G A R F r)
    (hS : IsClosed S) (hP : IsClosed P) (hA : IsSingularModelAlong S P A) {φ : ℝ × ℍ[ℝ] → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {v : X → ℍ[ℝ]} (h' : IsCobordism (sliceComplement S P) G
      (A + ofPath (sliceComplement S P) R r fun x => φ (r x) •
        F.gaugeTransform (fun y => (v y)⁻¹) 0 x) R F' r)
    (hv : ∀ p ∈ S ∪ P, φ =ᶠ[𝓝 p] 0 ∨ ∃ U n, IsOpen U ∧ p ∈ U ∧ IsReducedOn S P U A n ∧
      (∀ x, r x ∈ U → (r x).2 ∈ sliceComplement S P (r x).1 → F.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧
        (φ =ᶠ[𝓝 p] 1 ∨ ∃ α β : ℝ × ℍ[ℝ] → ℝ,
          (∀ q ∈ U, ‖q.2‖ = 1 → ContDiffAt ℝ ∞ α q ∧ ContDiffAt ℝ ∞ β q) ∧
            ∀ x, r x ∈ U → (r x).2 ∈ sliceComplement S P (r x).1 → α (r x) ^ 2 + β (r x) ^ 2 = 1 ∧
              v x = α (r x) + β (r x) • n (r x).1 (r x).2)) :
    IsSingularModelAlong S P (A + ofPath (sliceComplement S P) R r fun x => φ (r x) •
      F.gaugeTransform (fun y => (v y)⁻¹) 0 x) := by
  set A' : PairPath := A + ofPath (sliceComplement S P) R r fun x => φ (r x) •
    F.gaugeTransform (fun y => (v y)⁻¹) 0 x
  have hAA (x : X) (hx : (r x).2 ∈ sliceComplement S P (r x).1) :
      readPath R r (A' - A) x = φ (r x) • F.gaugeTransform (fun y => (v y)⁻¹) 0 x :=
    (h.eq_readPath_ofPath _ x hx).symm
  refine hA.of_forall_exists hS hP (isSmoothSection_restrict h') fun p hp => ?_
  obtain hφ0 | ⟨U, n, hU, hpU, hn, hvU, hv⟩ := hv p hp
  · obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 hφ0
    have h1 {t : ℝ} {x : ℍ[ℝ]} (hx : (t, x) ∈ V) := component_add_ofPath h (a := fun x => φ (r x) •
      F.gaugeTransform (fun y => (v y)⁻¹) 0 x) fun q hq => by rw [hq, hV _ hx]; exact zero_smul _ _
    exact ⟨V, hVo, hpV, .inl fun t x _ hx => ⟨h1 hx 0, fun k => h1 hx k.succ⟩⟩
  obtain hφ1 | ⟨α, β, hαβ, hv⟩ := hv
  · obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 hφ1
    refine ⟨V ∩ U, hVo.inter hU, ⟨hpV, hpU⟩, .inr ⟨n, mono hn inter_subset_right, .inl
      (h.isTransformOn (v := fun y => (v y)⁻¹) fun x hx hx' => ?_)⟩⟩
    obtain ⟨h1, h2⟩ := hvU x hx.2 hx'
    refine ⟨isSmoothAt_inv h1 (norm_ne_zero_iff.1 (by simp [h2])), by rw [norm_inv, h2, inv_one],
      ?_⟩
    rw [hAA x hx', hV _ hx.1]
    exact one_smul _ _
  · exact ⟨U, hU, hpU, .inr ⟨n, hn, .inr (h.isSumOn hU hn (φ := φ) (fun q hq hq1 =>
      ⟨hφ.contDiffAt, hαβ q hq hq1⟩) fun x hx hx' => ⟨(hvU x hx hx').1, (hv x hx hx').1,
        (hv x hx hx').2, hAA x hx'⟩)⟩⟩

/-- Parallel sections near finitely many points near which the connection is reducible. -/
private theorem exists_parallel [T2Space X] (h : IsCobordism (sliceComplement S P) G A R F r)
    {Z : Set (ℝ × ℍ[ℝ])} (hZ : Z.Finite)
    (hZn : ∀ p ∈ Z, ∃ U n, IsOpen U ∧ p ∈ U ∧ IsReducedOn S P U A n) {O : Set (ℝ × ℍ[ℝ])}
    (hO : IsOpen O) (hZO : Z ⊆ O) :
    ∃ (K : Set (ℝ × ℍ[ℝ])) (μ : X → ℍ[ℝ]), IsCompact K ∧ Z ⊆ interior K ∧ K ⊆ O ∧
      ∀ p ∈ K, ∃ U n, IsOpen U ∧ p ∈ U ∧ IsReducedOn S P U A n ∧ ∀ x, r x ∈ U →
        F.IsSmoothAt μ x ∧ (μ x).re = 0 ∧ ‖μ x‖ = 1 ∧
          ((r x).2 ∈ sliceComplement S P (r x).1 → μ x = n (r x).1 (r x).2) := by
  classical
  obtain ⟨V₀, hV₀, hV₀d⟩ := hZ.t2_separation
  choose! U n hU hpU hn using hZn
  choose! ν hν using fun p hp => h.exists_isSmoothAt_of_isReducedOn (hU p hp) (hn p hp)
  let V (p : ℝ × ℍ[ℝ]) : Set (ℝ × ℍ[ℝ]) := V₀ p ∩ U p ∩ O
  have hV {p : ℝ × ℍ[ℝ]} (hp : p ∈ Z) : IsOpen (V p) := ((hV₀ _).2.inter (hU p hp)).inter hO
  obtain ⟨K, hK, hZK, hKV⟩ := exists_compact_between hZ.isCompact
    (isOpen_biUnion fun p (hp : p ∈ Z) => hV hp) fun p hp =>
      mem_biUnion hp (⟨⟨(hV₀ _).1, hpU p hp⟩, hZO hp⟩ : p ∈ V p)
  let μ (x : X) : ℍ[ℝ] := if h : ∃ p ∈ Z, r x ∈ V p then ν h.choose x else 0
  have hμ {x : X} {p : ℝ × ℍ[ℝ]} (hp : p ∈ Z) (hx : r x ∈ V p) : μ x = ν p x := by
    have h1 : ∃ p ∈ Z, r x ∈ V p := ⟨p, hp, hx⟩
    have h2 : h1.choose = p := by_contra fun h2 => disjoint_left.1
      (hV₀d h1.choose_spec.1 hp h2) h1.choose_spec.2.1.1 hx.1.1
    simp only [μ, dif_pos h1, h2]
  refine ⟨K, μ, hK, hZK, fun p hp => ?_, fun p hp => ?_⟩ <;>
    obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (hKV hp)
  · exact hpz.2
  · refine ⟨V z, n z, hV hz, hpz, mono (hn z hz) fun y hy => hy.1.2, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3, -, h4⟩ := hν z hz x hx.1.2
    rw [hμ hz hx]
    refine ⟨h1.congr_of_eventuallyEq ?_, h2, h3, h4⟩
    filter_upwards [((hV hz).preimage h.continuous).mem_nhds hx] with y hy using hμ hz hy

end Sum

attribute [local instance] fact_finrank_four

variable {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C Z L : Set (ConeManifold D)}
  {κ α : Type*} {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F.Ends N ε}

/-- **The model connections of changed bundles**: a twist of the bundle of a model connection is
isomorphic to the bundle of another model connection.  The connection is changed in the open set `O`
only, near finitely many points of the surface near which it is reducible, if each part of the
surface which does not reach the ends has such a point. -/
theorem IsCobordism.exists_isSingularModelAlong (hD : IsStructureOf D S G) (hS : IsSurface S)
    (hP : IsSheet S P) (hA : IsSingularModelAlong S P A)
    (h : IsCobordism (sliceComplement S P) G A R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (hZ : Z.Finite) (hZn : ∀ q : ConeManifold D, q ∈ Z → (q.1, toQuaternion q.2) ∈ S \ P ∧
      ∃ U n, IsOpen U ∧ (q.1, toQuaternion q.2) ∈ U ∧ IsReducedOn S P U A n) {O : Set (ℝ × ℍ[ℝ])}
    (hO : IsOpen O) (hZO : ∀ q : ConeManifold D, q ∈ Z → (q.1, toQuaternion q.2) ∈ O)
    (hC : IsClosed C) (hOC : ∀ q : ConeManifold D, (q.1, toQuaternion q.2) ∈ O → q ∉ C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C)
    (hZS : ∀ x R, ∃ K, IsPreconnected K ∧ x ∈ K ∧ (∃ y ∈ K, y ∈ Z ∨ R < W.time y) ∧
      ∀ y ∈ K, y ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ↔
        x ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D))
    {s : Option α → Set (ConeManifold D)} {v : Option α → ConeManifold D → ℍ[ℝ]}
    (hv : F'.IsTwist F s v) (hv1 : ∀ x, v none x = 1) (hsC : C ⊆ s none) (hL : IsOpen L)
    (hLZ : Disjoint L Z) (hvL : ∀ i, ∀ x ∈ s i, x ∈ L → F.IsSmoothAt (v i) x) :
    ∃ A', IsSingularModelAlong S P A' ∧ (∀ t x, (t, x) ∉ O → (A' t).1 x = (A t).1 x ∧
      ∀ k, (A' t).2 k x = (A t).2 k x) ∧
      ∃ (T'' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
        (F'' : QuaternionBundle T''), IsCobordism (sliceComplement S P) G A' R F''
          (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
        F''.IsRelative F {q | (q.1, toQuaternion q.2) ∉ O} ∧
          F.AreIsomorphicAlong (C ∪ L) F'' F' := by
  set r : ConeManifold D → ℝ × ℍ[ℝ] := fun q => (q.1, toQuaternion q.2)
  have hr : Topology.IsClosedEmbedding r := isClosedEmbedding_cylinderPoint
  have hFr : IsCobordism (sliceComplement S P) G A R F r := h
  obtain ⟨K₀, μ, hK₀, hZK₀, hK₀O, hμ⟩ := exists_parallel hFr (hZ.image r)
    (by rintro _ ⟨q, hq, rfl⟩; exact (hZn q hq).2) (hO.inter hP.1.isOpen_compl)
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨hZO q hq, (hZn q hq).1.2⟩)
  -- the bundle is changed at the points
  obtain ⟨Q, hQK₀, hQ, hZQ, w, hw, hwF⟩ := hv.exists_areIsomorphicAlong hv1 isLocallyDouble W hC
    hWC hsC hZ (disjoint_left.2 fun q hq => hOC q (hZO q hq)) hZS
    ((isOpen_interior.preimage hr.continuous).mem_nhdsSet.2 fun q hq =>
      hZK₀ (mem_image_of_mem r hq)) hL hLZ hvL
  -- the cut-off
  obtain ⟨Q₁, hQ₁, hQQ⟩ := hr.isInducing.isOpen_iff.1 hQ
  have hQr {q : ConeManifold D} : r q ∈ Q₁ ↔ q ∈ Q := Set.ext_iff.1 hQQ q
  obtain ⟨K₂, hK₂, hZK₂, hK₂Q⟩ := exists_compact_between (hZ.image r).isCompact
    (hQ₁.inter isOpen_interior) (subset_inter (by
      rintro _ ⟨q, hq, rfl⟩
      exact hQr.2 (hZQ hq)) hZK₀)
  obtain ⟨K₁, hK₁, hZK₁, hK₁K₂⟩ :=
    exists_compact_between (hZ.image r).isCompact isOpen_interior hZK₂
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × ℍ[ℝ]) (n := ⊤)
    (isOpen_interior (s := K₂)).isClosed_compl hK₁.isClosed
      (disjoint_compl_left_iff_subset.2 hK₁K₂)
  rw [eventually_nhdsSet_iff_forall] at hφ0 hφ1
  -- the section is a combination of one and a parallel section where the cut-off is not constant
  have hB : IsCompact (r ⁻¹' (S ∩ (K₂ \ interior K₁))) := hr.isCompact_preimage
    ((hK₂.diff isOpen_interior).inter_left hS.isClosed)
  have hBQ : r ⁻¹' (S ∩ (K₂ \ interior K₁)) ⊆ Q \ Z := fun q hq => ⟨hQr.1 (hK₂Q hq.2.1).1,
    fun h1 => hq.2.2 (hZK₁ (mem_image_of_mem r h1))⟩
  have hμQ {q : ConeManifold D} (hq : q ∈ Q) : F.IsSmoothAt μ q ∧ (μ q).re = 0 ∧ ‖μ q‖ = 1 := by
    obtain ⟨U, n, -, h1, -, h2⟩ := hμ _ (interior_subset (hQK₀ hq))
    obtain ⟨h3, h4, h5, -⟩ := h2 q h1
    exact ⟨h3, h4, h5⟩
  have hrs : IsSmoothFunction 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) r := h.isReading.contMDiff
  obtain ⟨u, a, b, K, hK, hKQ, hu, huw, hab⟩ := F.exists_isSmoothAt_eq_add_smul hB
    (hQ.sdiff hZ.isClosed) hBQ hw (fun q hq => hμQ hq.1) (fun q hq =>
      exists_eq_add_smul_of_isTwistedAt ((h.isMarked hD hP hA).isTwistedAt (by
        rw [hD.singularSet_eq]
        exact hq.1)) (hw q (hBQ hq)).1 (hμQ (hBQ hq).1).1 (hμQ (hBQ hq).1).2.1
          (hμQ (hBQ hq).1).2.2) hrs hr.injective.injOn
  -- the glued bundle and its model connection
  obtain ⟨T'', F'', Y, d, d', hF'', hFg, hFc⟩ := h.exists_isGlued (O := Zᶜ) (O' := Q) (v := u)
    (f := φ ∘ r) (C := {q | r q ∉ O}) (D := r ⁻¹' K₀) hZ.isClosed.isOpen_compl hQ
    (compl_subset_iff_union.1 (by rwa [compl_compl])) (fun q hq hqZ => hq.2.1 (hZn q hqZ).1.1)
    (fun q hq => hu q ⟨hq.2, hq.1⟩) (φ.contMDiff.comp hrs)
    (fun q hq => hr.continuous.continuousAt.eventually (hφ0 (r q) fun h1 =>
      hq (hQr.1 (hK₂Q (interior_subset h1)).1)))
    (fun q hq => hr.continuous.continuousAt.eventually (hφ1 (r q) (interior_subset (hZK₁
      (mem_image_of_mem r (not_not.1 hq))))))
    (hr.isCompact_preimage hK₀) (disjoint_left.2 fun q hq h1 => h1 (hK₀O hq).1)
    (hQK₀.trans (preimage_mono interior_subset))
  refine ⟨_, hFr.isSingularModelAlong_add hS.isClosed hP.1 hA φ.contMDiff.contDiff hFc
    fun p hp => ?_, fun t x htx => ?_, T'', F'', hFc, hF'', hwF K (hKQ.trans sdiff_subset) hK u hu
      (fun q hq => huw q hq.2) hFg⟩
  · by_cases h1 : p ∈ interior K₂
    swap
    · exact .inl (hφ0 p h1)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, r x₀ = p := exists_cylinderPoint_eq (hp.elim (hS.1 p) (hP.2.1 p))
    have hpQ : p ∈ Q₁ := (hK₂Q (interior_subset h1)).1
    obtain ⟨U, n, hU, hpU, hn, hμU⟩ := hμ p (interior_subset (hK₂Q (interior_subset h1)).2)
    have hvU {x : ConeManifold D} (hx : r x ∈ Q₁) (hx' : (r x).2 ∈ sliceComplement S P (r x).1) :
        F.IsSmoothAt u x ∧ ‖u x‖ = 1 := hu x ⟨hQr.1 hx, fun h2 => hx'.2.1 (hZn x h2).1.1⟩
    by_cases h2 : p ∈ K₁
    · exact .inr ⟨Q₁ ∩ U, n, hQ₁.inter hU, ⟨hpQ, hpU⟩, mono hn inter_subset_right,
        fun x hx => hvU hx.1, .inl (hφ1 p h2)⟩
    · have h3 := eventually_nhdsSet_iff_forall.1 hab x₀ (by
        rw [mem_preimage, hx₀]
        exact ⟨hp.resolve_right (hK₀O (interior_subset (hK₂Q (interior_subset h1)).2)).2,
          interior_subset h1, fun h3 => h2 (interior_subset h3)⟩)
      rw [hr.isInducing.nhds_eq_comap, eventually_comap, hx₀] at h3
      obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 h3
      refine .inr ⟨V ∩ (Q₁ ∩ U), n, hVo.inter (hQ₁.inter hU), ⟨hpV, hpQ, hpU⟩,
        mono hn fun y hy => hy.2.2, fun x hx => hvU hx.2.1, .inr ⟨a, b, fun y hy hy' => ?_,
          fun x hx hx' => ?_⟩⟩
      · obtain ⟨x, rfl⟩ : ∃ x, r x = y := exists_cylinderPoint_eq hy'
        obtain ⟨h5, h6, -⟩ := hV _ hy.1 x rfl
        exact ⟨h5, h6⟩
      · obtain ⟨-, -, h7, h8⟩ := hV _ hx.1 x rfl
        rw [h8, (hμU x hx.2.2).2.2.2 hx']
        exact ⟨h7, rfl⟩
  · have h1 (μ : Fin 4) := component_add_ofPath hFr (t := t) (q := x)
      (a := fun x => φ (r x) • F.gaugeTransform (fun y => (u y)⁻¹) 0 x) (fun q hq => by
        rw [hq, (hφ0 (t, x) fun h1 => htx
          (hK₀O (interior_subset (hK₂Q (interior_subset h1)).2)).1).self_of_nhds]
        exact zero_smul _ _) μ
    exact ⟨h1 0, fun k => h1 k.succ⟩

end FurtherProofs.Orbifold
