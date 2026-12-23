/-
Bundles of quaternion algebras which are trivial over a dense open set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PreferredBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector
import Canon.Lemmas.FurtherProofs.SingularForms.SmoothFrame

/-!
# Bundles which are trivial over a dense open set

Let the trivial bundle of quaternion algebras over a dense open set have a connection.  If it
extends smoothly in frames near the other points, any two of which differ by smooth functions, then
the frames extend the bundle and its connection.

## Main definitions

* `FurtherProofs.InstantonKnot.frameGap`: the smooth function by which two frames differ.
* `FurtherProofs.InstantonKnot.IsFrameSystem`: the frames.
* `FurtherProofs.InstantonKnot.IsFrameSystem.bundle`: the bundle.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Gap

variable {D : Set M} {r s t : M → automorphisms} {x : M}

open scoped Classical in
variable (I D r s) in
/-- The smooth function by which two frames differ. -/
def frameGap (x : M) : automorphisms := if h : HasSmoothChange I D r s x then h.choose x else 1

theorem eventually_frameGap_eq (hD : Dense D) {g : M → automorphisms} (h : ∀ᶠ z in 𝓝 x,
    (∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => (g w).1 q) z) ∧ (z ∈ D → s z = r z * g z)) :
    ∀ᶠ z in 𝓝 x, frameGap I D r s z = g z := by
  filter_upwards [h.eventually_nhds] with z hz
  have h1 : HasSmoothChange I D r s z := ⟨g, hz⟩
  rw [frameGap, dif_pos h1]
  refine Subtype.ext (LinearIsometryEquiv.ext fun q => ?_)
  refine tendsto_nhds_unique_of_frequently_eq (h1.choose_spec.self_of_nhds.1 q).continuousAt
    (hz.self_of_nhds.1 q).continuousAt (((mem_closure_iff_frequently.1 (hD z)).and_eventually
      (h1.choose_spec.and hz)).mono fun w hw => ?_)
  exact congrArg (fun g : automorphisms => g.1 q)
    (mul_left_cancel ((hw.2.1.2 hw.1).symm.trans (hw.2.2.2 hw.1)))

theorem HasSmoothChange.eventually_frameGap (hD : Dense D) (h : HasSmoothChange I D r s x) :
    ∀ᶠ z in 𝓝 x, (∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => (frameGap I D r s w).1 q) z) ∧
      (z ∈ D → s z = r z * frameGap I D r s z) := by
  obtain ⟨g, hg⟩ := h
  filter_upwards [hg, (eventually_frameGap_eq hD hg).eventually_nhds] with z hz hz'
  refine ⟨fun q => (hz.1 q).congr_of_eventuallyEq
    (hz'.mono fun w hw => congrArg (fun g : automorphisms => g.1 q) hw), fun hzD => ?_⟩
  rw [hz'.self_of_nhds]
  exact hz.2 hzD

theorem frameGap_mul_frameGap (hD : Dense D) (hr : HasSmoothChange I D r s x)
    (hs : HasSmoothChange I D s t x) :
    frameGap I D r s x * frameGap I D s t x = frameGap I D r t x := by
  refine (eventually_frameGap_eq (I := I) hD (g := fun z => frameGap I D r s z * frameGap I D s t z)
    ?_).self_of_nhds.symm
  filter_upwards [hr.eventually_frameGap hD, hs.eventually_frameGap hD] with z h1 h2
  exact ⟨fun q => contMDiffAt_apply_apply h1.1 (h2.1 q), fun hz => by
    rw [h2.2 hz, h1.2 hz, mul_assoc]⟩

end Gap

variable [IsManifold I ∞ M] {n : ℕ} {C : FrameCover I M n} {D : Set M}
  {α : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]} {ι : Type} {s : ι → Set M} {r : ι → M → automorphisms}
  {β : ι → (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]}

variable (C D α s r β) in
/-- The functions `r a` are frames of the trivial bundle of quaternion algebras over the parts of
the sets `s a` in the dense open set `D`.  In them the connection with the potential `α` has the
smooth potentials `β a`, and two of them differ by smooth functions.  The trivial frame over `D`
belongs to them. -/
structure IsFrameSystem : Prop where
  dense : Dense D
  isOpen_source (a : Option ι) : IsOpen (a.elim D s)
  exists_mem (x : M) : ∃ a : Option ι, x ∈ a.elim D s
  contMDiffOn_potential (a : Option ι) (k : C.Index) (i : Fin n) : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞
    (fun x => a.elim α β x (C.frame k i x)) (C.source k ∩ a.elim D s)
  isFrameChange {a : Option ι} {x : M} : x ∈ a.elim D s → x ∈ D →
    IsFrameChange x (a.elim α β x) (α x) (a.elim 1 r)
  hasSmoothChange {a b : Option ι} {x : M} : x ∈ a.elim D s → x ∈ b.elim D s →
    HasSmoothChange I D (a.elim 1 r) (b.elim 1 r) x

namespace IsFrameSystem

variable (I D r) in
/-- The changes of frames. -/
def change (a b : Option ι) : M → automorphisms := frameGap I D (a.elim 1 r) (b.elim 1 r)

/-- The potential in a frame. -/
def potential (α : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]) (x : M) :
    TangentSpace I x →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip).comp (α x).toLinearMap

omit [IsManifold I ∞ M] in
theorem potential_apply {x : M} (X : TangentSpace I x) (p : ℍ[ℝ]) :
    potential α x X p = ⁅α x X, p⁆ := rfl

variable (h : IsFrameSystem C D α s r β) {a b c : Option ι} {x : M}
include h

/-- Over `D` the changes of frames are those from the trivial frame. -/
theorem eq_mul_change (hx : x ∈ D) (ha : x ∈ a.elim D s) (hb : x ∈ b.elim D s) :
    b.elim 1 r x = a.elim 1 r x * change I D r a b x :=
  ((h.hasSmoothChange ha hb).eventually_frameGap h.dense).self_of_nhds.2 hx

theorem contMDiffAt_change (ha : x ∈ a.elim D s) (hb : x ∈ b.elim D s) (q : ℍ[ℝ]) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (change I D r a b z).1 q) x :=
  ((h.hasSmoothChange ha hb).eventually_frameGap h.dense).self_of_nhds.1 q

/-- The changes of frames carry the potentials to each other. -/
theorem change_potential (k : C.Index) (i : Fin n) (hk : x ∈ C.source k) (ha : x ∈ a.elim D s)
    (hb : x ∈ b.elim D s) (q : ℍ[ℝ]) : mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun z => (change I D r a b z).1 q) x
      (C.frame k i x) = (change I D r a b x).1 ⁅b.elim α β x (C.frame k i x), q⁆ -
        ⁅a.elim α β x (C.frame k i x), (change I D r a b x).1 q⁆ := by
  have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞
      (frameDeriv (C.frame k) i fun z => (change I D r a b z).1 q) x :=
    contMDiffAt_frameDeriv ((C.isLocalFrameOn k).contMDiffAt (C.isOpen_source k) hk i)
      (h.contMDiffAt_change ha hb q)
  have h2 {a : Option ι} (ha : x ∈ a.elim D s) :
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => a.elim α β z (C.frame k i z)) x :=
    (h.contMDiffOn_potential a k i).contMDiffAt
      (((C.isOpen_source k).inter (h.isOpen_source a)).mem_nhds ⟨hk, ha⟩)
  have h3 := contMDiffAt_apply_apply (h.contMDiffAt_change ha hb)
    (ContDiff.comp_contMDiffAt (g := fun p : ℍ[ℝ] => ⁅p, q⁆)
      ((contDiff_id.mul contDiff_const).sub (contDiff_const.mul contDiff_id)) (h2 hb))
  have h4 := (h2 ha).continuousAt
  have h5 := (h.contMDiffAt_change ha hb q).continuousAt
  refine tendsto_nhds_unique_of_frequently_eq (X := ℍ[ℝ]) h1.continuousAt
    (h3.continuousAt.sub ((h4.mul h5).sub (h5.mul h4))) (((mem_closure_iff_frequently.1
      (h.dense x)).and_eventually (((h.isOpen_source a).eventually_mem ha).and
        ((h.isOpen_source b).eventually_mem hb))).mono fun z ⟨hz, hza, hzb⟩ => ?_)
  refine (((h.isFrameChange hza hz).inv.mul (h.isFrameChange hzb hz)).congr ?_).mfderiv_apply q _
  filter_upwards [(h.isOpen_source none).mem_nhds hz, (h.isOpen_source a).mem_nhds hza,
    (h.isOpen_source b).mem_nhds hzb] with w h6 h7 h8
  exact eq_inv_mul_of_mul_eq (h.eq_mul_change h6 h7 h8).symm

/-- The bundle of vector spaces which is trivial over `D`. -/
def bundleCover [Countable ι] : BundleCover (C.refine h.isOpen_source h.exists_mem) ℍ[ℝ] where
  change k l x := (change I D r k.2 l.2 x).1
  contMDiffOn_change k l p x hx := (h.contMDiffAt_change hx.1.2 hx.2.2 p).contMDiffWithinAt
  change_change k l m x p hk hl hm := congrArg (fun g : automorphisms => g.1 p)
    (frameGap_mul_frameGap h.dense (h.hasSmoothChange hk.2 hl.2) (h.hasSmoothChange hl.2 hm.2))
  potential k := potential (k.2.elim α β)
  contMDiffOn_potential k i p := ((contDiff_id.mul contDiff_const).sub (contDiff_const.mul
    contDiff_id)).contMDiff.comp_contMDiffOn (h.contMDiffOn_potential k.2 k.1 i)
  inner_potential k x X p q := by simp only [potential_apply, inner_lie_left, neg_add_cancel]
  change_potential k l m i x p hk hl hm :=
    (sub_eq_iff_eq_add.1 (h.change_potential m.1 i hm.1 hk.2 hl.2 p).symm)

variable [Countable ι] (k : C.Index)

/-- **The bundle** of quaternion algebras which is trivial over `D`. -/
def bundle : QuaternionBundle ((C.refine h.isOpen_source h.exists_mem).preferred (k, none)) :=
  h.bundleCover.preferred (fun k l x => (change I D r k.2 l.2 x).2) (fun k x X p q => by
    simp only [bundleCover, potential_apply, Ring.lie_def]
    noncomm_ring) (k, none)

theorem turn_bundle_none (p : ℍ[ℝ]) : (h.bundle k).turn (k, none) x p = p :=
  h.bundleCover.preferred_turn_self p

variable {k}

theorem turn_bundle {l : C.Index × Option ι} (hk : x ∈ C.source k) (hx : x ∈ D)
    (hl : x ∈ C.source l.1 ∩ l.2.elim D s) (p : ℍ[ℝ]) :
    (h.bundle k).turn l x p = (l.2.elim 1 r x)⁻¹.1 p := by
  rw [inv_eq_of_mul_eq_one_right (h.eq_mul_change (b := none) hx hl.2 hx).symm]
  exact BundleCover.preferred_turn (B := h.bundleCover) (k := (k, none)) ⟨hk, hx⟩ hl p

theorem form_bundle (hk : x ∈ C.source k) (hx : x ∈ D) (i : Fin n) (p : ℍ[ℝ]) :
    (h.bundle k).form (k, none) i x p = ⁅α x (C.frame k i x), p⁆ :=
  congrArg (fun L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] => L p)
    (BundleCover.preferred_form (B := h.bundleCover) (k := (k, none)) ⟨hk, hx⟩ i)

end IsFrameSystem

/-- The frames in the class `Q` extend the trivial bundle over `D`: the connection with the
potential `α` extends smoothly in them, there are some near all points off `D`, and two of them
differ by smooth functions. -/
structure IsFrameClass {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (α : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]) (D : Set M)
    (Q : (M → automorphisms) → M → Prop) : Prop where
  isSmoothFrame {r : M → automorphisms} {x : M} : Q r x → IsSmoothFrame α D r x
  eventually {r : M → automorphisms} {x : M} : Q r x → ∀ᶠ z in 𝓝 x, Q r z
  exists_frame {x : M} : x ∉ D → ∃ r, Q r x
  hasSmoothChange {r s : M → automorphisms} {x : M} : x ∉ D → Q r x → Q s x →
    HasSmoothChange I D r s x

/-- A countable system of frames in a class. -/
theorem IsFrameClass.exists_isFrameSystem {M : Type} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace H M] [IsManifold I ∞ M] {C : FrameCover I M n}
    {α : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]} {D : Set M} {Q : (M → automorphisms) → M → Prop}
    (h : IsFrameClass α D Q) (ho : IsOpen D) (hd : Dense D) (hα : ∀ k i,
      ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => α x (C.frame k i x)) (C.source k ∩ D)) :
    ∃ (ι : Type) (_ : Countable ι) (s : ι → Set M) (r : ι → M → automorphisms)
      (β : ι → (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]), IsFrameSystem C D α s r β ∧
        ∀ a, ∀ x ∈ s a, Q (r a) x := by
  have h1 (y : {y // y ∉ D}) : ∃ (r : M → automorphisms) (W : Set M)
      (β : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]), IsOpen W ∧ y.1 ∈ W ∧ ∀ z ∈ W, Q r z ∧
        (z ∈ D → IsFrameChange z (β z) (α z) r) ∧
          ∀ k i, z ∈ C.source k → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => β x (C.frame k i x)) z := by
    obtain ⟨r, hr⟩ := h.exists_frame y.2
    obtain ⟨e, b, hb⟩ := h.isSmoothFrame hr
    obtain ⟨W, hW, hWo, hy⟩ := eventually_nhds_iff.1 ((h.eventually hr).and hb)
    refine ⟨r, W, fun z => (b (e z)).comp (mfderiv I 𝓘(ℝ, E) e z), hWo, hy, fun z hz =>
      ⟨(hW z hz).1, (hW z hz).2.2.2, fun k i hk => ?_⟩⟩
    exact ((hW z hz).2.2.1.contMDiffAt.comp z (hW z hz).2.1).clm_apply (contMDiffAt_frameDeriv
      ((C.isLocalFrameOn k).contMDiffAt (C.isOpen_source k) hk i) (hW z hz).2.1)
  choose r W β hWo hy hW using h1
  obtain ⟨J, hJ, hJW⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  have := hJ.to_subtype
  have ho' (a : Option J) : IsOpen (a.elim D fun a => W a) := by
    obtain _ | a := a
    exacts [ho, hWo a]
  have h2 {a : Option J} {x : M} (ha : x ∈ a.elim D fun a => W a) (hx : x ∈ D) :
      IsFrameChange x (a.elim α (fun a => β a) x) (α x) (a.elim 1 fun a => r a) := by
    obtain _ | a := a
    exacts [.one _, (hW a x ha).2.1 hx]
  refine ⟨J, inferInstance, fun a => W a, fun a => r a, fun a => β a, ⟨hd, ho', fun x => ?_, ?_,
    h2, fun {a b x} ha hb => ?_⟩, fun a x hx => (hW a x hx).1⟩
  · by_cases hx : x ∈ D
    · exact ⟨none, hx⟩
    · have h3 : x ∈ ⋃ i ∈ J, W i := hJW ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hy _⟩
      obtain ⟨a, ha, hx'⟩ := mem_iUnion₂.1 h3
      exact ⟨some ⟨a, ha⟩, hx'⟩
  · rintro (_ | a) k i
    exacts [hα k i, fun x hx => ((hW a x hx.2).2.2 k i hx.1).contMDiffWithinAt]
  · by_cases hx : x ∈ D
    · refine ⟨fun z => (a.elim 1 (fun a => r a) z)⁻¹ * b.elim 1 (fun a => r a) z, ?_⟩
      filter_upwards [ho.mem_nhds hx, (ho' a).mem_nhds ha, (ho' b).mem_nhds hb] with z hz hza hzb
      exact ⟨((h2 hza hz).inv.mul (h2 hzb hz)).contMDiffAt, fun _ => (mul_inv_cancel_left _ _).symm⟩
    · obtain _ | a := a
      · exact (hx ha).elim
      obtain _ | b := b
      · exact (hx hb).elim
      exact h.hasSmoothChange hx (hW a x ha).1 (hW b x hb).1

end FurtherProofs.InstantonKnot
