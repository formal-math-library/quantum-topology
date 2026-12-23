/-
Sections carried along by a local cocycle, on neighbourhoods of closed sets.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Mathlib.Topology.Compactness.Paracompact

/-!
# Extension of sections

A group acts on a set, and a local cocycle with values in the group carries points of the set along
the space.  In a paracompact Hausdorff space a section over a closed set that is carried along
extends to a neighbourhood: near every point of the set the cocycle gives a section, a locally
finite family of these is enough, and two of them differ only on a closed set that misses the first.

## Main result

* `DualCore.exists_extension_nhds`
-/

open Set Topology

namespace FurtherProofs.ContactClass.DualCore

/-- **Extension of sections.**  A section over a closed set that is carried along by a local cocycle
extends to a neighbourhood. -/
theorem exists_extension_nhds {X G Z : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [Group G] [MulAction G Z] {φ : X → X → G} (hφ : IsLocalCocycle φ) {A : Set X} (hA : IsClosed A)
    {b : X → Z} (hb : ∀ x ∈ A, ∀ᶠ y in 𝓝[A] x, b x = φ x y • b y) :
    ∃ N, IsOpen N ∧ A ⊆ N ∧ ∃ a : X → Z, EqOn a b A ∧
      ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = φ x y • a y := by
  classical
  -- the section given by the point `x`, near `x`
  have hW (x : A) : ∃ W, IsOpen W ∧ (x : X) ∈ W ∧
      (∀ y ∈ W, ∀ᶠ z in 𝓝 y, φ x z = φ x y * φ y z) ∧ ∀ y ∈ W ∩ A, b x = φ x y • b y := by
    obtain ⟨W, hW, hWo, hxW⟩ :=
      eventually_nhds_iff.1 ((hφ.trans x).and (eventually_nhdsWithin_iff.1 (hb x x.2)))
    exact ⟨W, hWo, hxW, fun y hy => (hW y hy).1, fun y hy => (hW y hy.1).2 hy.2⟩
  choose W hWo hxW hWφ hWb using hW
  let w (x : A) (y : X) : Z := (φ x y)⁻¹ • b x
  have hw (x : A) (y : X) (hy : y ∈ W x) : ∀ᶠ z in 𝓝 y, w x y = φ y z • w x z :=
    (hWφ x y hy).mono fun z hz => by simp [w, hz, mul_smul]
  have hwA (x : A) (y : X) (hy : y ∈ W x ∩ A) : w x y = b y := by
    simp [w, hWb x y hy]
  -- a locally finite cover of the closed set
  have hC (x : A) : ∃ C, C ∈ 𝓝 (x : X) ∧ IsClosed C ∧ C ⊆ W x :=
    exists_mem_nhds_isClosed_subset ((hWo x).mem_nhds (hxW x))
  choose C hCx hCc hCW using hC
  obtain ⟨v, hvo, hAv, hv, hvC⟩ := precise_refinement_set hA (fun x => interior (C x))
    (fun x => isOpen_interior) fun x hx => mem_iUnion.2
      ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hCx ⟨x, hx⟩)⟩
  have hvW (x : A) : closure (v x) ⊆ W x :=
    (closure_minimal ((hvC x).trans interior_subset) (hCc x)).trans (hCW x)
  -- the points where two of the sections differ
  let E : A × A → Set X := fun p => closure (v p.1) ∩ closure (v p.2) ∩ {y | w p.1 y ≠ w p.2 y}
  have hE : IsClosed (⋃ p, E p) := by
    refine LocallyFinite.isClosed_iUnion (fun y => ?_) fun p =>
      isClosed_of_closure_subset fun y hy => ?_
    · obtain ⟨t, ht, hfin⟩ := hv.closure y
      refine ⟨t, ht, (hfin.prod hfin).subset ?_⟩
      rintro p ⟨z, hz, hzt⟩
      exact ⟨⟨z, hz.1.1, hzt⟩, ⟨z, hz.1.2, hzt⟩⟩
    · have hyC : y ∈ closure (v p.1) ∩ closure (v p.2) :=
        closure_minimal inter_subset_left (isClosed_closure.inter isClosed_closure) hy
      refine ⟨hyC, fun heq => ?_⟩
      have hev : ∀ᶠ z in 𝓝 y, w p.1 z = w p.2 z := by
        filter_upwards [hw _ y (hvW _ hyC.1), hw _ y (hvW _ hyC.2)] with z h1 h2
        exact MulAction.injective _ (h1.symm.trans (heq.trans h2))
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hy _ hev
      exact hz'.2 hz
  refine ⟨(⋃ x, v x) \ ⋃ p, E p, (isOpen_iUnion hvo).sdiff hE, fun y hy => ⟨hAv hy, fun hyE => ?_⟩,
    fun y => if hy : ∃ x, y ∈ v x then w hy.choose y else b y, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨p, ⟨h1, h2⟩, hne⟩ := mem_iUnion.1 hyE
    exact hne ((hwA _ y ⟨hvW _ h1, hy⟩).trans (hwA _ y ⟨hvW _ h2, hy⟩).symm)
  · have hex := mem_iUnion.1 (hAv hy)
    exact (dif_pos hex).trans (hwA _ y ⟨hvW _ (subset_closure hex.choose_spec), hy⟩)
  · obtain ⟨hyU, hyE⟩ := hy
    have hex := mem_iUnion.1 hyU
    filter_upwards [hw _ y (hvW _ (subset_closure hex.choose_spec)),
      (hvo _).mem_nhds hex.choose_spec, hE.isOpen_compl.mem_nhds hyE] with z hz hzx hzE
    have hex' : ∃ x, z ∈ v x := ⟨_, hzx⟩
    simp only [dif_pos hex, dif_pos hex']
    have heq : w hex.choose z = w hex'.choose z := by_contra fun hne => hzE <|
      mem_iUnion.2 ⟨(_, _), ⟨subset_closure hzx, subset_closure hex'.choose_spec⟩, hne⟩
    rw [hz, heq]

end FurtherProofs.ContactClass.DualCore
