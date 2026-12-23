/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.CellDecomposition
import Canon.Lemmas.KTheory.Sections.MapsAlong

/-!
# Pull-back of a filtration by cells

A proper map of twistings along a homomorphism of the groups pulls the suspended groups of a part
back to those of its preimage.  For a filtration this commutes with the differentials of the
complex of strata, and when the strata consist of cells it is injective when it is so at every
cell and its range is cut out cell by cell.

## Main definitions

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.preimagePullK`: pull-back to the preimage.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.preimagePullK_differential`: it commutes with
  the differentials.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.injective_preimagePullK_stratum`: injectivity
  cell by cell.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.mem_range_preimagePullK_stratum`: the range
  cell by cell.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory

section Components

variable {A B ι : Type*} {E E' : ι → Type*} [AddCommGroup A] [AddCommGroup B]
  [∀ c, AddCommGroup (E c)] [∀ c, AddCommGroup (E' c)] {f : A →+ B} {u : ∀ c, A →+ E c}
  {v : ∀ c, B →+ E' c} {r : ∀ c, E c →+ E' c}

/-- A map is injective when it is so at each component. -/
theorem injective_of_components (hcomm : ∀ c x, v c (f x) = r c (u c x))
    (hu : Function.Bijective fun x c => u c x) (hr : ∀ c, Function.Injective (r c)) :
    Function.Injective f := fun x y h =>
  hu.1 (funext fun c => hr c (by rw [← hcomm, ← hcomm, h]))

/-- A class is in the range when all its components are in the ranges at the components. -/
theorem mem_range_of_components (hcomm : ∀ c x, v c (f x) = r c (u c x))
    (hu : Function.Bijective fun x c => u c x) (hv : Function.Bijective fun x c => v c x)
    (y : B) : y ∈ f.range ↔ ∀ c, v c y ∈ (r c).range := by
  constructor
  · rintro ⟨x, rfl⟩ c
    exact ⟨u c x, (hcomm c x).symm⟩
  · intro hy
    choose z hz using hy
    obtain ⟨x, hx⟩ := hu.2 z
    refine ⟨x, hv.1 (funext fun c => ?_)⟩
    show v c (f x) = v c y
    rw [hcomm, ← hz c]
    exact congrArg (r c) (congrFun hx c)

end Components

namespace CompactOperatorBundle

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ' : CompactOperatorBundle K X' H P'} {τ : CompactOperatorBundle G X H P} {φ : K →* G}
  {f : X' → X} {Fm : P' → P}

omit [TopologicalSpace G] [ContinuousSMul G X] [TopologicalSpace K] [ContinuousSMul K X'] in
/-- A proper map is proper over the preimage of a part. -/
theorem isProperMap_preimage (hf : IsProperMap f) {S : SubMulAction G X}
    {S' : SubMulAction K X'} (h : (S' : Set X') = f ⁻¹' (S : Set X)) :
    IsProperMap (Set.MapsTo.restrict f (S' : Set X') (S : Set X) h.le) := by
  refine (isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hf.continuous.restrictPreimage,
    hf.isClosedMap.restrictPreimage _, fun y => ?_⟩ :
      IsProperMap ((S : Set X).restrictPreimage f)).comp (Homeomorph.setCongr h).isProperMap
  refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  convert hf.isCompact_preimage (isCompact_singleton (x := (y : X))) using 1
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact congrArg Subtype.val hz
  · have hx' : f x = (y : X) := hx
    exact ⟨⟨x, show f x ∈ (S : Set X) from hx' ▸ y.2⟩, Subtype.ext hx', rfl⟩

namespace IsBundleMapAlong

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  (hb : IsBundleMapAlong φ τ' τ f Fm) (hφ : Continuous φ) (hf : IsProperMap f)
  {S T : SubMulAction G X} {S' T' : SubMulAction K X'}

include hb

/-- **Pull-back of the groups of a part to those of its preimage.** -/
def preimagePullK (h : (S' : Set X') = f ⁻¹' (S : Set X)) (j : ℕ) :
    τ.PartK S j →+ τ'.PartK S' j :=
  hb.pullK hφ h.le (isProperMap_preimage hf h) j

/-- Pull-back to preimages commutes with restriction to a smaller part. -/
theorem preimagePullK_pullK (h : (S' : Set X') = f ⁻¹' (S : Set X))
    (hT : (T' : Set X') = f ⁻¹' (T : Set X)) (hST : (S : Set X) ⊆ T) (hST' : (S' : Set X') ⊆ T')
    (hp : IsProperMap (Set.inclusion hST)) (hp' : IsProperMap (Set.inclusion hST')) (j : ℕ)
    (x : τ.PartK T j) :
    hb.preimagePullK hφ hf h j (τ.isBundleMap_id.pullK hST hp j x) =
      τ'.isBundleMap_id.pullK hST' hp' j (hb.preimagePullK hφ hf hT j x) :=
  AlgAction.k0Map_k0Restrict_k0Map hφ
    (i := mapValues _ ((τ.isBundleMap_id.restrictParts hST).pullback hp)
      ((τ.isBundleMap_id.restrictParts hST).continuous_pullback hp))
    (((τ.isBundleMap_id.restrictParts hST).isEquivariant_pullback hp).mapValues _)
    (i' := mapValues _ ((τ'.isBundleMap_id.restrictParts hST').pullback hp')
      ((τ'.isBundleMap_id.restrictParts hST').continuous_pullback hp'))
    (((τ'.isBundleMap_id.restrictParts hST').isEquivariant_pullback hp').mapValues _)
    (((hb.restrictParts h.le).isEquivariant_pullback hφ (isProperMap_preimage hf h)).mapValues _)
    (((hb.restrictParts hT.le).isEquivariant_pullback hφ (isProperMap_preimage hf hT)).mapValues _)
    (fun _ => ZeroAtInftyContinuousMap.ext fun _ => Sections.ext fun _ => rfl) x

variable [T2Space X] [T2Space X'] {F : ℕ → SubMulAction G X} {F' : ℕ → SubMulAction K X'}
  (hF : ∀ p, (F' p : Set X') = f ⁻¹' (F p : Set X))

omit [TopologicalSpace G] [ContinuousSMul G X] [TopologicalSpace K] [ContinuousSMul K X']
  [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [T2Space X'] in
omit hb in
include hF in
/-- The strata of the preimage filtration are the preimages of the strata. -/
theorem stratum_preimage : ∀ p, (stratum F' p : Set X') = f ⁻¹' (stratum F p : Set X)
  | 0 => hF 0
  | p + 1 => by
    ext x
    exact and_congr (Set.ext_iff.1 (hF (p + 1)) x) (not_congr (Set.ext_iff.1 (hF p) x))

variable [LocallyCompactSpace X] [LocallyCompactSpace X']
  (hclosed : ∀ p, IsClosed (F p : Set X)) (hmono : ∀ p, (F p : Set X) ⊆ F (p + 1))
  (hclosed' : ∀ p, IsClosed (F' p : Set X')) (hmono' : ∀ p, (F' p : Set X') ⊆ F' (p + 1))

/-- **Pull-back commutes with the differentials of the complexes of strata.** -/
theorem preimagePullK_differential (p j : ℕ) (x : τ.PartK (stratum F p) (j + 1)) :
    hb.preimagePullK hφ hf (stratum_preimage hF (p + 1)) j
        ((τ.skeletaTower hclosed hmono).differential p j x) =
      (τ'.skeletaTower hclosed' hmono').differential p j
        (hb.preimagePullK hφ hf (stratum_preimage hF p) (j + 1) x) := by
  have : LocallyCompactSpace (F (p + 1)) := (hclosed (p + 1)).locallyCompactSpace
  have : LocallyCompactSpace (F' (p + 1)) := (hclosed' (p + 1)).locallyCompactSpace
  have e₁ := hb.pullK_boundary hφ (isCut_stratum hclosed hmono p) (isCut_stratum hclosed' hmono' p)
    (hF (p + 1)).le (stratum_preimage hF (p + 1)).le (hF p).le
    (isProperMap_preimage hf (hF (p + 1))) (isProperMap_preimage hf (stratum_preimage hF (p + 1)))
    (isProperMap_preimage hf (hF p)) j
    (τ.isBundleMap_id.pushK (stratum_subset F p) (isOpenEmbedding_stratum hclosed p) (j + 1) x)
  have e₂ := hb.pullK_pushK hφ (stratum_subset F p) (stratum_subset F' p)
    (isOpenEmbedding_stratum hclosed p) (isOpenEmbedding_stratum hclosed' p) (hF p).le
    (stratum_preimage hF p).le (isProperMap_preimage hf (hF p))
    (isProperMap_preimage hf (stratum_preimage hF p))
    (fun _ _ hy => (stratum_preimage hF p).ge hy) (j + 1) x
  exact e₁.trans (congrArg _ e₂)

variable {ι : Type*} [Fintype ι] {V : Finset ι → Prop} {N : ℕ} {C : Finset ι → SubMulAction G X}
  {C' : Finset ι → SubMulAction K X'} (hC : ∀ c, (C' c : Set X') = f ⁻¹' (C c : Set X))
  (hsub : ∀ {p c}, V c → c.card + p = N → (C c : Set X) ⊆ stratum F p)
  (hopen : ∀ {p c}, V c → c.card + p = N →
    IsOpen (Subtype.val ⁻¹' (C c : Set X) : Set (stratum F p)))
  (hcover : ∀ {p}, p ≤ N → ∀ x ∈ stratum F p, ∃ c, V c ∧ c.card + p = N ∧ x ∈ C c)
  (hdisj : ∀ {c c'}, V c → V c' → c.card = c'.card → c ≠ c' → Disjoint (C c : Set X) (C c'))
  (hsub' : ∀ {p c}, V c → c.card + p = N → (C' c : Set X') ⊆ stratum F' p)
  (hopen' : ∀ {p c}, V c → c.card + p = N →
    IsOpen (Subtype.val ⁻¹' (C' c : Set X') : Set (stratum F' p)))
  (hcover' : ∀ {p}, p ≤ N → ∀ x ∈ stratum F' p, ∃ c, V c ∧ c.card + p = N ∧ x ∈ C' c)
  (hdisj' : ∀ {c c'}, V c → V c' → c.card = c'.card → c ≠ c' →
    Disjoint (C' c : Set X') (C' c'))

omit [T2Space X] [T2Space X'] [LocallyCompactSpace X] [LocallyCompactSpace X'] [Fintype ι] in
include hsub hopen hcover hdisj hsub' hopen' hcover' hdisj' in
/-- The components commute with pull-back to preimages. -/
private theorem cellProj_preimagePullK {p j : ℕ} {c : Finset ι} (hc : V c)
    (hcard : c.card + p = N) (x : τ.PartK (stratum F p) j) :
    τ'.cellProj F' C' p j c (hb.preimagePullK hφ hf (stratum_preimage hF p) j x) =
      hb.preimagePullK hφ hf (hC c) j (τ.cellProj F C p j c x) := by
  have hp := isProperMap_cell hsub hopen hcover hdisj hc hcard
  have hp' := isProperMap_cell hsub' hopen' hcover' hdisj' hc hcard
  exact (cellProj_eq τ' (hsub' hc hcard) hp' _).trans
    ((hb.preimagePullK_pullK hφ hf (hC c) (stratum_preimage hF p) (hsub hc hcard) (hsub' hc hcard)
      hp hp' j x).symm.trans (congrArg (hb.preimagePullK hφ hf (hC c) j)
        (cellProj_eq τ (hsub hc hcard) hp x).symm))

omit [T2Space X'] [LocallyCompactSpace X'] in
include hclosed hC hsub hopen hcover hdisj hsub' hopen' hcover' hdisj' in
/-- **Pull-back to a stratum is injective when it is so at each of its cells.** -/
theorem injective_preimagePullK_stratum {p : ℕ} (j : ℕ) (hp : p ≤ N)
    (hinj : ∀ c, V c → c.card + p = N → Function.Injective (hb.preimagePullK hφ hf (hC c) j)) :
    Function.Injective (hb.preimagePullK hφ hf (stratum_preimage hF p) j) :=
  injective_of_components
    (u := fun c : {c : Finset ι // V c ∧ c.card + p = N} => τ.cellProj F C p j c.1)
    (v := fun c : {c : Finset ι // V c ∧ c.card + p = N} => τ'.cellProj F' C' p j c.1)
    (r := fun c : {c : Finset ι // V c ∧ c.card + p = N} => hb.preimagePullK hφ hf (hC c.1) j)
    (fun c x => cellProj_preimagePullK hb hφ hf hF hC hsub hopen hcover hdisj hsub' hopen' hcover'
      hdisj' c.2.1 c.2.2 x)
    (τ.bijective_cellProj hclosed hsub hopen hcover hdisj hp) fun c => hinj c.1 c.2.1 c.2.2

include hclosed hclosed' hC hsub hopen hcover hdisj hsub' hopen' hcover' hdisj' in
/-- **The range of the pull-back to a stratum is cut out cell by cell.** -/
theorem mem_range_preimagePullK_stratum {p j : ℕ} (hp : p ≤ N)
    (y : τ'.PartK (stratum F' p) j) :
    y ∈ (hb.preimagePullK hφ hf (stratum_preimage hF p) j).range ↔ ∀ c, V c → c.card + p = N →
      τ'.cellProj F' C' p j c y ∈ (hb.preimagePullK hφ hf (hC c) j).range :=
  (mem_range_of_components
    (u := fun c : {c : Finset ι // V c ∧ c.card + p = N} => τ.cellProj F C p j c.1)
    (v := fun c : {c : Finset ι // V c ∧ c.card + p = N} => τ'.cellProj F' C' p j c.1)
    (r := fun c : {c : Finset ι // V c ∧ c.card + p = N} => hb.preimagePullK hφ hf (hC c.1) j)
    (fun c x => cellProj_preimagePullK hb hφ hf hF hC hsub hopen hcover hdisj hsub' hopen' hcover'
      hdisj' c.2.1 c.2.2 x)
    (τ.bijective_cellProj hclosed hsub hopen hcover hdisj hp)
    (τ'.bijective_cellProj hclosed' hsub' hopen' hcover' hdisj' hp) y).trans
    ⟨fun h c hc hcard => h ⟨c, hc, hcard⟩, fun h c => h c.1 c.2.1 c.2.2⟩

end IsBundleMapAlong

end CompactOperatorBundle

end KTheory
