/-
Spheres in the universal pairing.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Closed
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Decides
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.CappingKernel
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.CappingUnique
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.PrimeSum
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.SphereUnion

/-!
# From irreducible manifolds to connected ones

A connected three-manifold bounded by a surface is cut along disjoint spheres and capped, until it
is irreducible.  The irreducible summands of a union are those of the union of the parts that meet
the surface, and the closed components on both sides.  Therefore sums over the irreducible summands
decide connected manifolds, as soon as they decide irreducible ones without closed components.

## Main definitions and results

* `UniversalPairing.IsSphereReduction`: the cut and capped manifold.
* `UniversalPairing.handleDeficit`, `UniversalPairing.summandProduct`: the first and the last
  function.
* `UniversalPairing.decides_of_connectedSpace`.
-/

open Set Metric Filter Function Topology BordismB KneserMilnor TopManifold FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

variable {S : ClosedOrientedManifold 2} {A B A' B' : SigmaManifold S}

/-- The manifold `A'` is the manifold `A`, cut along the spheres of the family `F` and capped; it is
irreducible, and none of its components is a sphere. -/
structure IsSphereReduction {A A' : SigmaManifold S} (F : Set (Set A.carrier))
    (f : A.carrier → A'.carrier) : Prop where
  /-- The cuts are along disjoint spheres. -/
  isSphereFamily : IsSphereFamily F
  /-- The result is capped. -/
  isCapping : IsCapping ∅ id (⋃₀ F) f
  /-- The result is irreducible. -/
  isIrreducible : Manifold3.IsIrreducible A'.carrier
  /-- No component is a sphere. -/
  isEmpty_homeomorph : ∀ z : A'.carrier,
    IsEmpty (connectedComponent z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A closed manifold whose components are irreducible and not spheres has its components as
summands. -/
theorem summandCount_of_components {X : ClosedOrientedManifold 3}
    (h : Manifold3.IsIrreducible X.carrier)
    (h' : ∀ z : X.carrier, IsEmpty (connectedComponent z ≃ₜ S3)) :
    summandCount (.mk X) = (DiffeoClass.mk X).componentCount ∧ handleNumber (.mk X) = 0 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  let := Fintype.ofFinite (ConnectedComponents X.carrier)
  let x : LocallyConstant X.carrier (ConnectedComponents X.carrier) :=
    ⟨ConnectedComponents.mk, .of_constant_on_connected_components fun y z hz =>
      ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hz).symm⟩
  have hk : ∀ k, ConnectedSpace (closedPart X x k).carrier ∧
      Manifold3.IsIrreducible (closedPart X x k).carrier ∧
      IsEmpty ((closedPart X x k).carrier ≃ₜ S3) := fun k => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe k
    have hz : (fibreOpens x (ConnectedComponents.mk z) : Set X.carrier) = connectedComponent z :=
      connectedComponents_preimage_singleton
    have hc : IsClosed (range
        (Subtype.val : fibreOpens x (ConnectedComponents.mk z) → X.carrier)) := by
      rw [Subtype.range_coe]
      exact isClosed_fibreOpens x _
    refine ⟨isConnected_iff_connectedSpace.1 (hz ▸ isConnected_connectedComponent),
      h.of_isOpenEmbedding_of_isClosed_range
        (fibreOpens x (ConnectedComponents.mk z)).isOpen.isOpenEmbedding_subtypeVal hc,
      ⟨fun e => (h' z).elim ((Homeomorph.setCongr hz.symm).trans e)⟩⟩
  constructor
  · rw [additive_eq_sum X (additive_empty summandCount_disjointUnion) summandCount_disjointUnion x,
      additive_eq_sum X (F := DiffeoClass.componentCount)
        ClosedOrientedManifold.componentCount_of_isEmpty
        DiffeoClass.componentCount_disjointUnion x]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨h1, h2, h3⟩ := hk k
    rw [summandCount_of_isIrreducible _ h2 (not_nonempty_iff.2 h3)]
    exact (ClosedOrientedManifold.componentCount_of_connectedSpace _).symm
  · rw [additive_eq_sum X (additive_empty handleNumber_disjointUnion) handleNumber_disjointUnion x]
    refine Finset.sum_eq_zero fun k _ => ?_
    obtain ⟨h1, h2, h3⟩ := hk k
    exact handleNumber_of_isIrreducible _ h2

/-- An open embedding with closed image maps components to components. -/
private theorem nonempty_homeomorph_connectedComponent {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyConnectedSpace X] {f : X → Y} (hf : IsOpenEmbedding f)
    (hc : IsClosed (range f)) (z : X) :
    Nonempty (connectedComponent z ≃ₜ connectedComponent (f z)) := by
  have h : f '' connectedComponent z = connectedComponent (f z) := by
    refine subset_antisymm ((isPreconnected_connectedComponent.image f
      hf.continuous.continuousOn).subset_connectedComponent ⟨z, mem_connectedComponent, rfl⟩) ?_
    exact IsClopen.connectedComponent_subset
      ⟨(IsClosedEmbedding.mk hf.isEmbedding hc).isClosedMap _ isClosed_connectedComponent,
        hf.isOpenMap _ isOpen_connectedComponent⟩ ⟨z, mem_connectedComponent, rfl⟩
  exact ⟨(hf.isEmbedding.homeomorphImage _).trans (.setCongr h)⟩

/-- The closed components of an irreducible manifold without spheres. -/
theorem summandCount_closedRest {A : SigmaManifold S} (h : Manifold3.IsIrreducible A.carrier)
    (h' : ∀ z : A.carrier, IsEmpty (connectedComponent z ≃ₜ S3)) :
    (summandCount (.mk (closedRest A)) = (DiffeoClass.mk (closedRest A)).componentCount ∧
      handleNumber (.mk (closedRest A)) = 0) ∧
    (summandCount (DiffeoClass.mk (closedRest A)).reverse =
      (DiffeoClass.mk (closedRest A)).reverse.componentCount ∧
      handleNumber (DiffeoClass.mk (closedRest A)).reverse = 0) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) (closedRest A).carrier
  let e : fibreOpens (seam A) false ≃ₜ (closedRest A).carrier :=
    (toClosedDiffeo (part A (seam A) (LocallyConstant.const S.carrier true)
      (seam_boundaryMap A) false)).toHomeomorph
  have hc : IsClosed (range (Subtype.val : fibreOpens (seam A) false → A.carrier)) := by
    rw [Subtype.range_coe]
    exact isClosed_fibreOpens (seam A) false
  have hi : IsOpenEmbedding ((Subtype.val : fibreOpens (seam A) false → A.carrier) ∘ e.symm) :=
    (fibreOpens (seam A) false).isOpen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hic : IsClosed (range ((Subtype.val : fibreOpens (seam A) false → A.carrier) ∘ e.symm)) := by
    rwa [range_comp, e.symm.range_coe, image_univ]
  have h1 : Manifold3.IsIrreducible (closedRest A).carrier :=
    h.of_isOpenEmbedding_of_isClosed_range hi hic
  have h2 : ∀ z : (closedRest A).carrier, IsEmpty (connectedComponent z ≃ₜ S3) := fun z =>
    ⟨fun φ => (nonempty_homeomorph_connectedComponent hi hic z).elim fun ψ =>
      (h' _).elim (ψ.symm.trans φ)⟩
  exact ⟨summandCount_of_components h1 h2,
    summandCount_of_components (X := (closedRest A).reverse) h1 h2⟩

variable {F : Set (Set A.carrier)} {G : Set (Set B.carrier)} {f : A.carrier → A'.carrier}
  {g : B.carrier → B'.carrier}

/-- The summands of a union are those of the union of the reduced parts that meet the boundary, and
the closed components of the reductions. -/
theorem IsSphereReduction.summandCount_unionClass (hf : IsSphereReduction F f)
    (hg : IsSphereReduction G g) :
    summandCount (unionClass (.mk A) (.mk B)) =
      summandCount (unionClass (.mk (seamPart A')) (.mk (seamPart B'))) +
        ((DiffeoClass.mk (closedRest A')).componentCount +
          (DiffeoClass.mk (closedRest B')).reverse.componentCount) := by
  obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion A B
  obtain ⟨X', hX'⟩ := SigmaManifold.exists_isUnion A' B'
  obtain ⟨Fs, q, hFs, -, hq, hd⟩ := hf.isCapping.exists_sphereFamily_union hf.isSphereFamily
    hg.isSphereFamily hg.isCapping hX hX'
  rw [unionClass_mk hX, (counts_eq_of_isPuncturing hFs hq hd).1, ← unionClass_mk hX',
    additive_unionClass_eq_add (additive_empty summandCount_disjointUnion)
      summandCount_disjointUnion,
    (summandCount_closedRest hf.isIrreducible hf.isEmpty_homeomorph).1.1,
    (summandCount_closedRest hg.isIrreducible hg.isEmpty_homeomorph).2.1]

/-- The number of handles of a union, less the number of components. -/
theorem IsSphereReduction.handleNumber_unionClass (hf : IsSphereReduction F f)
    (hg : IsSphereReduction G g) :
    handleNumber (unionClass (.mk A) (.mk B)) - componentNumber (unionClass (.mk A) (.mk B)) =
      handleNumber (unionClass (.mk (seamPart A')) (.mk (seamPart B'))) -
        componentNumber (unionClass (.mk (seamPart A')) (.mk (seamPart B'))) +
        ((F.ncard - componentNumber (.mk (closedRest A')) : ℤ) +
          (G.ncard - componentNumber (.mk (closedRest B')))) := by
  obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion A B
  obtain ⟨X', hX'⟩ := SigmaManifold.exists_isUnion A' B'
  obtain ⟨Fs, q, hFs, hcard, hq, hd⟩ := hf.isCapping.exists_sphereFamily_union hf.isSphereFamily
    hg.isSphereFamily hg.isCapping hX hX'
  have h1 := (counts_eq_of_isPuncturing hFs hq hd).2
  have h2 := additive_unionClass_eq_add (A := A') (B := B')
    (additive_empty handleNumber_disjointUnion) handleNumber_disjointUnion
  rw [(summandCount_closedRest hf.isIrreducible hf.isEmpty_homeomorph).1.2,
    (summandCount_closedRest hg.isIrreducible hg.isEmpty_homeomorph).2.2] at h2
  have h3 := additive_unionClass_eq_add (A := A') (B := B') componentNumber_empty
    componentNumber_disjointUnion
  rw [componentNumber_reverse] at h3
  rw [unionClass_mk hX'] at h2 h3
  rw [unionClass_mk hX, h1, h2, hcard, h3]
  push_cast
  ring

/-- The number of components less the number of handles. -/
def handleDeficit (P : DiffeoClass 3) : ℝ := componentNumber P - handleNumber P

/-- The number of pairs of summands which are the reverse of each other, and the square of the
number of handles. -/
def summandProduct (P : DiffeoClass 3) : ℝ :=
  countProduct (summandCount P) (summandCount P.reverse) + handleNumber P * handleNumber P.reverse

/-- Spheres do not change the defect of the first function. -/
theorem IsSphereReduction.defect_handleDeficit (hf : IsSphereReduction F f)
    (hg : IsSphereReduction G g) : defect handleDeficit (.mk A) (.mk B) =
      defect handleDeficit (.mk (seamPart A')) (.mk (seamPart B')) := by
  have h1 := congrArg (Int.cast (R := ℝ)) (hf.handleNumber_unionClass hg)
  have h2 := congrArg (Int.cast (R := ℝ)) (hf.handleNumber_unionClass hf)
  have h3 := congrArg (Int.cast (R := ℝ)) (hg.handleNumber_unionClass hg)
  push_cast at h1 h2 h3
  simp only [defect, handleDeficit]
  linarith

/-- Spheres do not change the defects of sums over the irreducible summands. -/
theorem IsSphereReduction.defect_primeSum (hf : IsSphereReduction F f)
    (hg : IsSphereReduction G g) {c : DiffeoClass 3 → ℝ} (hc : ∀ P, c P.reverse = c P) :
    defect (primeSum c) (.mk A) (.mk B) =
      defect (primeSum c) (.mk (seamPart A')) (.mk (seamPart B')) := by
  have hadd : ∀ u v : DiffeoClass 3 →₀ ℕ, ((u + v).sum fun P n => n * c P) =
      (u.sum fun P n => n * c P) + v.sum fun P n => n * c P := fun u v => by
    classical
    exact Finsupp.sum_add_index' (by simp) fun C k k' => by push_cast; ring
  have hrev : ∀ P : DiffeoClass 3, (P.reverse.componentCount.sum fun P n => n * c P) =
      P.componentCount.sum fun P n => n * c P := componentSum_reverse hc
  simp only [defect, primeSum, hf.summandCount_unionClass hg, hf.summandCount_unionClass hf,
    hg.summandCount_unionClass hg, hadd, hrev]
  ring

/-- **The tier of the spheres.**  Let the reductions of two connected manifolds agree in the parts
that meet the boundary. -/
theorem IsSphereReduction.defect_summandProduct [Nonempty S.carrier] [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (hf : IsSphereReduction F f) (hg : IsSphereReduction G g)
    (h : (seamPart A').Equiv (seamPart B')) :
    defect (componentSum summandProduct) (.mk A) (.mk B) ≤ 0 ∧
      (defect (componentSum summandProduct) (.mk A) (.mk B) = 0 → A.Equiv B) := by
  have hs : SigmaManifold.Class.mk (seamPart A') = SigmaManifold.Class.mk (seamPart B') :=
    SigmaManifold.Class.mk_eq_mk.2 h
  have hconn : ∀ (P Q : SigmaManifold S) [ConnectedSpace P.carrier] [ConnectedSpace Q.carrier],
      componentSum summandProduct (unionClass (.mk P) (.mk Q)) =
        summandProduct (unionClass (.mk P) (.mk Q)) ∧
      componentNumber (unionClass (.mk P) (.mk Q)) = 1 := fun P Q _ _ => by
    obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion P Q
    have := connectedSpace_union hX
    rw [unionClass_mk hX]
    exact ⟨componentSum_mk _ X, Nat.card_unique⟩
  set a := (DiffeoClass.mk (closedRest A')).componentCount
  set b := (DiffeoClass.mk (closedRest B')).componentCount
  set a' := (DiffeoClass.mk (closedRest A')).reverse.componentCount
  set b' := (DiffeoClass.mk (closedRest B')).reverse.componentCount
  set z := summandCount (unionClass (.mk (seamPart A')) (.mk (seamPart A')))
  -- the handles
  obtain ⟨κA, hκA⟩ : ∃ κ : ℤ, κ = F.ncard - componentNumber (.mk (closedRest A')) := ⟨_, rfl⟩
  obtain ⟨κB, hκB⟩ : ∃ κ : ℤ, κ = G.ncard - componentNumber (.mk (closedRest B')) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = handleNumber (unionClass (.mk (seamPart A')) (.mk (seamPart A'))) -
    componentNumber (unionClass (.mk (seamPart A')) (.mk (seamPart A'))) + 1 := ⟨_, rfl⟩
  have eAB : handleNumber (unionClass (.mk A) (.mk B)) = e + (κA + κB) := by
    have h1 := hf.handleNumber_unionClass hg
    rw [← hs, (hconn A B).2, Nat.cast_one] at h1
    linarith
  have eBA : handleNumber (unionClass (.mk B) (.mk A)) = e + (κB + κA) := by
    have h1 := hg.handleNumber_unionClass hf
    rw [← hs, (hconn B A).2, Nat.cast_one] at h1
    linarith
  have eAA : handleNumber (unionClass (.mk A) (.mk A)) = e + (κA + κA) := by
    have h1 := hf.handleNumber_unionClass hf
    rw [(hconn A A).2, Nat.cast_one] at h1
    linarith
  have eBB : handleNumber (unionClass (.mk B) (.mk B)) = e + (κB + κB) := by
    have h1 := hg.handleNumber_unionClass hg
    rw [← hs, (hconn B B).2, Nat.cast_one] at h1
    linarith
  have key := countProduct_defect z a a' b b'
  have hd : defect (componentSum summandProduct) (.mk A) (.mk B) =
      -(countProduct a a + countProduct b b - 2 * countProduct a b) -
        (countProduct a' a' + countProduct b' b' - 2 * countProduct a' b') -
        2 * ((κA : ℝ) - κB) ^ 2 := by
    rw [← key, defect, (hconn A B).1, (hconn A A).1, (hconn B B).1]
    simp only [summandProduct, unionClass_reverse, eAB, eBA, eAA, eBB]
    rw [hf.summandCount_unionClass hg, hg.summandCount_unionClass hf, hf.summandCount_unionClass hf,
      hg.summandCount_unionClass hg, ← hs]
    push_cast
    ring
  have h1 := countProduct_sub a b
  have h2 := countProduct_sub a' b'
  have h3 := sq_nonneg ((κA : ℝ) - κB)
  refine ⟨by linarith [h1.1, h2.1], fun h0 => ?_⟩
  have hab : DiffeoClass.mk (closedRest A') = DiffeoClass.mk (closedRest B') :=
    DiffeoClass.componentCount_injective (h1.2 (by linarith [h1.1, h2.1]))
  have hκ : κA = κB := by
    have h4 : ((κA : ℝ) - κB) ^ 2 = 0 := by linarith [h1.1, h2.1]
    exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  have hcard : F.ncard = G.ncard := by
    rw [hκA, hκB, hab] at hκ
    omega
  exact hf.isCapping.equiv_of_ncard_eq hf.isSphereFamily hg.isSphereFamily hcard hg.isCapping
    (equiv_of_seamPart h hab)

/-- The manifold is irreducible and all its components meet the surface. -/
structure IsReduced (A : SigmaManifold S) : Prop where
  /-- Spheres bound balls. -/
  isIrreducible : Manifold3.IsIrreducible A.carrier
  /-- There are no closed components. -/
  exists_mem : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x

/-- **From reduced manifolds to connected ones.**  A chain of sums over the irreducible summands
which decides reduced manifolds with the same kernel decides connected ones, after one more
function. -/
theorem decides_of_connectedSpace {ι : Type*} [LinearOrder ι] {c : ι → DiffeoClass 3 → ℝ}
    (hc : ∀ i P, c i P.reverse = c i P)
    (H : ∀ {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}, IsReduced A → IsReduced B →
      SameKernel A B → Decides (prepend handleDeficit fun i => primeSum (c i)) A B)
    [Nonempty S.carrier] [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    (h : SameKernel A B) :
    Decides (append (prepend handleDeficit fun i => primeSum (c i)) (componentSum summandProduct))
      A B := by
  obtain ⟨A', F, f, hF, hf, hA, hA'⟩ := exists_isCapping_isIrreducible A
  obtain ⟨B', G, g, hG, hg, hB, hB'⟩ := exists_isCapping_isIrreducible B
  have hrA : IsSphereReduction F f := ⟨hF, hf, hA, hA'⟩
  have hrB : IsSphereReduction G g := ⟨hG, hg, hB, hB'⟩
  have hk : SameKernel A' B' := fun p l =>
    (hf.map_boundaryInclusion_eq_one_iff hF rfl p l).symm.trans
      ((h p l).trans (hg.map_boundaryInclusion_eq_one_iff hG rfl p l))
  have H' := H ⟨isIrreducible_seamPart hA, exists_mem_connectedComponent_seamPart A'⟩
    ⟨isIrreducible_seamPart hB, exists_mem_connectedComponent_seamPart B'⟩ hk.seamPart
  have hd : ∀ i, defect (prepend handleDeficit (fun i => primeSum (c i)) i) (.mk A) (.mk B) =
      defect (prepend handleDeficit (fun i => primeSum (c i)) i) (.mk (seamPart A'))
        (.mk (seamPart B')) := fun i => by
    cases i with
    | bot => exact hrA.defect_handleDeficit hrB
    | coe i => exact hrA.defect_primeSum hrB (hc i)
  refine decides_append ?_ fun h0 =>
    hrA.defect_summandProduct hrB (H'.2 fun i => (hd i).symm.trans (h0 i))
  simp only [hd]
  exact H'.1

end UniversalPairing
