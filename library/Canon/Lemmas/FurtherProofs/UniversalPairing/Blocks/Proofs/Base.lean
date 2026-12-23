/-
Positivity for irreducible manifolds bounded by an incompressible surface, from connected ones.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Proofs.Sphere
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.ComponentNumber
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Decides
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.SameKernel

/-!
# Irreducible manifolds bounded by an incompressible surface

Let `A` and `B` be irreducible three-manifolds bounded by the same incompressible surface, which
meets all their components.  Their unions are irreducible, so the number of components decides
whether they cut the surface in the same way.  If they do, both consist of connected blocks over
the same parts of the surface, and functions which decide blocks decide `A` and `B`.

## Main definitions

* `UniversalPairing.DecidesBlocks c`: the functions `c i` decide connected blocks.

## Main results

* `UniversalPairing.decides_of_incompressible`
-/

open scoped Manifold ContDiff
open Set Function Topology Metric BordismB Manifold FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

section Part

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S} {κ : Type*}
  {a : LocallyConstant A.carrier κ} {s : LocallyConstant S.carrier κ}

/-- Parts of an irreducible manifold are irreducible. -/
theorem isIrreducible_part (hA : Manifold3.IsIrreducible A.carrier)
    (ha : ∀ p, a (A.boundaryMap p) = s p) (k : κ) :
    Manifold3.IsIrreducible (part A a s ha k).carrier := by
  have hc : IsClosed (range (Subtype.val : fibreOpens a k → A.carrier)) := by
    rw [Subtype.range_coe]
    exact isClosed_fibreOpens a k
  exact hA.of_isOpenEmbedding_of_isClosed_range
    (fibreOpens a k).isOpen.isOpenEmbedding_subtypeVal hc

/-- The surface of a part is injective on fundamental groups if the whole surface is. -/
theorem injective_map_boundaryInclusion_part
    (hinj : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (ha : ∀ p, a (A.boundaryMap p) = s p) (k : κ) (p : (closedPart S s k).carrier) :
    Injective (FundamentalGroup.map (boundaryInclusion (part A a s ha k)) p) := by
  classical
  refine (injective_iff_map_eq_one _).2 fun l hl => ?_
  induction l using Quotient.inductionOn with
  | _ γ =>
    have h1 := (homotopic_refl_part_iff ha γ).1 ((map_boundaryInclusion_eq_one_iff γ).1 hl)
    have h2 := (injective_iff_map_eq_one _).1 (hinj p.1) _
      ((map_boundaryInclusion_eq_one_iff (γ.map continuous_subtype_val)).2 h1)
    have hcl : IsClopen (fibreOpens s k : Set S.carrier) :=
      ⟨isClosed_fibreOpens s k, (fibreOpens s k).isOpen⟩
    have h3 : Manifold3.IsPi1Injective (fibreOpens s k : Set S.carrier) :=
      Manifold3.isPi1Injective_of_retraction (fun x => if x ∈ fibreOpens s k then x else p.1)
        (Continuous.if (fun x hx => by simp [hcl.frontier_eq] at hx) continuous_id
          continuous_const)
        (fun x => by split_ifs with hx; exacts [hx, p.2]) fun x hx => if_pos hx
    exact (injective_iff_map_eq_one _).1 (h3 p) _ h2

end Part

variable {ι : Type*} [LinearOrder ι]

/-- The functions `c i` **decide blocks**: two connected irreducible manifolds bounded by the same
incompressible surface, no component of which is a sphere. -/
def DecidesBlocks (c : ι → DiffeoClass 3 → ℝ) : Prop :=
  ∀ {S : ClosedOrientedManifold 2} (A B : SigmaManifold S), Nonempty S.carrier →
    ConnectedSpace A.carrier → ConnectedSpace B.carrier →
    Manifold3.IsIrreducible A.carrier → Manifold3.IsIrreducible B.carrier →
    (∀ p : S.carrier,
      IsEmpty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
    (∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p)) →
    (∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) →
    Decides c A B

variable {c F : ι → DiffeoClass 3 → ℝ}
  (hF : ∀ (i : ι) (X : ClosedOrientedManifold 3), ConnectedSpace X.carrier →
    Manifold3.IsIrreducible X.carrier →
    IsEmpty (X.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → F i (.mk X) = c i (.mk X))

include hF in
/-- Functions which agree with `c i` on irreducible manifolds other than the sphere decide connected
manifolds bounded by any incompressible surface. -/
theorem decides_block (hc : DecidesBlocks c) {S : ClosedOrientedManifold 2}
    {A B : SigmaManifold S} [Nonempty S.carrier] [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) : Decides F A B := by
  by_cases hS : ∃ p : S.carrier,
      Nonempty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · obtain ⟨p, hp⟩ := hS
    have h := equiv_of_sphere hA hB hp
    have h0 : ∀ i, defect (F i) (.mk A) (.mk B) = 0 := fun i => by
      rw [SigmaManifold.Class.mk_eq_mk.2 h, defect]
      ring
    exact ⟨fun i _ => (h0 i).le, fun _ => h⟩
  · have key : ∀ {C D : SigmaManifold S}, ConnectedSpace C.carrier → ConnectedSpace D.carrier →
        Manifold3.IsIrreducible C.carrier → Manifold3.IsIrreducible D.carrier →
        (∀ p, Injective (FundamentalGroup.map (boundaryInclusion C) p)) →
        (∀ p, Injective (FundamentalGroup.map (boundaryInclusion D) p)) → ∀ i,
        F i (unionClass (.mk C) (.mk D)) = c i (unionClass (.mk C) (.mk D)) := by
      intro C D _ _ hC hD hSC hSD i
      obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion C D
      rw [unionClass_mk hX]
      have hconn := connectedSpace_union hX
      obtain ⟨a, b, i', j, h⟩ := hX
      refine hF i X hconn (isIrreducible_of_isUnionAlong h hC hD hSC hSD) ⟨fun e => ?_⟩
      have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
      have := e.toHomotopyEquiv.simplyConnectedSpace
      obtain ⟨p⟩ := ‹Nonempty S.carrier›
      exact hS ⟨p, nonempty_homeomorph_sphere_of_isUnionAlong h hSC hSD p⟩
    have hdef : ∀ i, defect (F i) (.mk A) (.mk B) = defect (c i) (.mk A) (.mk B) := fun i => by
      rw [defect, defect, key ‹_› ‹_› hA hB hSA hSB, key ‹_› ‹_› hA hA hSA hSA,
        key ‹_› ‹_› hB hB hSB hSB]
    rw [Decides, funext hdef, forall_congr' fun i => Eq.congr_left (hdef i)]
    exact hc A B ‹_› ‹_› ‹_› hA hB (fun p => not_nonempty_iff.1 fun h => hS ⟨p, h⟩) hSA hSB

include hF in
/-- **Irreducible manifolds bounded by an incompressible surface** which they cut in the same way
are decided by additive functions which agree with `c i` on irreducible manifolds. -/
theorem decides_of_connectivityOf_eq [WellFoundedLT ι] (hc : DecidesBlocks c)
    (h0 : ∀ i, F i (.mk (.empty 3)) = 0)
    (hadd : ∀ i P Q, F i (P.disjointUnion Q) = F i P + F i Q) {S : ClosedOrientedManifold 2}
    {A B : SigmaManifold S} (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
    (hmA : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (hmB : ∀ x, ∃ p, B.boundaryMap p ∈ connectedComponent x)
    (hAB : connectivityOf A = connectivityOf B) : Decides F A B := by
  obtain ⟨a, b, s, ha, hb, hs, hka, hkb⟩ := exists_connected_parts hAB hmA hmB
  refine decides_of_part ha hb h0 hadd fun k => ?_
  have : ConnectedSpace (part A a s ha k).carrier := isConnected_iff_connectedSpace.1 (hka k)
  have : ConnectedSpace (part B b s hb k).carrier := isConnected_iff_connectedSpace.1 (hkb k)
  obtain ⟨p, hp⟩ := hs k
  have : Nonempty (closedPart S s k).carrier := ⟨⟨p, hp⟩⟩
  exact decides_block hF hc (isIrreducible_part hA ha k) (isIrreducible_part hB hb k)
    (injective_map_boundaryInclusion_part hSA ha k) (injective_map_boundaryInclusion_part hSB hb k)

/-- An additive function which vanishes on connected irreducible manifolds vanishes on all unions
of irreducible manifolds along an incompressible surface. -/
theorem additive_unionClass_eq_zero {e : DiffeoClass 3 → ℝ} (h0 : e (.mk (.empty 3)) = 0)
    (hadd : ∀ P Q, e (P.disjointUnion Q) = e P + e Q)
    (he : ∀ X : ClosedOrientedManifold 3, ConnectedSpace X.carrier →
      Manifold3.IsIrreducible X.carrier → e (.mk X) = 0) {S : ClosedOrientedManifold 2}
    {A B : SigmaManifold S} (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) :
    e (unionClass (.mk A) (.mk B)) = 0 := by
  classical
  obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion A B
  rw [unionClass_mk hX]
  obtain ⟨a, b, i, j, h⟩ := hX
  have hirr := isIrreducible_of_isUnionAlong h hA hB hSA hSB
  have := Fintype.ofFinite (ConnectedComponents X.carrier)
  let x : LocallyConstant X.carrier (ConnectedComponents X.carrier) :=
    ⟨ConnectedComponents.mk, .of_constant_on_connected_components fun x y hy =>
      ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy).symm⟩
  rw [additive_eq_sum X h0 hadd x]
  refine Finset.sum_eq_zero fun k _ => he _ ?_ ?_
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe k
    have hk : IsConnected (x ⁻¹' {ConnectedComponents.mk z}) :=
      (connectedComponents_preimage_singleton (x := z)).symm ▸ isConnected_connectedComponent
    exact isConnected_iff_connectedSpace.1 hk
  · have hc : IsClosed (range (Subtype.val : fibreOpens x k → X.carrier)) := by
      rw [Subtype.range_coe]
      exact isClosed_fibreOpens x k
    exact hirr.of_isOpenEmbedding_of_isClosed_range
      (fibreOpens x k).isOpen.isOpenEmbedding_subtypeVal hc

include hF in
/-- **Irreducible manifolds bounded by an incompressible surface**, every component of which meets
it, are decided by the number of components less a function `e` which vanishes on irreducible
manifolds, followed by functions which agree with `c i` there. -/
theorem decides_of_incompressible [WellFoundedLT ι] (hc : DecidesBlocks c)
    (h0 : ∀ i, F i (.mk (.empty 3)) = 0)
    (hadd : ∀ i P Q, F i (P.disjointUnion Q) = F i P + F i Q) {e : DiffeoClass 3 → ℝ}
    (he0 : e (.mk (.empty 3)) = 0) (headd : ∀ P Q, e (P.disjointUnion Q) = e P + e Q)
    (he : ∀ X : ClosedOrientedManifold 3, ConnectedSpace X.carrier →
      Manifold3.IsIrreducible X.carrier → e (.mk X) = 0) {S : ClosedOrientedManifold 2}
    {A B : SigmaManifold S} (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
    (hmA : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (hmB : ∀ x, ∃ p, B.boundaryMap p ∈ connectedComponent x) :
    Decides (prepend (fun P => componentNumber P - e P) F) A B := by
  have h : defect (fun P => componentNumber P - e P) (.mk A) (.mk B) =
      defect (fun P => (componentNumber P : ℝ)) (.mk A) (.mk B) := by
    simp only [defect, additive_unionClass_eq_zero he0 headd he hA hB hSA hSB,
      additive_unionClass_eq_zero he0 headd he hA hA hSA hSA,
      additive_unionClass_eq_zero he0 headd he hB hB hSB hSB, sub_zero]
  obtain ⟨h1, h2⟩ := defect_componentNumber hmA hmB
  exact decides_prepend (h.trans_le h1) fun h3 =>
    decides_of_connectivityOf_eq hF hc h0 hadd hA hB hSA hSB hmA hmB (h2 (h.symm.trans h3))

end UniversalPairing
