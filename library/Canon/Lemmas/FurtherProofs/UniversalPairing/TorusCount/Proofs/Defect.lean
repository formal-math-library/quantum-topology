/-
The two functions of tori do not increase on the union of two different parts.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Chain
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Functions
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.Comparison
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.UnionTori

/-!
# The defects of the functions of tori

Two parts with the same boundary are given, whose unions have trees of the common surface.  Then the
number of bare tori has a defect that is not positive; and if this defect is zero, then the same
holds for minus the number of pairs of fibre classes.  If both defects are zero, then the two parts
have the same classes at every torus of the surface.

## Main results

* `UniversalPairing.leadsNegative_torusFunction`: the defects.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function MulAction BordismB Topology FieldTheoryResults.UniversalPairing
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)

namespace UniversalPairing

attribute [local instance] conjSubgroup

variable {S : ClosedOrientedManifold 2}

/-- The torus groups of a surface do not depend on the point of a component. -/
theorem isTorusGroup_top_of_mem {s t : S.carrier} (h : s ∈ connectedComponent t)
    (hL : IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier s))) :
    IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier t)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  rw [← pathComponent_eq_connectedComponent] at h
  obtain ⟨η⟩ := h
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath η.symm
  have key := (isTorusGroup_map_iff (f := e.toMonoidHom) e.injective).2 hL
  rwa [Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at key

/-- **The numbers of a part**: those of its inner tori, thin pairs, inner pairs and thick pairs, up
to conjugation. -/
def partNumbers (A : SigmaManifold S) (s : S.carrier) : Fin 4 → ℕ :=
  let G := FundamentalGroup A.carrier (boundaryInclusion A s)
  let E := Piece (boundaryInclusion A s) (range (boundaryInclusion A))
  ![(orbit G '' innerTori G E).ncard, (orbit G '' thinPairs G E).ncard,
    (orbit G '' innerPairs G E).ncard, (orbit G '' thickPairs G E).ncard]

section Union

variable {A B : SigmaManifold S} {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} [ConnectedSpace A.carrier]
  [ConnectedSpace B.carrier]

/-- **The numbers of tori of a union.** -/
theorem torusNumbers_union (h : A.IsUnionAlong B a b X i j)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) {x₀ : X.carrier}
    (hT : IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀))
    (hfin : (orbit (FundamentalGroup X.carrier x₀) ''
      {P : Subgroup (FundamentalGroup X.carrier x₀) | IsBareTorus P}).Finite)
    (hfin' : (orbit (FundamentalGroup X.carrier x₀) ''
      fibrePairs (FundamentalGroup X.carrier x₀)).Finite) (s₀ : S.carrier) {J : Type*}
    {r : J → S.carrier} (hr : ∀ t t', r t ∈ connectedComponent (r t') → t = t')
    (hL : ∀ t, IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier (r t))))
    (hcov : ∀ s, IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier s)) →
      ∃ t, r t ∈ connectedComponent s) :
    partNumbers A s₀ 1 = partNumbers B s₀ 1 ∧ partNumbers A s₀ 3 = partNumbers B s₀ 3 ∧
      bareTorusNumber (FundamentalGroup X.carrier x₀) = partNumbers A s₀ 0 + (partNumbers B s₀ 0 +
        (partNumbers A s₀ 1 +
          {t | boundaryClasses A (r t) = ∅ ∧ boundaryClasses B (r t) = ∅}.ncard)) ∧
      (torusPairs fun t => boundaryClasses A (r t) ∪ boundaryClasses B (r t)).Finite ∧
        fibrePairNumber (FundamentalGroup X.carrier x₀) = partNumbers A s₀ 2 +
          (partNumbers B s₀ 2 + (partNumbers A s₀ 3 + (partNumbers A s₀ 3 +
            (torusPairs fun t => boundaryClasses A (r t) ∪ boundaryClasses B (r t)).ncard))) := by
  have : Nonempty S.carrier := ⟨s₀⟩
  have := connectedSpace_union ⟨a, b, i, j, h⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let γ : Path x₀ (unionLeft h (boundaryInclusion A s₀)) := PathConnectedSpace.somePath _ _
  let δ : Path x₀ (unionRight h (boundaryInclusion B s₀)) := PathConnectedSpace.somePath _ _
  let η : ∀ t, Path x₀ (unionLeft h (boundaryInclusion A (r t))) := fun t =>
    PathConnectedSpace.somePath _ _
  have hv := isVertexModel_left h hSA hSB γ
  have hw := isVertexModel_right h hSA hSB δ
  have hvw := Nat.not_even_iff_odd.1 fun e => by
    simpa using (even_dist_seamGraph_iff hT.isTree.connected
      (.inl (Piece.of (mem_range_self (f := i) (boundaryInclusion A s₀)) (qmk γ)))
      (.inr (Piece.of (mem_range_self (f := j) (boundaryInclusion B s₀)) (qmk δ)))).1 e
  have hc := exists_smul_eq_vertex h γ δ
  have hsys := isTorusSystem_union h hSA hSB η hr hL hcov
  have h1 := hT.ncard_bare hsys hv hw hvw hc hfin
  have h2 := hT.ncard_fibrePairs hsys hv hw hvw hc hfin'
  simp only [sideClasses_seamLeft h hSA hSB, sideClasses_seamRight h hSA hSB] at h1 h2
  exact ⟨hT.ncard_thinPairs_eq hv hw hc, hT.ncard_thickPairs_eq hv hw hc, h1, h2⟩

end Union

variable [Nonempty S.carrier] {A : Bool → SigmaManifold S} [∀ x, ConnectedSpace (A x).carrier]

/-- **The defects of the functions of tori.** -/
theorem leadsNegative_torusFunction
    (hinj : ∀ x p, Injective (FundamentalGroup.map (boundaryInclusion (A x)) p))
    (hT : ∀ {x y a b} {X : ClosedOrientedManifold 3} {i j},
      (A x).IsUnionAlong (A y) a b X i j → ∀ x₀ : X.carrier,
        IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀) ∧
          (orbit (FundamentalGroup X.carrier x₀) ''
            {P : Subgroup (FundamentalGroup X.carrier x₀) | IsBareTorus P}).Finite ∧
          (orbit (FundamentalGroup X.carrier x₀) ''
            fibrePairs (FundamentalGroup X.carrier x₀)).Finite) :
    (LeadsNegative fun t => defect (torusFunction t) (.mk (A false)) (.mk (A true))) ∧
      ((∀ t, defect (torusFunction t) (.mk (A false)) (.mk (A true)) = 0) →
        ∀ s, IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier s)) →
          boundaryClasses (A false) s = boundaryClasses (A true) s) := by
  have hS := ‹Nonempty S.carrier›
  choose X hX using fun x y => SigmaManifold.exists_isUnion (A x) (A y)
  have := fun x y => connectedSpace_union (hX x y)
  let c : ∀ x y, (X x y).carrier := fun x y => Classical.arbitrary _
  let R : Bool → Bool → ℕ := fun x y => bareTorusNumber (FundamentalGroup (X x y).carrier (c x y))
  let D : Bool → Bool → ℕ := fun x y => fibrePairNumber (FundamentalGroup (X x y).carrier (c x y))
  have hR : defect (torusFunction false) (.mk (A false)) (.mk (A true)) =
      2 * R false true - R false false - R true true := by
    rw [defect, unionClass_mk (hX _ _), unionClass_mk (hX _ _), unionClass_mk (hX _ _),
      torusFunction_mk _ _ (c _ _), torusFunction_mk _ _ (c _ _), torusFunction_mk _ _ (c _ _)]
    rfl
  have hD : defect (torusFunction true) (.mk (A false)) (.mk (A true)) =
      2 * -D false true - -D false false - -D true true := by
    rw [defect, unionClass_mk (hX _ _), unionClass_mk (hX _ _), unionClass_mk (hX _ _),
      torusFunction_mk _ _ (c _ _), torusFunction_mk _ _ (c _ _), torusFunction_mk _ _ (c _ _)]
    rfl
  choose a b i j h using hX
  obtain ⟨s₀⟩ := hS
  -- representatives of the components
  have key : ∀ r : ConnectedComponents S.carrier → S.carrier,
      (∀ k, ConnectedComponents.mk (r k) = k) →
      (LeadsNegative fun t => defect (torusFunction t) (.mk (A false)) (.mk (A true))) ∧
        ((∀ t, defect (torusFunction t) (.mk (A false)) (.mk (A true)) = 0) → ∀ k,
          IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier (r k))) →
            boundaryClasses (A false) (r k) = boundaryClasses (A true) (r k)) := fun r hr => by
    let J := {k // IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier (r k)))}
    have hN := fun x y => torusNumbers_union (h x y) (hinj x) (hinj y) (hT (h x y) (c x y)).1
      (hT (h x y) (c x y)).2.1 (hT (h x y) (c x y)).2.2 s₀ (r := fun t : J => r t)
      (fun t t' ht => Subtype.ext (by
        rw [← hr t.1, ← hr t'.1]
        exact ConnectedComponents.coe_eq_coe'.2 ht)) (fun t => t.2) fun s hs =>
          have e : r (.mk s) ∈ connectedComponent s := ConnectedComponents.coe_eq_coe'.1 (hr _)
          ⟨⟨.mk s, isTorusGroup_top_of_mem (by
            rw [← connectedComponent_eq e]
            exact mem_connectedComponent) hs⟩, e⟩
    obtain ⟨h1, h2, h3⟩ := eq_of_torusNumbers (J := J)
      (U := fun x t => boundaryClasses (A x) (r t)) (R := R) (D := D)
      (I := fun x => partNumbers (A x) s₀ 0) (X := fun x => partNumbers (A x) s₀ 1)
      (P := fun x => partNumbers (A x) s₀ 2) (K := fun x => partNumbers (A x) s₀ 3)
      (hN false true).1 (hN false true).2.1 (fun x y => (hN x y).2.2.1) fun x y => (hN x y).2.2.2
    have h1' : (2 * R false true : ℝ) ≤ R false false + R true true := by exact_mod_cast h1
    have h2' : (D false false + D true true : ℝ) ≤ 2 * D false true := by exact_mod_cast h2
    refine ⟨fun t _ => ?_, fun h0 k hk => congrFun (h3 ?_ ?_) ⟨k, hk⟩⟩
    · cases t
      exacts [hR.trans_le (by linarith), hD.trans_le (by linarith)]
    · have h := hR.symm.trans (h0 false)
      exact_mod_cast (by linarith : (2 * R false true : ℝ) = R false false + R true true)
    · have h := hD.symm.trans (h0 true)
      exact_mod_cast (by linarith : (D false false + D true true : ℝ) = 2 * D false true)
  refine ⟨(key Quotient.out fun k => Quotient.out_eq k).1, fun h0 s hs => ?_⟩
  classical
  have hr : ∀ k : ConnectedComponents S.carrier,
      ConnectedComponents.mk (if k = .mk s then s else Quotient.out k) = k := fun k => by
    split_ifs with hk
    exacts [hk.symm, Quotient.out_eq k]
  have := (key _ hr).2 h0 (.mk s)
  rw [if_pos rfl] at this
  exact this hs

end UniversalPairing
