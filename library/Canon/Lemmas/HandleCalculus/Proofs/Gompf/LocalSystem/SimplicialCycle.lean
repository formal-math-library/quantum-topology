/-
Singular cycles modulo two near a subcomplex of a triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Comparison
import Canon.Lemmas.EulerStructure.Vect.Carrier
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.FlatDisc

/-!
# Singular cycles near a subcomplex

A fine singular chain of a triangulated space is pulled straight to a chain of simplices.  The
number modulo two of times that a simplex occurs in the result is a cochain, dual to the simplex. It
is a cocycle near the points whose carriers are not larger than the simplex, it vanishes near the
points whose carriers do not contain the simplex, and it counts the simplex in the subdivisions of
chains of simplices.

## Main definitions

* `HandleCalculus.Gompf.dualCochain`: the cochain dual to a simplex.

## Main results

* `HandleCalculus.Gompf.coboundary_dualCochain`, `HandleCalculus.Gompf.dualCochain_eq_zero`
* `HandleCalculus.Gompf.eventually_linearCombination_dualCochain`: its values.
* `HandleCalculus.Gompf.eventually_linearCombination_eq_zero`: coboundaries near a closed set vanish
  on fine cycles of the set.
* `HandleCalculus.Gompf.exists_eq_ofSimplices_add`: cycles near a set.
-/

open SingularSubdivision SpineCalculus.Singular Finsupp Set Filter Topology
open Canon (SingularSimplex TwistedChains EdgeTwist chainBoundary twistedWithin twistedSmall)

noncomputable section

namespace HandleCalculus.Gompf

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X} {k : ℕ}

/-- The constant local system modulo two. -/
def constantSystem (X : Type) [TopologicalSpace X] : LocalSystem (ZMod 2) (ZMod 2) X where
  val _ := LinearEquiv.refl _ _
  val_triangle _ := rfl

/-- The constant system has trivial transports. -/
theorem constantSystem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) (σ : C(s, X)) (p q : s) :
    (constantSystem X).segment hs σ p q = LinearEquiv.refl _ _ :=
  rfl

/-- The two forms of the faces of a singular simplex agree. -/
theorem comp_face_eq (k : ℕ) (σ : SingularSimplex X (k + 1)) (i : Fin (k + 2)) :
    (ContinuousMap.comp σ (SingularSubdivision.face k i) : SingularSimplex X k) = σ.face i :=
  rfl

/-- The boundary with coefficients in the constant system. -/
theorem bdry_constantSystem (k : ℕ) (c : TwistedChains X (ZMod 2) (k + 1)) :
    (constantSystem X).bdry k c = chainBoundary X (ZMod 2) k c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single σ u =>
    rw [LocalSystem.bdry_single, chainBoundary_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comp_face_eq, constantSystem_segment, smul_single]
    simp

/-- In a set of close points the nearest vertex of one is in the carrier of every other. -/
theorem near_mem_carrier {U : Set X} (hU : U ∈ nearSets T) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    near T y ∈ EulerVect.carrier T x :=
  EulerVect.mem_carrier.2 (hU y hy x hx)

/-- Every point has a neighbourhood of close points. -/
theorem exists_mem_nhds_nearSets (x : X) : ∃ U ∈ 𝓝 x, U ∈ nearSets T := by
  obtain ⟨U, hU, hx⟩ := mem_iUnion₂.1 ((interior_nearSets T).symm ▸ mem_univ x)
  exact ⟨U, mem_interior_iff_mem_nhds.1 hx, hU⟩

/-- The cochain modulo two which counts a simplex in the straightened chains. -/
def dualCochain (s : T.Simplex k) (σ : SingularSimplex X k) : ZMod 2 :=
  (constantSystem X).retract T k (single σ 1) s

/-- The value of the dual cochain of a simplex on a chain. -/
theorem linearCombination_dualCochain (s : T.Simplex k) (c : TwistedChains X (ZMod 2) k) :
    linearCombination (ZMod 2) (dualCochain s) c = (constantSystem X).retract T k c s := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.add_apply]
  | single σ u =>
    rw [linearCombination_single, dualCochain, ← Finsupp.smul_single_one σ u, map_smul,
      Finsupp.smul_apply]

/-- A simplex which appears in the straightening of a simplex of close points has its vertices in
the carrier of each of the points. -/
theorem subset_carrier_of_retract_ne_zero {U : Set X} (hU : U ∈ nearSets T) {x : X} (hx : x ∈ U)
    {σ : SingularSimplex X k} (hσ : range σ ⊆ U) {s : T.Simplex k} {u : ZMod 2}
    (h : (constantSystem X).retract T k (single σ u) s ≠ 0) : s.1 ⊆ EulerVect.carrier T x := by
  rw [← Finsupp.mem_support_iff, LocalSystem.retract, Finsupp.lsum_single] at h
  split at h
  · rw [LinearMap.smul_apply] at h
    rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul h))]
    exact Finset.image_subset_iff.2 fun i _ => near_mem_carrier hU hx (hσ ⟨_, rfl⟩)
  · simp at h

/-- Near a point of small carrier nothing remains of a straightened simplex. -/
theorem retract_eq_zero {U : Set X} (hU : U ∈ nearSets T) {x : X} (hx : x ∈ U)
    (hk : (EulerVect.carrier T x).card ≤ k) {σ : SingularSimplex X k} (hσ : range σ ⊆ U)
    (u : ZMod 2) : (constantSystem X).retract T k (single σ u) = 0 := by
  refine Finsupp.ext fun s => by_contra fun h => ?_
  have := Finset.card_le_card (subset_carrier_of_retract_ne_zero hU hx hσ h)
  rw [s.2.2] at this
  omega

/-- A dual cochain is a cocycle near the points of carriers of its dimension. -/
theorem coboundary_dualCochain {U : Set X} (hU : U ∈ nearSets T) {x : X} (hx : x ∈ U)
    (hk : (EulerVect.carrier T x).card ≤ k + 1) (s : T.Simplex k) {σ : SingularSimplex X (k + 1)}
    (hσ : range σ ⊆ U) : (EdgeTwist.trivial X (ZMod 2)).coboundary k (dualCochain s) σ = 0 := by
  show linearCombination (ZMod 2) (dualCochain s) (chainBoundary X (ZMod 2) k (single σ 1)) = 0
  rw [linearCombination_dualCochain, ← bdry_constantSystem,
    ← LocalSystem.simplexBdry_retract T _ (single_mem_chainsIn ⟨U, hU, hσ⟩ _),
    retract_eq_zero hU hx hk hσ, map_zero, Finsupp.zero_apply]

/-- A dual cochain vanishes near the points whose carriers do not contain the simplex. -/
theorem dualCochain_eq_zero {U : Set X} (hU : U ∈ nearSets T) {x : X} (hx : x ∈ U)
    {s : T.Simplex k} (hs : ¬s.1 ⊆ EulerVect.carrier T x) {σ : SingularSimplex X k}
    (hσ : range σ ⊆ U) : dualCochain s σ = 0 :=
  by_contra fun h => hs (subset_carrier_of_retract_ne_zero hU hx hσ h)

/-- The dual cochain of a simplex counts it in fine subdivisions of a chain of simplices. -/
theorem eventually_linearCombination_dualCochain (s : T.Simplex k) (c : T.Simplex k →₀ ZMod 2) :
    ∀ᶠ M in atTop, linearCombination (ZMod 2) (dualCochain s) (((constantSystem X).subdiv k ^ M)
      (ofSimplices T (ZMod 2) (ZMod 2) k c)) = c s := by
  filter_upwards [(constantSystem X).eventually_isFineFor T T] with M hM
  rw [linearCombination_dualCochain]
  exact DFunLike.congr_fun ((constantSystem X).comparison_self hM c) s

/-- A cochain which is a coboundary near a closed set vanishes on fine subdivisions of the cycles of
the set. -/
theorem eventually_linearCombination_eq_zero {P : Set X} (hP : IsClosed P)
    {φ : SingularSimplex X (k + 1) → ZMod 2} {ψ : SingularSimplex X k → ZMod 2}
    (h : ∀ x ∈ P, ∃ U ∈ 𝓝 x, ∀ σ : SingularSimplex X (k + 1), range σ ⊆ U →
      φ σ = (EdgeTwist.trivial X (ZMod 2)).coboundary k ψ σ)
    {z : TwistedChains X (ZMod 2) (k + 1)} (hz : chainBoundary X (ZMod 2) k z = 0)
    (hzP : z ∈ twistedWithin (ZMod 2) P (k + 1)) :
    ∀ᶠ M in atTop,
      linearCombination (ZMod 2) φ (((constantSystem X).subdiv (k + 1) ^ M) z) = 0 := by
  have hcov : ⋃ U ∈ {U : Set X | U = Pᶜ ∨ ∀ σ : SingularSimplex X (k + 1), range σ ⊆ U →
      φ σ = (EdgeTwist.trivial X (ZMod 2)).coboundary k ψ σ}, interior U = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ P
    · obtain ⟨U, hU, hU'⟩ := h x hx
      exact mem_iUnion₂.2 ⟨U, .inr hU', mem_interior_iff_mem_nhds.2 hU⟩
    · exact mem_iUnion₂.2 ⟨Pᶜ, .inl rfl, hP.isOpen_compl.interior_eq.symm ▸ hx⟩
  have hz' : z ∈ (constantSystem X).cycles (k + 1) := by
    rw [LocalSystem.cycles, LinearMap.mem_ker, bdry_constantSystem, hz]
  filter_upwards [(constantSystem X).eventually_iterate_subdiv_mem hcov z] with M hM
  have hMP := (constantSystem X).iterate_subdiv_mem_chainsIn (𝒰 := {P}) M
    (x := z) fun σ hσ => ⟨P, rfl, hzP hσ⟩
  have h0 := ((constantSystem X).iterate_subdiv_homologous M hz').1
  rw [LocalSystem.cycles, LinearMap.mem_ker, bdry_constantSystem] at h0
  rw [← map_zero (linearCombination (ZMod 2) ψ), ← h0, EdgeTwist.linearCombination_boundary,
    linearCombination_apply, linearCombination_apply]
  refine Finsupp.sum_congr fun σ hσ => ?_
  obtain ⟨U, hU | hU, hσU⟩ := hM hσ
  · obtain ⟨_, rfl, hσP⟩ := hMP hσ
    have := hσU ⟨vertices _ 0, rfl⟩
    rw [hU] at this
    exact absurd (hσP ⟨vertices _ 0, rfl⟩) this
  · rw [hU σ hσU]

/-- The points close to a set, with respect to a triangulation. -/
def nearNhd (T : TriangulationB X) (B : Set X) : Set X :=
  ⋃ U : {U : Set X // U ∈ nearSets T ∧ (U ∩ B).Nonempty}, interior U.1

/-- The union of the simplices which meet the carriers of the points of a set. -/
def closedStar (T : TriangulationB X) (B : Set X) : Set X :=
  {x | ∃ t ∈ T.faces, EulerVect.carrier T x ⊆ t ∧ ∃ p ∈ B, (t ∩ EulerVect.carrier T p).Nonempty}

variable {B : Set X}

/-- The points close to a set form an open set. -/
theorem isOpen_nearNhd : IsOpen (nearNhd T B) :=
  isOpen_iUnion fun _ => isOpen_interior

/-- The points of a set are close to it. -/
theorem subset_nearNhd : B ⊆ nearNhd T B := by
  intro x hx
  obtain ⟨U, hU, hU'⟩ := exists_mem_nhds_nearSets (T := T) x
  exact mem_iUnion.2 ⟨⟨U, hU', x, mem_of_mem_nhds hU, hx⟩, mem_interior_iff_mem_nhds.2 hU⟩

/-- The points close to a set are in its closed star. -/
theorem nearNhd_subset_closedStar : nearNhd T B ⊆ closedStar T B := by
  intro x hx
  obtain ⟨⟨U, hU, p, hpU, hp⟩, hxU⟩ := mem_iUnion.1 hx
  exact ⟨_, EulerVect.carrier_mem_faces x, subset_rfl, p, hp, near T p, Finset.mem_inter.2
    ⟨near_mem_carrier hU (interior_subset hxU) hpU, near_mem_carrier hU hpU hpU⟩⟩

/-- **Cycles near a set.**  A singular cycle close to a set is homologous in the closed star of the
set to a cycle of simplices in the carriers of its points. -/
theorem exists_eq_ofSimplices_add {a : TwistedChains X (ZMod 2) (k + 1)}
    (ha : chainBoundary X (ZMod 2) k a = 0)
    (haB : a ∈ twistedWithin (ZMod 2) (nearNhd T B) (k + 1)) :
    ∃ c : T.Simplex (k + 1) →₀ ZMod 2, (constantSystem X).simplexBdry T k c = 0 ∧
      (∀ s, c s ≠ 0 → ∃ p ∈ B, s.1 ⊆ EulerVect.carrier T p) ∧
      ∃ w ∈ twistedWithin (ZMod 2) (closedStar T B) (k + 2),
        a = ofSimplices T (ZMod 2) (ZMod 2) (k + 1) c + chainBoundary X (ZMod 2) (k + 1) w := by
  let θ := EdgeTwist.trivial X (ZMod 2)
  obtain ⟨r, hr⟩ := (θ.eventually_iterate_subdivide_mem_of_within (fun _ => isOpen_interior)
    haB).exists
  set a' := (θ.subdivide (k + 1) ^ r) a with ha'
  have h1 : θ.boundary k a' = 0 := by
    rw [ha', EdgeTwist.boundary_iterate_subdivide, show θ.boundary k a = 0 from ha, map_zero]
  have h2 := θ.boundary_iterateHomotopy r a
  rw [show θ.boundary k a = 0 from ha, map_zero, add_zero] at h2
  have hcyc : a' ∈ (constantSystem X).cycles (k + 1) := by
    rw [LocalSystem.cycles, LinearMap.mem_ker, bdry_constantSystem]
    exact h1
  have hA : ∀ x ∈ closedStar T B, ∃ t ∈ T.faces, T.carrier t ⊆ closedStar T B ∧ x ∈ T.carrier t :=
    fun x ⟨t, ht, hxt, hs⟩ => ⟨t, ht, fun y hy =>
      ⟨t, ht, EulerVect.mem_simplex_iff_carrier_subset.1 hy, hs⟩,
      EulerVect.mem_simplex_iff_carrier_subset.2 hxt⟩
  have hnear : a' ∈ chainsIn (ZMod 2) (ZMod 2) (nearSets T) (k + 1) := fun σ hσ => by
    obtain ⟨⟨U, hU, hUP⟩, hσU⟩ := hr hσ
    exact ⟨U, hU, hσU.trans interior_subset⟩
  have hstar : a' ∈ chainsIn (ZMod 2) (ZMod 2) {closedStar T B} (k + 1) := fun σ hσ => by
    obtain ⟨U, hσU⟩ := hr hσ
    exact ⟨_, rfl, (hσU.trans (subset_iUnion (fun U : {U : Set X // U ∈ nearSets T ∧
      (U ∩ B).Nonempty} => interior U.1) U)).trans nearNhd_subset_closedStar⟩
  obtain ⟨hc, hD⟩ := (constantSystem X).retract_homologous T hcyc hnear
  have hDstar := (constantSystem X).straightHomotopy_mem_chainsIn T hA hnear hstar
  refine ⟨(constantSystem X).retract T (k + 1) a', hc, fun s hs => ?_,
    θ.iterateHomotopy (k + 1) r a - (constantSystem X).straightHomotopy T (k + 1) a',
    sub_mem ?_ ?_, ?_⟩
  · by_contra! h
    refine hs ?_
    rw [← linearCombination_dualCochain, linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    obtain ⟨⟨U, hU, p, hpU, hp⟩, hσU⟩ := hr hσ
    show a' σ • dualCochain s σ = 0
    rw [dualCochain_eq_zero hU hpU (h p hp) (hσU.trans interior_subset), smul_zero]
  · have := θ.iterateHomotopy_mem_small r (U := fun _ : Unit => nearNhd T B) (c := a)
      (by rwa [EdgeTwist.twistedSmall_const])
    rw [EdgeTwist.twistedSmall_const] at this
    exact Canon.twistedWithin_mono nearNhd_subset_closedStar this
  · intro σ hσ
    obtain ⟨_, rfl, h⟩ := hDstar hσ
    exact h
  · rw [map_sub, ← bdry_constantSystem (k + 1) ((constantSystem X).straightHomotopy T (k + 1) a'),
      hD, show chainBoundary X (ZMod 2) (k + 1) (θ.iterateHomotopy (k + 1) r a) = a - a' from h2]
    abel

end HandleCalculus.Gompf
