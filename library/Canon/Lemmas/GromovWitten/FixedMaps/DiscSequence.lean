/-
The deformations and obstructions of stable maps with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.NormalBundle
import Canon.Lemmas.GromovWitten.FixedMaps.SerreDuality

/-!
# Deformations of stable maps with discs

Let `f : (Σ, ∂Σ) → (X, L)` be a map to the resolved conifold and the brane of a torus knot that
consists of a closed stable map `F`, whose first `h` marked points lie over `0`, and of an invariant
disc for each of these points, whose centre is joined to it (`GromovWitten.FixedMaps.join`).  The
deformations and the obstructions of the map `f` are the groups `H⁰` and `H¹` of the sheaf of the
holomorphic sections of `f^*TX` with boundary values tangent to `L`.  They and those of the parts
form a long exact sequence

`0 → H⁰(Σ) → H⁰(Σ₀) × ∏ H⁰(Δ) → ∏ T₀X → H¹(Σ) → H¹(Σ₀) × ∏ H¹(Δ) → 0`,

in which `Σ₀` is the closed part and the products are over the discs `Δ`.  So in the Euler class of
the virtual normal bundle of the space of the fixed maps there is a factor for each disc, and one
for each node that joins a disc to the closed part.

## Main definitions

* `GromovWitten.FixedMaps.NodeCover`: covers of `Σ` by two open sets.
* `GromovWitten.FixedMaps.JoinDeformations`: the group `H⁰(Σ)`, the deformations of `f`.
* `GromovWitten.FixedMaps.JoinObstructions`: the group `H¹(Σ)`, the obstructions of `f`.

## Main results

* `GromovWitten.FixedMaps.exact_deformations`: the exact sequence.
-/

open Filter Function Metric Module RiemannSurface Set Topology
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli (finite_connectedComponents tendsto_chartAt_symm_punctured)
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-! ### The discs -/

/-- The centre of the disc is a limit of other points. -/
theorem neBot_nhdsWithin_puncturedDisc : (𝓝[puncturedDisc] (0 : ℂ)).NeBot := by
  have h : puncturedDisc ∈ 𝓝[≠] (0 : ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos)) self_mem_nhdsWithin
  exact (NormedField.nhdsNE_neBot (0 : ℂ)).mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 h))

attribute [local instance] neBot_nhdsWithin_puncturedDisc

theorem tendsto_centre {s G : ℂ → Fin 3 → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hs : EqOn s G puncturedDisc) : Tendsto s (𝓝[puncturedDisc] 0) (𝓝 (G 0)) :=
  ((hG.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt.mono_left
    nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun _ ht => (hs ht).symm)

/-- The value at the centre of a section that extends to the interior of the disc. -/
def centreValue (P Q μ : ℕ) : (interiorSections P Q μ).toSubmodule →ₗ[ℝ] (Fin 3 → ℂ) where
  toFun s := limUnder (𝓝[puncturedDisc] 0) s.1.1
  map_add' := fun ⟨_, _, hG, hs⟩ ⟨_, _, hH, ht⟩ => by
    have h1 := tendsto_centre hG hs
    have h2 := tendsto_centre hH ht
    exact (h1.add h2).limUnder_eq.trans (congrArg₂ (· + ·) h1.limUnder_eq h2.limUnder_eq).symm
  map_smul' := fun c ⟨_, _, hG, hs⟩ => by
    have h1 := tendsto_centre hG hs
    exact (h1.const_smul c).limUnder_eq.trans (congrArg (c • ·) h1.limUnder_eq).symm

theorem centreValue_eq {P Q μ : ℕ} {s : puncturedSections} {G : ℂ → Fin 3 → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hs : EqOn s.1 G puncturedDisc) :
    centreValue P Q μ ⟨s, G, hG, hs⟩ = G 0 :=
  (tendsto_centre hG hs).limUnder_eq

/-- The constant sections over the punctured disc. -/
def constantSection : (Fin 3 → ℂ) →ₗ[ℝ] puncturedSections where
  toFun w := ⟨puncturedDisc.indicator fun _ => w, (differentiableOn_const w).congr fun _ ht =>
    indicator_of_mem ht _, fun _ ht => indicator_of_notMem ht _⟩
  map_add' _ _ := Subtype.ext (indicator_add _ _ _)
  map_smul' _ _ := Subtype.ext (indicator_const_smul _ _ _)

theorem eqOn_constantSection (w : Fin 3 → ℂ) :
    EqOn (constantSection w).1 (fun _ => w) puncturedDisc :=
  eqOn_indicator (s := puncturedDisc) (f := fun _ => w)

/-! ### Covers -/

variable {g h n d : ℕ} (F : StableMap g (h + n) d)

/-- A **cover of the curve `Σ`** that consists of the curve of a stable map `F` and of discs, whose
centres are joined to the first `h` marked points.  It is given by two finite sets of smooth points
of the curve of `F`, which meet every component.  The first open set contains the nodes and the
interiors of the discs, but not the points of `fst`.  The second contains the discs without their
centres, but not the points of `snd`. -/
structure NodeCover where
  /-- The points of the closed part that are not in the first open set. -/
  fst : Finset F.curve.carrier
  /-- The points of the closed part that are not in the second open set. -/
  snd : Finset F.curve.carrier
  /-- The two open sets cover the closed part. -/
  disjoint : Disjoint fst snd
  /-- The first open set contains the nodes of the closed part. -/
  disjoint_fst : Disjoint (branches F.curve.node) fst
  /-- The second open set contains the nodes of the closed part. -/
  disjoint_snd : Disjoint (branches F.curve.node) snd
  /-- The second open set does not contain the centres of the discs. -/
  mark_mem : ∀ j : Fin h, F.curve.mark (j.castAdd n) ∈ snd
  /-- The first open set contains no component. -/
  exists_mem_fst : ∀ y, ∃ x ∈ fst, x ∈ connectedComponent y
  /-- The second open set contains no component. -/
  exists_mem_snd : ∀ y, ∃ x ∈ snd, x ∈ connectedComponent y

/-- Off a finite set there are finitely many points that meet every component. -/
theorem exists_finset_components {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [CompactSpace Y] [T1Space Y] {A : Set Y} (hA : A.Finite) :
    ∃ S : Finset Y, Disjoint A S ∧ ∀ y, ∃ x ∈ S, x ∈ connectedComponent y := by
  have := finite_connectedComponents Y
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  have h1 (y : Y) : ∃ x ∈ connectedComponent y, x ∉ A := by
    have := (tendsto_chartAt_symm_punctured y).neBot
    exact nonempty_of_mem (nhdsNE_of_nhdsNE_sdiff_finite (mem_nhdsWithin_of_mem_nhds
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent)) hA)
  choose p hp hpA using h1
  refine ⟨(finite_range fun K : ConnectedComponents Y =>
    p (surjInv ConnectedComponents.surjective_coe K)).toFinset, ?_, fun y => ?_⟩
  · rw [Finite.coe_toFinset, disjoint_right]
    rintro _ ⟨K, rfl⟩
    exact hpA _
  · refine ⟨_, (Finite.mem_toFinset _).2 ⟨ConnectedComponents.mk y, rfl⟩, ?_⟩
    have h3 := surjInv_eq ConnectedComponents.surjective_coe (ConnectedComponents.mk y)
    exact connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1 h3) ▸ hp _

instance : Nonempty (NodeCover F) := by
  classical
  have hB : (branches F.curve.node).Finite := (finite_range _).union (finite_range _)
  set M : Finset F.curve.carrier := Finset.univ.image fun j : Fin h => F.curve.mark (j.castAdd n)
  have hM : Disjoint (branches F.curve.node) M := by
    rw [disjoint_right]
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    exacts [F.curve.mark_ne_branch _ (k, false) hk.symm, F.curve.mark_ne_branch _ (k, true) hk.symm]
  obtain ⟨T, hT, hT'⟩ := exists_finset_components hB
  obtain ⟨S, hS, hS'⟩ := exists_finset_components (hB.union (M ∪ T).finite_toSet)
  rw [disjoint_union_left] at hS
  exact ⟨{
    fst := S
    snd := M ∪ T
    disjoint := (Finset.disjoint_coe.1 hS.2).symm
    disjoint_fst := hS.1
    disjoint_snd := by
      rw [Finset.coe_union]
      exact hM.union_right hT
    mark_mem := fun j => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exists_mem_fst := hS'
    exists_mem_snd := fun y => (hT' y).imp fun _ h => ⟨Finset.mem_union_right _ h.1, h.2⟩ }⟩

variable {F} (C : NodeCover F) (P Q : ℕ) (ε : ℝ) (μ : Fin h → ℕ)

/-- The sections of `f^*TX` over the intersection of the two open sets: sections of three line
bundles over the closed part, and one section over each disc. -/
abbrev OverlapSections : Type :=
  (∀ i : Fin 3, polarSections F.curve.node F.toFun (lineDegree i)
    (C.fst ∪ C.snd : Set F.curve.carrier)) × (Fin h → puncturedSections)

/-- The sections that extend to the first open set.  At each node that joins a disc to the closed
part they have equal values, in the frame of the line bundles at the point `0`.  The line bundles
over the closed part, of which the first is the tangent bundle of the sphere, correspond to the
coordinates of the discs in the opposite order. -/
def innerSections : Submodule ℝ (OverlapSections C) where
  carrier := {p | (∀ i, (p.1 i).1 ∈ polarSections F.curve.node F.toFun (lineDegree i) C.fst) ∧
    ∀ j, ∃ G : ℂ → Fin 3 → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ EqOn (p.2 j).1 G puncturedDisc ∧
      ∀ i, (p.1 i).1 false (F.curve.mark (j.castAdd n)) = G 0 i.rev}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => ⟨0, differentiableOn_const 0,
    fun _ _ => rfl, fun _ => rfl⟩⟩
  add_mem' := fun ⟨hp, hp'⟩ ⟨hq, hq'⟩ => ⟨fun i => Submodule.add_mem _ (hp i) (hq i), fun j => by
    obtain ⟨G, h1, h2, h3⟩ := hp' j
    obtain ⟨G', h1', h2', h3'⟩ := hq' j
    exact ⟨G + G', h1.add h1', fun t ht => congrArg₂ (· + ·) (h2 ht) (h2' ht),
      fun i => congrArg₂ (· + ·) (h3 i) (h3' i)⟩⟩
  smul_mem' := fun c _ ⟨hp, hp'⟩ => ⟨fun i => Submodule.smul_mem _ (c : ℂ) (hp i), fun j => by
    obtain ⟨G, h1, h2, h3⟩ := hp' j
    exact ⟨c • G, h1.const_smul c, fun t ht => congrArg (c • ·) (h2 ht),
      fun i => congrArg (c • ·) (h3 i)⟩⟩

/-- The sections that extend to the second open set, with boundary values tangent to the brane. -/
def outerSections : Submodule ℝ (OverlapSections C) where
  carrier := {p | (∀ i, (p.1 i).1 ∈ polarSections F.curve.node F.toFun (lineDegree i) C.snd) ∧
    ∀ j, p.2 j ∈ (boundarySections P Q ε (μ j)).toSubmodule}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  add_mem' := fun ⟨hp, hp'⟩ ⟨hq, hq'⟩ => ⟨fun i => Submodule.add_mem _ (hp i) (hq i),
    fun j => Submodule.add_mem _ (hp' j) (hq' j)⟩
  smul_mem' := fun c _ ⟨hp, hp'⟩ => ⟨fun i => Submodule.smul_mem _ (c : ℂ) (hp i),
    fun j => Submodule.smul_mem _ c (hp' j)⟩

/-- The cohomology group `H⁰` of the curve with discs: the sections over the intersection that
extend to both open sets.  They are the infinitesimal deformations of the map. -/
abbrev JoinDeformations : Type :=
  ↥(innerSections C ⊓ outerSections C P Q ε μ)

/-- The cohomology group `H¹` of the curve with discs: the sections over the intersection modulo the
sums of sections over the two open sets.  They are the obstructions to deforming the map. -/
abbrev JoinObstructions : Type :=
  OverlapSections C ⧸ (innerSections C ⊔ outerSections C P Q ε μ)

/-! ### The exact sequence -/

theorem lineSections_eq (i : Fin 3) : lineSections F.curve.node F.toFun (lineDegree i) =
    polarSections F.curve.node F.toFun (lineDegree i) C.fst ⊓
      polarSections F.curve.node F.toFun (lineDegree i) C.snd :=
  lineSections_eq_inf F.mdifferentiable.continuous (Finset.disjoint_coe.2 C.disjoint)

/-- The restrictions of the deformations to the closed part and to the discs. -/
def restrictDeformation : JoinDeformations C P Q ε μ →ₗ[ℝ]
    (∀ i, lineSections F.curve.node F.toFun (lineDegree i)) × ∀ j, discH0 P Q ε (μ j) where
  toFun p := (fun i => ⟨(p.1.1 i).1, (lineSections_eq C i).ge ⟨p.2.1.1 i, p.2.2.1 i⟩⟩,
    fun j => ⟨p.1.2 j, (p.2.1.2 j).imp fun _ h => ⟨h.1, h.2.1⟩, p.2.2.2 j⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (F) in
/-- The differences of the values of the deformations of the parts at the nodes that join them. -/
def nodeDifference : ((∀ i, lineSections F.curve.node F.toFun (lineDegree i)) ×
    ∀ j, discH0 P Q ε (μ j)) →ₗ[ℝ] (Fin h → Fin 3 → ℂ) where
  toFun p j i := (p.1 i.rev).1 false (F.curve.mark (j.castAdd n)) -
    centreValue P Q (μ j) ⟨(p.2 j).1, (p.2 j).2.1⟩ i
  map_add' p q := funext₂ fun j i => by
    have h1 := congrFun (map_add (centreValue P Q (μ j)) ⟨(p.2 j).1, (p.2 j).2.1⟩
      ⟨(q.2 j).1, (q.2 j).2.1⟩) i
    exact (congrArg (_ - ·) h1).trans (add_sub_add_comm _ _ _ _)
  map_smul' c p := funext₂ fun j i => by
    have h1 := congrFun (map_smul (centreValue P Q (μ j)) c ⟨(p.2 j).1, (p.2 j).2.1⟩) i
    exact (congrArg (_ - ·) h1).trans (smul_sub c _ _).symm

/-- The obstructions to joining deformations of the parts whose values at the nodes differ by given
tangent vectors. -/
def nodeObstruction : (Fin h → Fin 3 → ℂ) →ₗ[ℝ] JoinObstructions C P Q ε μ :=
  (innerSections C ⊔ outerSections C P Q ε μ).mkQ ∘ₗ
    LinearMap.inr ℝ _ _ ∘ₗ constantSection.compLeft (Fin h)

/-- The classes on the closed part and on the discs of a section over the intersection. -/
def overlapClass : OverlapSections C →ₗ[ℝ]
    (∀ i, Dual ℂ (lineForms F.curve.node F.toFun (-lineDegree i))) × ∀ j, discH1 P Q ε (μ j) :=
  LinearMap.prod
    (LinearMap.pi fun i => (residuePairing F.curve.node F.toFun (lineDegree i)
      F.mdifferentiable.continuous C.disjoint_snd (C.fst ∪ C.snd)).restrictScalars ℝ ∘ₗ
        LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _)
    (LinearMap.pi fun j => (interiorSections P Q (μ j) ⊔
      boundarySections P Q ε (μ j)).toSubmodule.mkQ ∘ₗ LinearMap.proj j ∘ₗ LinearMap.snd ℝ _ _)

variable {C P Q ε μ}

theorem overlapClass_eq_zero {p : OverlapSections C} : overlapClass C P Q ε μ p = 0 ↔
    (∀ i, (p.1 i).1 ∈ polarSections F.curve.node F.toFun (lineDegree i) C.fst ⊔
      polarSections F.curve.node F.toFun (lineDegree i) C.snd) ∧
    ∀ j, p.2 j ∈ (interiorSections P Q (μ j)).toSubmodule ⊔
      (boundarySections P Q ε (μ j)).toSubmodule := by
  refine Prod.ext_iff.trans (and_congr (funext_iff.trans (forall_congr' fun i => ?_))
    (funext_iff.trans (forall_congr' fun j => ?_)))
  · exact Submodule.ext_iff.1 (ker_residuePairing F.mdifferentiable F.toFun_node
      F.curve.injective_branch C.disjoint_snd C.disjoint) (p.1 i)
  · exact Submodule.Quotient.mk_eq_zero _

theorem overlapClass_surjective : Surjective (overlapClass C P Q ε μ) := fun y => by
  choose v hv using fun i => residuePairing_surjective F.mdifferentiable F.toFun_node
    F.curve.injective_branch C.disjoint_snd C.disjoint C.exists_mem_fst C.exists_mem_snd (y.1 i)
  choose s hs using fun j => Submodule.Quotient.mk_surjective _ (y.2 j)
  exact ⟨(v, s), Prod.ext (funext hv) (funext hs)⟩

theorem sup_le_ker_overlapClass : innerSections C ⊔ outerSections C P Q ε μ ≤
    LinearMap.ker (overlapClass C P Q ε μ) :=
  sup_le (fun _ hp => overlapClass_eq_zero.2 ⟨fun i => Submodule.mem_sup_left (hp.1 i),
      fun j => Submodule.mem_sup_left ((hp.2 j).imp fun _ h => ⟨h.1, h.2.1⟩)⟩)
    fun _ hp => overlapClass_eq_zero.2 ⟨fun i => Submodule.mem_sup_right (hp.1 i),
      fun j => Submodule.mem_sup_right (hp.2 j)⟩

variable (C P Q ε μ)

/-- The restrictions of the obstructions to the closed part and to the discs.  By Serre duality the
obstructions of the closed part are functions on the regular differentials. -/
def restrictObstruction : JoinObstructions C P Q ε μ →ₗ[ℝ]
    (∀ i, Dual ℂ (lineForms F.curve.node F.toFun (-lineDegree i))) × ∀ j, discH1 P Q ε (μ j) :=
  (innerSections C ⊔ outerSections C P Q ε μ).liftQ (overlapClass C P Q ε μ) sup_le_ker_overlapClass

theorem exact_restrictDeformation :
    Exact (restrictDeformation C P Q ε μ) (nodeDifference F P Q ε μ) := fun p => by
  refine ⟨fun hp => ?_, ?_⟩
  · have h1 (i) := (lineSections_eq C i).le (p.1 i).2
    refine ⟨⟨(fun i => ⟨(p.1 i).1, polarSections_mono subset_union_left (h1 i).1⟩,
      fun j => (p.2 j).1), ⟨fun i => (h1 i).1, fun j => ?_⟩, fun i => (h1 i).2,
        fun j => (p.2 j).2.2⟩, rfl⟩
    obtain ⟨G, hG, hs⟩ := (p.2 j).2.1
    refine ⟨G, hG, hs, fun i => ?_⟩
    have h2 := sub_eq_zero.1 (congrFun (congrFun hp j) i.rev)
    rw [centreValue_eq hG hs, Fin.rev_rev] at h2
    exact h2
  · rintro ⟨q, rfl⟩
    funext j i
    obtain ⟨G, hG, hs, h1⟩ := q.2.1.2 j
    refine sub_eq_zero.2 ((h1 _).trans ?_)
    rw [Fin.rev_rev]
    exact (congrFun (centreValue_eq hG hs) i).symm

theorem exact_nodeDifference :
    Exact (nodeDifference F P Q ε μ) (nodeObstruction C P Q ε μ) := fun w => by
  refine ⟨fun hw => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 hw)
    have h1 (i) : (a.1 i).1 = -(b.1 i).1 := eq_neg_of_add_eq_zero_left
      (congrArg (fun r : OverlapSections C => (r.1 i).1) hab)
    have h2 (j) : a.2 j - constantSection (w j) = -b.2 j := by
      rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', sub_neg_eq_add]
      exact congrArg (fun r : OverlapSections C => r.2 j) hab
    choose G hG hGa hGi using ha.2
    have h3 (j) : EqOn (a.2 j - constantSection (w j)).1 (fun t => G j t - w j) puncturedDisc :=
      fun t ht => congrArg₂ (· - ·) (hGa j ht) (eqOn_constantSection _ ht)
    have h4 (j) : DifferentiableOn ℂ (fun t => G j t - w j) (ball 0 1) := (hG j).sub_const _
    refine ⟨(fun i => ⟨(a.1 i).1, (lineSections_eq C i).ge ⟨ha.1 i, ?_⟩⟩,
      fun j => ⟨a.2 j - constantSection (w j), ⟨_, h4 j, h3 j⟩, ?_⟩), funext₂ fun j i => ?_⟩
    · rw [h1]
      exact Submodule.neg_mem _ (hb.1 i)
    · rw [h2]
      exact Submodule.neg_mem _ (hb.2 j)
    · refine (congrArg₂ (· - ·) (hGi j i.rev) (congrFun (centreValue_eq (h4 j) (h3 j)) i)).trans ?_
      rw [Fin.rev_rev]
      exact sub_sub_cancel _ _
  · rintro ⟨p, rfl⟩
    have h1 (i) := (lineSections_eq C i).le (p.1 i).2
    choose G hG hs using fun j => (p.2 j).2.1
    set w := nodeDifference F P Q ε μ p
    set v : ∀ i, polarSections F.curve.node F.toFun (lineDegree i)
        (C.fst ∪ C.snd : Set F.curve.carrier) :=
      fun i => ⟨(p.1 i).1, polarSections_mono subset_union_left (h1 i).1⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup.2
      ⟨(v, fun j => (p.2 j).1 + constantSection (w j)), ⟨fun i => (h1 i).1,
        fun j => ⟨fun t => G j t + w j, (hG j).add_const _, fun t ht =>
          congrArg₂ (· + ·) (hs j ht) (eqOn_constantSection _ ht), fun i => ?_⟩⟩,
      -(v, fun j => (p.2 j).1), Submodule.neg_mem _ ⟨fun i => (h1 i).2, fun j => (p.2 j).2.2⟩,
      Prod.ext (add_neg_cancel _) (funext fun j => add_neg_cancel_comm _ _)⟩)
    have h2 : w j i.rev = (p.1 i.rev.rev).1 false (F.curve.mark (j.castAdd n)) - G j 0 i.rev :=
      congrArg (_ - ·) (congrFun (centreValue_eq (hG j) (hs j)) i.rev)
    rw [Fin.rev_rev] at h2
    exact eq_add_of_sub_eq' h2.symm

theorem exact_nodeObstruction :
    Exact (nodeObstruction C P Q ε μ) (restrictObstruction C P Q ε μ) := fun x => by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := overlapClass_eq_zero.1 hx
    choose a ha b hb hab using fun i => Submodule.mem_sup.1 (h1 i)
    choose s hs t ht hst using fun j => Submodule.mem_sup.1 (h2 j)
    choose G hG hsG using hs
    set w : Fin h → Fin 3 → ℂ := fun j i =>
      G j 0 i - a i.rev false (F.curve.mark (j.castAdd n))
    refine ⟨w, (Submodule.Quotient.eq' _).2 (Submodule.mem_sup.2
      ⟨(fun i => ⟨a i, polarSections_mono subset_union_left (ha i)⟩,
        fun j => s j - constantSection (w j)), ⟨ha, fun j => ⟨fun t => G j t - w j,
          (hG j).sub_const _, fun t ht => congrArg₂ (· - ·) (hsG j ht)
            (eqOn_constantSection _ ht), fun i => ?_⟩⟩,
      (fun i => ⟨b i, polarSections_mono subset_union_right (hb i)⟩, t), ⟨hb, ht⟩, ?_⟩)⟩
    · have h3 : w j i.rev = G j 0 i.rev - a i.rev.rev false (F.curve.mark (j.castAdd n)) := rfl
      rw [Fin.rev_rev] at h3
      exact (sub_eq_of_eq_add (eq_add_of_sub_eq' h3.symm)).symm
    · refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun j => ?_)
      · exact (hab i).trans (by simp)
      · show s j - constantSection (w j) + t j = -constantSection (w j) + p.2 j
        rw [← hst]
        abel
  · rintro ⟨w, hw⟩
    rw [← hw]
    exact overlapClass_eq_zero.2 ⟨fun i => Submodule.zero_mem _, fun j =>
      Submodule.mem_sup_left ⟨fun _ => w j, differentiableOn_const _, eqOn_constantSection _⟩⟩

/-- **The deformations and obstructions of a map with discs** and those of its parts form a long
exact sequence with the tangent spaces of `X` at the nodes that join the parts. -/
theorem exact_deformations :
    Injective (restrictDeformation C P Q ε μ) ∧
      Exact (restrictDeformation C P Q ε μ) (nodeDifference F P Q ε μ) ∧
        Exact (nodeDifference F P Q ε μ) (nodeObstruction C P Q ε μ) ∧
          Exact (nodeObstruction C P Q ε μ) (restrictObstruction C P Q ε μ) ∧
            Surjective (restrictObstruction C P Q ε μ) :=
  ⟨fun _ _ h => Subtype.ext (Prod.ext (funext fun i => Subtype.ext
      (congrArg (fun r => (r.1 i).1) h)) (funext fun j => congrArg (fun r => (r.2 j).1) h)),
    exact_restrictDeformation C P Q ε μ, exact_nodeDifference C P Q ε μ,
    exact_nodeObstruction C P Q ε μ,
    fun y => (overlapClass_surjective y).imp' Submodule.Quotient.mk fun _ h => h⟩

end GromovWitten.FixedMaps
