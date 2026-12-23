/-
Serre duality for the obstructions of stable maps with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscDuality
import Canon.Lemmas.GromovWitten.FixedMaps.DiscModes
import Canon.Lemmas.GromovWitten.FixedMaps.RegularMarkForms
import Canon.Lemmas.LinearAlgebra.AnnihilatorSequence

/-!
# Serre duality for stable maps with discs

Let `f : (Σ, ∂Σ) → (X, L)` be a stable map with discs, which are joined to the closed part `Σ₀`.
The values at the centre of the deformations of a disc form a line `V` in the tangent space of `X`.
By Serre duality the obstructions `H¹(Σ)` of `f` are given by the differentials on `Σ₀` with values
in `f^*T^*X` that may have simple poles at the discs, with residues that vanish on `V`:  `H¹(Σ)` is
the product of the dual of this space and of the groups `H¹(Δ)` of the discs `Δ`.

The duality is the sum of the residues of the products of sections and differentials.  At a disc it
is corrected by the value of the section at the centre modulo `V`, which the sections over the
punctured disc still have.

## Main definitions

* `GromovWitten.FixedMaps.joinPairing`: the pairing of sections and differentials.
* `GromovWitten.FixedMaps.joinDuality`: the duality.
-/

open Filter Function Matrix Metric Module RiemannSurface Set Topology
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g h n d : ℕ} {F : StableMap g (h + n) d} (C : NodeCover F) {V : Submodule ℂ (Fin 3 → ℂ)}

/-! ### Differentials with poles at the discs -/

variable (F V) in
/-- Tangent vectors at the discs as functions on the differentials. -/
def nodePairing : (Fin h → Fin 3 → ℂ) →ₗ[ℂ] Dual ℂ (F.centredForms V) :=
  (F.discResidues ∘ₗ (F.centredForms V).subtype).flip

theorem nodePairing_apply (w : Fin h → Fin 3 → ℂ) (θ : F.centredForms V) :
    nodePairing F V w θ = F.discResidues θ.1 w :=
  rfl

/-- The functions depend only on the vectors modulo `V`. -/
theorem nodePairing_congr {w w' : Fin h → Fin 3 → ℂ} (hw : ∀ j, w j - w' j ∈ V) :
    nodePairing F V w = nodePairing F V w' :=
  LinearMap.ext fun θ => sub_eq_zero.1 ((map_sub (F.discResidues θ.1) w w').symm.trans
    ((Submodule.mem_dualAnnihilator _).1 θ.2 _ fun j _ => hw j))

variable (V) in
/-- The sum of the residues of the products of sections over the intersection and differentials. -/
def closedPairing : (∀ i : Fin 3, polarSections F.curve.node F.toFun (lineDegree i)
    (C.fst ∪ C.snd : Set F.curve.carrier)) →ₗ[ℂ] Dual ℂ (F.centredForms V) :=
  ∑ i, (LinearMap.proj i ∘ₗ (F.centredForms V).subtype).dualMap ∘ₗ
    markPairing F.curve.node F.toFun (lineDegree i) (discMarks F) F.mdifferentiable.continuous
      (finite_range _) C.disjoint_snd (C.fst ∪ C.snd) ∘ₗ LinearMap.proj i

theorem closedPairing_apply (v : ∀ i : Fin 3, polarSections F.curve.node F.toFun (lineDegree i)
    (C.fst ∪ C.snd : Set F.curve.carrier)) (θ : F.centredForms V) : closedPairing C V v θ =
      ∑ i, ∑ x ∈ C.snd, residueAt (lineProduct F.toFun (v i).1 (θ.1 i).1) x := by
  simp only [closedPairing, LinearMap.sum_apply]
  rfl

/-- The pairing of sections without poles at the discs. -/
theorem closedPairing_of_mem_fst (hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ))
    {v : ∀ i : Fin 3, polarSections F.curve.node F.toFun (lineDegree i)
      (C.fst ∪ C.snd : Set F.curve.carrier)}
    (hv : ∀ i, (v i).1 ∈ polarSections F.curve.node F.toFun (lineDegree i) C.fst) :
    closedPairing C V v = nodePairing F V fun j i =>
      (v i.rev).1 false (F.curve.mark (j.castAdd n)) := by
  classical
  have hφ := F.mdifferentiable.continuous
  have hS : (discMarks F).Finite := finite_range _
  refine LinearMap.ext fun θ => ?_
  have h1 : ∀ i, ∑ x ∈ C.snd, residueAt (lineProduct F.toFun (v i).1 (θ.1 i).1) x =
      ∑ j : Fin h, (v i).1 false (F.curve.mark (j.castAdd n)) *
        markResidues _ _ _ _ (θ.1 i) ⟨_, mem_range_self j⟩ := fun i => by
    rw [← Finset.sum_subset (s₁ := Finset.univ.image fun j : Fin h => F.curve.mark (j.castAdd n))
      (Finset.image_subset_iff.2 fun j _ => C.mark_mem j) fun x hx hx' => ?_,
      Finset.sum_image fun j _ k _ h' => Fin.castAdd_injective h n (F.curve.injective_mark h')]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : frameAt F.toFun (F.curve.mark (j.castAdd n)) = false := by simp [frameAt, hF]
      have h3 := hasSimpleResidue_markResidues (θ.1 i) ⟨_, mem_range_self j⟩
      have h4 := ne_framePole_frameAt F.toFun (F.curve.mark (j.castAdd n))
      rw [h2] at h3 h4
      exact residueAt_markProduct hφ hS C.fst.finite_toSet (hv i) (θ.1 i).2
        (Finset.disjoint_right.1 C.disjoint (C.mark_mem j)) h4 h3
    · have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
      refine residue_eq_zero_of_analyticAt (analyticAt_markProduct hφ hS (hv i).2.1 (θ.1 i).2
        (e := chartMem x) (mem_chart_target ℂ x) ?_ ?_)
      · rw [hxx]
        rintro (h2 | ⟨j, rfl⟩)
        exacts [disjoint_left.1 C.disjoint_snd h2 hx,
          hx' (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
      · rw [hxx]
        filter_upwards [C.fst.finite_toSet.isClosed.isOpen_compl.mem_nhds
          fun h' => Finset.disjoint_left.1 C.disjoint h' hx] with y hy b hb
        exact (((hv i).1 b y).1 hb).2 hy
  rw [closedPairing_apply, nodePairing_apply, StableMap.discResidues_apply,
    Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => (Equiv.sum_comp Fin.revPerm _).symm.trans
    (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem closedPairing_of_mem_snd {v : ∀ i : Fin 3, polarSections F.curve.node F.toFun (lineDegree i)
      (C.fst ∪ C.snd : Set F.curve.carrier)}
    (hv : ∀ i, (v i).1 ∈ polarSections F.curve.node F.toFun (lineDegree i) C.snd) :
    closedPairing C V v = 0 :=
  LinearMap.ext fun θ => (closedPairing_apply C v θ).trans <| Finset.sum_eq_zero fun i _ =>
    sum_residueAt_markProduct F.mdifferentiable.continuous F.toFun_node F.curve.injective_branch
      C.disjoint_snd (range_subset_iff.2 C.mark_mem) (hv i) (θ.1 i).2

theorem closedPairing_toCentredForms (v : ∀ i : Fin 3, polarSections F.curve.node F.toFun
    (lineDegree i) (C.fst ∪ C.snd : Set F.curve.carrier))
    (θ : ∀ i, lineForms F.curve.node F.toFun (-lineDegree i)) :
    closedPairing C V v (F.toCentredForms V θ) = ∑ i, residuePairing F.curve.node F.toFun
      (lineDegree i) F.mdifferentiable.continuous C.disjoint_snd (C.fst ∪ C.snd) (v i) (θ i) :=
  (closedPairing_apply C v _).trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
    fun _ _ => residueAt_toMarkForms F.mdifferentiable.continuous F.toFun_node (finite_range _) _

variable (V) in
/-- The **pairing of the sections over the intersection with the differentials**: the sum of the
residues of the products, with a correction at the discs.  The map `β` gives the values at the
centre modulo `V` of the sections over the punctured disc. -/
def joinPairing (β : Fin h → puncturedSections →ₗ[ℝ] (Fin 3 → ℂ)) :
    OverlapSections C →ₗ[ℝ] Dual ℂ (F.centredForms V) :=
  (closedPairing C V).restrictScalars ℝ ∘ₗ LinearMap.fst ℝ _ _ -
    (nodePairing F V).restrictScalars ℝ ∘ₗ (LinearMap.pi fun j => β j ∘ₗ LinearMap.proj j) ∘ₗ
      LinearMap.snd ℝ _ _

theorem joinPairing_apply {β : Fin h → puncturedSections →ₗ[ℝ] (Fin 3 → ℂ)} (p : OverlapSections C)
    (θ : F.centredForms V) : joinPairing C V β p θ =
      ∑ i, ∑ x ∈ C.snd, residueAt (lineProduct F.toFun (p.1 i).1 (θ.1 i).1) x -
        ∑ j, F.discResidue j θ.1 ⬝ᵥ β j (p.2 j) :=
  congrArg₂ (· - ·) (closedPairing_apply C p.1 θ) (F.discResidues_apply θ.1 _)

/-- Tangent vectors at the discs that are orthogonal to the differentials are the values of a
section, up to vectors in `V`. -/
theorem exists_discValue_sub_mem
    (hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ)) {w : Fin h → Fin 3 → ℂ}
    (hw : nodePairing F V w = 0) : ∃ σ, ∀ j, w j - F.discValue j σ ∈ V := by
  have hq := Submodule.mkQ_surjective (Submodule.pi univ fun _ : Fin h => V)
  have hV := Submodule.ker_mkQ (Submodule.pi univ fun _ : Fin h => V)
  obtain ⟨σ, hσ⟩ := (LinearMap.exact_residueFunctional F.discResidues hq hV
    (range_discResidues fun j => hF j ▸ OnePoint.coe_ne_infty 0) _).1 ((LinearMap.ext fun θ =>
      LinearMap.residueFunctional_apply F.discResidues hq hV w θ).trans hw)
  exact ⟨σ, fun j => (Submodule.Quotient.eq _).1 hσ.symm j (mem_univ j)⟩

/-- Functionals that vanish on the regular differentials are given by tangent vectors at the
discs. -/
theorem exists_nodePairing_eq {φ : Dual ℂ (F.centredForms V)}
    (hφ : ∀ η, φ (F.toCentredForms V η) = 0) : ∃ w, nodePairing F V w = φ := by
  have hq := Submodule.mkQ_surjective (Submodule.pi univ fun _ : Fin h => V)
  have hV := Submodule.ker_mkQ (Submodule.pi univ fun _ : Fin h => V)
  obtain ⟨x, hx⟩ := (LinearMap.exact_residueFunctional_dualMap F.discResidues hq hV
    (i := F.toCentredForms V) (fun _ => StableMap.mem_range_toCentredForms) φ).1 (LinearMap.ext hφ)
  obtain ⟨w, rfl⟩ := hq x
  exact ⟨w, hx ▸ LinearMap.ext fun θ =>
    (LinearMap.residueFunctional_apply F.discResidues hq hV w θ).symm⟩

section Duality

variable {P Q : ℕ} {ε : ℝ} {μ : Fin h → ℕ} {β : Fin h → puncturedSections →ₗ[ℝ] (Fin 3 → ℂ)}

variable (P Q ε μ β) in
/-- The pairing with the differentials, and the classes on the discs. -/
def joinClass : OverlapSections C →ₗ[ℝ]
    Dual ℂ (F.centredForms (centreLine P Q)) × ∀ j, discH1 P Q ε (μ j) :=
  LinearMap.prod (joinPairing C (centreLine P Q) β)
    (LinearMap.snd ℝ _ _ ∘ₗ overlapClass C P Q ε μ)

variable (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)
  (hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ))
  (h1 : ∀ j, ∀ s : (interiorSections P Q (μ j)).toSubmodule,
    β j s - centreValue P Q (μ j) s ∈ centreLine P Q)
  (h2 : ∀ j, ∀ s ∈ (boundarySections P Q ε (μ j)).toSubmodule, β j s = 0)

include hF h1 h2 in
theorem sup_le_ker_joinClass : innerSections C ⊔ outerSections C P Q ε μ ≤
    LinearMap.ker (joinClass C P Q ε μ β) := by
  have h3 : ∀ p ∈ innerSections C ⊔ outerSections C P Q ε μ, (overlapClass C P Q ε μ p).2 = 0 :=
    fun p hp => congrArg Prod.snd (LinearMap.mem_ker.1 (sup_le_ker_overlapClass hp))
  refine sup_le (fun p hp => ?_) fun p hp => ?_
  · refine LinearMap.mem_ker.2 (Prod.ext ?_ (h3 p (Submodule.mem_sup_left hp)))
    refine sub_eq_zero.2 ((closedPairing_of_mem_fst C hF hp.1).trans
      (nodePairing_congr fun j => ?_))
    obtain ⟨G, hG, hs, hG0⟩ := hp.2 j
    have h4 := h1 j ⟨p.2 j, G, hG, hs⟩
    rw [centreValue_eq hG hs] at h4
    have h5 : (fun i => (p.1 (Fin.rev i)).1 false (F.curve.mark (j.castAdd n))) = G 0 :=
      funext fun i => (hG0 i.rev).trans (by rw [Fin.rev_rev])
    rw [h5, ← neg_sub]
    exact Submodule.neg_mem _ h4
  · refine LinearMap.mem_ker.2 (Prod.ext ?_ (h3 p (Submodule.mem_sup_right hp)))
    exact (congrArg₂ (· - ·) (closedPairing_of_mem_snd C hp.1) ((congrArg (nodePairing F _)
      (funext fun j => h2 j _ (hp.2 j))).trans (map_zero _))).trans (sub_zero _)

/-- The pairing with regular differentials. -/
theorem joinPairing_toCentredForms (p : OverlapSections C)
    (θ : ∀ i, lineForms F.curve.node F.toFun (-lineDegree i)) :
    joinPairing C V β p (F.toCentredForms V θ) = ∑ i, (overlapClass C P Q ε μ p).1 i (θ i) := by
  refine (congrArg₂ (· - ·) (closedPairing_toCentredForms C p.1 θ) ?_).trans (sub_zero _)
  exact LinearMap.congr_fun ((StableMap.mem_range_toCentredForms (V := V)).1 ⟨θ, rfl⟩) _

theorem joinClass_constantSection (h1 : ∀ j, ∀ s : (interiorSections P Q (μ j)).toSubmodule,
    β j s - centreValue P Q (μ j) s ∈ centreLine P Q) (w : Fin h → Fin 3 → ℂ) :
    joinClass C P Q ε μ β (0, fun j => constantSection (w j)) = (-nodePairing F _ w, 0) := by
  refine Prod.ext ?_ (funext fun j => (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_sup_left ⟨_, differentiableOn_const _, eqOn_constantSection _⟩))
  refine (congrArg₂ (· - ·) (map_zero (closedPairing C (centreLine P Q)))
    (nodePairing_congr fun j => ?_)).trans (zero_sub _)
  have h3 := h1 j ⟨constantSection (w j), fun _ => w j, differentiableOn_const _,
    eqOn_constantSection _⟩
  rwa [centreValue_eq (differentiableOn_const _) (eqOn_constantSection _)] at h3

include hP hQ hμ hF h1 h2 in
theorem ker_joinClass : LinearMap.ker (joinClass C P Q ε μ β) =
    innerSections C ⊔ outerSections C P Q ε μ := by
  classical
  refine le_antisymm (fun p hp => ?_) (sup_le_ker_joinClass C hF h1 h2)
  have h3 : overlapClass C P Q ε μ p = 0 := by
    have h4 : (overlapClass C P Q ε μ p).2 = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hp)
    refine Prod.ext (funext fun i => LinearMap.ext fun θ => ?_) h4
    have h5 := LinearMap.congr_fun (congrArg Prod.fst (LinearMap.mem_ker.1 hp))
      (F.toCentredForms _ (Pi.single i θ))
    refine Eq.trans ?_ ((joinPairing_toCentredForms (P := P) (Q := Q) (ε := ε) (μ := μ) C p
      (Pi.single i θ)).symm.trans h5)
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero])
      fun h' => (h' (Finset.mem_univ _)).elim, Pi.single_eq_same]
  obtain ⟨w, hw⟩ := (exact_nodeObstruction C P Q ε μ (Submodule.Quotient.mk p)).1 h3
  have h4 : joinClass C P Q ε μ β (0, fun j => constantSection (w j)) = 0 := by
    have h5 := sup_le_ker_joinClass C hF h1 h2 ((Submodule.Quotient.eq _).1 hw)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h5
    exact h5.trans hp
  rw [joinClass_constantSection C h1] at h4
  obtain ⟨σ, hσ⟩ := exists_discValue_sub_mem hF (neg_eq_zero.1 (congrArg Prod.fst h4))
  choose s hs using fun j => exists_deformationCentre_eq hP hQ (hμ j) ε (neg_mem (hσ j))
  refine (Submodule.Quotient.mk_eq_zero _).1 (hw.symm.trans
    ((exact_nodeDifference C P Q ε μ w).2 ⟨(σ, s), funext₂ fun j i => ?_⟩))
  refine (congrArg (_ - ·) (congrFun (hs j) i)).trans ?_
  rw [neg_sub]
  exact sub_sub_cancel _ _

include h1 in
theorem joinClass_surjective : Surjective (joinClass C P Q ε μ β) := fun y => by
  classical
  obtain ⟨p, hp⟩ := overlapClass_surjective (C := C) (P := P) (Q := Q) (ε := ε) (μ := μ)
    (fun i => y.1 ∘ₗ F.toCentredForms _ ∘ₗ LinearMap.single ℂ
      (fun i => lineForms F.curve.node F.toFun (-lineDegree i)) i, y.2)
  obtain ⟨w, hw⟩ := exists_nodePairing_eq (V := centreLine P Q)
    (φ := y.1 - joinPairing C (centreLine P Q) β p) fun η => by
      refine sub_eq_zero.2 (Eq.trans ?_ (joinPairing_toCentredForms (P := P) (Q := Q) (ε := ε)
        (μ := μ) C p η).symm)
      rw [hp]
      nth_rw 1 [← Finset.univ_sum_single η]
      rw [map_sum, map_sum]
      rfl
  have h3 : (overlapClass C P Q ε μ p).2 = y.2 := congrArg Prod.snd hp
  refine ⟨p - (0, fun j => constantSection (w j)), ?_⟩
  rw [map_sub, joinClass_constantSection C h1, hw, neg_sub]
  exact Prod.ext (sub_sub_cancel _ _) ((sub_zero _).trans h3)

/-- **Serre duality for a map with discs**: its obstructions are the functions on the differentials
with values in `f^*T^*X` that may have simple poles at the discs, with residues that vanish on the
values of the deformations of the discs, and the obstructions of the discs. -/
def joinDuality : JoinObstructions C P Q ε μ ≃ₗ[ℝ]
    Dual ℂ (F.centredForms (centreLine P Q)) × ∀ j, discH1 P Q ε (μ j) :=
  (Submodule.quotEquivOfEq _ _ (ker_joinClass C hP hQ hμ hF h1 h2).symm).trans
    ((joinClass C P Q ε μ β).quotKerEquivOfSurjective (joinClass_surjective C h1))

theorem joinDuality_mk (p : OverlapSections C) :
    joinDuality C hP hQ hμ hF h1 h2 (Submodule.Quotient.mk p) =
      (joinPairing C (centreLine P Q) β p, fun j => Submodule.Quotient.mk (p.2 j)) :=
  rfl

end Duality

end GromovWitten.FixedMaps
