/-
Serre duality for the cohomology group of a curve with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredObstructions
import Canon.Lemmas.GromovWitten.FixedMaps.CoverMaps
import Canon.Lemmas.GromovWitten.FixedMaps.JoinDuality

/-!
# Serre duality without a choice of a cover

The duality of the obstructions of a map with discs does not depend on the cover that computes them.
So it is a duality of the cohomology group `H¹(Σ)`.  Isomorphisms of the closed parts respect it.

## Main definition

* `GromovWitten.FixedMaps.joinClasses.duality`

## Main results

* `GromovWitten.FixedMaps.joinDuality_restrict`
* `GromovWitten.FixedMaps.joinClasses.duality_pullClasses`
-/

open Function Matrix Module
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli TopologicalRecursion
open scoped OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {g h n d : ℕ} {F : StableMap g (h + n) d} {C C' : NodeCover F} {P Q : ℕ} {ε : ℝ}
  {μ : Fin h → ℕ} {β : Fin h → puncturedSections →ₗ[ℝ] (Fin 3 → ℂ)}

theorem joinPairing_restrictOverlap (hC : C ≤ C') (V : Submodule ℂ (Fin 3 → ℂ))
    (p : OverlapSections C) :
    joinPairing C' V β (restrictOverlap hC p) = joinPairing C V β p := by
  refine LinearMap.ext fun θ => ?_
  rw [joinPairing_apply, joinPairing_apply]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
  exact sum_residueAt_finer hC (Set.range_subset_iff.2 C.mark_mem) (p.1 i).2 (θ.1 i).2

variable (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)
  (hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ))
  (h1 : ∀ j, ∀ s : (interiorSections P Q (μ j)).toSubmodule,
    β j s - centreValue P Q (μ j) s ∈ centreLine P Q)
  (h2 : ∀ j, ∀ s ∈ (boundarySections P Q ε (μ j)).toSubmodule, β j s = 0)

/-- **The duality does not depend on the cover.** -/
theorem joinDuality_restrict (hC : C ≤ C') (x : JoinObstructions C P Q ε μ) :
    joinDuality C' hP hQ hμ hF h1 h2 (JoinObstructions.restrict P Q ε μ hC x) =
      joinDuality C hP hQ hμ hF h1 h2 x := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact Prod.ext (joinPairing_restrictOverlap hC _ p) rfl

/-- **Serre duality for the cohomology group `H¹(Σ)`** of a curve with discs. -/
def joinClasses.duality : joinClasses F P Q ε μ ≃ₗ[ℝ]
    Dual ℂ (F.centredForms (centreLine P Q)) × ∀ j, discH1 P Q ε (μ j) :=
  LinearEquiv.symm <| .ofBijective
    ((LinearMap.pi fun C => (joinDuality C hP hQ hμ hF h1 h2).symm.toLinearMap).codRestrict
      (joinClasses F P Q ε μ) fun y _ _ hC => (LinearEquiv.eq_symm_apply _).2
        ((joinDuality_restrict hP hQ hμ hF h1 h2 hC _).trans (LinearEquiv.apply_symm_apply _ y)))
    ⟨fun _ _ h => (joinDuality (Classical.arbitrary (NodeCover F)) hP hQ hμ hF h1 h2).symm.injective
      (congrFun (congrArg Subtype.val h) _), fun _ =>
        ⟨_, joinClasses.ext (Classical.arbitrary (NodeCover F))
          ((joinDuality _ hP hQ hμ hF h1 h2).symm_apply_apply _)⟩⟩

/-- Every cover computes the duality. -/
theorem joinClasses.duality_eq (C : NodeCover F) (x : joinClasses F P Q ε μ) :
    joinClasses.duality hP hQ hμ hF h1 h2 x = joinDuality C hP hQ hμ hF h1 h2 (x.1 C) := by
  obtain ⟨y, rfl⟩ := (joinClasses.duality hP hQ hμ hF h1 h2).symm.surjective x
  exact (LinearEquiv.apply_symm_apply _ y).trans (LinearEquiv.apply_symm_apply _ y).symm

/-! ### Isomorphisms of the closed parts -/

variable {a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

theorem joinPairing_pullOverlap {A A' : AssembledMap Γ m} (I : A.Iso A') (C : NodeCover A'.map)
    {V : Submodule ℂ (Fin 3 → ℂ)} (p : OverlapSections (I.symm.isIso.mapCover C))
    {θ : A'.map.centredForms V} {θ' : A.map.centredForms V} (hθ : θ'.1 = I.pullDiscForms θ) :
    joinPairing C V β (I.symm.isIso.pullOverlap C p) θ = joinPairing _ V β p θ' := by
  rw [joinPairing_apply, joinPairing_apply, hθ]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => Eq.symm ((Finset.sum_map _ _ _).trans
    (Finset.sum_congr rfl fun y hy => ?_))) (Finset.sum_congr rfl fun j _ =>
      congrArg (· ⬝ᵥ _) (I.discResidue_pullDiscForms j θ.1).symm)
  have h3 := I.isIso.residueAt_pull (Set.finite_range _)
    ((I.symm.isIso.pullOverlap C p).1 i).2 (θ.1 i).2 (x := I.domain.toEquiv.symm y)
    fun hy' => Set.disjoint_right.1 C.disjoint_snd hy (I.symm.isIso.mem_branches_iff.1 hy')
  rw [I.domain.toEquiv.apply_symm_apply] at h3
  exact (congrArg (fun v => residueAt (lineProduct A.map.toFun v _) _) (funext₂ fun b x =>
    congrArg ((p.1 i).1 b) (I.domain.toEquiv.symm_apply_apply x).symm)).trans h3

theorem joinDuality_pullObstructions {A A' : AssembledMap Γ m} (I : A.Iso A')
    (C : NodeCover A'.map) {t : ℂ} {α : Fin 3 → ℂ}
    (hV : ∀ v ∈ centreLine P Q, (fun i => α i.rev * v i) ∈ centreLine P Q) (hF hF')
    (x : JoinObstructions (I.symm.isIso.mapCover C) P Q ε μ) :
    joinDuality C hP hQ hμ hF h1 h2 (I.symm.isIso.pullObstructions P Q ε μ C x) =
      Prod.map ((NaturalRepresentation.centredObstructions Γ m t α _ hV).map I) id
        (joinDuality _ hP hQ hμ hF' h1 h2 x) := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact Prod.ext (LinearMap.ext fun θ => joinPairing_pullOverlap I C p rfl) rfl

/-- **Serre duality respects isomorphisms.** -/
theorem joinClasses.duality_pullClasses {A A' : AssembledMap Γ m} (I : A.Iso A') {t : ℂ}
    {α : Fin 3 → ℂ} (hV : ∀ v ∈ centreLine P Q, (fun i => α i.rev * v i) ∈ centreLine P Q) (hF hF')
    (x : joinClasses A.map P Q ε μ) :
    joinClasses.duality (F := A'.map) hP hQ hμ hF h1 h2 (I.symm.isIso.pullClasses P Q ε μ x) =
      Prod.map ((NaturalRepresentation.centredObstructions Γ m t α _ hV).map I) id
        (joinClasses.duality (F := A.map) hP hQ hμ hF' h1 h2 x) :=
  have C := Classical.arbitrary (NodeCover A'.map)
  (joinClasses.duality_eq hP hQ hμ hF h1 h2 C _).trans
    ((joinDuality_pullObstructions hP hQ hμ h1 h2 I C hV hF hF' _).trans
      (congrArg _ (joinClasses.duality_eq hP hQ hμ hF' h1 h2 _ x).symm))

end GromovWitten.FixedMaps
