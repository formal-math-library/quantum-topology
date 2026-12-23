/-
Continuous maps between complete hyperbolic manifolds and the homomorphisms of their groups.
-/
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.Hyperbolic.CurveLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.LiftHolonomy

/-!
# The homomorphism of a map between hyperbolic manifolds

A continuous map between spaces with complete hyperbolic structures lifts to hyperbolic space, and
the lift is equivariant for a homomorphism of the groups.  On the elements that are represented by
closed curves the homomorphism is read off the images of the curves.

## Main results

* `FurtherProofs.HaydenSundberg.exists_lift_hom`: the lift and its homomorphism.
* `FurtherProofs.HaydenSundberg.surjective_of_lift`: a map that is surjective on fundamental
  groups has a surjective homomorphism.
* `FurtherProofs.HaydenSundberg.represents_comp`: the image of a curve represents the image of
  what the curve represents.
* `FurtherProofs.HaydenSundberg.eq_one_of_represents`: a null-homotopic curve represents only the
  identity.
-/

noncomputable section

open Hyperbolic Function
open VolumeConjecture.Expansion (eq_one_of_lift_of_nullhomotopic exists_monoidHom_of_lift)

namespace FurtherProofs.HaydenSundberg

variable {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
  {S : CompleteStructure X} {S' : CompleteStructure Y}

/-- Two maps to hyperbolic space with the same projection differ by an element of the group. -/
theorem exists_mem_eq_of_proj_eq (S : CompleteStructure X) (A B : C(UpperHalfSpace, UpperHalfSpace))
    (h : ∀ z, S.proj (A z) = S.proj (B z)) : ∃ g ∈ S.Γ, ∀ z, A z = g (B z) := by
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨g, hg, hgo⟩ := S.proj_eq_iff_exists_mem.1 (h o).symm
  refine ⟨g, hg, congrFun (S.proj_isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq A.continuous
    (g.continuous.comp B.continuous) (funext fun z => ?_) o hgo.symm)⟩
  exact (h z).trans (S.proj_apply_of_mem hg _).symm

/-- **The homomorphism of a map.**  A continuous map between spaces with complete hyperbolic
structures has a lift to hyperbolic space, which is equivariant for a homomorphism of the groups. -/
theorem exists_lift_hom (S : CompleteStructure X) (S' : CompleteStructure Y) (f : C(X, Y)) :
    ∃ (F : C(UpperHalfSpace, UpperHalfSpace)) (π : S.Γ →* S'.Γ),
      (∀ z, S'.proj (F z) = f (S.proj z)) ∧ ∀ g z, F (g.1 z) = (π g).1 (F z) := by
  obtain ⟨w, hw⟩ := S'.proj_surj (f (S.proj (UpperHalfSpace.mk 0 1 one_pos)))
  obtain ⟨F, -, hF⟩ := VolumeConjecture.Expansion.exists_lift f hw
  obtain ⟨π, hπ⟩ := exists_monoidHom_of_lift F.continuous hF
  exact ⟨F, π, hF, hπ⟩

variable {f : C(X, Y)} {F : C(UpperHalfSpace, UpperHalfSpace)} {π : S.Γ →* S'.Γ}

/-- The homomorphism of a map is onto if the map is surjective on fundamental groups. -/
theorem surjective_of_lift (hF : ∀ z, S'.proj (F z) = f (S.proj z))
    (hπ : ∀ g z, F (g.1 z) = (π g).1 (F z)) {x : X}
    (hf : Surjective (FundamentalGroup.map f x)) : Surjective π := by
  refine VolumeConjecture.Expansion.surjective_of_lift F.continuous hF hπ (x₀ := x) fun b => ?_
  obtain ⟨g, hg⟩ := hf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b))
  induction g using Quotient.inductionOn with
  | _ a => exact ⟨a, Quotient.exact hg⟩

/-- A curve that represents an element of the group is continuous. -/
theorem continuous_of_represents {ι : X → M} {c : Circle → M} {γ : S.Γ}
    (h : S.Represents ι c γ) : Continuous c := by
  obtain ⟨-, H, -, hH, -⟩ := h
  exact (H.continuous.comp (Continuous.prodMk_left 0)).congr hH

/-- The image of a curve represents the image of what the curve represents. -/
theorem represents_comp (hF : ∀ z, S'.proj (F z) = f (S.proj z))
    (hπ : ∀ g z, F (g.1 z) = (π g).1 (F z)) {ι : X → M} (e : C(M, Y)) (he : ∀ x, e (ι x) = f x)
    {c : Circle → M} {γ : S.Γ} (h : S.Represents ι c γ) :
    S'.Represents id (fun u => e (c u)) (π γ) := by
  obtain ⟨a, H, ha, h0, h1⟩ := h
  refine ⟨F.comp a, e.comp H, ?_, fun u => congrArg e (h0 u), fun t => ?_⟩
  · exact (congrArg F ha).trans (hπ γ _)
  · exact (congrArg e (h1 t)).trans ((he _).trans (hF _).symm)

/-- **Null-homotopic curves** represent only the identity. -/
theorem eq_one_of_represents {c : Circle → X} {γ : S.Γ} (h : S.Represents id c γ)
    (hc : (⟨c, continuous_of_represents h⟩ : C(Circle, X)).Nullhomotopic) : γ = 1 := by
  obtain ⟨a, H, ha, h0, h1⟩ := h
  -- the closed curve at the other end of the homotopy
  let ℓ : C(Circle, X) := H.comp ⟨fun u => (u, 1), by fun_prop⟩
  have hℓ : ℓ.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hc
    refine ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
    refine ContinuousMap.Homotopic.symm ⟨⟨H.comp ⟨Prod.swap, continuous_swap⟩, h0, fun u => rfl⟩⟩
  let p : Path (1 : Circle) 1 :=
    { toFun := fun t => Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hp : (p.map ℓ.continuous).Homotopic (Path.refl _) := Quotient.exact
    (FundamentalGroup.map_eq_one_of_nullhomotopic ℓ hℓ 1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
  have hs : ℓ 1 = S.proj (a 0) := (congrArg ℓ p.source.symm).trans (h1 0)
  obtain ⟨G⟩ := hp
  exact eq_one_of_lift_of_nullhomotopic (f := .id X) (D := id) (ρ := .id _) continuous_id
    (fun _ => rfl) (fun _ _ => rfl) (P := ⟨a, rfl, ha⟩)
    (b := (p.map ℓ.continuous).cast hs.symm hs.symm) h1
    ⟨ContinuousMap.HomotopyRel.cast G rfl (ContinuousMap.ext fun _ => hs)⟩

end FurtherProofs.HaydenSundberg

end
