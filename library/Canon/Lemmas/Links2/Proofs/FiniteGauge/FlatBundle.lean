/-
The principal bundle of a homomorphism from the fundamental group: the version of the proofs and the
official one.
-/
import Canon.Lemmas.FiniteGauge.Sections
import Canon.Lemmas.Links2.Proofs.FiniteGauge.Holonomy
import Canon.Other.Proofs.Lemmas.FiniteGauge.Construction
import Canon.Published2.FiniteGauge.FlatBundle

/-!
# The flat bundle of a homomorphism

In the proofs the principal bundle of a homomorphism `β` from the fundamental group of a space to a
discrete group is glued from trivial bundles over simply connected open sets.  Officially the flat
bundle of a homomorphism is a quotient of the product of the universal cover with the group.  The
first is the second for the inverse of `β`: the holonomy of the official bundle at its base point is
the inverse of the given homomorphism.

## Main definitions

* `Published2.Links.FiniteGauge.inverseHom`: the inverse of a homomorphism, for the official product
  of loops.
* `Published2.Links.FiniteGauge.pt`: the points of the official flat bundle.

## Main results

* `Published2.Links.FiniteGauge.holonomy_base`: the holonomy of the official flat bundle.
* `Published2.Links.FiniteGauge.exists_hom_monodromyBundle`: the bundles agree.
* `Published2.Links.FiniteGauge.exists_homeomorph_monodromyCore`: the fibre bundle which is glued
  in the proofs is the total space of the official bundle.
-/

universe u v

open CategoryTheory MulOpposite
open Canon.FiniteGauge (GoodNhds mkPoint monodromyBundle monodromyCore)
open Published2.FiniteGauge (flatBundle)

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

variable {X : Type v} [TopologicalSpace X]

/-- A space in which every point has a simply connected open neighbourhood is semilocally simply
connected. -/
theorem semilocallySimplyConnectedSpace (c : GoodNhds X) : SemilocallySimplyConnectedSpace X :=
  SemilocallySimplyConnected.semilocallySimplyConnectedSpace fun x =>
    ⟨c.nhd x, (c.isOpen_nhd x).mem_nhds (c.mem_nhd x), fun _ _ _ _ h h' =>
      Path.Homotopic.Quotient.eq.1 (Canon.PathClass.eq_of_range_subset
        (c.isSimplyConnected_nhd x) (Set.range_subset_iff.2 h) (Set.range_subset_iff.2 h'))⟩

variable {G : Type u} [Group G] {x : X}

/-- The inverse `γ ↦ (β γ)⁻¹` of a homomorphism `β` from the fundamental group.  It is a
homomorphism for the official product of loops, which runs through the first factor first. -/
noncomputable def inverseHom (β : FundamentalGroup X x →* G) : FundamentalGroup.Concat X x →* G :=
  β.comp (MulEquiv.inv' (FundamentalGroup X x)).symm.toMonoidHom

/-- The value of the inverse of a homomorphism at a loop. -/
theorem inverseHom_op (β : FundamentalGroup X x →* G) (γ : FundamentalGroup X x) :
    inverseHom β (op γ) = (β γ)⁻¹ :=
  map_inv β γ

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-! ### Parallel transport in the official bundle -/

section Official

variable [SemilocallySimplyConnectedSpace X] (ρ : FundamentalGroup.Concat X x →* G)

/-- The point `[z, h]` of the official flat bundle that a class `z` of paths from the base point and
an element `h` of the group give. -/
def pt (z : UniversalCover X x) (h : G) : (flatBundle ρ).TotalSpace :=
  Quot.mk _ (z, h)

/-- A path `γ` carries the point `[z, h]` to the point `[z γ, h]`. -/
theorem monodromy_pt {y z : X} (p : Path.Homotopic.Quotient x y) (γ : Path.Homotopic.Quotient y z)
    (h : G) :
    ((flatBundle ρ).isQuotientCoveringMap.isCoveringMap.monodromy γ ⟨pt ρ ⟨y, p⟩ h, rfl⟩ :
      (flatBundle ρ).TotalSpace) = pt ρ ⟨z, p.trans γ⟩ h := by
  let _ : MulAction (FundamentalGroup.Concat X x) G := MulAction.compHom G ρ
  exact ActionCover.monodromy_proj
    SemilocallySimplyConnectedSpace.semilocallySimplyConnected p γ h

/-- The point `[x, 1]` over the base point `x`, with the constant path. -/
def base : (flatBundle ρ).proj ⁻¹' {x} :=
  ⟨pt ρ (UniversalCover.basepoint x) 1, rfl⟩

/-- The holonomy of the official flat bundle at the point `[x, 1]` is the inverse of `ρ`. -/
theorem holonomy_base (γ : FundamentalGroup X x) :
    (flatBundle ρ).holonomy (base ρ) γ = (ρ (op γ))⁻¹ := by
  have h1 := (flatBundle ρ).op_holonomy_smul (base ρ) γ
  have h2 : ((flatBundle ρ).isQuotientCoveringMap.isCoveringMap.monodromy γ (base ρ) :
      (flatBundle ρ).TotalSpace) = op (ρ (op γ))⁻¹ • (base ρ : (flatBundle ρ).TotalSpace) := by
    refine (monodromy_pt ρ (Path.Homotopic.Quotient.refl x) γ 1).trans ?_
    let _ : MulAction (FundamentalGroup.Concat X x) G := MulAction.compHom G ρ
    refine ((ActionCover.mk_eq_mk_iff _ _).2 ⟨op γ, Prod.ext ?_ ?_⟩).symm
    · change (⟨x, (Path.Homotopic.Quotient.refl x).trans γ⟩ : UniversalCover X x) =
        ⟨x, (FundamentalGroup.toPath γ).trans (Path.Homotopic.Quotient.refl x)⟩
      rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
    · change (1 : G) = ρ (op γ) * (1 * (ρ (op γ))⁻¹)
      group
  have := (flatBundle ρ).isQuotientCoveringMap.isCancelSMul
  exact op_injective (IsCancelSMul.right_cancel _ _ _ (h1.trans h2))

end Official

/-! ### The bundle of the proofs -/

variable [TopologicalSpace G] [DiscreteTopology G] (c : GoodNhds X) (β : FundamentalGroup X x →* G)

/-- The point over the base point at which the bundle of `β` in the proofs has monodromy `β`. -/
noncomputable def monodromyBase : (monodromyBundle c β).proj ⁻¹' {x} :=
  ⟨mkPoint c β x (β (.mk (PathConnectedSpace.somePath x x)))⁻¹, rfl⟩

/-- The monodromy of the bundle of `β` at this point is `β`. -/
theorem monodromyHom_monodromyBase :
    (monodromyBundle c β).monodromyHom (monodromyBase c β) = β := by
  refine MonoidHom.ext fun γ => ?_
  rw [Canon.FiniteGauge.PrincipalBundle.monodromyHom_eq_iff]
  refine Subtype.ext ((Canon.FiniteGauge.transport_monodromyBundle c β γ _).trans
    (congrArg (mkPoint c β x) ?_))
  rw [Canon.FiniteGauge.pathElement_loop]
  exact mul_inv_cancel_right _ _

/-- The transport of this point along the chosen path to `y` has the coordinate `1`. -/
theorem transport_monodromyBase (y : X) :
    ((monodromyBundle c β).transport (.mk (PathConnectedSpace.somePath x y))
      (monodromyBase c β)).1 = mkPoint c β y 1 := by
  refine (Canon.FiniteGauge.transport_monodromyBundle c β _ _).trans
    (congrArg (mkPoint c β y) (mul_inv_eq_one.2 (congrArg β ?_)))
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

variable [SemilocallySimplyConnectedSpace X]

/-- **The bundles agree**: the bundle of a homomorphism `β` in the proofs is isomorphic to the
official flat bundle of the inverse of `β`.  The isomorphism sends the point over `y` with the
coordinate `v` to the class of the pair of the chosen path from the base point to `y` and of `v`. -/
theorem exists_hom_monodromyBundle :
    ∃ f : principalBundle (monodromyBundle c β) ⟶ flatBundle (inverseHom β),
      ∀ y v, f.toFun (mkPoint c β y v) =
        pt (inverseHom β) ⟨y, .mk (PathConnectedSpace.somePath x y)⟩ v := by
  obtain ⟨f, hf⟩ := (PrincipalBundleB.exists_hom_apply_eq_smul_iff
    (principalBundle (monodromyBundle c β)) (flatBundle (inverseHom β)) (monodromyBase c β)
    (base (inverseHom β)) 1).2 fun γ => by
      rw [holonomy_base, inverseHom_op, inv_inv, one_mul, inv_one, mul_one,
        holonomy_principalBundle, monodromyHom_monodromyBase]
  rw [op_one, one_smul] at hf
  have hb : (⟨f.toFun (monodromyBase c β).1, (f.proj_toFun _).trans (monodromyBase c β).2⟩ :
      (flatBundle (inverseHom β)).proj ⁻¹' {x}) = base (inverseHom β) := Subtype.ext hf
  have h1 : ∀ y, f.toFun (mkPoint c β y 1) =
      pt (inverseHom β) ⟨y, .mk (PathConnectedSpace.somePath x y)⟩ 1 := fun y => by
    rw [← transport_monodromyBase]
    refine (IsCoveringMap.map_monodromy
      (principalBundle (monodromyBundle c β)).isQuotientCoveringMap.isCoveringMap
      (flatBundle (inverseHom β)).isQuotientCoveringMap.isCoveringMap
      f.continuous_toFun f.proj_toFun (.mk (PathConnectedSpace.somePath x y))
      (monodromyBase c β)).trans ?_
    refine (congrArg (fun e => (((flatBundle
      (inverseHom β)).isQuotientCoveringMap.isCoveringMap.monodromy _ e :) :
        (flatBundle (inverseHom β)).TotalSpace)) hb).trans ?_
    refine (monodromy_pt (inverseHom β) (Path.Homotopic.Quotient.refl x) _ 1).trans ?_
    rw [Path.Homotopic.Quotient.refl_trans]
  refine ⟨f, fun y v => ?_⟩
  have h2 : f.toFun (mkPoint c β y (1 * v)) =
      pt (inverseHom β) ⟨y, .mk (PathConnectedSpace.somePath x y)⟩ (1 * v) :=
    (f.map_smul' (op v) (mkPoint c β y 1)).trans (congrArg (op v • ·) (h1 y))
  rwa [one_mul] at h2

/-- **The total spaces agree**: the total space of the fibre bundle which is glued in the proofs
from the transports of `β` is homeomorphic over the base to the total space of the official flat
bundle of the inverse of `β`. -/
theorem exists_homeomorph_monodromyCore :
    ∃ h : (monodromyCore c β).TotalSpace ≃ₜ (flatBundle (inverseHom β)).TotalSpace,
      (∀ p, (flatBundle (inverseHom β)).proj (h p) = p.proj) ∧
        ∀ y v, h (mkPoint c β y v) =
          pt (inverseHom β) ⟨y, .mk (PathConnectedSpace.somePath x y)⟩ v := by
  obtain ⟨f, hf⟩ := exists_hom_monodromyBundle c β
  let φ : (monodromyBundle c β).Iso (principalBundle.symm (flatBundle (inverseHom β))) :=
    isoEquivHom.symm f
  exact ⟨φ.toHomeomorph, f.proj_toFun, hf⟩

end Published2.Links.FiniteGauge
