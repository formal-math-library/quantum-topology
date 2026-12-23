/-
Renumberings of the points over which stable maps to the sphere are read.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Renumbering
import Canon.Lemmas.GromovWitten.VirtualClass.Hausdorff
import Canon.Lemmas.GromovWitten.VirtualClass.Obstruction
import Canon.Lemmas.GromovWitten.VirtualClass.PoleLimit

/-!
# Renumberings of the marked fibres

The domain of a stable map of degree `d` to the sphere is marked by the fibres over three points.
The permutations of the marked points within the fibres form a finite group.  It acts on the bundle
of the linear forms on the differentials with simple poles at the points over the first of the three
points.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.renumberings`: the group, which acts on the total space of
  `GromovWitten.FixedMaps.StableMap.fibreBundle`.

## Main results

* `GromovWitten.FixedMaps.StableMap.smul_mk_eq_mk_iff`
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

variable {g n : ℕ} {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}

/-- The differentials with poles at marked points are the same after a renumbering of these. -/
def relabelForms (hσ : σ.symm '' (S : Set (Fin n)) = S) (C : StableNodalCurve g n) :
    poleForms C.node (C.mark '' S) ≃ₗ[ℂ]
      poleForms (relabelMarks σ C).node ((relabelMarks σ C).mark '' S) :=
  .ofEq _ _ (by rw [image_comp, hσ])

theorem coe_relabelForms (hσ : σ.symm '' (S : Set (Fin n)) = S) {C : StableNodalCurve g n}
    (θ : poleForms C.node (C.mark '' S)) :
    (relabelForms hσ C θ : atlas ℂ C.carrier → ℂ → ℂ) = θ :=
  rfl

/-- Converging differentials converge after a renumbering. -/
theorem tendsToVector_relabelForms_iff {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h)
    (hσ : σ.symm '' (S : Set (Fin n)) = S) {θ : ∀ k, poleForms (D k).node ((D k).mark '' S)}
    {θ₀ : poleForms C.node (C.mark '' S)} :
    (poleBundle g S).TendsToVector (C := relabelMarks σ C) (D := fun k => relabelMarks σ (D k)) h
      (fun k => relabelForms hσ (D k) (θ k)) (relabelForms hσ C θ₀) ↔
        (poleBundle g S).TendsToVector h θ θ₀ := by
  have H' : IsNearLimit (relabelMarks σ C) (fun k => relabelMarks σ (D k)) h := H.relabelMarks
  have h1 {B : Set C.carrier} := Iff.of_eq (congrArg₂ (TendsToForm atTop h B)
    (funext fun k => coe_relabelForms hσ (θ k)) (coe_relabelForms hσ θ₀))
  exact ⟨fun hθ => tendsToVector_of_tendsToForm H (finite_range _)
      (h1.1 (tendsToForm_of_tendsToVector (C := relabelMarks σ C)
        (D := fun k => relabelMarks σ (D k)) H' hθ)),
    fun hθ => tendsToVector_of_tendsToForm (C := relabelMarks σ C)
      (D := fun k => relabelMarks σ (D k)) H' (finite_range _)
        (h1.2 (tendsToForm_of_tendsToVector H hθ))⟩

/-- Isomorphisms carry the differentials over in the same way after a renumbering. -/
theorem poleMap_relabelForms {C D : StableNodalCurve g n} {e : Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) (hσ : σ.symm '' (S : Set (Fin n)) = S)
    (θ : poleForms C.node (C.mark '' S)) :
    poleMap (C := relabelMarks σ C) (D := relabelMarks σ D) S e he.relabelMarks
      (relabelForms hσ C θ) = relabelForms hσ D (poleMap S e he θ) :=
  Subtype.ext ((congrArg (pullForm e.toEquiv.symm) (coe_relabelForms hσ θ)).trans
    (coe_relabelForms hσ (poleMap S e he θ)).symm)

/-- The bundle of the differentials with poles at marked points does not change when these are
renumbered. -/
def poleRenumbering (hσ : σ.symm '' (S : Set (Fin n)) = S) : (poleBundle g S).Renumbering σ where
  equiv := relabelForms hσ
  map_equiv _ he := poleMap_relabelForms he hσ
  tendsToVector_iff H _ _ := tendsToVector_relabelForms_iff H hσ

end GromovWitten.FixedMaps

namespace GromovWitten.FixedMaps.StableMap

variable {ι : Type} [Finite ι] {g n d : ℕ}

variable (n d) in
/-- The group of the permutations of the marked points that **renumber the three fibres**. -/
def renumberings : Subgroup (Equiv.Perm (Fin (n + 3 * d))) where
  carrier := {σ | RenumbersFibres σ}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' {σ τ} hσ hτ := ⟨fun i => (congrArg σ (hτ.1 i)).trans (hσ.1 i), fun i => by
    refine Eq.trans ?_ (hσ.2 i)
    refine (range_comp σ fun j => τ (Fin.natAdd n (finProdFinEquiv (i, j)))).trans ?_
    rw [hτ.2, ← range_comp]
    rfl⟩
  inv_mem' {σ} hσ := ⟨fun i => σ.symm_apply_eq.2 (hσ.1 i).symm, fun i => by
    refine σ.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine Eq.trans ?_ (hσ.2 i).symm
    exact congrArg range (funext fun j => σ.apply_symm_apply _)⟩

variable (σ : renumberings n d)

/-- The marked points over `q 0` are permuted. -/
theorem symm_image_zeroMarks :
    σ.1.symm '' (zeroMarks n d : Set (Fin (n + 3 * d))) = zeroMarks n d := by
  rw [coe_zeroMarks, ← range_comp]
  exact σ⁻¹.2.2 0

variable (ι g) in
/-- The renumberings act on the bundle over the stable curves marked by fibres. -/
def fibreRenumbering : (fibreBundle ι g n d).Renumbering σ.1 :=
  .pi fun _ => (poleRenumbering (symm_image_zeroMarks σ)).dual

/-- The group of renumberings acts on the total space. -/
instance : SMul (renumberings n d) (fibreBundle ι g n d).Total :=
  ⟨fun σ => (fibreRenumbering ι g σ).total⟩

@[simp]
theorem proj_renumbering_smul (x : (fibreBundle ι g n d).Total) :
    (σ • x).proj = relabelMap g σ.1 x.proj :=
  (fibreRenumbering ι g σ).proj_total x

/-- Linear forms on the differentials of two curves have the same class, up to a renumbering,
exactly when an isomorphism of the curves carries them to each other. -/
theorem smul_mk_eq_mk_iff {C D : StableNodalCurve g (n + 3 * d)}
    {μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))}
    {ν : ι → Module.Dual ℂ (poleForms D.node (D.mark '' zeroMarks n d))} :
    σ • (.mk (V := fibreBundle ι g n d) μ : (fibreBundle ι g n d).Total) =
      .mk (V := fibreBundle ι g n d) ν ↔ ∃ ε : Biholomorph C.carrier D.carrier,
        IsNodalIso (relabelMarks σ.1 C) D ε ∧ ∀ i (θ : poleForms C.node (C.mark '' zeroMarks n d))
          (η : poleForms D.node (D.mark '' zeroMarks n d)),
          (θ : atlas ℂ C.carrier → ℂ → ℂ) = pullForm ε.toEquiv η → μ i θ = ν i η := by
  refine CurveBundle.Total.mk_eq_mk_iff.trans (exists_congr fun ε => ?_)
  have h1 (hε : IsNodalIso (relabelMarks σ.1 C) D ε)
      (η : poleForms D.node (D.mark '' zeroMarks n d)) :
      ((relabelForms (symm_image_zeroMarks σ) C).symm ((poleMap (C := relabelMarks σ.1 C)
        (zeroMarks n d) ε hε).symm η) : atlas ℂ C.carrier → ℂ → ℂ) = pullForm ε.toEquiv η := rfl
  refine ⟨fun ⟨hε, h⟩ => ⟨hε, fun i θ η hθ => ?_⟩, fun ⟨hε, h⟩ => ⟨hε, funext fun i =>
    LinearMap.ext fun η => h i _ η (h1 hε η)⟩⟩
  rw [← h]
  exact congrArg (μ i) (Subtype.ext (hθ.trans (h1 hε η).symm))

instance : MulAction (renumberings n d) (fibreBundle ι g n d).Total where
  one_smul x := by
    obtain ⟨C, μ, rfl⟩ := CurveBundle.Total.exists_mk x
    refine (smul_mk_eq_mk_iff 1).2 ⟨biholRefl C.carrier, isNodalIso_refl C, fun i θ η h => ?_⟩
    rw [show θ = η from Subtype.ext (h.trans (pullForm_id η.2.1))]
  mul_smul σ τ x := by
    obtain ⟨C, μ, rfl⟩ := CurveBundle.Total.exists_mk x
    refine (smul_mk_eq_mk_iff (σ * τ)).2 ⟨biholRefl C.carrier, isNodalIso_refl _,
      fun i θ η h => ?_⟩
    rw [show θ = (relabelForms (symm_image_zeroMarks τ) C).symm ((relabelForms
      (symm_image_zeroMarks σ) (relabelMarks τ.1 C)).symm η) from
        Subtype.ext (h.trans (pullForm_id η.2.1))]
    rfl

instance : ContinuousConstSMul (renumberings n d) (fibreBundle ι g n d).Total where
  continuous_const_smul σ :=
    have := Fintype.ofFinite ι
    (fibreRenumbering ι g σ).continuous_total

end GromovWitten.FixedMaps.StableMap
