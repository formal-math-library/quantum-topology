/-
Regular differentials of a stable curve and of its non-separating gluing.
-/
import Canon.Lemmas.GromovWitten.Hodge.Join

/-!
# Regular differentials after joining two marks

A regular differential of a stable curve is one of the curve in which the last two marks are joined,
without a residue at the new node.  These are all such differentials, and there is one with a
residue.

## Main definitions

* `GromovWitten.joinResidue`: the residue at the new node.
* `GromovWitten.joinForm`: a regular differential as one of the glued curve.

## Main results

* `GromovWitten.ker_joinResidue`, `GromovWitten.joinResidue_surjective`.
* `GromovWitten.joinMap_joinForm`, `GromovWitten.joinResidue_joinMap`: isomorphisms of curves.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ} (C : StableNodalCurve g (n + 2))

/-- The residue at the new node of a differential of the glued curve. -/
def joinResidue : regularOneForms (joinMarks C).node →ₗ[ℂ] ℂ :=
  LinearMap.proj 0 ∘ₗ nodeResidues (joinMarks C).node

variable {C}

/-- The residue at the first of the joined marks. -/
theorem hasSimpleResidue_joinResidue (θ : regularOneForms (joinMarks C).node) :
    HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (C.mark (Fin.last n).castSucc)
      (joinResidue C θ) :=
  (hasSimpleResidue_nodeResidues θ 0).1

variable (C) in
/-- A regular differential of a curve as one of the glued curve. -/
def joinForm : regularOneForms C.node →ₗ[ℂ] regularOneForms (joinMarks C).node :=
  glueForms (isGluingMap_joinMarks C) ∘ₗ LinearMap.pi fun _ => .id

/-- The coefficients are the same off the joined marks. -/
theorem coefficient_joinForm (θ : regularOneForms C.node) {φ : OpenPartialHomeomorph C.carrier ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) {x : C.carrier} (hx : x ∈ φ.source)
    (hb : x ∉ branches (joinMarks C).node) :
    coefficient φ x (joinForm C θ : atlas ℂ C.carrier → ℂ → ℂ) =
      coefficient φ x (θ : atlas ℂ C.carrier → ℂ → ℂ) :=
  ((isPullbackAt_glueForms (isGluingMap_joinMarks C) (fun _ => θ) (v := ()) hb).coefficient_eq
    mdifferentiable_id hφ hφ hx hx .rfl).symm

/-- A differential is determined by that of the glued curve. -/
theorem joinForm_injective : Function.Injective (joinForm C) :=
  (glueForms_injective (isGluingMap_joinMarks C)).comp fun _ _ h => congrFun h ()

/-- **The differentials without residue at the new node** are those of the curve, and there are
differentials with a residue there. -/
private theorem joinResidue_spec : Function.Surjective (joinResidue C) ∧
    LinearMap.ker (joinResidue C) = LinearMap.range (joinForm C) := by
  obtain ⟨r, hr, hker, h⟩ := exists_residue_join (isGluingMap_joinMarks C) rfl
  obtain rfl : r = joinResidue C := LinearMap.ext fun θ =>
    (h θ).1.unique (hasSimpleResidue_joinResidue θ)
  refine ⟨hr, hker.trans ?_⟩
  rw [joinForm, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 fun η => ⟨η (), rfl⟩

/-- **The differentials without residue at the new node** are those of the curve. -/
theorem ker_joinResidue : LinearMap.ker (joinResidue C) = LinearMap.range (joinForm C) :=
  joinResidue_spec.2

/-- **There are differentials with a residue** at the new node. -/
theorem joinResidue_surjective : Function.Surjective (joinResidue C) :=
  joinResidue_spec.1

variable {D : StableNodalCurve g (n + 2)} {e : Biholomorph C.carrier D.carrier}

variable (e) in
/-- The isomorphism of the differentials of the glued curves given by an isomorphism of curves. -/
abbrev joinMap (he : IsNodalIso C D e) :
    regularOneForms (joinMarks C).node ≃ₗ[ℂ] regularOneForms (joinMarks D).node :=
  regularMap (C := joinMarks C) (D := joinMarks D) e he.joinMarks

/-- The differentials of the curves correspond under isomorphisms. -/
theorem joinMap_joinForm (he : IsNodalIso C D e) (θ : regularOneForms C.node) :
    joinMap e he (joinForm C θ) = joinForm D (regularMap e he θ) :=
  regularMap_glueForms (isGluingMap_joinMarks C) (isGluingMap_joinMarks D) (fun _ => e)
    (fun _ => he) he.joinMarks (fun _ _ => rfl) fun _ => θ

/-- Isomorphisms keep the residue at the new node. -/
theorem joinResidue_joinMap (he : IsNodalIso C D e) (θ : regularOneForms (joinMarks C).node) :
    joinResidue D (joinMap e he θ) = joinResidue C θ := by
  refine HasSimpleResidue.unique (hasSimpleResidue_joinResidue _) ?_
  refine he.2 (Fin.last n).castSucc ▸ (hasSimpleResidue_iff_of_isPullbackAt e.mdifferentiable_toFun
    (biholHomeomorph e).isOpenEmbedding θ.2 (joinMap e he θ).2 ?_).1
      (hasSimpleResidue_joinResidue θ)
  filter_upwards [eventually_apply_notMem .id (finite_branchSet (joinMarks C)) _] with x hx
  exact isPullbackAt_regularMap he.joinMarks θ hx

end GromovWitten
