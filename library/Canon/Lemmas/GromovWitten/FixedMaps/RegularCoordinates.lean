/-
Differentials on an assembled map with values in a line bundle of negative degree.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FormCoordinates

/-!
# Differentials with values in a line bundle of negative degree

A regular differential of the curve of an assembled map with values in the pull back of a line
bundle of negative degree is zero on the covers, and so it has no poles at their ends.  It is given
by regular differentials on the curves of the vertices, which are arbitrary.

## Main definitions

* `GromovWitten.FixedMaps.IsAssembly.regularCoordinates`: the regular differentials on the curves.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.bijective_regularCoordinates`
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- Marked points are not on nodes. -/
theorem disjoint_branches_mark {g n : ℕ} (C : StableNodalCurve g n) (S : Set (Fin n)) :
    Disjoint (branches C.node) (C.mark '' S) := by
  refine disjoint_left.2 ?_
  rintro _ (⟨k, hk⟩ | ⟨k, hk⟩) ⟨i, -, rfl⟩
  exacts [C.mark_ne_branch i (k, false) hk.symm, C.mark_ne_branch i (k, true) hk.symm]

namespace IsAssembly

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier} {l : ℤ}

/-- The residues at the ends of the covers are zero. -/
theorem endResidue_eq_zero_of_nonpos (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ l < 0)
    (θ : lineForms f.curve.node f.toFun l) (s : Fin e × Bool) : hA.endResidue l s θ = 0 :=
  hA.endResidue_eq_zero_of_neg θ (hl.resolve_left fun h => (h ▸ s.1).elim0) s

/-- The restriction to the curve of a vertex is regular. -/
theorem vertexForm_mem_range (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ l < 0)
    {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) (θ : lineForms f.curve.node f.toFun l) :
    hA.vertexForm l hv θ ∈ LinearMap.range (toPoleForms (C v).node
      (((toFinite (endMarks Γ m v (N v) : Set (Fin (N v)))).image (C v).mark))) := by
  rw [range_toPoleForms _ (disjoint_branches_mark _ _), LinearMap.mem_ker]
  refine funext fun ⟨_, x, hx, rfl⟩ => ?_
  obtain ⟨s, hs⟩ := mem_endMarks.1 hx
  refine (hasSimpleResidue_poleResidues _ _).unique ?_
  have h := hA.hasSimpleResidue_vertexForm θ hv hs
  rwa [hA.endResidue_eq_zero_of_nonpos hl, neg_zero] at h

/-- **The coordinates of a differential with values in a line bundle of negative degree**: its
restrictions to the curves of the vertices, which are regular. -/
def regularCoordinates (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ l < 0) :
    lineForms f.curve.node f.toFun l →ₗ[ℂ]
      ∀ v : {v // ¬ IsPoint Γ m v}, regularOneForms (C v).node :=
  LinearMap.pi fun v => (LinearEquiv.ofInjective _ (toPoleForms_injective _)).symm.toLinearMap ∘ₗ
    (hA.vertexForm l v.2).codRestrict _ (hA.vertexForm_mem_range hl v.2)

theorem toPoleForms_regularCoordinates (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ l < 0)
    (θ : lineForms f.curve.node f.toFun l) (v : {v // ¬ IsPoint Γ m v}) :
    toPoleForms (C v).node ((toFinite _).image (C v).mark) (hA.regularCoordinates hl θ v) =
      hA.vertexForm l v.2 θ :=
  congrArg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective _
    (toPoleForms_injective _)) ((hA.vertexForm l v.2).codRestrict _
      (hA.vertexForm_mem_range hl v.2) θ))

/-- **The regular differentials on the curves of the vertices determine a differential and are
arbitrary.** -/
theorem bijective_regularCoordinates (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ l < 0) :
    Bijective (hA.regularCoordinates hl) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun θ hθ => hA.injective_formCoordinates ?_, fun η => ?_⟩
  · rw [map_zero]
    refine Prod.ext (funext fun v => ?_) (Prod.ext (funext fun p =>
      hA.endResidue_eq_zero_of_nonpos hl θ _) (funext₂ fun k r => ?_))
    · exact (hA.toPoleForms_regularCoordinates hl θ v).symm.trans (by
        rw [hθ, Pi.zero_apply, map_zero]
        rfl)
    · have hr := Finset.mem_Ioo.1 r.2
      exact absurd (hr.1.trans hr.2) (mul_neg_of_neg_of_pos (hl.resolve_left fun h =>
        (h ▸ k).elim0) (Int.natCast_pos.2 (Γ.degree_pos k))).not_gt
  · obtain ⟨θ, hθ, -⟩ := hA.exists_vertexForm_eq (l := l) (ρ := 0) (σ := 0) (α := 0)
      (fun v => toPoleForms (C v).node ((toFinite _).image (C v).mark) (η v))
      (fun v hv x s hs => by
        have h := hasSimpleResidue_poleResidues
          (toPoleForms (C v).node ((toFinite _).image (C v).mark) (η ⟨v, hv⟩))
          ⟨(C v).mark x, x, mem_endMarks.2 ⟨s, hs⟩, rfl⟩
        rwa [LinearMap.mem_ker.1 ((range_toPoleForms _ (disjoint_branches_mark _ _)).le ⟨_, rfl⟩),
          ← neg_zero] at h) (fun _ _ _ => add_zero 0) (fun _ _ _ => rfl)
      (fun k => HasLinePoles.sum (s := (∅ : Finset Empty)) (θ := fun _ => 0) (a := fun _ => 0)
        fun x => x.elim) fun _ => rfl
    exact ⟨θ, funext fun v => toPoleForms_injective ((toFinite _).image (C v).mark)
      ((hA.toPoleForms_regularCoordinates hl θ v).trans (hθ v))⟩

end IsAssembly

end GromovWitten.FixedMaps
