import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Isomorphism
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.TrivialAction

/-!
# Finite families of stable affine opens

If any two members of a finite cover of a smooth separated scheme by stable affine opens meet in the
locus where a function on the first one is not zero, the scheme with its action is glued from the
graded rings of functions on the intersections of the members.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.familyDiagram`: the diagram of the intersections.
* `FurtherTheory.EquivariantSheaf.exists_isModHom_familyDiagram`: the scheme is glued from it.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothLifting TopologicalSpace

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {X : Over (Spec (.of ℂ))} {ι : Type} (W : ι → X.left.Opens)

/-- The intersection of some members of a family of opens. -/
def intersection (S : {s : Finset ι // s.Nonempty}) : X.left.Opens := S.1.inf W

variable {W} {S T : {s : Finset ι // s.Nonempty}}

theorem intersection_anti (h : S ≤ T) : intersection W T ≤ intersection W S := Finset.inf_mono h

/-- Joins of sets of members are intersections. -/
theorem intersection_eq_inf {R : {s : Finset ι // s.Nonempty}} (h : IsLUB {S, T} R) :
    intersection W R = intersection W S ⊓ intersection W T := by
  classical
  have h1 : R = ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩ := h.unique ⟨by
    rintro _ (rfl | rfl)
    exacts [Finset.subset_union_left, Finset.subset_union_right], fun R hR =>
      Finset.union_subset (hR (Set.mem_insert S {T})) (hR (Set.mem_insert_of_mem S rfl))⟩
  rw [h1]
  exact Finset.inf_union

theorem intersection_le {i : ι} (hi : i ∈ S.1) : intersection W S ≤ W i := Finset.inf_le hi

theorem intersection_chart (i : ι) : intersection W (chart i) = W i := Finset.inf_singleton

theorem exists_mem_intersection (hW : ⨆ i, W i = ⊤) (x : X.left) : ∃ S, x ∈ intersection W S := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW.ge (Opens.mem_top x))
  exact ⟨chart i, (intersection_chart i).ge hi⟩

/-- A property of opens that holds for the members and passes to intersections. -/
theorem intersection_induction {p : X.left.Opens → Prop} (hp : ∀ {U V}, p U → p V → p (U ⊓ V))
    (hW : ∀ i, p (W i)) (S : {s : Finset ι // s.Nonempty}) : p (intersection W S) :=
  S.2.cons_induction (motive := fun s _ => p (s.inf W))
    (fun i => (Finset.inf_singleton (f := W) (b := i)).symm ▸ hW i)
    fun i _ hi _ ih => (Finset.inf_cons (f := W) hi).symm ▸ hp (hW i) ih

/-- Intersections of members are affine. -/
theorem isAffineOpen_intersection [IsSeparated X.hom] (hW : ∀ i, IsAffineOpen (W i))
    (S : {s : Finset ι // s.Nonempty}) : IsAffineOpen (intersection W S) :=
  have : X.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from X.hom]; infer_instance⟩
  intersection_induction (fun h h' => h.inf h') hW S

/-- Intersections of members are stable. -/
theorem isStableOpen_intersection [ModObj multiplicativeGroup X]
    (hW : ∀ i, IsStableOpen multiplicativeGroup (W i)) (S : {s : Finset ι // s.Nonempty}) :
    IsStableOpen multiplicativeGroup (intersection W S) :=
  intersection_induction (fun h h' _ hx => ⟨h hx.1, h' hx.2⟩) hW S

/-- The functions that cut out the members cut out their intersections. -/
theorem basicOpen_prod {i : ι} {g : ι → Γ(X.left, W i)}
    (hg : ∀ j, X.left.basicOpen (g j) = W i ⊓ W j) (s : Finset ι) :
    X.left.basicOpen (∏ j ∈ s, g j) = W i ⊓ s.inf W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.inf_empty, inf_top_eq]
    exact X.left.basicOpen_of_isUnit isUnit_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.inf_insert]
    refine (X.left.basicOpen_mul _ _).trans ?_
    rw [ih, hg, inf_inf_inf_comm, inf_idem]

/-- A smaller intersection is cut out by one function. -/
theorem exists_basicOpen_eq (hW : ∀ i j, ∃ g : Γ(X.left, W i), X.left.basicOpen g = W i ⊓ W j)
    (h : S ≤ T) : ∃ g : Γ(X.left, intersection W S), intersection W T = X.left.basicOpen g := by
  obtain ⟨i, hi⟩ := S.2
  choose g hg using hW i
  refine ⟨X.left.presheaf.map (homOfLE (intersection_le hi)).op (∏ j ∈ T.1, g j), ?_⟩
  rw [Scheme.basicOpen_res, basicOpen_prod hg]
  exact le_antisymm (le_inf (intersection_anti h) (le_inf (intersection_le (h hi)) le_rfl))
    (inf_le_right.trans inf_le_right)

variable [ModObj multiplicativeGroup X] [IsSeparated X.hom] (haff : ∀ i, IsAffineOpen (W i))
  (hst : ∀ i, IsStableOpen multiplicativeGroup (W i))

/-- The graded rings of functions on the intersections of the members of a family of stable affine
opens. -/
abbrev familyDiagram : GradedRingDiagram {s : Finset ι // s.Nonempty} :=
  stableDiagram (isAffineOpen_intersection haff) (isStableOpen_intersection hst) intersection_anti

/-- It is the diagram of a smooth variety. -/
theorem isSmoothVariety_familyDiagram [Smooth X.hom] [Finite ι] [Nonempty ι]
    (hW : ∀ i j, ∃ g : Γ(X.left, W i), X.left.basicOpen g = W i ⊓ W j) :
    IsSmoothVariety (familyDiagram haff hst) :=
  have : Nonempty {s : Finset ι // s.Nonempty} := ⟨chart (Classical.arbitrary ι)⟩
  isSmoothVariety_stableDiagram _ _ _ exists_isLUB_charts (fun h => (intersection_eq_inf h).ge)
    (exists_basicOpen_eq hW)

/-- **The scheme with its action is glued from the diagram.** -/
theorem exists_isModHom_familyDiagram [IsSmoothVariety (familyDiagram haff hst)]
    (hcov : ⨆ i, W i = ⊤) : ∃ e : overScheme (familyDiagram haff hst) ≅ X,
      IsModHom multiplicativeGroup e.hom :=
  ⟨stableDiagramIso _ _ _ (exists_mem_intersection hcov) exists_isLUB_charts
    fun h => (intersection_eq_inf h).ge, inferInstance⟩

end FurtherTheory.EquivariantSheaf
