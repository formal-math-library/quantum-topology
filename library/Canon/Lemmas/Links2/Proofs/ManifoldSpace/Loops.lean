import Canon.Lemmas.Links2.Proofs.FamilyLoops.FamilyClass
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.AffinePlane
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Scan
import Canon.Published2.ManifoldSpace.Loops

/-!
# Loop spaces of spaces of submanifolds

The proofs about the cobordism category use the loop spaces of the space of all closed submanifolds
of a Euclidean space, with a field, and of its subspace of affine planes. They are the official loop
spaces of the spaces of submanifolds with structure, based at the empty manifold.

## Main results

* `Published2.Links.ManifoldSpace.loopSpaceIso`: loop spaces of classes of families of submanifolds.
* `Published2.Links.ManifoldSpace.closedLoopsIso`: loops of closed submanifolds.
* `Published2.Links.ManifoldSpace.planeLoopsIso`: loops of affine planes.
* `Published2.Links.ManifoldSpace.inclPlaneLoops_closedLoopsIso`: the inclusion.
-/

open CategoryTheory CobordismProgram CobordismProgram.Submanifolds Opposite Set
open Published2.ManifoldSpace
open Published2.Links.FamilyLoops

noncomputable section

namespace Published2.Links.ManifoldSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {U : Set E}

/-- **Loop spaces.** Take a class of families in the proofs: the families of submanifolds closed in
`U`, with a field of any kind, whose members have their graphs in a set `S` that contains the empty
set. Its loop spaces at the empty submanifold are the official loop spaces of the subspace `S` of
the space of submanifolds of `U` with structure. -/
def loopSpaceIso {F : FamilyClass (Member D)} {S : Set (Set (E × ValuePlane D d))}
    (hF : ∀ {P : Type} [TopologicalSpace P] (v : P → Member D),
      F.IsMember v ↔ Submanifolds.IsFamily D d U v ∧ ∀ s, graph d (v s) ∈ S)
    (hS : ∅ ∈ S) (q : ℕ) :
    (F.loops q (emptyMember D)).space ≅
      loopSpace (subspace ⊤ d U (planeOf : ValuePlane D d → Submodule ℝ E) S) (fun _ => hS) q :=
  let b : (RepresentingSpace.families F).obj (op (TopCat.of PUnit)) :=
    ⟨fun _ => emptyMember D, (hF _).2 ⟨.empty, fun _ => by rwa [graph_emptyMember]⟩⟩
  have hb : (familiesIso hF).hom.app _ b = ⟨emptyFamily ⊤ d U planeOf _, fun _ => hS⟩ :=
    Subtype.ext (StructuredFamily.ext (funext fun _ => graph_emptyMember))
  Functor.isoWhiskerLeft SimplexCategory.toTop₀.op
    (loopsIso F b q ≪≫ loopsMapIso (familiesIso hF) hb q)

variable {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (q : ℕ)

/-- **Loops of closed submanifolds.** The `q`-fold loops of all closed submanifolds of `ℝ^(q + 1)`
with a `θ`-structure in the proofs are the official loop space. -/
def closedLoopsIso : Stages.closedLoops θ q ≅
    loopSpace (subspace ⊤ d univ (planeOf (D := Stages.kind θ (q + 1)) (d := d)) univ)
      (fun _ => mem_univ ∅) q :=
  loopSpaceIso (fun _ => (and_iff_left fun _ => trivial).symm) _ q

/-- **Loops of affine planes.** The `q`-fold loops of the affine planes of `ℝ^(q + 1)` with constant
`θ`-structure in the proofs are the official loop space of this subspace. -/
def planeLoopsIso : Stages.planeLoops θ q ≅ loopSpace
    (subspace ⊤ d univ (planeOf (D := Stages.kind θ (q + 1)) (d := d)) (affinePlanes planeOf))
      (fun _ => mem_insert ∅ _) q :=
  loopSpaceIso (fun _ => and_congr_right fun hv => forall_congr' (isPlaneMember_iff hv)) _ q

/-- The inclusion of the loops of affine planes in the loops of closed submanifolds in the proofs is
the official one. -/
theorem inclPlaneLoops_closedLoopsIso :
    Stages.inclPlaneLoops θ q ≫ (closedLoopsIso θ q).hom = (planeLoopsIso θ q).hom ≫
      loopSpaceInclusion (G' := subspace ⊤ d univ planeOf univ) (fun _ _ _ _ => mem_univ _) _ q :=
  rfl

end Published2.Links.ManifoldSpace
