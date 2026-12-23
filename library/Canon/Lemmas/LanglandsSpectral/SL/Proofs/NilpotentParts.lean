import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PartRestriction

/-!
# Parts cut out on slices by nilpotence of one element

Let `v : K ⟶ B` be a left fibration and `π` a map from `B` to ordinary algebras.  A part of `K` is
cut out near a vertex `y` by an element of the algebra of `y` when it consists, among the ends of
the edges out of `y`, of those along which the element becomes nilpotent.  If restriction to the
arrows out of each vertex of `B` along which one element becomes nilpotent is affine for affine
left fibrations, so is restriction to a part that is cut out near every vertex by one element.

## Main definitions and results

* `LanglandsSpectral.nilArrows`: the arrows along which an element becomes nilpotent.
* `LanglandsSpectral.isAffineMorphism_partInclusion_of_nilArrows`: the reduction.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- The arrows out of `s` along which `a` becomes nilpotent. -/
def nilArrows {s : B _⦋0⦌} (a : pointRing π (𝟙 B) s) : Set ((slice s) _⦋0⦌) :=
  {c | IsNilpotent ((edgeMap π (sliceEdge c)).hom a)}

/-- Arrows along which an element is nilpotent stay so after composition. -/
theorem mem_nilArrows_of_edge {s : B _⦋0⦌} {a : pointRing π (𝟙 B) s} {c c' : (slice s) _⦋0⦌}
    (e : SSet.Edge c c') (hc : c ∈ nilArrows π a) : c' ∈ nilArrows π a := by
  change IsNilpotent _
  rw [← edgeMap_sliceEdge_comp π e]
  exact hc.map (edgeMap π (e.map (sliceEnd s))).hom

/-- Whether an element becomes nilpotent along an edge depends only on the simplex. -/
theorem isNilpotent_edgeMap_congr {s t t' : B _⦋0⦌} (e : SSet.Edge s t) (e' : SSet.Edge s t')
    (h : e.edge = e'.edge) (a : pointRing π (𝟙 B) s) :
    IsNilpotent ((edgeMap π e).hom a) ↔ IsNilpotent ((edgeMap π e').hom a) := by
  obtain rfl : t = t' := e.tgt_eq.symm.trans ((congrArg (B.δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

variable {K : SSet.{u + 1}} [Quasicategory B] [Quasicategory K] {v : K ⟶ B} {P : Set (K _⦋0⦌)}

/-- **Restriction to a part cut out near every vertex by one element is affine** when restriction
to the parts cut out on the slices of `B` is. -/
theorem isAffineMorphism_partInclusion_of_nilArrows (hv : leftFibrations v)
    (hB : ∀ (b : B _⦋0⦌) (a : pointRing π (𝟙 B) b) (W' : Over (slice b)),
      leftFibrations W'.hom → IsAffineMorphism W'.hom →
        IsAffineMorphism (precomp (partInclusion (fullSubcomplex _ (nilArrows π a))) W').left)
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    (hcut : ∀ y : K _⦋0⦌, ∃ a : pointRing π v y,
      ∀ (y' : K _⦋0⦌) (e : SSet.Edge y y'), y' ∈ P ↔ IsNilpotent ((pointMap π v e).hom a))
    {W : Over K} (hW : leftFibrations W.hom) (hWa : IsAffineMorphism W.hom) :
    IsAffineMorphism (precomp (partInclusion (fullSubcomplex K P)) W).left := by
  refine isAffineMorphism_partInclusion_of_slices hP hW hWa fun y W' hW' hWa' => ?_
  obtain ⟨a, ha⟩ := hcut y
  have := quasicategory_slice y
  have := quasicategory_slice (v.app _ y)
  have e : (sliceEnd y).app _ ⁻¹' P = (sliceMap v y).app _ ⁻¹' nilArrows π (s := v.app _ y) a :=
    Set.ext fun c => (ha _ (sliceEdge c)).trans
      (isNilpotent_edgeMap_congr π ((sliceEdge c).map v) _ (map_sliceEdge_edge v y c) a)
  rw [e]
  exact isAffineMorphism_partInclusion_of_rlp _ (rlp_sliceMap hv y)
    (fun _ _ => mem_nilArrows_of_edge π) hW' hWa' (hB _ a)

end LanglandsSpectral

end
