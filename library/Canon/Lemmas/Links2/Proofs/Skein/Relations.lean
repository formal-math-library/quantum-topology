/-
The submodules of skein relations of the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Equiv

/-!
# The submodule of skein relations

A framed link is a union of curves with a vector field along them that is nowhere tangent, or a
union of embedded annuli.  Thickening the curves along their field is a bijection between the
isotopy classes of the two kinds of framed links in an oriented three-manifold without boundary,
and so between bases of the two free modules on isotopy classes.  It carries the submodule of
Kauffman bracket skein relations for curves with fields onto that for annuli.

## Main results

* `Published2.Links.Skein.mem_relations_iff`, `Published2.Links.Skein.map_relations`: the two
  submodules correspond under the bijection of isotopy classes.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Skein

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [BoundarylessManifold I M]
  (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ)

/-- The comparison of skein modules is induced by the comparison of isotopy classes. -/
theorem skeinModuleEquiv_mkQ (x : Canon.LinkClass I M →₀ R) :
    skeinModuleEquiv o hE R A ((Canon.Skein.relations o.toOther R A).mkQ x) =
      (skeinSubmodule o R A).mkQ (classFinsuppEquiv o hE R x) := by
  refine LinearMap.congr_fun (f := (skeinModuleEquiv o hE R A).toLinearMap ∘ₗ
    (Canon.Skein.relations o.toOther R A).mkQ) (g := (skeinSubmodule o R A).mkQ ∘ₗ
    (classFinsuppEquiv o hE R).toLinearMap) (Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_) x
  obtain ⟨L, rfl⟩ := Quotient.exists_rep c
  obtain ⟨U, hU⟩ := Quotient.exists_rep (linkClass L)
  refine (skeinModuleEquiv_mk o hE R A L U hU.symm).trans ?_
  refine Eq.trans ?_
    (congrArg (skeinSubmodule o R A).mkQ (classFinsuppEquiv_single o hE R L 1)).symm
  rw [← hU]
  rfl

/-- **The two submodules of skein relations agree**: a combination of isotopy classes of framed
links, given by curves with vector fields, is a combination of Kauffman bracket skein relations if
and only if the combination of the classes of their thickenings is one. -/
theorem mem_relations_iff (x : Canon.LinkClass I M →₀ R) :
    x ∈ Canon.Skein.relations o.toOther R A ↔
      classFinsuppEquiv o hE R x ∈ skeinSubmodule o R A := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero,
    ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← skeinModuleEquiv_mkQ]
  exact (LinearEquiv.map_eq_zero_iff _).symm

/-- **The two submodules of skein relations agree**: the isomorphism of the free modules on
isotopy classes that thickens framed links carries one onto the other. -/
theorem map_relations :
    (Canon.Skein.relations o.toOther R A).map (classFinsuppEquiv o hE R).toLinearMap =
      skeinSubmodule o R A := by
  ext y
  rw [Submodule.mem_map_equiv, mem_relations_iff o hE, LinearEquiv.apply_symm_apply]

end Published2.Links.Skein
