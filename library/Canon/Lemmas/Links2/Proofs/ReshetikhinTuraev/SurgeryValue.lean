/-
The Reshetikhin–Turaev values of the proofs are the official Reshetikhin–Turaev invariants of
connected manifolds.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.Components
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed

/-!
# Surgery values and the Reshetikhin–Turaev invariant

`Canon.IsReshetikhinTuraevValue` relates an oriented 3-manifold to the numbers that the surgery
formula gives for diagrams of framed links in `ℝ³`; the official `ReshetikhinTuraev.IsInvariant`
multiplies, over the components of the manifold, the values of closed braids.  On connected
manifolds the two relations are the same, for every modular category whose simple objects have
only scalar endomorphisms, and the first holds for connected manifolds only.

## Main statements

* `Published2.Links.ReshetikhinTuraev.isReshetikhinTuraevValue_iff`: the two relations, for a
  ribbon category of the proofs and its twist.
* `Published2.Links.ReshetikhinTuraev.isInvariant_iff`: the same for an official ribbon structure.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Published2.Links.ReshetikhinTuraev

section Simple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If the representatives of the classes of simple objects have only scalar endomorphisms, then
so has every simple object. -/
theorem isSimpleObject_of_simple [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep]
    (X : C) [Simple X] : IsSimpleObject k X := by
  have hs : IsSimpleObject k (Canon.SimpleClass.mk X).rep := by
    have h := Canon.HasScalarEnd_o.bijective_smul_id (k := k) (X := (Canon.SimpleClass.mk X).rep)
    exact (congrArg Function.Bijective (funext fun a => Algebra.algebraMap_eq_smul_one a)).mpr h
  exact hs.of_iso (TensorCat.SimpleClass.nonempty_out_mk_iso X).some

end Simple

/-- A manifold obtained by surgery along a closed braid is a Hausdorff space. -/
theorem t2Space_of_isClosureSurgery {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (h : Braid.IsClosureSurgery w M o) : T2Space M := by
  obtain ⟨m, L, e, -, -, T, -, f, -⟩ := h
  have := Kirby.Trace.t2Space_boundary_attachingMap T
  exact f.symm.t2Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  [Finite (Canon.SimpleClass C)] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The numbers that the proofs attach to an oriented 3-manifold by surgery, for a modular
category whose simple objects have only scalar endomorphisms, are its official Reshetikhin–Turaev
invariants, if the manifold is connected; if it is not, the proofs attach no number to it. -/
theorem isReshetikhinTuraevValue_iff [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
    (o : Manifold.Orientation (𝓡 3) M) (D z : k) :
    Canon.IsReshetikhinTuraevValue k C D o.toOther z ↔
      ConnectedSpace M ∧ ReshetikhinTuraev.IsInvariant k (TensorCat.otherTwist C) D M o z := by
  have hmod := TensorCat.isModular_of_otherModular k (C := C)
  have hsimple : ∀ X : C, Simple X → IsSimpleObject k X := fun X _ => isSimpleObject_of_simple X
  constructor
  · intro h
    obtain ⟨hD, L, m, d, hd, ⟨L', -, τ, ψ, σ, -, g⟩, -⟩ := id h
    have := g.t2Space
    have := g.compactSpace
    exact ⟨g.connectedSpace, (ReshetikhinTuraev.isInvariant_iff_multiplicativeValue hD hmod hsimple
      { carrier := M, orientation := o } z).2 (.of_isValue h)⟩
  · rintro ⟨hc, h⟩
    obtain ⟨-, hdim, -, hcpt, τ, hτ, -⟩ := id h
    have hD : D ^ 2 = Canon.sphericalDim k C := by
      have h := TensorCat.otherSphericalDim_eq k (TensorCat.isRibbon_otherTwist C) hmod.1
      rw [TensorCat.toOtherRibbonCategory_otherTwist] at h
      rw [hdim, h]
    have : T2Space M := by
      obtain ⟨x⟩ := hc.toNonempty
      obtain ⟨U, hU, n, w, hw, -⟩ := hτ x
      have := t2Space_of_isClosureSurgery hw
      have hU' : (U : Set M) = Set.univ := by
        rw [hU]
        exact Set.eq_univ_of_forall fun y => Subsingleton.elim _ _
      exact ((Homeomorph.setCongr hU').trans (Homeomorph.Set.univ M)).t2Space
    have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
    obtain ⟨x, hx⟩ := Canon.Modular.exists_isReshetikhinTuraevValue M o.toOther hD
    rwa [Canon.IsMultiplicativeReshetikhinTuraevValue.unique
      (fun _ _ _ _ h hy hy' =>
        Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hy hy')
      ((ReshetikhinTuraev.isInvariant_iff_multiplicativeValue hD hmod hsimple
        { carrier := M, orientation := o } z).1 h) (.of_isValue hx)]

/-- For an official ribbon structure `θ` on a modular category the official invariants of a
connected oriented 3-manifold are the numbers that the proofs attach to it by surgery, for the
ribbon category of `θ`. -/
theorem isInvariant_iff [ConnectedSpace M] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModular k θ)
    (o : Manifold.Orientation (𝓡 3) M) (D z : k) :
    letI := TensorCat.toOtherRibbonCategory θ hθ.1.2
    haveI := hθ.toOtherModular k
    ReshetikhinTuraev.IsInvariant k θ D M o z ↔
      Canon.IsReshetikhinTuraevValue k C D o.toOther z := by
  let _ := TensorCat.toOtherRibbonCategory θ hθ.1.2
  have := hθ.toOtherModular k
  have h : TensorCat.otherTwist C = θ := by ext X; rfl
  exact ((isReshetikhinTuraevValue_iff o D z).trans (by rw [h, and_iff_right ‹_›])).symm

end Published2.Links.ReshetikhinTuraev
