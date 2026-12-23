import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Basic
import Canon.Lemmas.SingularHomology.EulerAdditivity

/-!
# The homology of a space glued from disks

The Mayer–Vietoris sequence shows that the integral singular homology of a space glued from disks
is finitely generated in every degree and zero in all but finitely many.  In particular such a
space has finitely many connected components.

## Main results

* `FurtherTheory.GluedManifold.IsGluedClass.exists_isHomologyFinite`: the homology of a space glued
  from disks is of finite type.
* `FurtherTheory.GluedManifold.isHomologyFinite_collar`: if a manifold with a collar-gluing and its
  two pieces have homology of finite type, then so has the collar.
* `FurtherTheory.GluedManifold.finite_of_isHomologyFinite`: a discrete quotient of a space with
  homology of finite type is finite.
-/

universe u

open AlgebraicTopology CategoryTheory FactorizationHomology Set

namespace FurtherTheory.GluedManifold

section FiniteType

variable {X : Type u} [TopologicalSpace X] {N : ℕ}

/-- The homology of a finite discrete space is of finite type. -/
theorem isHomologyFinite_of_finite [DiscreteTopology X] [Finite X] : IsHomologyFinite X 1 := by
  have h n (hn : 1 ≤ n) := subsingleton_singularHomology_of_totallyDisconnectedSpace
    (ModuleCat.of ℤ (ULift.{u} ℤ)) (n := n) (by omega) X
  refine ⟨fun n => ?_, h⟩
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact Module.Finite.equiv
      (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℤ (ULift.{u} ℤ)) X).symm
  · have := h n hn
    infer_instance

/-- A space with homology of finite type has finitely many connected components: a totally
disconnected space onto which it maps is finite. -/
theorem finite_of_isHomologyFinite (h : IsHomologyFinite X N) {T : Type*} [TopologicalSpace T]
    [TotallyDisconnectedSpace T] {g : X → T} (hg : Continuous g) (hs : Function.Surjective g) :
    Finite T := by
  have := h.1 0
  have : Module.Finite ℤ (ZerothHomotopy X →₀ ℤ) := Module.Finite.equiv
    ((singularHomologyZeroLinearEquiv (ModuleCat.of ℤ (ULift.{u} ℤ)) X).trans
      (Finsupp.mapRange.linearEquiv ULift.moduleEquiv))
  have : Finite (ZerothHomotopy X) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ZerothHomotopy X))
  refine Finite.of_surjective (hg.connectedComponentsLift ∘ ZerothHomotopy.toConnectedComponents)
    (Function.Surjective.comp (fun t => ?_) ZerothHomotopy.toConnectedComponents_surjective)
  obtain ⟨x, rfl⟩ := hs t
  exact ⟨x, hg.connectedComponentsLift_apply_coe x⟩

open SingularHomology in
/-- If the homology of a space and of two subsets whose interiors cover it is of finite type, then
so is the homology of the intersection of the two subsets. -/
theorem isHomologyFinite_inter_of_cover (hX : IsHomologyFinite X N) {U V : Set X}
    (hUV : interior U ∪ interior V = univ) (hU : IsHomologyFinite U N)
    (hV : IsHomologyFinite V N) : IsHomologyFinite ↥(U ∩ V) N := by
  let R : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  let S n := ShortComplex.mk _ _ (mayerVietorisδ_comp_lift R U V hUV n)
  have hS n : Function.Exact (S n).f.hom (S n).g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mayerVietoris_exact₁ R U V hUV n)
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have := hX.1 (n + 1)
    have := hU.1 n
    have := hV.1 n
    have hB := (finite_biprod_and_finrank_biprod_of_finite (R := ℤ)
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj R).obj (TopCat.of U))
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj R).obj (TopCat.of V))).1
    have := isNoetherian_of_isNoetherianRing_of_finite ℤ (S n).X₁
    have := isNoetherian_of_isNoetherianRing_of_finite ℤ (S n).X₃
    have := isNoetherian_of_range_eq_ker (S n).f.hom (S n).g.hom (hS n).linearMap_ker_eq.symm
    exact Module.IsNoetherian.finite ℤ (S n).X₂
  · have := hX.2 (n + 1) (by omega)
    have := hU.2 n hn
    have := hV.2 n hn
    have : Subsingleton (S n).X₃ :=
      (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective.subsingleton
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := (hS n x).1 (Subsingleton.elim _ _)
    obtain ⟨b, rfl⟩ := (hS n y).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim a b]

end FiniteType

variable {n N : ℕ} {M : Type u} [TopologicalSpace M] {f : C(M, ℝ)}

/-- The interiors of the two pieces of a collar-gluing cover the manifold. -/
theorem interior_union_interior_of_isCollarGluing (hf : IsCollarGluing n f) :
    interior (f ⁻¹' Ico (-1 : ℝ) 1) ∪ interior (f ⁻¹' Ioc (-1 : ℝ) 1) = univ := by
  rw [hf.isOpen_preimage_Ico.interior_eq, hf.isOpen_preimage_Ioc.interior_eq,
    hf.preimage_Ico_union_preimage_Ioc]

/-- The collar of a collar-gluing is the intersection of the two pieces. -/
theorem nonempty_homeomorph_inter_of_isCollarGluing (hf : IsCollarGluing n f) :
    Nonempty (↥(f ⁻¹' Ico (-1 : ℝ) 1 ∩ f ⁻¹' Ioc (-1 : ℝ) 1) ≃ₜ (f ⁻¹' {(0 : ℝ)}) × ℝ) := by
  rw [preimage_Ico_inter_preimage_Ioc]
  exact hf.nonempty_homeomorph_prod_real

/-- If the homology of a manifold with a collar-gluing and of its two pieces is of finite type,
then so is the homology of the collar. -/
theorem isHomologyFinite_collar (hf : IsCollarGluing n f) (h : IsHomologyFinite M N)
    (h₁ : IsHomologyFinite (f ⁻¹' Ico (-1 : ℝ) 1) N)
    (h₂ : IsHomologyFinite (f ⁻¹' Ioc (-1 : ℝ) 1) N) :
    IsHomologyFinite ((f ⁻¹' {(0 : ℝ)}) × ℝ) N :=
  (isHomologyFinite_inter_of_cover h (interior_union_interior_of_isCollarGluing hf) h₁
    h₂).of_homotopyEquiv (nonempty_homeomorph_inter_of_isCollarGluing hf).some.symm.toHomotopyEquiv

/-- The homology of a space glued from disks is finitely generated in every degree and zero in all
but finitely many degrees. -/
theorem IsGluedClass.exists_isHomologyFinite {P : ∀ (M : Type u) [TopologicalSpace M], Prop}
    (hP : IsGluedClass n P) (h : P M) : ∃ N, IsHomologyFinite M N := by
  refine hP.least (fun M _ => ∃ N, IsHomologyFinite M N) (fun M _ k e => ⟨1, ?_⟩)
    (fun M _ f hf ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ⟨N₀, h₀⟩ => ⟨max (max N₁ N₂) N₀ + 1, ?_⟩) M h
  · exact (isHomologyFinite_of_finite (X := ULift.{u} (Fin k))).prod_of_contractibleSpace
      (Y := EuclideanSpace ℝ (Fin n)) |>.1.of_homotopyEquiv
        (e.trans (Homeomorph.ulift.symm.prodCongr (Homeomorph.refl _))).toHomotopyEquiv
  · obtain ⟨e⟩ := nonempty_homeomorph_inter_of_isCollarGluing hf
    exact (IsHomologyFinite.of_cover _ _ (interior_union_interior_of_isCollarGluing hf)
      (h₁.mono (by simp)) (h₂.mono (by simp))
      ((h₀.mono (by simp)).of_homotopyEquiv e.toHomotopyEquiv)).1

end FurtherTheory.GluedManifold
