/-
Conformal blocks of a complex curve through the sections of its structure sheaf.
-/
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.RationalPoints

/-!
# Vacua of a curve as a scheme

Let `X` be a smooth projective connected curve over `ℂ` with distinct rational points and
uniformisers at them.  The conformal blocks of the Riemann surface of `X` with the coordinates of
the uniformisers are the linear forms killed by the Lie algebra valued functions regular off the
points, acting through their expansions.

## Main definitions

* `StackVerlinde.Bridge.puncture x`: the curve without a rational point.
* `StackVerlinde.Bridge.curveVacua ht ρ`: the vacua of a module at one point.

## Main results

* `StackVerlinde.Bridge.conformalRelations_eq_span_sections`: the relations at several points.
* `StackVerlinde.Bridge.curveVacuaEquiv`: the vacua are the conformal blocks.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet CurveField
open CurveField.Complex CFT LieAlgebra
open scoped TensorProduct

noncomputable section

namespace StackVerlinde.Bridge

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}

section Points

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)]

/-- **The relations of the conformal blocks** are those of the sections over the complement of the
points. -/
theorem conformalRelations_eq_span_sections {p : ι ↪ Surface (RationalFunctions X)}
    {π : ι → RationalFunctions X} {hπ : ∀ i, ord (p i).place (π i) = 1}
    {ε : ι → RationalFunctions X →+* LaurentSeries ℂ}
    (hε : ∀ i, IsExpansion (p i) (π i) (ε i)) {U : X.left.Opens} [Nonempty U]
    (hU : ∀ y : Surface (RationalFunctions X), (closedPoint y : X.left) ∈ U ↔ y ∉ Set.range p)
    (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)) :
    conformalRelations (insertionData p hπ) ρ = Submodule.span ℂ
      {w | ∃ (a : g) (s : Γ(X.left, U)) (v : ⨂[ℂ] i, H i),
        w = ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
          ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (ε i (toRational U s) ⊗ₜ a)))) v} := by
  rw [conformalRelations_eq_span hε]
  refine congrArg (Submodule.span ℂ) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨a, f, v, hf, rfl⟩
    obtain ⟨s, rfl⟩ := exists_toRational_eq fun y hy => hf y ((hU y).1 hy)
    exact ⟨a, s, v, rfl⟩
  · rintro ⟨a, s, v, rfl⟩
    exact ⟨a, _, v, fun y hy => toRational_mem ((hU y).2 hy) s, rfl⟩

end Points

variable (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X)

/-- The curve without a rational point. -/
def puncture : X.left.Opens :=
  ⟨{ratPointImage x}ᶜ, (isClosed_singleton_ratPointImage x).isOpen_compl⟩

/-- A place lies in the punctured curve unless it is the one of the point. -/
theorem closedPoint_mem_puncture_iff {y : Surface (RationalFunctions X)} :
    (closedPoint y : X.left) ∈ puncture x ↔ y ≠ ratPlace x := by
  refine not_congr ⟨fun h => ?_, fun h => h ▸ closedPoint_ratPlace x⟩
  refine (ClassicalLanglands.CurveBridge.placeEquiv X.hom).symm.injective (Subtype.ext ?_)
  exact (show (closedPoint y : X.left) = _ from h).trans (closedPoint_ratPlace x).symm

instance : Nonempty (puncture x) := by
  obtain ⟨y, hy⟩ := exists_ne (ratPlace x)
  exact ⟨⟨_, (closedPoint_mem_puncture_iff x).2 hy⟩⟩

variable {x} {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : AffineLaurent.LevelModule hκ hκs ℓ V)

/-- The action on a module at a rational point of a Lie algebra element times a function regular
off the point. -/
def sectionAction (a : g) (s : Γ(X.left, puncture x)) : Module.End ℂ V :=
  ρ.toLieHom (AffineLaurent.loop hκ hκs
    (ht.laurentExpansion (X.left.germToFunctionField (puncture x) s) ⊗ₜ a))

/-- The vacua of a module at a rational point of a curve: the linear forms killed by the functions
regular off the point. -/
def curveVacua : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {φ | ∀ a s v, φ (sectionAction ht ρ a s v) = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' h h' a s v := by rw [LinearMap.add_apply, h, h', add_zero]
  smul_mem' r φ h a s v := by rw [LinearMap.smul_apply, h, smul_zero]

/-- The Riemann surface of the curve with the coordinate of a uniformiser. -/
def pointInsertion : InsertionData (Surface (RationalFunctions X)) Unit :=
  insertionData (p := ⟨fun _ => ratPlace x, Function.injective_of_subsingleton _⟩)
    fun _ => ord_germToRational ht

/-- A map of tensor products with one factor. -/
theorem subsingletonEquiv_map (f : Unit → Module.End ℂ V) (v : ⨂[ℂ] _ : Unit, V) :
    PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => V) ()
        (PiTensorProduct.map f v) =
      f () (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => V) () v) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r m => simp
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]

/-- **The vacua are the conformal blocks** of the Riemann surface. -/
def curveVacuaEquiv :
    curveVacua ht ρ ≃ₗ[ℂ] conformalBlocks (pointInsertion ht) fun _ : Unit => ρ :=
  (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => V) ()).dualMap.submoduleMap
    (curveVacua ht ρ) |>.trans (LinearEquiv.ofEq _ _ (by
      set e := PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => V) () with he
      have hU : ∀ y : Surface (RationalFunctions X), (closedPoint y : X.left) ∈ puncture x ↔
          y ∉ Set.range fun _ : Unit => ratPlace x := fun y => by
        rw [closedPoint_mem_puncture_iff, Set.range_const, Set.mem_singleton_iff]
      ext ψ
      rw [conformalBlocks, pointInsertion, conformalRelations_eq_span_sections
        (fun _ => isExpansion_laurentExpansion ht) hU, Submodule.mem_dualAnnihilator]
      have hsum : ∀ (A : Module.End ℂ V) (v : ⨂[ℂ] _ : Unit, V),
          e (∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i A) v) =
            A (e v) := fun A v => by
        rw [Finset.univ_unique, Finset.sum_singleton, he, subsingletonEquiv_map]
        simp
      constructor
      · rintro ⟨φ, hφ, rfl⟩ w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨a, s, v, rfl⟩ := hw
          exact (congrArg φ (hsum _ v)).trans (hφ a s (e v))
        | zero => exact map_zero _
        | add w w' _ _ h h' => rw [map_add, h, h', add_zero]
        | smul r w _ h => rw [map_smul, h, smul_zero]
      · intro h
        refine ⟨e.symm.dualMap ψ, fun a s v => ?_, LinearMap.ext fun w => congrArg ψ
          (e.symm_apply_apply w)⟩
        have h1 := h _ (Submodule.subset_span ⟨a, s, e.symm v, rfl⟩)
        rw [← h1]
        refine congrArg ψ (e.symm_apply_eq.2 ?_)
        exact (congrArg _ (e.apply_symm_apply v)).symm.trans (hsum _ (e.symm v)).symm))

end StackVerlinde.Bridge
