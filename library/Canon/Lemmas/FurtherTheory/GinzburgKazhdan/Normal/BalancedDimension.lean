import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Constants
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.RegularDimension
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Sections

/-!
# Normality and dimension of the variety of balanced functions

Let `S` be an affine subspace of the dual of the Lie algebra of a connected group `G` such that all
centralisers of the members of `S` have the same dimension.  The balanced functions on `G^α × S` are
the constants of derivations along the sections of the centralisers.  So they form a normal domain,
and its dimension is bounded.

## Main results

* `FurtherTheory.GinzburgKazhdan.isIntegrallyClosed_balancedFunctions`: normality.
* `FurtherTheory.GinzburgKazhdan.ringKrullDim_balancedFunctions_add_le`: the bound.
-/

noncomputable section

open HopfAlgebra Matrix Module TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions] (α : Type) [DecidableEq α]

/-- The inclusion of the balanced functions. -/
def balancedInclusion (S : Set (Module.Dual ℂ G.LieAlg)) :
    balancedFunctions S α →ₐ[ℂ] regularFunctions S α :=
  Subalgebra.inclusion fun _ h ↦ h.1

/-- The inclusion is injective. -/
theorem balancedInclusion_injective (S : Set (Module.Dual ℂ G.LieAlg)) :
    Function.Injective (balancedInclusion α S) :=
  Subalgebra.inclusion_injective _

variable {S : Set (Module.Dual ℂ G.LieAlg)} {r : ℕ} {α}

/-- A balanced function is killed by the differences of the derivations by a section of the
centralisers along two factors. -/
theorem sectionDerivation_balancedInclusion {y : SliceRing S ⊗[ℂ] G.LieAlg}
    (hy : y ∈ centraliserSections S) (a b : α) (F : balancedFunctions S α) :
    sectionDerivation a y (balancedInclusion α S F) =
      sectionDerivation b y (balancedInclusion α S F) := by
  refine Subtype.ext (funext₂ fun g s ↦ ?_)
  rw [coe_sectionDerivation_apply, coe_sectionDerivation_apply]
  exact F.2.2 s _ (hy s) g a b

/-- The derivative at the unit of a function on a factor. -/
theorem legDerivative_legInclusion_one (x : G.LieAlg) (a b : α) (f : G.functions) (s : S) :
    legDerivative x a (legInclusion S b f).1 1 s =
      if a = b then PointDerivation.toForm ℂ G.functions x f else 0 := by
  split_ifs with h
  · subst h
    exact legDerivative_eq (fun h ↦ by simp) x
  · exact legDerivative_eq_zero (fun h' ↦ by simp [Pi.mulSingle_eq_of_ne (Ne.symm h)]) _

variable [ConnectedSpace (PrimeSpectrum G.functions)] [Finite α] (C : SliceCoordinates S r)

include C in
/-- The balanced functions form a domain. -/
theorem isDomain_balancedFunctions : IsDomain (balancedFunctions S α) :=
  have := isDomain_regularFunctions (α := α) C
  (balancedInclusion_injective α S).isDomain (balancedInclusion α S)

variable {d : ℕ} (hd : ∀ s ∈ S, finrank ℂ (centraliser s) = d)

include C hd in
/-- **Normality**: the balanced functions are integrally closed. -/
theorem isIntegrallyClosed_balancedFunctions : IsIntegrallyClosed (balancedFunctions S α) := by
  have := isDomain_regularFunctions (α := α) C
  have := isIntegrallyClosed_regularFunctions (α := α) C
  have := isDomain_balancedFunctions (α := α) C
  refine isIntegrallyClosed_of_forall_eq_zero (k := ℂ) (balancedInclusion α S).toRingHom
    (balancedInclusion_injective α S)
    (fun p : centraliserSections S × α × α ↦
      sectionDerivation p.2.1 p.1.1 - sectionDerivation p.2.2 p.1.1)
    (fun p F ↦ ?_) fun F hF ↦ ⟨⟨F.1, F.2, fun s x hx g a b ↦ ?_⟩, rfl⟩
  · rw [Derivation.sub_apply, sub_eq_zero]
    exact sectionDerivation_balancedInclusion p.1.2 _ _ F
  · obtain ⟨y, hy, rfl⟩ := exists_mem_centraliserSections C hd s hx
    have h := hF (⟨y, hy⟩, a, b)
    rw [Derivation.sub_apply, sub_eq_zero] at h
    rw [← coe_sectionDerivation_apply, ← coe_sectionDerivation_apply]
    exact congrFun (congrFun (congrArg Subtype.val h) g) s

include C hd in
/-- **The bound of the dimension.** -/
theorem ringKrullDim_balancedFunctions_add_le [Nonempty α]
    [Algebra.FiniteType ℂ (balancedFunctions S α)] :
    ringKrullDim (balancedFunctions S α) + ((Nat.card α - 1) * d : ℕ) ≤
      (Nat.card α * finrank ℂ G.LieAlg + r : ℕ) := by
  refine le_trans ?_ (ringKrullDim_regularFunctions_le (α := α) C)
  have := isDomain_regularFunctions (α := α) C
  have := finiteType_regularFunctions (S := S) (α := α)
  have := isDomain_balancedFunctions (α := α) C
  have := Fintype.ofFinite α
  obtain ⟨c⟩ := ‹Nonempty α›
  let s : S := C.equiv.symm 0
  let x : Basis (Fin d) ℂ (centraliser s.1) := finBasisOfFinrankEq ℂ _ (hd s.1 s.2)
  choose y hy hyx using fun i ↦ exists_mem_centraliserSections C hd s (x i).2
  choose l hl using fun j ↦ (x.coord j).exists_extend
  choose f hf using fun j ↦ PointDerivation.exists_toForm_eq (l j)
  have hxf : ∀ i j, PointDerivation.toForm ℂ G.functions (x i) (f j) = if i = j then 1 else 0 := by
    intro i j
    have h := LinearMap.congr_fun (hl j) (x i)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, x.coord_apply, x.repr_self,
      Finsupp.single_apply] at h
    rw [hf, h]
  have hcard : Fintype.card ({a // a ≠ c} × Fin d) = (Nat.card α - 1) * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Nat.card_eq_fintype_card]
  have h := ringKrullDim_add_le_of_det_ne_zero (balancedInclusion α S)
    (balancedInclusion_injective α S)
    (fun p : {a // a ≠ c} × Fin d ↦ sectionDerivation p.1.1 (y p.2) - sectionDerivation c (y p.2))
    (fun p F ↦ by
      rw [Derivation.sub_apply, sub_eq_zero]
      exact sectionDerivation_balancedInclusion (hy _) _ _ F)
    (fun p ↦ legInclusion S p.1.1 (f p.2)) fun h0 ↦ ?_
  · rwa [hcard] at h
  · let ev : regularFunctions S α →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ _ s).comp ((Pi.evalAlgHom ℂ _ 1).comp (regularFunctions S α).val)
    have h1 := congrArg ev h0
    rw [map_zero, AlgHom.map_det] at h1
    refine one_ne_zero (α := ℂ) (h1 ▸ ?_)
    rw [← Matrix.det_one (n := {a // a ≠ c} × Fin d)]
    congr 1
    ext p q
    have h2 : ∀ a i, ev (sectionDerivation a (y i) (legInclusion S q.1.1 (f q.2))) =
        if a = q.1.1 ∧ i = q.2 then 1 else 0 := fun a i ↦ by
      refine (coe_sectionDerivation_apply a (y i) _ 1 s).trans ?_
      rw [hyx, legDerivative_legInclusion_one, hxf, ite_and]
    have h3 : ev ((sectionDerivation p.1.1 (y p.2) - sectionDerivation c (y p.2))
        (legInclusion S q.1.1 (f q.2))) =
          (1 : Matrix ({a // a ≠ c} × Fin d) ({a // a ≠ c} × Fin d) ℂ) p q := by
      have hc : ¬ (c = q.1.1 ∧ p.2 = q.2) := fun h ↦ q.1.2 h.1.symm
      rw [Derivation.sub_apply, map_sub, h2, h2, if_neg hc, sub_zero, Matrix.one_apply]
      simp only [Prod.ext_iff, Subtype.ext_iff]
    exact h3.symm

end FurtherTheory.GinzburgKazhdan
