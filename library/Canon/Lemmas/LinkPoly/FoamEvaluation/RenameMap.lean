/-
The isomorphism of state spaces of a renaming of webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRenamed
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamPairing
import Canon.LinkPoly.FoamEvaluation.FoamMap

/-!
# Renamed state spaces

When a bijection of the plane takes a web to another, a foam into the first web renamed is a slab
foam into the second, so its colour vector is that of a class there.  This gives an isomorphism of
the state spaces over the integers.  It keeps the degrees and commutes with the maps of any two
foams of which one is the other renamed.

* `GlFoam.renameMap`: the map, with `GlFoam.pairingWith_renameMap`.
* `GlFoam.renameEquiv`: the isomorphism, with `GlFoam.map_part_renameEquiv`.
* `GlFoam.foamMap_comp_renameEquiv`: it commutes with renamed foams.
-/

namespace GlFoam

open Triangulation FoamBetween

set_option maxSynthPendingDepth 3

variable {N : ℕ} {π : ℝ × ℝ ≃ ℝ × ℝ}

/-- A renamed slab foam has the weight degree of the slab foam. -/
theorem SlabFoam.HasWeightDegree.of_isRenamed {Γ Γ' Δ Δ' : PlaneWeb} {W : SlabFoam Γ Γ'}
    {W' : SlabFoam Δ Δ'} {d : ℤ} (hW : HasWeightDegree N W d)
    (h : IsRenamed π W.toDecoratedFoam W'.toDecoratedFoam) : HasWeightDegree N W' d := by
  obtain ⟨e, -, hnum⟩ := h
  intro y
  obtain ⟨x, rfl⟩ := (e.colouringEquiv N).surjective y
  obtain ⟨a, ha, he⟩ := hW x
  refine ⟨a, hnum N x ▸ ha, ?_⟩
  rw [← he]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [e.bichrome_colouringEquiv, e.eulerChar_map]

variable {Γ Γ' : PlaneWeb}

/-- A homogeneous foam into a dual web has its degree as weight degree. -/
theorem IsDualWeb.hasWeightDegree_lower (hΓ : IsDualWeb N Γ) (F : FoamBetween PlaneWeb.empty Γ)
    (hF : F.toDecoratedFoam.IsHomogeneous) :
    SlabFoam.HasWeightDegree N F.toSlab (F.toDecoratedFoam.degree N) := fun x => by
  let : Fintype (Facet F.vertex) := Fintype.ofFinite _
  refine ⟨_, F.toDecoratedFoam.numerator_isHomogeneous hF x, ?_⟩
  rw [sum_eulerChar_bichrome_of_top F x (hΓ.isFillable _ (F.isColouring_topPigments x))]
  simp only [DecoratedFoam.degree, finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.mul_sum]
  ring

/-- A homogeneous foam out of a dual web has its degree as weight degree. -/
theorem IsDualWeb.hasWeightDegree_upper (hΓ : IsDualWeb N Γ) (G : FoamBetween Γ PlaneWeb.empty)
    (hG : G.toDecoratedFoam.IsHomogeneous) :
    SlabFoam.HasWeightDegree N G.toSlab (G.toDecoratedFoam.degree N) := fun z => by
  let : Fintype (Facet G.vertex) := Fintype.ofFinite _
  refine ⟨_, G.toDecoratedFoam.numerator_isHomogeneous hG z, ?_⟩
  rw [sum_eulerChar_bichrome_of_bottom G z (hΓ.isFillable _ (G.isColouring_bottomPigments z))]
  simp only [DecoratedFoam.degree, finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.mul_sum]
  ring

/-- The value of a closed slab foam has its weight degree. -/
theorem SlabFoam.isSymDegree_integralValue {K : SlabFoam PlaneWeb.empty PlaneWeb.empty} {d : ℤ}
    (hK : HasWeightDegree N K d) : IsSymDegree (K.toDecoratedFoam.integralValue N) d := by
  intro s hs
  have hdeg : ∀ c : Colouring N K.toFoam, ∃ m,
      2 * m = d ∧ HasDegree (K.toDecoratedFoam.colourValue c) m := by
    intro c
    obtain ⟨a, ha, he⟩ := hK c
    obtain ⟨m, hm, hmw⟩ := c.hasDegree_colourWeight (isClosed_of_empty K)
    refine ⟨a + m, by linarith, ?_⟩
    rw [DecoratedFoam.colourValue_eq]
    exact (hasDegree_algebraMap ha).mul hmw
  have hp := K.toDecoratedFoam.algebraMap_integralValue N (isClosed_of_empty K)
  rcases isEmpty_or_nonempty (Colouring N K.toFoam) with hC | ⟨⟨c₀⟩⟩
  · rw [show K.evaluation N = 0 by
      unfold DecoratedFoam.evaluation; rw [Finset.univ_eq_empty, Finset.sum_empty]] at hp
    rw [IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) (hp.trans (map_zero _).symm),
      MvPolynomial.support_zero] at hs
    exact absurd hs (Finset.notMem_empty s)
  obtain ⟨m, hm, -⟩ := hdeg c₀
  have key : HasDegree (K.evaluation N) m := HasDegree.sum _ fun c _ => by
    obtain ⟨m', hm', hc⟩ := hdeg c
    rwa [show m = m' by omega]
  rw [← hp] at key
  rw [key.degree_eq_of_mem_support hs, hm]

/-- Pairing with a foam after the map of a foam is pairing with their stack. -/
theorem StateSpace.pairingWith_foamMap {k : Type} [CommRing k] (W : FoamBetween Γ Γ')
    (G : FoamBetween Γ' PlaneWeb.empty) (x : StateSpace N k Γ) :
    StateSpace.pairingWith N k G (StateSpace.foamMap N k W x) =
      StateSpace.pairingWith N k (W.stack G) x := by
  refine LinearMap.congr_fun (StateSpace.linearMap_ext
    (f := (StateSpace.pairingWith N k G).comp (StateSpace.foamMap N k W))
    (g := StateSpace.pairingWith N k (W.stack G)) fun F => ?_) x
  rw [LinearMap.comp_apply, StateSpace.foamMap_foamClass, StateSpace.pairingWith_foamClass,
    StateSpace.pairingWith_foamClass, polynomialValue_stack_assoc]

section Map

variable (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') (h : PlaneWeb.IsRenaming π Γ Γ')

/-- A foam into a web as a slab foam into the renamed web. -/
noncomputable def renameInto (F : FoamBetween PlaneWeb.empty Γ) :
    SlabFoam PlaneWeb.empty Γ' :=
  F.toSlab.rename (PlaneWeb.isRenaming_empty π) h

/-- A foam out of the renamed web as a slab foam out of the web. -/
noncomputable def renameOut (G : FoamBetween Γ' PlaneWeb.empty) : SlabFoam Γ PlaneWeb.empty :=
  G.toSlab.rename h.symm (PlaneWeb.isRenaming_empty π.symm)

/-- A foam into the web and one renamed out of it stack to the value of the renamed stack. -/
theorem integralValue_renameInto (N : ℕ) (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ' PlaneWeb.empty) :
    ((renameInto h F).stack G.toSlab).toDecoratedFoam.integralValue N =
      (F.toSlab.stack (renameOut h G)).toDecoratedFoam.integralValue N :=
  IsRenamed.integralValue_eq (π := π)
    (SlabFoam.isRenamed_stack (F := F.toSlab) (G := renameOut h G) (F' := renameInto h F)
      (G' := G.toSlab) (isRenamed_mapVertices _) (isRenamed_mapVertices_symm _))
    N (SlabFoam.isClosed_of_empty _)

/-- The map on combinations of foams. -/
noncomputable def renameCombination :
    (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℤ) →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' :=
  Finsupp.linearCombination (SymPoly N ℤ) fun F =>
    classOfVector N Γ' ⟨_, hΓ'.colourVector_mem (renameInto h F)⟩

include hΓ in
/-- The renamed combination pairs as the combination does with the foam renamed. -/
theorem pairingWith_renameCombination (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℤ)
    (G : FoamBetween Γ' PlaneWeb.empty) :
    algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (StateSpace.pairingWith N ℤ G (renameCombination hΓ' h u)) =
      vectorOfCombination N Γ u ⬝ᵥ SlabFoam.colourCovector N (renameOut h G) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, map_add, add_dotProduct]
  | single F p =>
    rw [renameCombination, Finsupp.linearCombination_single, map_smul, smul_eq_mul, map_mul,
      pairingWith_classOfVector, vectorOfCombination, Finsupp.linearCombination_single,
      smul_dotProduct, Algebra.smul_def, ← SlabFoam.colourCovector_toSlab,
      ← hΓ'.algebraMap_integralValue_stack, integralValue_renameInto,
      hΓ.algebraMap_integralValue_stack, SlabFoam.colourVector_toSlab]

/-- The map of state spaces of a renaming of webs. -/
noncomputable def renameMap : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' :=
  Submodule.liftQ _ (renameCombination hΓ' h) fun u hu => by
    have h0 : vectorOfCombination N Γ u = 0 :=
      hΓ.separate _ (range_vectorOfCombination.le (LinearMap.mem_range_self _ u)) fun G => by
        rw [← algebraMap_pairingWith_mk,
          (Submodule.Quotient.mk_eq_zero _).2 hu, map_zero, map_zero]
    refine LinearMap.mem_ker.2 (StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_)
    refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) ?_)
    show algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) _ = _
    rw [pairingWith_renameCombination hΓ, h0, zero_dotProduct, ZeroMemClass.coe_zero, map_zero]

/-- The map on the class of a foam is the class of the renamed foam's vector. -/
theorem renameMap_foamClass (F : FoamBetween PlaneWeb.empty Γ) :
    renameMap hΓ hΓ' h (StateSpace.foamClass N ℤ F) =
      classOfVector N Γ' ⟨_, hΓ'.colourVector_mem (renameInto h F)⟩ := by
  show renameCombination hΓ' h (Finsupp.single F 1) = _
  rw [renameCombination, Finsupp.linearCombination_single, one_smul]

/-- **The defining property.**  A class of the web pairs with the renamed foam as the renamed
class does with the foam. -/
theorem pairingWith_renameMap (x : colourLattice N Γ) (G : FoamBetween Γ' PlaneWeb.empty) :
    algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (StateSpace.pairingWith N ℤ G (renameMap hΓ hΓ' h (classOfVector N Γ x))) =
      x.1 ⬝ᵥ SlabFoam.colourCovector N (renameOut h G) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨u, rfl⟩ := range_vectorOfCombination.ge hx
  rw [classOfVector_vectorOfCombination]
  exact pairingWith_renameCombination hΓ hΓ' h u G

/-- The renamed class of a foam pairs with a foam to the value of the renamed stack. -/
theorem pairingWith_renameMap_foamClass (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ' PlaneWeb.empty) :
    StateSpace.pairingWith N ℤ G (renameMap hΓ hΓ' h (StateSpace.foamClass N ℤ F)) =
      ((renameInto h F).stack G.toSlab).toDecoratedFoam.integralValue N := by
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) ?_)
  show algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) _ =
    algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) _
  rw [renameMap_foamClass, pairingWith_classOfVector, hΓ'.algebraMap_integralValue_stack,
    SlabFoam.colourCovector_toSlab]

/-- Renaming there and back is the identity. -/
theorem renameMap_renameMap (x : StateSpace N ℤ Γ) :
    renameMap hΓ' hΓ h.symm (renameMap hΓ hΓ' h x) = x := by
  refine LinearMap.congr_fun (StateSpace.linearMap_ext
    (f := (renameMap hΓ' hΓ h.symm).comp (renameMap hΓ hΓ' h)) (g := LinearMap.id) fun F => ?_) x
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← sub_eq_zero]
  refine StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_
  rw [map_sub, sub_eq_zero]
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) ?_)
  show algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) _ =
    algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) _
  rw [renameMap_foamClass, pairingWith_renameMap, ← hΓ'.algebraMap_integralValue_stack]
  refine congrArg _ ?_
  refine Eq.trans (IsRenamed.integralValue_eq (π := π)
    (SlabFoam.isRenamed_stack (F := F.toSlab) (G := G.toSlab) (F' := renameInto h F)
      (G' := renameOut h.symm G) (isRenamed_mapVertices _) (isRenamed_mapVertices _))
    N (SlabFoam.isClosed_of_empty _)) ?_
  rw [StateSpace.pairingWith_foamClass]
  exact Subtype.ext (by
    rw [← SlabFoam.toSlab_stack]
    show _ = MvPolynomial.map (Int.castRingHom ℤ) _
    rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _, MvPolynomial.map_id])

/-- The renaming keeps the degree of a class. -/
theorem renameMap_mem_part {j : ℤ} {x : StateSpace N ℤ Γ} (hx : x ∈ StateSpace.part N ℤ Γ j) :
    renameMap hΓ hΓ' h x ∈ StateSpace.part N ℤ Γ' j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    rw [map_smul, show 2 * (n : ℤ) + F.toDecoratedFoam.degree N =
      F.toDecoratedFoam.degree N + 2 * n by ring]
    refine StateSpace.smul_mem_part N ℤ hp (StateSpace.mem_part_of_pairing fun G hG => ?_)
    rw [pairingWith_renameMap_foamClass]
    refine SlabFoam.isSymDegree_integralValue (SlabFoam.HasWeightDegree.stack ?_ ?_)
    · exact (hΓ.hasWeightDegree_lower F hF).of_isRenamed (isRenamed_mapVertices _)
    · exact hΓ'.hasWeightDegree_upper G hG
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

/-- The isomorphism of state spaces of a renaming. -/
noncomputable def renameEquiv : StateSpace N ℤ Γ ≃ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' :=
  LinearEquiv.ofLinearMap (renameMap hΓ hΓ' h) (renameMap hΓ' hΓ h.symm)
    (LinearMap.ext fun x => renameMap_renameMap hΓ' hΓ h.symm x)
    (LinearMap.ext fun x => renameMap_renameMap hΓ hΓ' h x)

/-- The isomorphism takes each part onto the part of the same degree. -/
theorem map_part_renameEquiv (j : ℤ) :
    (StateSpace.part N ℤ Γ j).map ((renameEquiv hΓ hΓ' h).toLinearMap.restrictScalars ℤ) =
      StateSpace.part N ℤ Γ' j := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => renameMap_mem_part hΓ hΓ' h hx)
    fun y hy => ⟨(renameEquiv hΓ hΓ' h).symm y, renameMap_mem_part hΓ' hΓ h.symm hy,
      (renameEquiv hΓ hΓ' h).apply_symm_apply y⟩

end Map

/-- **Naturality.**  The isomorphisms commute with the maps of a foam and of a foam that it is
renamed into. -/
theorem foamMap_comp_renameEquiv {Δ₀ Δ₁ : PlaneWeb} (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ')
    (hΔ₀ : IsDualWeb N Δ₀) (hΔ₁ : IsDualWeb N Δ₁) (h₀ : PlaneWeb.IsRenaming π Γ Δ₀)
    (h₁ : PlaneWeb.IsRenaming π Γ' Δ₁) (W : FoamBetween Γ Γ') (W' : FoamBetween Δ₀ Δ₁)
    (hW : IsRenamed π W.toDecoratedFoam W'.toDecoratedFoam) :
    (StateSpace.foamMap N ℤ W').comp (renameEquiv hΓ hΔ₀ h₀).toLinearMap =
      (renameEquiv hΓ' hΔ₁ h₁).toLinearMap.comp (StateSpace.foamMap N ℤ W) := by
  refine StateSpace.linearMap_ext fun F => ?_
  rw [← sub_eq_zero]
  refine StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_
  rw [map_sub, sub_eq_zero]
  show StateSpace.pairingWith N ℤ G (StateSpace.foamMap N ℤ W'
      (renameMap hΓ hΔ₀ h₀ (StateSpace.foamClass N ℤ F))) =
    StateSpace.pairingWith N ℤ G (renameMap hΓ' hΔ₁ h₁
      (StateSpace.foamMap N ℤ W (StateSpace.foamClass N ℤ F)))
  rw [StateSpace.pairingWith_foamMap, StateSpace.foamMap_foamClass,
    pairingWith_renameMap_foamClass, pairingWith_renameMap_foamClass,
    integralValue_renameInto h₁, SlabFoam.toSlab_stack, SlabFoam.toSlab_stack,
    SlabFoam.integralValue_stack_assoc _ _ N (SlabFoam.isClosed_of_empty _)]
  exact IsRenamed.integralValue_eq (π := π)
    (SlabFoam.isRenamed_stack (F := F.toSlab.stack W.toSlab) (G := renameOut h₁ G)
      (F' := (renameInto h₀ F).stack W'.toSlab) (G' := G.toSlab)
      (SlabFoam.isRenamed_stack (F := F.toSlab) (G := W.toSlab) (F' := renameInto h₀ F)
        (G' := W'.toSlab) (isRenamed_mapVertices _) hW)
      (isRenamed_mapVertices_symm _)) N (SlabFoam.isClosed_of_empty _)

end GlFoam
