/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointWeights
import Canon.Lemmas.KTheory.FHT.VertexExtension
import Canon.Lemmas.KTheory.FHT.WallAction

/-!
# The groups of a point of the alcove

A twisting of a level, over a point of a face of the alcove and for a group mapped onto the
centraliser of a point `x` of the alcove, has in even degree the twisted classes of the extension
of a frame.  Their weights, along the splitting class of the field over the Cartan algebra, give
an injective map to the functions on the weights whose image is the invariants of the reflections
in the walls through `x` at the level.  For a point `x` with no walls the group is the torus and
every function occurs.

## Main results

* `LieStrata.IsFactorFrame.exists_isComponentExtension`: the extension of a frame.
* `LieStrata.IsFactorFrame.exists_mem_twistedClasses_iff`: the weights that occur.
* `LieStrata.IsFactorFrame.exists_pointWeights`: the map on the groups of the point.
* `LieStrata.IsFactorFrame.pointWeights_suspendedRestrict`: it commutes with the change of group.
-/

noncomputable section

open Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator ZeroAtInfty

namespace KTheory

/-- A twisted class has the character of an integral combination of twisted representations. -/
theorem exists_character_eq_sum {E M : Type*} [Group E] [TopologicalSpace E] [Group M]
    {q : E →* M} {χ : E → ℂ} {y : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))}
    (hy : y ∈ twistedClasses q χ) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (ρ : ∀ i, E →* Matrix (Fin (d i)) (Fin (d i)) ℂ) (a : Fin N → ℤ),
      (∀ i, Continuous (ρ i) ∧ ∀ e, q e = 1 → ρ i e = χ e • 1) ∧
        ∀ e, equivariantK0.character e y = ∑ i, (a i : ℂ) * Matrix.trace (ρ i e) := by
  suffices h : ∃ (κ : Type) (_ : Fintype κ) (d : κ → ℕ)
      (ρ : ∀ i, E →* Matrix (Fin (d i)) (Fin (d i)) ℂ) (a : κ → ℤ),
      (∀ i, Continuous (ρ i) ∧ ∀ e, q e = 1 → ρ i e = χ e • 1) ∧
        ∀ e, equivariantK0.character e y = ∑ i, (a i : ℂ) * Matrix.trace (ρ i e) by
    obtain ⟨κ, hκ, d, ρ, a, hρ, hc⟩ := h
    exact ⟨_, fun i => d ((Fintype.equivFin κ).symm i), fun i => ρ _,
      fun i => a ((Fintype.equivFin κ).symm i), fun i => hρ _,
      fun e => (hc e).trans ((Fintype.equivFin κ).symm.sum_comp _).symm⟩
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, ρ, hρ, htw, rfl⟩ := hy
    exact ⟨Fin 1, inferInstance, fun _ => r, fun _ => ρ, fun _ => 1, fun _ => ⟨hρ, htw⟩,
      fun e => by simp [equivariantK0.character_idemClass_one hρ]⟩
  | zero => exact ⟨Fin 0, inferInstance, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun e => by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨κ, hκ, d, ρ, a, hρ, hc⟩ := hy
    obtain ⟨κ', hκ', d', ρ', a', hρ', hc'⟩ := hy'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim d d', fun i => match i with
      | .inl i => ρ i
      | .inr i => ρ' i, Sum.elim a a', fun i => ?_, fun e => ?_⟩
    · cases i with
      | inl i => exact hρ i
      | inr i => exact hρ' i
    · rw [map_add, hc, hc', Fintype.sum_sum_type]
      rfl
  | neg y _ hy =>
    obtain ⟨κ, hκ, d, ρ, a, hρ, hc⟩ := hy
    exact ⟨κ, hκ, d, ρ, -a, hρ, fun e => by simp [hc]⟩

end KTheory

namespace LieStrata

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L}

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] in
/-- Weights of the torus from tuples of weights of the factors, and back. -/
theorem mapDomain_uncurry_curry (g : ((Σ j, I j) → ℤ) →₀ ℤ) :
    (g.mapDomain Sigma.curry).mapDomain (Sigma.uncurry (γ := fun j (_ : I j) => ℤ)) = g := by
  rw [← Finsupp.mapDomain_comp, show Sigma.uncurry ∘ Sigma.curry = id from funext fun μ => rfl,
    Finsupp.mapDomain_id]

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] in
/-- Tuples of weights of the factors are determined by the weight of the torus. -/
theorem mapDomain_uncurry_injective :
    Function.Injective (Finsupp.mapDomain (M := ℤ)
      (Sigma.uncurry (γ := fun j (_ : I j) => ℤ))) :=
  Finsupp.mapDomain_injective fun _ _ h => funext fun j => funext fun i => congrFun h ⟨j, i⟩

namespace IsFactorFrame

variable (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)

include h

/-- **The centraliser of a point with no walls is the torus.** -/
theorem mem_faceGroup_iff_of_wallSet_eq_empty {x : (Σ j, I j) → ℝ}
    (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) (hw : wallSet C x = ∅) {g : G} :
    g ∈ h.toIsCompactFrame.faceGroup x ↔ ∃ z, h.toIsCompactFrame.torusElement z = g := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  refine ⟨fun hg => ?_, fun ⟨z, hz⟩ => hz ▸ ?_⟩
  · let T : Submonoid (Matrix n n ℂ) :=
      { carrier := Set.range (torusPoint B φ)
        one_mem' := ⟨0, IsCompactFrame.torusPoint_zero⟩
        mul_mem' := by
          rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
          exact ⟨z + z', h.toIsCompactFrame.torusPoint_add z z'⟩ }
    have hT : IsClosed (T : Set (Matrix n n ℂ)) := by
      have heq : Set.range (torusPoint B φ) = torusPoint B φ ''
          (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
        refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
        rintro _ ⟨z, rfl⟩
        refine ⟨fun i => Int.fract (z i),
          fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
        conv_rhs => rw [show z = (fun i => Int.fract (z i)) + fun i => (⌊z i⌋ : ℝ) from
          funext fun i => (Int.fract_add_floor _).symm, h.toIsCompactFrame.torusPoint_add,
          (h.toIsCompactFrame.torusPoint_eq_one_iff _).2 fun i => ⟨_, rfl⟩, mul_one]
      show IsClosed (Set.range (torusPoint B φ))
      rw [heq]
      exact ((isCompact_univ_pi fun _ => isCompact_Icc).image
        IsCompactFrame.continuous_torusPoint).isClosed
    have hle : centralizerComponent φ θ (torusPoint B φ x) ≤ T := by
      refine Submonoid.topologicalClosure_minimal _ ((Submonoid.closure_le).2 ?_) hT
      rintro _ ⟨y, hy, hc, rfl⟩
      -- no root is integral at the point, so the vector lies in the Cartan subalgebra
      have hc' := h.toIsCompactFrame.mem_biSup_weightSpace_of_commute hc
      have hyH : y ∈ H := by
        refine (LieSubalgebra.mem_toSubmodule H).1 
          ((iSup₂_le (a := H.toSubmodule) fun β hβ => ?_ : _ ≤ H.toSubmodule) hc')
        rcases eq_or_ne β 0 with rfl | h0
        · exact B.weightSpace_zero.le
        refine le_of_eq_of_le ?_ bot_le
        by_contra hne
        obtain ⟨k, hk⟩ := hβ
        have hmem : rootForm B β ∈ rootForms B := mem_rootForms.2 ⟨β, h0, hne, rfl⟩
        have h2 := h.apply_eq_mul hmem hx hk
          (y := h.toIsCompactFrame.alcoveSystem.coroot (rootForm B β)) (c := 0)
          fun w hw' => absurd hw' (by rw [hw]; exact Finset.notMem_empty w)
        rw [h.toIsCompactFrame.alcoveSystem.apply_coroot _ hmem, zero_mul] at h2
        norm_num at h2
      obtain ⟨z, hz⟩ := h.toIsCompactFrame.exists_torusDir_eq hyH hy
      exact ⟨z, congrArg NormedSpace.exp hz.symm⟩
    obtain ⟨z, hz⟩ := hle hg
    exact ⟨z, toMatrix_injective ((h.toIsCompactFrame.toMatrix_torusElement z).trans hz)⟩
  · show toMatrix G (h.toIsCompactFrame.torusElement z) ∈
      centralizerComponent φ θ (torusPoint B φ x)
    rw [h.toIsCompactFrame.toMatrix_torusElement]
    exact h.toIsCompactFrame.torusPoint_mem_centralizerComponent x z

variable {Γ X₀ P₀ K P : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TopologicalSpace X₀] [Subsingleton X₀] [MulAction Γ X₀] [ContinuousSMul Γ X₀]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P₀] [MulAction Γ P₀] [TopologicalSpace P] [MulAction G P]
  {τ₀ : CompactOperatorBundle Γ X₀ K P₀} {τ : CompactOperatorBundle G (Conjugation G) K P}
  {inc : Γ →* G} {F : P₀ → P} {x z : (Σ j, I j) → ℝ}
  (hF : IsPointMap τ₀ τ inc F (Conjugation.mk (h.toIsCompactFrame.torusElement z)))
  (hinc : Set.range inc = h.toIsCompactFrame.faceGroup x) (p₀ : P₀)

include hinc

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Γ] [DecidableEq J]
  [∀ j, DecidableEq (I j)] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus lies in the image of the group. -/
theorem torusElement_mem_range (y : (Σ j, I j) → ℝ) :
    h.toIsCompactFrame.torusElement y ∈ Set.range inc := by
  rw [hinc]
  show toMatrix G (h.toIsCompactFrame.torusElement y) ∈ centralizerComponent φ θ (torusPoint B φ x)
  rw [h.toIsCompactFrame.toMatrix_torusElement]
  exact h.toIsCompactFrame.torusPoint_mem_centralizerComponent x y

include hF

omit [DecidableEq J] [∀ j, DecidableEq (I j)] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **The extension of a frame over the point is an extension of the component of the
centraliser**, with the scalars of the kernel as twist. -/
theorem exists_isComponentExtension :
    ∃ (d : ℕ) (_ : Nonempty (Fin d))
      (W : τ₀.FrameExtension p₀ →* Matrix (Fin d) (Fin d) ℂ),
      IsComponentExtension B φ θ x
        ((Matrix.unitaryGroup n ℂ).subtype.comp
          (G.subtype.comp (inc.comp (τ₀.frameHom p₀))))
        (τ₀.frameScalar p₀) W := by
  classical
  have hM := τ₀.isCompactOperatorModel p₀
  obtain ⟨V⟩ := hM.nonempty_nonzeroInvariant
  refine ⟨V.1.dim, inferInstance, V.1.matrixRep, ?_, ?_,
    (hM.isTwistedExtension_matrixRep V.1).continuous_rep, fun k hk => ?_, fun k hk hW => ?_⟩
  · exact continuous_subtype_val.comp (continuous_subtype_val.comp
      (hF.continuous_inc.comp (τ₀.continuous_frameHom p₀)))
  · ext M
    constructor
    · rintro ⟨e, rfl⟩
      have h1 : inc (τ₀.frameHom p₀ e) ∈ Set.range inc := ⟨_, rfl⟩
      rw [hinc] at h1
      exact h1
    · intro hM'
      obtain ⟨g, rfl⟩ :=
        exists_toMatrix_eq (h.toIsCompactFrame.centralizerComponent_le _ hM')
      obtain ⟨γ, hγ⟩ : g ∈ Set.range inc := hinc.symm ▸ hM'
      obtain ⟨e, he⟩ := τ₀.surjective_frameHom p₀ (fun _ => Subsingleton.elim _ _) γ
      exact ⟨e, by rw [← hγ, ← he]; rfl⟩
  · have hk' : τ₀.frameHom p₀ k = 1 := hF.injective_inc
      ((toMatrix_injective (G := G)
        (show toMatrix G (inc (τ₀.frameHom p₀ k)) = toMatrix G 1 from hk)).trans inc.map_one.symm)
    rw [FiniteInvariant.matrixRep_apply, τ₀.frameRep_eq_frameScalar_smul_one p₀ hk']
    ext i j
    simp [inner_smul_right, V.1.inner_vec, Matrix.one_apply]
  · have hk' : τ₀.frameHom p₀ k = 1 := hF.injective_inc
      ((toMatrix_injective (G := G)
        (show toMatrix G (inc (τ₀.frameHom p₀ k)) = toMatrix G 1 from hk)).trans inc.map_one.symm)
    have hs := τ₀.frameRep_eq_frameScalar_smul_one p₀ hk'
    refine τ₀.frameExtension_ext p₀ (hk'.trans (map_one _).symm) ?_
    obtain ⟨i⟩ : Nonempty (Fin V.1.dim) := inferInstance
    have h1 := congrFun (congrFun hW i) i
    rw [FiniteInvariant.matrixRep_apply, FiniteInvariant.coeff_apply, hs, FunLike.coe_smul,
      Pi.smul_apply, one_apply_eq_self, inner_smul_right, V.1.inner_vec, if_pos rfl, mul_one,
      Matrix.one_apply_eq] at h1
    rw [hs, h1, one_smul, map_one]

variable (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) (hxz : wallSet C x ⊆ wallSet C z)
  {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)
  {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
  (hℓ : ∀ y, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
    (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single y s)))
    fun y' => (ℓ y y' : ℝ))
  {k : J → ℤ} (hk : ∀ j, ∑ y, wallCoroot C ⟨j, none⟩ y • ℓ y =
    Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0)

include hx hxz hΛ hΛ₀ hℓ hk

omit hinc in
/-- **A lift of the reflection in a wall through the point** moves the weights by the wall map at
the level. -/
theorem exists_wall_lift [T2Space Γ] {p : τ₀.FrameExtension p₀ →* Matrix n n ℂ}
    (hp : ∀ e, p e = toMatrix G (inc (τ₀.frameHom p₀ e))) {d : ℕ} [Nonempty (Fin d)]
    {W : τ₀.FrameExtension p₀ →* Matrix (Fin d) (Fin d) ℂ}
    (hE : IsComponentExtension B φ θ x p (τ₀.frameScalar p₀) W)
    {S : τ.TorusSplitting h.toIsCompactFrame.torusElement} (hSC : S.toClass = Λ z)
    (hS : S.frame = F p₀) {s : ((Σ j, I j) → ℝ) → τ₀.FrameExtension p₀}
    (hsec : IsTorusSection B φ p s)
    (hs : ∀ y, inc (τ₀.frameHom p₀ (s y)) = h.toIsCompactFrame.torusElement y ∧
      τ₀.frameRep p₀ (s y) = (S.rep y : K →L[ℂ] K))
    {w : Σ j, Option (I j)} (hw : w ∈ wallSet C x) :
    ∃ m : τ₀.FrameExtension p₀,
      (∀ y, p m * torusDir B φ y * (p m).adjugate = torusDir B φ
        (reflection (h.toIsCompactFrame.alcoveSystem.apply_coroot _
          (h.wallForm_mem_rootForms w)) y)) ∧
      ∀ μ, ∀ t t' : h.toIsCompactFrame.torusLifts p, m * t * m⁻¹ = t' →
        h.toIsCompactFrame.weightHom hE hsec
            (Sigma.uncurry (productWallMap C k w (Sigma.curry μ))) t =
          h.toIsCompactFrame.weightHom hE hsec μ t' := by
  have hker : ∀ e, p e = 1 ↔ τ₀.frameHom p₀ e = 1 := fun e => by
    refine ⟨fun he => hF.injective_inc
      ((toMatrix_injective (G := G) (((hp e).symm.trans he).trans rfl)).trans
        inc.map_one.symm), fun he => ?_⟩
    rw [hp, he, map_one]
    rfl
  set Fw : ((Σ j, I j) → ℤ) → (Σ j, I j) → ℤ := fun μ =>
    Sigma.uncurry (productWallMap C k w (Sigma.curry μ))
  set A := reflection (h.toIsCompactFrame.alcoveSystem.apply_coroot _
    (h.wallForm_mem_rootForms w)) with hAdef
  have hAw : ∀ y, A y = y - wallForm C w y • fun i => (wallCoroot C w i : ℝ) := fun y => by
    rw [← h.coroot_wallForm, reflection_apply]
  have hstab : A ∈ h.toIsCompactFrame.alcoveSystem.stabilizerGroup x := by
    obtain ⟨j, o⟩ := w
    refine Subgroup.subset_closure ⟨_, h.wallForm_mem_rootForms _, ?_, rfl⟩
    rcases o with _ | i
    · exact ⟨1, by simpa [wallLevel] using mem_wallSet.1 hw⟩
    · exact ⟨0, by simpa [wallLevel] using mem_wallSet.1 hw⟩
  obtain ⟨m, hm⟩ := (h.toIsCompactFrame.mem_stabilizerGroup_iff_exists_normalizes hE hx).1 hstab
  refine ⟨m⁻¹, fun y => ?_, fun μ t t' htt' => ?_⟩
  · rw [h.toIsCompactFrame.normalizes_inv hE hm, reflection_symm]
  set g := inc (τ₀.frameHom p₀ m) with hg
  have hgA := fun y => h.toIsCompactFrame.torusElement_apply_eq (g := g) (A := A)
    (fun y' => by rw [hg, ← hp]; exact hm y') y
  have hA' := fun m' => h.toIsCompactFrame.exists_symm_intCast
    (h.toIsCompactFrame.alcoveSystem.stabilizerGroup_le x hstab) m'
  have hmap := h.map_shift_eq_productWallMap hΛ hℓ hk (hxz hw) hAw
    (hΛ₀ g A hgA hA' fun y' => by rw [hg, ← hp]; exact hm y')
    (Sigma.curry μ) (hg := hgA) (hA := hA')
  -- both sides at the frame `F p₀`
  set u := τ₀.frameUnitary p₀ m with hu
  have hfr : ((TorusSplitting.map g A hgA hA' (S.shift μ)).move u⁻¹).frame = F p₀ := by
    rw [TorusSplitting.move_frame, TorusSplitting.map_frame, TorusSplitting.shift_frame, hS,
      hg, ← hF.map_smul, τ₀.frameHom_smul, hF.map_act, τ.act_mul, hu, mul_inv_cancel,
      τ.act_one]
  have hrep : ∀ y, u * (S.shift μ).rep (A.symm y) * u⁻¹ = (S.shift (Fw μ)).rep y := by
    intro y
    have h1 : ((TorusSplitting.map g A hgA hA' (S.shift μ)).move u⁻¹).toClass =
        (S.shift (Fw μ)).toClass := by
      have hμ : Sigma.uncurry (γ := fun j (_ : I j) => ℤ) (Sigma.curry μ) = μ := funext fun _ => rfl
      rw [hμ] at hmap
      rw [← TorusSplitting.toClass_eq_iff.2 ⟨u⁻¹, rfl⟩, ← SplittingClass.map_toClass,
        ← SplittingClass.shift_toClass, hSC,
        hmap,
        ← SplittingClass.shift_toClass, hSC]
    have h2 := congrFun (rep_eq_of_toClass_eq h1
      ((TorusSplitting.shift_frame _ _).trans (hS.trans hfr.symm))) y
    rw [h2, TorusSplitting.move_rep, TorusSplitting.map_rep, inv_inv]
  obtain ⟨c', hc'⟩ := h.toIsCompactFrame.exists_hom_apply_conj hE hm
    (h.toIsCompactFrame.weightHom hE hsec (Fw μ))
  have hc : c' = h.toIsCompactFrame.weightHom hE hsec μ := by
    refine h.toIsCompactFrame.hom_ext hsec (fun e he => ?_)
      (fun e he => h.toIsCompactFrame.weightHom_of_map_eq_one hE hsec μ he)
      fun y => ?_
    · rw [hc' e e (by rw [← (IsCompactFrame.commute_of_map_eq_one hE he m).eq,
        mul_inv_cancel_right]), h.toIsCompactFrame.weightHom_of_map_eq_one hE hsec _ he]
    rw [h.toIsCompactFrame.weightHom_section hE hsec]
    have hmem : m * s y * m⁻¹ ∈ h.toIsCompactFrame.torusLifts p :=
      h.toIsCompactFrame.conj_mem_torusLifts hE hm
        (h.toIsCompactFrame.section_mem_torusLifts hsec y)
    rw [hc' ⟨s y, h.toIsCompactFrame.section_mem_torusLifts hsec y⟩ ⟨_, hmem⟩ rfl]
    -- the translate is the value at `A y` times an element of the kernel
    set e := (s (A y))⁻¹ * (m * s y * m⁻¹) with he
    have he1 : τ₀.frameHom p₀ e = 1 := hF.injective_inc <| by
      rw [he, map_mul, map_inv, map_mul, map_mul, map_inv, map_mul, map_inv, map_mul, map_mul,
        map_inv, (hs (A y)).1, (hs y).1, ← hg, ← hgA, inv_mul_cancel, map_one]
    have hek : e ∈ h.toIsCompactFrame.torusLifts p :=
      ⟨0, by rw [(hker e).2 he1, IsCompactFrame.torusPoint_zero]⟩
    have hsplit : (⟨_, hmem⟩ : h.toIsCompactFrame.torusLifts p) =
        ⟨s (A y), h.toIsCompactFrame.section_mem_torusLifts hsec _⟩ * ⟨e, hek⟩ :=
      Subtype.ext (mul_inv_cancel_left _ _).symm
    rw [hsplit, map_mul, h.toIsCompactFrame.weightHom_section hE hsec,
      h.toIsCompactFrame.weightHom_of_map_eq_one hE hsec _ ((hker e).2 he1)]
    -- the scalar of that element
    have hr := hrep (A y)
    rw [A.symm_apply_apply] at hr
    have hr' := congrArg (Subtype.val : unitary (K →L[ℂ] K) → K →L[ℂ] K) hr
    simp only [TorusSplitting.shift_rep, Submonoid.coe_mul, coe_weightUnitary, hu,
      ← frameRep_apply, ← map_inv, smul_mul_assoc, one_mul, mul_smul_comm] at hr'
    rw [← (hs y).2, ← (hs (A y)).2] at hr'
    simp only [← map_mul] at hr'
    have hsc := τ₀.frameRep_eq_frameScalar_smul_one p₀ he1
    have hsplit' : m * s y * m⁻¹ = s (A y) * e := (mul_inv_cancel_left _ _).symm
    rw [hsplit', map_mul, hsc, mul_smul_comm, mul_one, smul_smul] at hr'
    have h3 := eq_of_smul_unitary_eq (u := τ₀.frameUnitary p₀ (s (A y))) hr'
    have h4 : ∀ ν : (Σ j, I j) → ℤ, ∀ v,
        (weightExp ν v : ℂ) * weightExp (-ν) v = 1 := fun ν v => by
      rw [← Circle.coe_mul, ← weightExp_add_weight, add_neg_cancel, weightExp_zero,
        Circle.coe_one]
    calc (weightExp (Fw μ) (A y) : ℂ) * τ₀.frameScalar p₀ e
        = (weightExp (Fw μ) (A y) : ℂ) *
            ((weightExp μ y : ℂ) * ((weightExp (-μ) y : ℂ) * τ₀.frameScalar p₀ e)) := by
          rw [← mul_assoc (weightExp μ y : ℂ), h4, one_mul]
      _ = weightExp μ y := by
          rw [h3, mul_left_comm, h4, mul_one]
  rw [← hc, hc' t' t (by rw [← htt']; group)]

/-- **The weights of twisted classes are the invariants of the walls through the point.** -/
theorem exists_mem_twistedClasses_iff [T2Space Γ] (g : (∀ j, I j → ℤ) →₀ ℤ) :
    (∃ y ∈ twistedClasses (τ₀.frameHom p₀) (τ₀.frameScalar p₀),
        HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀ y
          (g.mapDomain Sigma.uncurry)) ↔
      g ∈ invariants C k (wallSet C x) := by
  classical
  obtain ⟨d, hd, W, hE⟩ := h.exists_isComponentExtension hF hinc p₀
  obtain ⟨S, hSC, hS⟩ := exists_toClass_eq_and_frame_eq
    (show (Λ z).point = τ.proj (F p₀) from (hΛ.point_eq z trivial).trans (hF.proj_map p₀).symm)
  obtain ⟨s, hsc, hsadd, hsint, hs⟩ := hF.exists_section h.toIsCompactFrame.continuous_torusElement
    h.toIsCompactFrame.torusElement_add h.toIsCompactFrame.torusElement_intCast
    (h.torusElement_mem_range hinc) S hS
  set p : τ₀.FrameExtension p₀ →* Matrix n n ℂ := (Matrix.unitaryGroup n ℂ).subtype.comp
    (G.subtype.comp (inc.comp (τ₀.frameHom p₀)))
  have hpe : ∀ e, p e = toMatrix G (inc (τ₀.frameHom p₀ e)) := fun e => rfl
  have hsec : IsTorusSection B φ p s :=
    ⟨hsc, hsadd, hsint, fun y => by rw [hpe, (hs y).1, h.toIsCompactFrame.toMatrix_torusElement]⟩
  have hker : ∀ e, p e = 1 ↔ τ₀.frameHom p₀ e = 1 := fun e => by
    refine ⟨fun he => hF.injective_inc
      ((toMatrix_injective (G := G) (((hpe e).symm.trans he).trans rfl)).trans
        inc.map_one.symm), fun he => ?_⟩
    rw [hpe, he, map_one]
    rfl
  -- the reflections in the walls through `x` and their lifts
  set gens : ↥(wallSet C x) → ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ) := fun w =>
    reflection (h.toIsCompactFrame.alcoveSystem.apply_coroot _ (h.wallForm_mem_rootForms w.1))
  have hgen : h.toIsCompactFrame.alcoveSystem.stabilizerGroup x ≤
      Subgroup.closure (Set.range gens) := fun A hA =>
    Subgroup.closure_mono (k := Set.range gens)
      (by rintro R ⟨w, hw, hR⟩; exact ⟨⟨w, hw⟩, hR.symm⟩)
      (h.exists_eq_reflection_wallForm hx hA)
  set Fw : ↥(wallSet C x) → ((Σ j, I j) → ℤ) → (Σ j, I j) → ℤ := fun w μ =>
    Sigma.uncurry (productWallMap C k w.1 (Sigma.curry μ))
  have hlift := fun w : ↥(wallSet C x) =>
    h.exists_wall_lift hF p₀ hx hxz hΛ hΛ₀ hℓ hk hpe hE hSC hS hsec hs w.2
  have hkey := h.toIsCompactFrame.exists_twisted_iff_weights_invariant hE hsec hx gens hgen Fw hlift
    (g.mapDomain Sigma.uncurry)
  have hinj : Function.Injective (Sigma.uncurry (γ := fun j (_ : I j) => ℤ)) :=
    fun _ _ he => funext fun j => funext fun i => congrFun he ⟨j, i⟩
  have hinv : g ∈ invariants C k (wallSet C x) ↔
      ∀ (w : ↥(wallSet C x)) μ, g.mapDomain Sigma.uncurry (Fw w μ) =
        g.mapDomain Sigma.uncurry μ := by
    refine mem_invariants_iff.trans ⟨fun hg w μ => ?_, fun hg w hw y => ?_⟩
    · conv_rhs => rw [show μ = Sigma.uncurry (γ := fun j (_ : I j) => ℤ) (Sigma.curry μ)
        from funext fun _ => rfl]
      rw [Finsupp.mapDomain_apply hinj, Finsupp.mapDomain_apply hinj]
      exact hg _ w.2 _
    · have h1 := hg ⟨w, hw⟩ (Sigma.uncurry y)
      simp only [Fw] at h1
      rwa [show Sigma.curry (Sigma.uncurry y) = y from rfl, Finsupp.mapDomain_apply hinj,
        Finsupp.mapDomain_apply hinj] at h1
  rw [hinv, ← hkey]
  constructor
  · rintro ⟨y, hy, hyw⟩
    obtain ⟨N, d', ρ, a, hρ, hchar⟩ := exists_character_eq_sum hy
    exact ⟨N, d', ρ, a, fun i => ⟨(hρ i).1, fun e he => (hρ i).2 e ((hker e).1 he)⟩, fun v =>
      (hyw S hSC hS (s v) v (hs v).1 (hs v).2).symm.trans (hchar (s v))⟩
  · rintro ⟨N, d', ρ, a, hρ, hsum⟩
    refine ⟨∑ i, a i • idemClass (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ)) (ρ i) (hρ i).1 1
      IsIdempotentElem.one intertwines_one, sum_mem fun i _ => zsmul_mem ?_ _, ?_⟩
    · exact AddSubgroup.subset_closure ⟨_, ρ i, (hρ i).1,
        fun e he => (hρ i).2 e ((hker e).2 he), rfl⟩
    · rw [← hSC]
      refine hF.hasPointWeights_of_section hS hs fun v => ?_
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, equivariantK0.character_idemClass_one (hρ i).1, zsmul_eq_mul]

omit hx hxz hΛ₀ hℓ hk [IsTopologicalGroup Γ] [DecidableEq J] [∀ j, DecidableEq (I j)] in
/-- Every twisted class has weights. -/
theorem exists_hasPointWeights {y : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))}
    (hy : y ∈ twistedClasses (τ₀.frameHom p₀) (τ₀.frameScalar p₀)) :
    ∃ g : ((Σ j, I j) → ℤ) →₀ ℤ,
      HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀ y g := by
  obtain ⟨S, hSC, hS⟩ := exists_toClass_eq_and_frame_eq
    (show (Λ z).point = τ.proj (F p₀) from (hΛ.point_eq z trivial).trans (hF.proj_map p₀).symm)
  obtain ⟨s, hsc, hsadd, hsint, hs⟩ := hF.exists_section
    h.toIsCompactFrame.continuous_torusElement h.toIsCompactFrame.torusElement_add
    h.toIsCompactFrame.torusElement_intCast (h.torusElement_mem_range hinc) S hS
  suffices hex : ∃ g : ((Σ j, I j) → ℤ) →₀ ℤ, ∀ v,
      equivariantK0.character (s v) y = g.sum fun μ a => (a : ℂ) * weightExp μ v by
    obtain ⟨g, hg⟩ := hex
    exact ⟨g, hSC ▸ hF.hasPointWeights_of_section hS hs hg⟩
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, ρ, hρ, -, rfl⟩ := hy
    obtain ⟨g, hg⟩ := exists_trace_eq_weightSum (η := fun v => ρ (s v)) (hρ.comp hsc)
      (by
        rw [show (0 : (Σ j, I j) → ℝ) = fun i => ((0 : (Σ j, I j) → ℤ) i : ℝ) from
          funext fun i => by simp, hsint, map_one])
      (fun v v' => by rw [hsadd, map_mul])
      fun m hm => by
        choose m' hm' using hm
        rw [funext hm', hsint, map_one]
    refine ⟨g, fun v => ?_⟩
    rw [equivariantK0.character_idemClass_one hρ, hg, weightSum]
    exact Finsupp.sum_congr fun μ _ => by rw [coe_weightExp_eq_weightCharacter]
  | zero => exact ⟨0, fun v => by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨g, hg⟩ := hy
    obtain ⟨g', hg'⟩ := hy'
    exact ⟨g + g', fun v => by
      rw [map_add, hg, hg', Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by
        push_cast; ring]⟩
  | neg y _ hy =>
    obtain ⟨g, hg⟩ := hy
    exact ⟨-g, fun v => by
      rw [map_neg, hg, Finsupp.sum_neg_index fun _ => by simp, Finsupp.sum, Finsupp.sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun μ _ => by push_cast; ring⟩

omit hx hxz hΛ₀ hℓ hk [DecidableEq J] [∀ j, DecidableEq (I j)] in
/-- A twisted class is determined by its weights. -/
theorem eq_of_hasPointWeights [T2Space Γ]
    {y y' : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))}
    (hy : y ∈ twistedClasses (τ₀.frameHom p₀) (τ₀.frameScalar p₀))
    (hy' : y' ∈ twistedClasses (τ₀.frameHom p₀) (τ₀.frameScalar p₀))
    {g : ((Σ j, I j) → ℤ) →₀ ℤ}
    (hg : HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀ y g)
    (hg' : HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀ y' g) : y = y' := by
  obtain ⟨S, hSC, hS⟩ := exists_toClass_eq_and_frame_eq
    (show (Λ z).point = τ.proj (F p₀) from (hΛ.point_eq z trivial).trans (hF.proj_map p₀).symm)
  obtain ⟨s, hsc, hsadd, hsint, hs⟩ := hF.exists_section
    h.toIsCompactFrame.continuous_torusElement h.toIsCompactFrame.torusElement_add
    h.toIsCompactFrame.torusElement_intCast (h.torusElement_mem_range hinc) S hS
  obtain ⟨d, hd, W, hE⟩ := h.exists_isComponentExtension hF hinc p₀
  have hsec : IsTorusSection B φ ((Matrix.unitaryGroup n ℂ).subtype.comp
      (G.subtype.comp (inc.comp (τ₀.frameHom p₀)))) s :=
    ⟨hsc, hsadd, hsint, fun v => by
      show toMatrix G (inc (τ₀.frameHom p₀ (s v))) = _
      rw [(hs v).1, h.toIsCompactFrame.toMatrix_torusElement]⟩
  exact h.toIsCompactFrame.eq_of_character_section_eq hE hsec
    (fun e he => hF.injective_inc ((toMatrix_injective (G := G)
      (show toMatrix G (inc (τ₀.frameHom p₀ e)) = toMatrix G 1 from he)).trans inc.map_one.symm))
    hy hy' fun v =>
      (hg S hSC hS (s v) v (hs v).1 (hs v).2).trans (hg' S hSC hS (s v) v (hs v).1 (hs v).2).symm

/-- **The groups of the point**: in even degree their weights give an injective map onto the
invariants of the reflections in the walls through `x`. -/
theorem exists_pointWeights [T2Space Γ] {j m : ℕ} (hj : j = 2 * m) :
    ∃ Φ : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0 →+
        ((∀ j, I j → ℤ) →₀ ℤ),
      Function.Injective Φ ∧ Φ.range = (invariants C k (wallSet C x)).toAddSubgroup ∧
      ∀ v, HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀ (τ₀.pointEquiv p₀ hj v).1
        ((Φ v).mapDomain Sigma.uncurry) := by
  have huniq : ∀ {y : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))}
      {g g' : ((Σ j, I j) → ℤ) →₀ ℤ},
      HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀ y g →
      HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀ y g' → g = g' :=
    fun {y g g'} hg hg' => hF.hasPointWeights_unique h.toIsCompactFrame.continuous_torusElement
      h.toIsCompactFrame.torusElement_add h.toIsCompactFrame.torusElement_intCast
      (h.torusElement_mem_range hinc) (hΛ.point_eq z trivial) hg hg'
  have hex : ∀ v, ∃ g : (∀ j, I j → ℤ) →₀ ℤ,
      HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀ (τ₀.pointEquiv p₀ hj v).1
        (g.mapDomain Sigma.uncurry) := fun v => by
    obtain ⟨g, hg⟩ := h.exists_hasPointWeights hF hinc p₀ hΛ (τ₀.pointEquiv p₀ hj v).2
    exact ⟨g.mapDomain Sigma.curry, by rwa [mapDomain_uncurry_curry]⟩
  choose Φ hΦ using hex
  have hadd : ∀ v v', Φ (v + v') = Φ v + Φ v' := fun v v' => by
    refine mapDomain_uncurry_injective (huniq (hΦ (v + v')) ?_)
    rw [map_add, AddSubgroup.coe_add, Finsupp.mapDomain_add]
    exact (hΦ v).add (hΦ v')
  refine ⟨AddMonoidHom.mk' Φ hadd, fun v v' he => ?_, ?_, hΦ⟩
  · refine (τ₀.pointEquiv p₀ hj).injective (Subtype.ext ?_)
    refine h.eq_of_hasPointWeights hF hinc p₀ hΛ (Subtype.prop _) (Subtype.prop _) (hΦ v) ?_
    rw [show Φ v = Φ v' from he]
    exact hΦ v'
  · ext g
    rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup,
      ← h.exists_mem_twistedClasses_iff hF hinc p₀ hx hxz hΛ hΛ₀ hℓ hk g]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, Subtype.prop _, hΦ v⟩
    · rintro ⟨y, hy, hyg⟩
      obtain ⟨v, hv⟩ := (τ₀.pointEquiv p₀ hj).surjective ⟨y, hy⟩
      refine ⟨v, mapDomain_uncurry_injective (huniq (y := y) ?_ hyg)⟩
      rw [show y = (τ₀.pointEquiv p₀ hj v : equivariantK0
        (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))) by rw [hv]]
      exact hΦ v

omit hinc hx hxz hΛ₀ hℓ hk [DecidableEq J] [∀ j, DecidableEq (I j)] in
/-- **The weights commute with the change of group.** -/
theorem pointWeights_suspendedRestrict [T2Space Γ] {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
    [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [MulAction Δ X₀] [ContinuousSMul Δ X₀]
    [MulAction Δ P₀] (ψ : Δ →* Γ) (hψ : Continuous ψ) (hψinj : Function.Injective ψ)
    (hX : ∀ (g : Δ) (u : X₀), g • u = ψ g • u) (hP : ∀ (g : Δ) (q : P₀), g • q = ψ g • q)
    (htorus : ∀ y, h.toIsCompactFrame.torusElement y ∈ Set.range (inc.comp ψ))
    {j m : ℕ} (hj : j = 2 * m)
    {Φ : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0 →
      ((∀ j, I j → ℤ) →₀ ℤ)}
    (hΦ : ∀ v, HasPointWeights h.toIsCompactFrame.torusElement (Λ z) inc F p₀
      (τ₀.pointEquiv p₀ hj v).1 ((Φ v).mapDomain Sigma.uncurry))
    {Φ' : ((τ₀.comapGroup ψ hψ hX hP).sectionsAction.zeroAtInfty
      (EuclideanSpace ℝ (Fin j))).k0 → ((∀ j, I j → ℤ) →₀ ℤ)}
    (hΦ' : ∀ v, HasPointWeights (τ₀ := τ₀.comapGroup ψ hψ hX hP)
      h.toIsCompactFrame.torusElement (Λ z) (inc.comp ψ) F p₀
      ((τ₀.comapGroup ψ hψ hX hP).pointEquiv p₀ hj v).1 ((Φ' v).mapDomain Sigma.uncurry))
    (v : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    Φ' (AlgAction.suspendedRestrict (τ₀.isEquivariant_restrictGroup ψ hψ hX hP)
      (τ₀.continuous_restrictGroup ψ hψ hX hP) (EuclideanSpace ℝ (Fin j)) v) = Φ v := by
  refine mapDomain_uncurry_injective
    ((hF.comapGroup ψ hψ hψinj hX hP).hasPointWeights_unique
      h.toIsCompactFrame.continuous_torusElement h.toIsCompactFrame.torusElement_add
      h.toIsCompactFrame.torusElement_intCast htorus (hΛ.point_eq z trivial) (hΦ' _) ?_)
  rw [τ₀.pointEquiv_suspendedRestrict p₀ ψ hψ hX hP hj v]
  exact (hΦ v).comapGroup ψ hψ hX hP

end IsFactorFrame

end LieStrata
