/-
The trace of a mapping cylinder in a field theory as the number of the mapping torus.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.Bordism.BentCylinderTrace
import Canon.Lemmas.FurtherTheory.GraphFunctorRestriction
import Canon.Lemmas.FurtherTheory.RTMappingClasses
import Canon.Lemmas.Topology.MappingTorus.Basic
import Canon.Lemmas.Topology.MappingTorus.Quotient

/-!
# The trace of a mapping cylinder

Two bent cylinders over a closed manifold, joined through a diffeomorphism `f` along one end, glue
to the mapping torus of `f`.  So in a theory on extended surfaces, and in a symmetric monoidal
functor on decorated cobordisms, the trace of the operator of `f` is the number of a closed
cobordism whose manifold is the mapping torus of `f`.

## Main results

* `FurtherTheory.MappingTorusTrace.nonempty_homeomorph_mappingTorus_of_isGluing`
* `FurtherTheory.MappingTorusTrace.exists_closed_mappingTorus_eq_trace`
* `FurtherTheory.MappingTorusTrace.exists_closedValue_mappingTorus_eq_trace`
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Set Function

noncomputable section

universe u

namespace FurtherTheory.MappingTorusTrace

open BordismB BordismB.ClosedOrientedManifold

section Gluing

variable {m : ℕ} {M : ClosedOrientedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
  (hf : M.orientation.Preserves M.orientation f)

/-- The ends of the first bent cylinder, read in those of the second one through `f` on the first
end. -/
abbrev seam : (M.sum M.reverse).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M.reverse.sum M).carrier :=
  (sumCongr (N' := M.reverse) f (Diffeomorph.refl (𝓡 m) M.reverse.carrier ∞)).trans
    (sumComm M M.reverse)

include hf in
theorem preserves_seam :
    (M.sum M.reverse).orientation.Preserves (M.reverse.sum M).orientation (seam f) :=
  preserves_trans (preserves_sumCongr hf (preserves_refl M.reverse)) (preserves_sumComm M M.reverse)

/-- The cylinder with both ends outgoing and the one with both ends incoming, joined through `f`
along one end, glue to the mapping torus of `f`. -/
theorem nonempty_homeomorph_mappingTorus_of_isGluing
    {X : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
    {j₁ : (cylinder M).carrier → X.carrier} {j₂ : (cylinder M).carrier → X.carrier}
    (h : BordismB.IsGluing (cylinder M).bendIn
      ((cylinder M).bendOut.relabelIn (seam f) (preserves_seam f hf)) X j₁ j₂) :
    Nonempty (X.carrier ≃ₜ MappingTorusB f.toHomeomorph) := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hu, hs⟩, -⟩ := h
  let φ := f.toHomeomorph
  let e := (cylinderDiffeomorph M).toHomeomorph
  let H₁ : (cylinder M).carrier → M.carrier × ℝ := fun w => ((e w).2, -((e w).1.1 / 2))
  let H₂ : (cylinder M).carrier → M.carrier × ℝ :=
    fun w => (φ.symm (e w).2, -((1 + (e w).1.1) / 2))
  have hH₁ : Continuous H₁ := (continuous_snd.comp e.continuous).prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp e.continuous)).div_const 2).neg
  have hH₂ : Continuous H₂ := (φ.symm.continuous.comp (continuous_snd.comp e.continuous)).prodMk
    ((continuous_const.add
      (continuous_subtype_val.comp (continuous_fst.comp e.continuous))).div_const 2).neg
  have hin : ∀ x : M.carrier, e ((cylinder M).inCollar (Manifold.halfLineMk 0, x)) =
      (⟨0, by norm_num⟩, x) := fun x => cylinderDiffeomorph_inCollar_zero x
  have hout : ∀ x : M.carrier, e ((cylinder M).outCollar (Manifold.halfLineMk 0, x)) =
      (⟨1, by norm_num⟩, x) := fun x => cylinderDiffeomorph_outCollar_zero x
  have hleft : ∀ x : M.carrier, H₁ ((cylinder M).outCollar (Manifold.halfLineMk 0, x)) =
      H₂ ((cylinder M).inCollar (Manifold.halfLineMk 0, f x)) := fun x => by
    simp only [H₁, H₂, hin, hout, add_zero]
    exact congrArg (·, _) (f.symm_apply_apply x).symm
  have hright : ∀ x : M.carrier,
      MappingTorusB.mk φ (H₁ ((cylinder M).inCollar (Manifold.halfLineMk 0, x))) =
        MappingTorusB.mk φ (H₂ ((cylinder M).outCollar (Manifold.halfLineMk 0, x))) := fun x => by
    have h1 : H₁ ((cylinder M).inCollar (Manifold.halfLineMk 0, x)) = (x, 0) := by
      simp only [H₁, hin, zero_div, neg_zero]
    have h2 : H₂ ((cylinder M).outCollar (Manifold.halfLineMk 0, x)) = (φ.symm x, -1) := by
      simp only [H₂, hout]
      norm_num
    rw [h1, h2, ← MappingTorusB.mk_apply_add_one φ (φ.symm x) (-1), φ.apply_symm_apply,
      neg_add_cancel]
  have hseam : ∀ y : (M.sum M.reverse).carrier,
      MappingTorusB.mk φ (H₁ ((cylinder M).bendIn.outCollar (Manifold.halfLineMk 0, y))) =
        MappingTorusB.mk φ (H₂ (((cylinder M).bendOut.relabelIn (seam f)
          (preserves_seam f hf)).inCollar (Manifold.halfLineMk 0, y))) := by
    rintro (x | x)
    · exact congrArg (MappingTorusB.mk φ) (hleft x)
    · exact hright x
  -- the two maps are injective, and meet along the seam alone
  have hinj₁ : ∀ w w', MappingTorusB.mk φ (H₁ w) = MappingTorusB.mk φ (H₁ w') → w = w' := by
    intro w w' h
    obtain ⟨n, hn⟩ := (MappingTorusB.mk_eq_mk_iff φ).1 h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hn
    have h1 := (e w).1.2
    have h2 := (e w').1.2
    simp only [H₁] at h₁ h₂
    have hk1 : (-1 : ℤ) < n := by
      exact_mod_cast (show (-1 : ℝ) < n by linarith [h1.1, h1.2, h2.1, h2.2])
    have hk2 : n < (1 : ℤ) := by
      exact_mod_cast (show (n : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
    obtain rfl : n = 0 := by omega
    refine e.injective (Prod.ext (Subtype.ext ?_) h₁.symm)
    push_cast at h₂
    linarith
  have hinj₂ : ∀ w w', MappingTorusB.mk φ (H₂ w) = MappingTorusB.mk φ (H₂ w') → w = w' := by
    intro w w' h
    obtain ⟨n, hn⟩ := (MappingTorusB.mk_eq_mk_iff φ).1 h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hn
    have h1 := (e w).1.2
    have h2 := (e w').1.2
    simp only [H₂] at h₁ h₂
    have hk1 : (-1 : ℤ) < n := by
      exact_mod_cast (show (-1 : ℝ) < n by linarith [h1.1, h1.2, h2.1, h2.2])
    have hk2 : n < (1 : ℤ) := by
      exact_mod_cast (show (n : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
    obtain rfl : n = 0 := by omega
    refine e.injective (Prod.ext (Subtype.ext ?_) (φ.symm.injective h₁.symm))
    push_cast at h₂
    linarith
  have hcross : ∀ w w', j₁ w = j₂ w' ↔
      MappingTorusB.mk φ (H₁ w) = MappingTorusB.mk φ (H₂ w') := by
    intro w w'
    refine (hs w w').trans ⟨?_, fun h => ?_⟩
    · rintro ⟨y, rfl, rfl⟩
      exact hseam y
    · obtain ⟨n, hn⟩ := (MappingTorusB.mk_eq_mk_iff φ).1 h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hn
      have h1 := (e w).1.2
      have h2 := (e w').1.2
      simp only [H₁, H₂] at h₁ h₂
      have hk1 : (-2 : ℤ) < n := by
        exact_mod_cast (show (-2 : ℝ) < n by linarith [h1.1, h1.2, h2.1, h2.2])
      have hk2 : n < (1 : ℤ) := by
        exact_mod_cast (show (n : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
      have hy : ∃ y : (M.sum M.reverse).carrier,
          w = (cylinder M).bendIn.outCollar (Manifold.halfLineMk 0, y) := by
        rcases (show n = 0 ∨ n = -1 by omega) with rfl | rfl <;> push_cast at h₂
        · refine ⟨Sum.inl (e w).2, e.injective ?_⟩
          refine Eq.trans ?_ (hout (e w).2).symm
          exact Prod.ext (Subtype.ext (show ((e w).1 : ℝ) = 1 by linarith [h1.2, h2.1])) rfl
        · refine ⟨Sum.inr (e w).2, e.injective ?_⟩
          refine Eq.trans ?_ (hin (e w).2).symm
          exact Prod.ext (Subtype.ext (show ((e w).1 : ℝ) = 0 by linarith [h1.1, h2.2])) rfl
      obtain ⟨y, rfl⟩ := hy
      exact ⟨y, rfl, hinj₂ _ _ (h.symm.trans (hseam y))⟩
  let G : (cylinder M).carrier ⊕ (cylinder M).carrier → X.carrier := Sum.elim j₁ j₂
  let K : (cylinder M).carrier ⊕ (cylinder M).carrier → MappingTorusB φ :=
    Sum.elim (fun w => MappingTorusB.mk φ (H₁ w)) fun w => MappingTorusB.mk φ (H₂ w)
  have hfib : ∀ a b, G a = G b ↔ K a = K b := by
    rintro (w | w) (w' | w')
    · exact hi₁.eq_iff.trans ⟨fun h => by rw [h], hinj₁ w w'⟩
    · exact hcross w w'
    · exact eq_comm.trans ((hcross w' w).trans eq_comm)
    · exact hi₂.eq_iff.trans ⟨fun h => by rw [h], hinj₂ w w'⟩
  have hG : Surjective G := fun z => by
    rcases hu.symm.subset (mem_univ z) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨Sum.inl w, rfl⟩
    · exact ⟨Sum.inr w, rfl⟩
  have hK : Surjective K := fun q => by
    induction q using MappingTorusB.ind with
    | h a =>
      obtain ⟨x, t⟩ := a
      set n : ℤ := -⌈t⌉ with hn
      have h1 : t + n ≤ 0 := by
        rw [hn]
        push_cast
        linarith [Int.le_ceil t]
      have h2 : -1 < t + n := by
        rw [hn]
        push_cast
        linarith [Int.ceil_lt_add_one t]
      rw [← MappingTorusB.mk_zpow φ n x t]
      by_cases h : -(1 / 2) ≤ t + n
      · refine ⟨Sum.inl (e.symm (⟨-(2 * (t + n)), by constructor <;> linarith⟩, (φ ^ n) x)), ?_⟩
        refine congrArg (MappingTorusB.mk φ) (Prod.ext ?_ ?_)
        · simp only [H₁, Homeomorph.apply_symm_apply]
        · simp only [H₁, Homeomorph.apply_symm_apply]
          ring
      · refine ⟨Sum.inr (e.symm (⟨-(2 * (t + n)) - 1, by constructor <;> linarith⟩,
          φ ((φ ^ n) x))), ?_⟩
        refine congrArg (MappingTorusB.mk φ) (Prod.ext ?_ ?_)
        · simp only [H₂, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
        · simp only [H₂, Homeomorph.apply_symm_apply]
          ring
  obtain ⟨r, hr⟩ := hG.hasRightInverse
  have hrK : ∀ a, K (r (G a)) = K a := fun a => (hfib _ _).1 (hr (G a))
  have hq : Topology.IsQuotientMap G :=
    Topology.IsQuotientMap.of_surjective_continuous hG (hc₁.sumElim hc₂)
  have hcont : Continuous (K ∘ r) := hq.continuous_iff.2 <| by
    simpa [Function.comp_def, hrK] using
      ((MappingTorusB.continuous_mk φ).comp hH₁).sumElim ((MappingTorusB.continuous_mk φ).comp hH₂)
  have hbij : Bijective (K ∘ r) := by
    refine ⟨fun z z' h => ?_, fun p => ?_⟩
    · rw [← hr z, ← hr z']
      exact (hfib _ _).2 h
    · obtain ⟨a, rfl⟩ := hK p
      exact ⟨G a, hrK a⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)⟩

end Gluing

section Extended

open BordismB.ExtendedTQFTB

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V) (S : ExtendedSurface)

/-- **The trace of a mapping cylinder is the number of a mapping torus.**  For every
orientation-preserving diffeomorphism `f` of an extended surface some closed extended bordism
homeomorphic to the mapping torus of `f` has the trace of the map of the mapping cylinder of `f`
as its number. -/
theorem exists_closed_mappingTorus_eq_trace
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) :
    ∃ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
      Nonempty (X.toBordismB.carrier ≃ₜ MappingTorusB f.toHomeomorph) ∧
      Z.unit (Z.map X (Z.unit.symm 1)) =
        LinearMap.trace ℂ (V S) (Z.map (ExtendedBordismB.mappingCylinder (S := S) (S' := S) f hf)) := by
  have : FiniteDimensional ℂ (V S) := (Z.finiteDimensional_and_bijective_pairing S).1
  obtain ⟨n, hn⟩ := Z.exists_cylinder_zigzag S
  obtain ⟨m, hm, -⟩ := Z.exists_cylinder_inverse (S := S) n
  let C := ExtendedBordismB.mappingCylinder (S := S) (S' := S) f hf
  obtain ⟨W, hW, hWm⟩ := Z.exists_comp (⟨cylinder S.surface, m⟩ : ExtendedBordismB S S) C
  have hW' : Hom.mk W.toBordismB = Hom.ofDiffeo f hf :=
    hW.trans ((congrArg _ (mk_mappingCylinder_toBordismB hf)).trans (Hom.id_comp _))
  let g' := Z.map W
  let cylO := ExtendedBordismB.cylinder S.surface.reverse (opposite S).isLagrangian
    (opposite S).isLagrangian
  let coev : ExtendedBordismB ExtendedSurface.empty (S.sum (opposite S)) :=
    ⟨(cylinder S.surface).bendIn, 0⟩
  let ev : ExtendedBordismB ((opposite S).sum S) ExtendedSurface.empty :=
    ⟨(cylinder S.surface).bendOut, 0⟩
  let σ := ExtendedBordismB.mappingCylinder (S := S.sum (opposite S))
    (S' := (opposite S).sum S) (sumComm S.surface S.surface.reverse)
    (preserves_sumComm S.surface S.surface.reverse)
  obtain ⟨X₁, hX₁, h₁⟩ := Z.exists_comp σ ev
  obtain ⟨X₂, hX₂, h₂⟩ := Z.exists_comp (W.sum cylO) X₁
  obtain ⟨X₃, hX₃, h₃⟩ := Z.exists_comp coev X₂
  obtain ⟨X₀, j₁, j₂, hj⟩ := BordismB.exists_isGluing (cylinder S.surface).bendIn
    ((cylinder S.surface).bendOut.relabelIn (seam f) (preserves_seam f hf))
  have hcl : Hom.mk X₃.toBordismB = Hom.mk X₀ := by
    have eσ : Hom.mk σ.toBordismB = Hom.ofDiffeo (sumComm S.surface S.surface.reverse)
        (preserves_sumComm S.surface S.surface.reverse) := mk_mappingCylinder_toBordismB _
    have hid : Hom.mk (W.sum cylO).toBordismB = Hom.ofDiffeo (sumCongr (N' := S.surface.reverse) f
        (Diffeomorph.refl (𝓡 2) S.surface.reverse.carrier ∞))
        (preserves_sumCongr hf (preserves_refl S.surface.reverse)) := by
      refine Eq.trans ?_ (Hom.ofDiffeo_tensor_ofDiffeo f hf _ (preserves_refl S.surface.reverse))
      exact (Hom.mk_tensor_mk _ _).symm.trans (congrArg (fun a => Hom.tensor a _) hW')
    rw [hX₃, hX₂, hX₁, eσ, hid]
    refine Eq.trans ?_ (Hom.mk_comp_mk_eq_of_isGluing hj)
    exact congrArg _ ((Hom.comp_assoc _ _ _).symm.trans ((congrArg (fun a => Hom.comp a _)
      (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).trans (Hom.ofDiffeo_comp_mk _ _ _)))
  obtain ⟨ψ, -, -, -⟩ := Hom.mk_eq_mk_iff.1 hcl
  obtain ⟨φ⟩ := nonempty_homeomorph_mappingTorus_of_isGluing f hf hj
  refine ⟨X₃, ⟨ψ.toHomeomorph.trans φ⟩, ?_⟩
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset (Z.bentVector S)
  have hid : Z.map C = ∑ i ∈ F, ((Z.bentPairing S) i.2).smulRight (g' i.1) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    have e : Z.map C x = g' (Z.map (⟨cylinder S.surface, n⟩ : ExtendedBordismB S S) x) := by
      show _ = Z.map W _
      rw [hWm, LinearMap.comp_apply, hm]
    rw [e, hn, hF, _root_.map_sum, _root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul g' _ _
  have hval : Z.unit (Z.map X₃ (Z.unit.symm 1)) = ∑ i ∈ F, Z.bentPairing S i.2 (g' i.1) := by
    rw [h₃, h₂, h₁]
    simp only [LinearMap.comp_apply]
    rw [show Z.map coev (Z.unit.symm 1) = Z.tensor S (opposite S) (Z.bentVector S) from
      ((Z.tensor S (opposite S)).apply_symm_apply _).symm, hF, _root_.map_sum, _root_.map_sum,
      _root_.map_sum, _root_.map_sum, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Z.map_sum, LinearMap.congr_fun (Z.map_cylinder (opposite S)), LinearMap.id_apply]
    exact congrArg (fun v => Z.unit (Z.map ev v)) (Z.map_braiding S (opposite S) _ _)
  rw [hval, hid, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => (LinearMap.trace_smulRight _ _).symm

end Extended

section Graph

open DGGPR DefectTQFT
open DGGPR.DecoratedSurface (ofExtended)
open DGGPR.DecoratedCobordism (plain)
open FurtherTheory.GraphRestriction

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- **The trace of an operator is the number of a mapping torus.**  In a symmetric monoidal
functor on decorated cobordisms some closed cobordism whose manifold is the mapping torus of `f`
has the trace of the operator of `f` as its number. -/
theorem exists_closedValue_mappingTorus_eq_trace (h : IsGraphFunctor obj map μ ε)
    {S : DecoratedSurface C} (hS : S.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    {φ : obj S ⟶ obj S} (hφ : IsCylinderOperator map f φ) :
    ∃ N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
      Nonempty (N.toBordismB.carrier ≃ₜ MappingTorusB f.toHomeomorph) ∧
        closedValue map ε N = LinearMap.trace ℂ (obj S) φ.hom := by
  obtain ⟨E, m, hm, hi⟩ := S
  replace hS : m = (∅ : Set (MarkedPoint C E.surface)) := hS
  subst hS
  obtain ⟨Z, hu, hZ, -⟩ := exists_restriction h
  obtain ⟨X, hX, hv⟩ := exists_closed_mappingTorus_eq_trace Z E f hf
  refine ⟨plain (marks_ofExtended ExtendedSurface.empty) (marks_ofExtended ExtendedSurface.empty)
    X.toBordismB X.weight, hX, ?_⟩
  have hc : ∀ c : ℂ, Z.unit.symm c = ε.hom.hom c := fun c => by
    refine (congrArg Z.unit.symm (mul_one c).symm).trans ((map_smul Z.unit.symm c 1).trans ?_)
    rw [hu]
    exact (map_smul ε.hom.hom c (1 : ℂ)).symm.trans (congrArg ε.hom.hom (mul_one c))
  have hinv : ∀ y : obj (ofExtended ExtendedSurface.empty), ε.inv.hom y = Z.unit y := fun y =>
    (congrArg ε.inv.hom ((Z.unit.symm_apply_apply y).symm.trans (hc _))).trans
      (congrArg (fun q : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => q.hom (Z.unit y))
        ε.hom_inv_id)
  obtain ⟨M, hM, rfl⟩ := hφ
  have hM' : map M = map (plain (marks_ofExtended E) (marks_ofExtended E)
      (ExtendedBordismB.mappingCylinder (S := E) (S' := E) f hf).toBordismB
      (ExtendedBordismB.mappingCylinder (S := E) (S' := E) f hf).weight) :=
    FurtherTheory.RTMappingClasses.map_eq h hM
      (FurtherTheory.RTMappingClasses.isMappingCylinder_plain (S := ofExtended E)
        (T := ofExtended E) (marks_ofExtended E) (marks_ofExtended E) f hf)
  refine Eq.trans ?_ (congrArg (fun q => LinearMap.trace ℂ _ (ModuleCat.Hom.hom q)) hM').symm
  refine Eq.trans ?_ (hv.trans (congrArg _ (hZ E E _)))
  refine (hinv _).trans (congrArg Z.unit ?_)
  rw [hu, hZ]
  rfl

end Graph

end FurtherTheory.MappingTorusTrace

end
