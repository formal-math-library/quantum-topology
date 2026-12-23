/-
Probes tell the states of a thickened graph apart.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.LatticeConjectures.Skein.CenterAlgebra.DualFamily
import Canon.Lemmas.LatticeConjectures.Skein.CenterAlgebra.Embedding
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.MapColours
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Probe
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Straightened
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateGraphs
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph
import Canon.Lemmas.TensorCat.FusionMultiplicity

/-!
# Detection of states

The probe of a configuration vanishes on the states with other labels and multiplies, on those
with its labels, the pairings at the vertices with chosen functionals. With functionals dual to
the basis vectors of the vertices, each admissible configuration has an invariant of the core that
is one on its state and zero on the other admissible states.

## Main results

* `LatticeConjectures.Skein.exists_stateDetection`: the invariants, from probes.
* `LatticeConjectures.Skein.exists_stateDetection_premodular`: the invariants, by the centre.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB FusionTheory TensorCat
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w v' w'

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F' : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  {Γ : CombinatorialMapB D V E F'} {T : FusionTheory M}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
  {W : Type w'} [Category.{v'} W] [Preadditive W] [Linear ℂ W] [MonoidalCategory W]
  [RightRigidCategory W]

omit [DecidableEq M] [Fintype M] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory W] in
/-- A full and faithful linear functor into a fusion category carries objects with scalar
endomorphisms to simple objects. -/
theorem simple_obj_of_finrank_end [TensorCat.IsFusion ℂ W] {F : C ⥤ W} [F.Additive]
    [F.Linear ℂ] [F.Full] [F.Faithful] {X : C} (h : Module.finrank ℂ (X ⟶ X) = 1) :
    Simple (F.obj X) :=
  TensorCat.simple_of_finrank_end_eq_one ℂ _
    ((LinearEquiv.finrank_eq (LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := X) (Y := X))
      ⟨F.map_injective, F.map_surjective⟩)).symm.trans h)

/-- **Each admissible configuration has an invariant that detects its state**, given a probe for
each colouring by simple objects in a category into which `C` is embedded. -/
theorem exists_stateDetection [TensorCat.IsFusion ℂ C] [TensorCat.IsFusion ℂ W] {F : C ⥤ W}
    [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] (hF : IsStrictOnObjects F)
    (G : ThickGraph Γ) {dir : E → D} (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    (σ : Splittings B θ S) (hinj : ∀ a b, Nonempty (S a ≅ S b) → a = b)
    (hend : ∀ a, Module.finrank ℂ (S a ⟶ S a) = 1)
    (hprobe : ∀ col₀ : E → C, (∀ e, Simple (F.obj (col₀ e))) →
      ∀ ψ : ∀ v, G.coupColour (G.alongBranching dir) (F.obj ∘ col₀) v ⟶ 𝟙_ W,
      ∃ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ G.core f ∧
        (∀ col φ (K : InManifold C spaceManifoldOrientation),
          K.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
            (shapeFigure (G.stateShape hΓ (G.alongBranching dir) col φ)) →
          (∀ e, Simple (F.obj (col e))) →
          (∃ e, IsEmpty (F.obj (col e) ≅ F.obj (col₀ e))) → f K = 0) ∧
        ∃ z ≠ (0 : ℂ), ∀ φ (φW : ∀ v, 𝟙_ W ⟶ G.coupColour (G.alongBranching dir) (F.obj ∘ col₀) v),
          (∀ v, Arrow.mk (φW v) = F.mapArrow.obj (Arrow.mk (φ v))) →
          ∀ K : InManifold C spaceManifoldOrientation,
            K.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
              (shapeFigure (G.stateShape hΓ (G.alongBranching dir) col₀ φ)) →
            ∀ c : V → ℂ, (∀ v, φW v ≫ ψ v = c v • 𝟙 _) → f K = z * ∏ v, c v)
    {c₀ : (x : E ⊕ V) → T.SiteBasis Γ x} (hc₀ : ∀ v, T.IsAdmissibleAt Γ dir c₀ v) :
    ∃ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ G.core f ∧
      ∀ c, (∀ v, T.IsAdmissibleAt Γ dir c v) →
        (c = c₀ → f (G.stateOf hb hΓ σ isSpaceChart_id (subset_univ _) c) = 1) ∧
        (c ≠ c₀ → f (G.stateOf hb hΓ σ isSpaceChart_id (subset_univ _) c) = 0) := by
  classical
  obtain ⟨_, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := ℂ) (C := C)
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := C)
  -- a configuration with given labels draws the basis vectors of its vertices
  have key : ∀ c, (∀ v, T.IsAdmissibleAt Γ dir c v) →
      ∀ l : E → M, ThickGraph.configLabel dir c = l →
        ∃ x : ∀ v, ThickGraph.VertexVector T hb hΓ l v,
          (∀ v, localConfig Γ dir c v =
            stateConfig Γ dir v (ThickGraph.vertexState T hb hΓ l v (x v))) ∧
          (G.stateOf hb hΓ σ isSpaceChart_id (subset_univ _) c).figure =
            Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (G.stateShape hΓ (G.alongBranching dir)
              (fun e => S (l e)) fun v => G.vertexBasis hb hΓ σ l v (x v))) := by
    rintro c hc _ rfl
    choose x hx using fun v => ThickGraph.exists_localConfig_eq_vertexState hb hΓ c (hc v)
    refine ⟨x, hx, ?_⟩
    rw [G.figure_stateOf hb hΓ σ isSpaceChart_id (subset_univ _) c]
    refine congrArg (fun φ => Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure
      (G.stateShape hΓ (G.alongBranching dir) (fun e => S (ThickGraph.configLabel dir c e)) φ)))
      (funext fun v => ?_)
    rw [hx v, G.vertexCoupon_stateConfig]
  set l₀ := ThickGraph.configLabel dir c₀
  obtain ⟨x₀, hx₀, -⟩ := key c₀ hc₀ l₀ rfl
  have hsimple : ∀ a, Simple (F.obj (S a)) := fun a => simple_obj_of_finrank_end (hend a)
  choose g hg using fun v => exists_dual_family ℂ (G.vertexBasis hb hΓ σ l₀ v)
  let ψ : ∀ v, G.coupColour (G.alongBranching dir) (F.obj ∘ fun e => S (l₀ e)) v ⟶ 𝟙_ W := fun v =>
    eqToHom (hF.obj_coupColour G _ _ v).symm ≫ F.map (g v (x₀ v)) ≫ eqToHom hF.obj_unit
  obtain ⟨f, hf, hother, z, hz, hsame⟩ := hprobe (fun e => S (l₀ e)) (fun e => hsimple _) ψ
  refine ⟨fun K => z⁻¹ * f K, hf.map_linear (LinearMap.mulLeft ℂ z⁻¹), fun c hc => ?_⟩
  by_cases hl : ThickGraph.configLabel dir c = l₀
  · obtain ⟨x, hx, hfig⟩ := key c hc l₀ hl
    have hval := hsame _ (fun v => eqToHom hF.obj_unit.symm ≫
        F.map (G.vertexBasis hb hΓ σ l₀ v (x v)) ≫ eqToHom (hF.obj_coupColour G _ _ v))
      (fun v => Assembly.arrow_mk_eqToHom _ _ _) _ hfig (fun v => if x v = x₀ v then 1 else 0)
      fun v => by
        have hmap : ∀ a : ℂ, eqToHom hF.obj_unit.symm ≫ F.map (a • 𝟙 (𝟙_ C)) ≫
            eqToHom hF.obj_unit = a • 𝟙 (𝟙_ W) := fun a => by
          rw [F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
            eqToHom_trans, eqToHom_refl]
        rw [← hmap]
        simp only [ψ, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (F.map _), ← F.map_comp, hg v]
        split_ifs <;> simp
    dsimp only
    rw [hval, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    by_cases he : c = c₀
    · refine ⟨fun _ => Finset.prod_eq_one fun v _ => if_pos ?_, fun h => absurd he h⟩
      subst he
      simpa [ThickGraph.vertexState] using
        stateConfig_injective hb hΓ v ((hx v).symm.trans (hx₀ v))
    · refine ⟨fun h => absurd h he, fun _ => ?_⟩
      obtain ⟨v, hv⟩ : ∃ v, x v ≠ x₀ v := by
        by_contra hall
        push Not at hall
        exact he (localConfig_injective hb (funext fun v => by simp only [hx v, hx₀ v, hall v]))
      exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)
  · obtain ⟨x, -, hfig⟩ := key c hc _ rfl
    obtain ⟨e, he⟩ := Function.ne_iff.1 hl
    have hzero := hother _ _ _ hfig (fun e => hsimple _) ⟨e, ⟨fun i => he (hinj _ _
      ⟨F.preimageIso i⟩)⟩⟩
    refine ⟨fun h => absurd (by rw [h]) hl, fun _ => ?_⟩
    dsimp only
    rw [hzero, mul_zero]

/-- **Detection in a premodular category**: the probes of its Drinfeld centre tell the states of
the admissible configurations apart. -/
theorem exists_stateDetection_premodular [DecidableEq E] (hC : TensorCat.IsPremodular ℂ θ)
    (hS : B.IsCoordinatesOf θ S)
    (G : ThickGraph Γ) {dir : E → D} (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    (σ : Splittings B θ S)
    {c₀ : (x : E ⊕ V) → T.SiteBasis Γ x} (hc₀ : ∀ v, T.IsAdmissibleAt Γ dir c₀ v) :
    ∃ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ G.core f ∧
      ∀ c, (∀ v, T.IsAdmissibleAt Γ dir c v) →
        f (G.stateOf hb hΓ σ isSpaceChart_id (subset_univ _) c) = if c = c₀ then 1 else 0 := by
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨θZ, hmod, hdimZ, htw, -⟩ := exists_modular_centre_extends hC
  have := hC.1
  have := hmod.1.1
  have := hmod.2.choose
  have := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  have := DrinfeldCenter.full_ofBraided (C := C)
  have := DrinfeldCenter.faithful_ofBraided (C := C)
  have := DrinfeldCenter.additive_ofBraided (C := C)
  have := DrinfeldCenter.linear_ofBraided (k := ℂ) (C := C)
  have hF := isRecolouring_ofBraided θ θZ htw
  obtain ⟨f, hf, hval⟩ := exists_stateDetection hF.toIsStrictOnObjects G hb hΓ σ
    (Coordinates.eq_of_iso hS) (Coordinates.finrank_end hS)
    (G.exists_probeInvariant hΓ _ hF hmod hdimZ) hc₀
  refine ⟨f, hf, fun c hc => ?_⟩
  split_ifs with h
  exacts [(hval c hc).1 h, (hval c hc).2 h]

end LatticeConjectures.Skein
