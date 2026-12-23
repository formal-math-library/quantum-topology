import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LoopAddition
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The boundary of a gluing

When the loops at compatible sections of the three fibrations under a gluing have tensor products
as components, the components of the gluing whose legs lie in the components of the sections are
the cokernel of the two maps of loops, tensored with the argument.

## Main results

* `LanglandsSpectral.exists_natural_boundary_of_gluing`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat TensorProduct
open HigherCat (IsHomotopyPullback)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

variable {K : Type u} [CommRing K]

/-- The image of a map out of pairs, tensored, is the sum of the images. -/
theorem range_rTensor_coprod {M₁ M₂ M : ModuleCat.{u} K} (ρ₁ : M₁ ⟶ M) (ρ₂ : M₂ ⟶ M)
    (V : ModuleCat.{u} K) :
    LinearMap.range ((ρ₁.hom.coprod ρ₂.hom).rTensor V) =
      LinearMap.range (ρ₁.hom.rTensor V) ⊔ LinearMap.range (ρ₂.hom.rTensor V) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul m v =>
      rw [LinearMap.rTensor_tmul, LinearMap.coprod_apply, TensorProduct.add_tmul]
      exact add_mem (Submodule.mem_sup_left ⟨m.1 ⊗ₜ v, rfl⟩)
        (Submodule.mem_sup_right ⟨m.2 ⊗ₜ v, rfl⟩)
  · rw [← LinearMap.coprod_inl ρ₁.hom ρ₂.hom, LinearMap.rTensor_comp, LinearMap.coprod_inl]
    exact LinearMap.range_comp_le_range _ _
  · rw [← LinearMap.coprod_inr ρ₁.hom ρ₂.hom, LinearMap.rTensor_comp, LinearMap.coprod_inr]
    exact LinearMap.range_comp_le_range _ _

variable {C : Type (u + 1)} [Category.{u} C] {T : ModuleCat.{u} K ⥤ C}
  {D X U W : Over (nerve C : SSet.{u + 1})} {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W}
  {s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D}
  {tX : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ X} {tU : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ U}
  {tW : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ W} {M₁ M₂ M : ModuleCat.{u} K}
  {φ₁ : ∀ V : ModuleCat.{u} K,
    M₁ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tX tX) (T.obj V))}
  {φ₂ : ∀ V : ModuleCat.{u} K,
    M₂ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tU tU) (T.obj V))}
  {φ : ∀ V : ModuleCat.{u} K,
    M ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tW tW) (T.obj V))}
  {ρ₁ : M₁ ⟶ M} {ρ₂ : M₂ ⟶ M}

/-- **The boundary**: the components with legs in those of the sections are the cokernel of the
maps of loops, naturally, and the one of a class of loops goes in the fibre product by paths to
the boundary of the loop. -/
theorem exists_natural_boundary_of_gluing (h : a ≫ f = c ≫ g)
    (hsq : ∀ V : ModuleCat.{u} K, IsHomotopyPullback (overFibreMap a (objectVertex (T.obj V)))
      (overFibreMap c (objectVertex (T.obj V))) (overFibreMap f (objectVertex (T.obj V)))
      (overFibreMap g (objectVertex (T.obj V))))
    (hD : leftFibrations D.hom) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hW : leftFibrations W.hom) (ha : s ≫ a = tX) (hc : s ≫ c = tU) (hf : tX ≫ f = tW)
    (hg : tU ≫ g = tW) (hφ : IsTensorComponents T M φ)
    (hρ₁ : IsTensorComponentsMap (loopsMap f hf) ρ₁ φ₁ φ)
    (hρ₂ : IsTensorComponentsMap (loopsMap g hg) ρ₂ φ₂ φ) :
    ∃ ι : ∀ V : ModuleCat.{u} K, (M ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)) ⊗[K] V →
        SSet.π₀ (objectFibre D (T.obj V)),
      (∀ (V V' : ModuleCat.{u} K) (r : V ⟶ V') t,
        (componentsFunctor hD).map (T.map r) (ι V t) = ι V' (r.hom.lTensor _ t)) ∧
      (∀ V, Function.Injective (ι V)) ∧
      (∀ V z, (∃ t, ι V t = z) ↔
        SSet.mapπ₀ (overFibreMap a (objectVertex (T.obj V))) z =
            SSet.π₀.mk (sectionValue tX (objectVertex (T.obj V))) ∧
          SSet.mapπ₀ (overFibreMap c (objectVertex (T.obj V))) z =
            SSet.π₀.mk (sectionValue tU (objectVertex (T.obj V)))) ∧
      ∀ V t, SSet.mapπ₀ (overFibreMap (pathFibreProduct.lift a c h) (objectVertex (T.obj V)))
          (ι V ((LinearMap.range (ρ₁.hom.coprod ρ₂.hom)).mkQ.rTensor V t)) =
        SSet.mapπ₀ (overFibreMap (gluingBoundary (s := tW) (t := tX) (t' := tU) (f := f) (g := g)
          hf hg) (objectVertex (T.obj V))) (φ V t) := by
  obtain rfl : tW = s ≫ a ≫ f := by rw [← hf, ← ha, Category.assoc]
  subst ha hc
  let R := LinearMap.range (ρ₁.hom.coprod ρ₂.hom)
  let q (V : ModuleCat.{u} K) := R.mkQ.rTensor V
  have hq : ∀ V, Function.Surjective (q V) := fun V =>
    LinearMap.rTensor_surjective V R.mkQ_surjective
  have hker : ∀ (V : ModuleCat.{u} K) t t', q V t = q V t' ↔
      t - t' ∈ LinearMap.range (ρ₁.hom.rTensor V) ⊔ LinearMap.range (ρ₂.hom.rTensor V) := by
    intro V t t'
    rw [← sub_eq_zero, ← map_sub, ← range_rTensor_coprod]
    exact rTensor_exact V (LinearMap.exact_map_mkQ_range _) R.mkQ_surjective _
  let P := pathFibreProduct f g
  let δ := gluingBoundary (t := s ≫ a) (t' := s ≫ c) (f := f) (g := g) hf hg
  have hB := leftFibrations_id (nerve C : SSet.{u + 1})
  have hP : leftFibrations P.hom := pathFibreProduct.leftFibrations_hom f g hX hU hW
  have hL := pathFibreProduct.leftFibrations_hom (s ≫ a ≫ f) (s ≫ a ≫ f) hB hB hW
  let e (V : ModuleCat.{u} K) :=
    SSet.mapπ₀ (overFibreMap (pathFibreProduct.lift a c h) (objectVertex (T.obj V)))
  have he : ∀ V, Function.Bijective (e V) := fun V =>
    (isWeakEquivalence_lift_of_gluing (hsq V) hX hU hW h).bijective_mapπ₀
  let d (V : ModuleCat.{u} K) (t : M ⊗[K] V) : SSet.π₀ (objectFibre P (T.obj V)) :=
    SSet.mapπ₀ (overFibreMap δ (objectVertex (T.obj V))) (φ V t)
  have hd : ∀ V t t', d V t = d V t' ↔ q V t = q V t' := by
    intro V t t'
    obtain ⟨l, hl⟩ := SSet.π₀.mk_surjective (φ V t)
    obtain ⟨l', hl'⟩ := SSet.π₀.mk_surjective (φ V t')
    simp only [d, ← hl, ← hl', SSet.mapπ₀_mk]
    rw [hker]
    exact π₀_mk_gluingBoundary_eq_iff_sub_mem hX hU hW hf hg hφ hρ₁ hρ₂ hl hl'
  have hι : ∀ (V : ModuleCat.{u} K) (x : (M ⧸ R) ⊗[K] V),
      ∃ z, e V z = d V (Function.surjInv (hq V) x) := fun V x => (he V).2 _
  choose ι hι using hι
  have key : ∀ V t, e V (ι V (q V t)) = d V t := fun V t =>
    (hι V _).trans ((hd V _ _).2 (Function.surjInv_eq (hq V) _))
  refine ⟨ι, fun V V' r x => ?_, fun V x y hxy => ?_, fun V z => ⟨?_, fun hz => ?_⟩, key⟩
  · obtain ⟨t, rfl⟩ := hq V x
    have hqr : r.hom.lTensor (M ⧸ R) (q V t) = q V' (r.hom.lTensor M t) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    rw [hqr]
    refine (he V').1 ?_
    refine ((NatTrans.naturality_apply (componentsMap hD hP (pathFibreProduct.lift a c h))
      (T.map r) _).trans ?_).trans (key V' _).symm
    refine (congrArg ((componentsFunctor hP).map (T.map r)) (key V t)).trans ?_
    refine (NatTrans.naturality_apply (componentsMap hL hP δ) (T.map r) (φ V t)).symm.trans ?_
    exact congrArg (SSet.mapπ₀ (overFibreMap δ (objectVertex (T.obj V')))) (hφ.map_apply hL r t)
  · obtain ⟨t, rfl⟩ := hq V x
    obtain ⟨t', rfl⟩ := hq V y
    exact (hd V t t').1 (((key V t).symm.trans (congrArg (e V) hxy)).trans (key V t'))
  · rintro ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := hq V x
    obtain ⟨l, hl⟩ := SSet.π₀.mk_surjective (φ V t)
    obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective (ι V (q V t))
    have hzl : SSet.π₀.mk ((overFibreMap (pathFibreProduct.lift a c h)
          (objectVertex (T.obj V))).app _ z) =
        SSet.π₀.mk ((overFibreMap δ (objectVertex (T.obj V))).app _ l) := by
      have h' := key V t
      simp only [d, e, ← hl, ← hz, SSet.mapπ₀_mk] at h'
      exact h'
    rw [← hz, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    constructor
    · have h₁ := congrArg (SSet.mapπ₀ (overFibreMap (pathFibreProduct.fst f g)
        (objectVertex (T.obj V)))) hzl
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, overFibreMap_app_comp _ _
        (Over.OverMorphism.ext (pathFibreProduct.lift_projections a c h).1) z,
        overFibreMap_app_comp δ (pathFibreProduct.fst f g) (pathFibreProduct.mapTerms_fst ..) l]
        at h₁
      refine h₁.trans (congrArg SSet.π₀.mk ?_)
      rw [← overFibreMap_app_comp (pathFibreProduct.fst _ _) (s ≫ a) rfl l]
      exact congrArg ((overFibreMap (s ≫ a) (objectVertex (T.obj V))).app (op ⦋0⦌))
        (eq_identityFibrePoint _)
    · have h₁ := congrArg (SSet.mapπ₀ (overFibreMap (pathFibreProduct.snd f g)
        (objectVertex (T.obj V)))) hzl
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, overFibreMap_app_comp _ _
        (Over.OverMorphism.ext (pathFibreProduct.lift_projections a c h).2.1) z,
        overFibreMap_app_comp δ (pathFibreProduct.snd f g) (pathFibreProduct.mapTerms_snd ..) l]
        at h₁
      refine h₁.trans (congrArg SSet.π₀.mk ?_)
      rw [← overFibreMap_app_comp (pathFibreProduct.snd _ _) (s ≫ c) rfl l]
      exact congrArg ((overFibreMap (s ≫ c) (objectVertex (T.obj V))).app (op ⦋0⦌))
        (eq_identityFibrePoint _)
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hz
    obtain ⟨l, hl⟩ := exists_gluingBoundary_of_gluing hX hU hW s h x hz.1 hz.2
    refine ⟨q V ((φ V).symm (SSet.π₀.mk l)), (he V).1 ((key V _).trans ?_)⟩
    simp only [d, e, Equiv.apply_symm_apply, SSet.mapπ₀_mk]
    exact hl

end LanglandsSpectral

end
