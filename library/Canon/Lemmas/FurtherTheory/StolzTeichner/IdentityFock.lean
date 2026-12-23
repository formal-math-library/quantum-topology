import Canon.FurtherTheory.StolzTeichner.FermionicTwist.FockModule
import Canon.Lemmas.FurtherTheory.StolzTeichner.BoundaryValues
import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleFourier
import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordBimodule
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedFock
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderPairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.Summand

/-!
# The Fock module of an identity bordism

The Fock module of the identity bordism of a collar is the Clifford algebra of the collar if the
boundary values of harmonic spinors are dense, as for the circle of length one.

## Main results

* `FurtherTheory.Bordism.closedSpinors_refl`: an identity bordism has no closed spinors except zero.
* `FurtherTheory.Collar.IsCliffordAlgebra.isFockModule_refl`: the Fock module.
* `FurtherTheory.SuperCylinder.mem_closure_boundaryValues`: the boundary values on the circle.
* `FurtherTheory.SuperCylinder.isFockModule_circle`: the Fock module for the circle.
-/

open TopologicalSpace Set Module Filter

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{u}}

/-- A function that vanishes on a dense open set is zero. -/
theorem CSManifold.eq_zero_of_dense (M : CSManifold.{u}) {U V : Opens M.space} (h : V ≤ U)
    (hV : (U : Set M.space) ⊆ closure V) {a : M.functions U} (ha : M.restrict h a = 0) : a = 0 := by
  refine M.ext_eval fun t x hx hxU => ?_
  rw [map_zero]
  refine (grassmannBasis _).ext_elem fun s => ?_
  rw [map_zero, Finsupp.zero_apply]
  by_contra hs
  let l : ExteriorAlgebra ℂ (Fin M.oddDim → ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.lapply s ∘ₗ (grassmannBasis M.oddDim).repr.toLinearMap
  have hl : Continuous fun y : (t.domain ⊓ U : Opens M.space) => l (t.eval y.2.1 y.2.2 a) := by
    refine (applyForm l (t.onCoords U a)).2.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.comp (t.chart.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  obtain ⟨_, ⟨y, hy, rfl⟩, hyV⟩ := mem_closure_iff.1 (hV hxU) _
    ((t.domain ⊓ U).2.isOpenMap_subtype_val _ (isOpen_ne.preimage hl)) ⟨⟨x, hx, hxU⟩, hs, rfl⟩
  refine hy ?_
  change l (t.eval _ _ a) = 0
  rw [← t.eval_restrict h y.2.1 hyV, ha, map_zero, map_zero]

/-- An identity bordism has no closed spinors except zero. -/
theorem Bordism.closedSpinors_refl (Y : Collar S) : (Bordism.refl Y).closedSpinors = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  refine Y.total.eq_zero_of_dense (V := Y.plus ⊔ Y.minus) le_top (fun y _ => ?_) (ha.2 _ ?_)
  · by_cases h : y ∈ range Y.incl
    · exact closure_mono subset_union_left (Y.core_subset_closure h).1
    · exact subset_closure (Y.compl_core.subset h)
  · rw [core_refl]
    exact disjoint_compl_left.mono_left Y.compl_core.superset

/-- Maps of families over a point are determined by their values on global sections. -/
theorem ModuleSheaf.hom_ext_point (hS : S.IsPoint) {V W : ModuleSheaf S} {L L' : Hom (.id S) V W}
    (h : ∀ x : V.sections ⊤, L.app ⊤ x = L'.app ⊤ x) : L = L' := Hom.ext_app fun U x => by
  obtain ⟨-, -, ⟨hu⟩⟩ := hS
  by_cases hU : default ∈ U
  · obtain rfl : U = ⊤ := top_le_iff.1 fun y _ => Subsingleton.elim default y ▸ hU
    exact h x
  · exact W.eq_of_isEmpty (fun y hy => hU (Subsingleton.elim y default ▸ hy)) _ _

/-- The Clifford algebra of a collar is the Fock module of its identity bordism if the boundary
values of harmonic spinors are dense. -/
theorem Collar.IsCliffordAlgebra.isFockModule_refl {Y : Collar S} {V : ModuleSheaf S}
    {m : Bilinear V V V} {e : V.sections ⊤} {j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤}
    (h : Y.IsCliffordAlgebra m e j)
    (hd : ∀ a, a ∈ @closure (Y.core.oddFunctions ⊤)
      ((Y.core.functionsTopology ⊤).induced Subtype.val) Y.boundaryValues) :
    (Bordism.refl Y).IsFockModule m e j m e j m m (Bordism.vacua ![] e) := by
  have he := Bilinear.parity_one h.2.1.2.1
  obtain ⟨-, ⟨h₁, h₂, h₃, h₄, h₅⟩, -⟩ := id h
  have hb : IsBimodule m e m e m m :=
    ⟨h₂, h₁, fun x a b => (h₁ x a b).symm, fun a x b => (h₁ a x b).symm⟩
  refine ⟨h, h, ?_, hb, fun d => ⟨?_, fun a₁ a₀ ⟨_, _, _, _, h₁, h₀⟩ => ?_⟩,
    fun {W} l r h' v hv => ?_⟩
  · rw [Bordism.closedSpinors_refl, finrank_bot]
  · change V.parity ⊤ (d ![] • e) = (-1 : ℤ) ^ 0 • d ![] • e
    rw [map_smul, he, pow_zero, one_smul]
  · obtain rfl : a₁ = a₀ := Subtype.ext (Germ.IsPullback.unique h₁ h₀)
    change m.app ⊤ (j a₁) (d ![] • e) = (-1 : ℤ) ^ 0 • m.app ⊤ (d ![] • e) (j a₁)
    rw [map_smul, map_smul, LinearMap.smul_apply, (h₂ _).1, (h₂ _).2, pow_zero, one_smul]
  · let w := v (.constOfIsEmpty ℂ _ _ 1)
    have hw := hv (.constOfIsEmpty ℂ _ _ 1)
    have hp : W.parity ⊤ w = w := hw.1.trans (by rw [pow_zero, one_smul])
    have hj : ∀ a, l.app ⊤ (j a) w = r.app ⊤ w (j a) := by
      let _ := (Y.core.functionsTopology ⊤).induced
        (Subtype.val (p := (· ∈ Y.core.oddFunctions ⊤)))
      refine fun a => closure_minimal ?_ (isClosed_eq
        ((l.continuous ⊤).comp (h₃.prodMk continuous_const))
          ((r.continuous ⊤).comp (continuous_const.prodMk h₃))) (hd a)
      refine (Submodule.span_le (p := LinearMap.eqLocus ((l.app ⊤).flip w ∘ₗ j)
        (r.app ⊤ w ∘ₗ j))).2 ?_
      rintro b ⟨U, hU, a, ha, hb⟩
      refine (hw.2 b b ⟨U, hU, a, ha, hb, hb⟩).trans ?_
      rw [pow_zero, one_smul]
      rfl
    have key := h.commute h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 hp hj
    let L := l.applyRight w hp
    have hL : ∀ x, L.app ⊤ x = l.app ⊤ x w := fun x =>
      congrArg (l.app ⊤ x) (W.restrict_refl ⊤ w)
    refine ⟨L, ⟨fun a x => ?_, fun x a => ?_, fun d => ?_⟩, fun L' hL' => ?_⟩
    · exact (hL _).trans ((h'.2.1 a x w).trans (congrArg (l.app ⊤ a) (hL x).symm))
    · refine (hL _).trans ((h'.2.1 x a w).trans ?_)
      rw [key, h'.2.2.2]
      exact congrArg (fun x => r.app ⊤ x a) (hL x).symm
    · have ed : d = d ![] • .constOfIsEmpty ℂ _ _ 1 := AlternatingMap.ext fun x => by
        rw [Subsingleton.elim x ![]]
        exact (mul_one _).symm
      refine (hL _).trans (Eq.trans ?_ ((congrArg v ed).trans (map_smul v _ _)).symm)
      change l.app ⊤ (d ![] • e) w = _
      rw [map_smul, LinearMap.smul_apply, (h'.1 _).1]
    · refine hom_ext_point h.1 fun x => Eq.trans ?_ (hL x).symm
      have hw' : L'.app ⊤ e = w :=
        (congrArg (L'.app ⊤) (one_smul ℂ e).symm).trans (hL'.2.2 (.constOfIsEmpty ℂ _ _ 1))
      exact (congrArg (L'.app ⊤) (h₂ x).2.symm).trans ((hL'.1 x e).trans
        (congrArg (l.app ⊤ x) hw'))

namespace SuperCylinder

theorem mode_mem_boundaryValues (k : ℤ) : mode ⊤ 0 k ∈
    (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).boundaryValues :=
  Submodule.subset_span ⟨⊤, subset_univ _, harmonicMode ⊤ 0 k, harmonicMode_mem ⊤ 0 k,
    Collar.isPullback_comp_inclGerm.2 ⟨fun _ => trivial, rfl⟩⟩

/-- The boundary values of harmonic spinors are dense in the spinors on the circle. -/
theorem mem_closure_boundaryValues
    (a : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤) :
    a ∈ @closure _ (((circle ⊤ 0).core.functionsTopology ⊤).induced Subtype.val)
      ((circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).boundaryValues :
        Set ((circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤)) := by
  let _ := (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functionsTopology ⊤
  refine (exists_tendsto_sum_mode a).elim fun c hc => mem_closure_of_tendsto (b := atTop)
    (f := fun s : Finset ℤ => ∑ k ∈ s, c k • mode (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0 k) ?_
      (.of_forall fun s => sum_mem fun k _ => Submodule.smul_mem _ _ (mode_mem_boundaryValues k))
  rw [nhds_induced, tendsto_comap_iff]
  exact hc.congr fun s => (map_sum (Submodule.subtype _) _ _).symm

/-- The Fock module of the identity bordism of the circle is its Clifford algebra. -/
theorem isFockModule_circle {V : ModuleSheaf (superDomain 0 0 ⊤)} {m : Bilinear V V V}
    {e : V.sections ⊤} {j : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤}
    (h : (circle ⊤ 0).IsCliffordAlgebra m e j) :
    (Bordism.refl (circle ⊤ 0)).IsFockModule m e j m e j m m (Bordism.vacua ![] e) :=
  h.isFockModule_refl mem_closure_boundaryValues

end SuperCylinder

end FurtherTheory

end
