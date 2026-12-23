import Canon.Lemmas.FurtherTheory.PointDefects.Extension
import Canon.Lemmas.FurtherTheory.TrivialRT.InvariantStates
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.AddsPoints

/-!
# The trivial theory with points exists

The theory without points extends to the bordisms with points, the balls around points having the
states of their labels.

* `DefectTQFT.exists_extension_pointDefect`: the extension.
-/

universe u

open CategoryTheory MonoidalCategory DefectTQFT.StratifiedComplex FurtherTheory
  FurtherTheory.PointDefects

noncomputable section

namespace DefectTQFT

open Ribbonisation

variable {k : Type u} [Field k]

/-- A theory isomorphic to the theory without points is that theory. -/
theorem IsEulerRTTheory.of_iso {Z Z' : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
    [Z'.Braided] {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      Z.obj X →ₗ[k] (EndColouring X.complex → k)} (hι : IsEulerRTTheory Z ι) (e : Z' ≅ Z)
    [NatTrans.IsMonoidal e.hom] :
    IsEulerRTTheory Z' fun X μ => ι X μ ∘ₗ (e.hom.app X).hom := by
  obtain ⟨hinj, hrange, hmap, hprod⟩ := hι
  have he (X) : Function.Bijective (e.hom.app X).hom :=
    ConcreteCategory.bijective_of_isIso (e.hom.app X)
  refine ⟨fun X μ => (hinj X μ).comp (he X).1, fun X μ W d hW => ?_, fun X Y μ ν W d z => ?_,
    fun X Y μ ν ρ a b c h₁ h₂ y z => ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (he X).2)]
    exact hrange X μ W d hW
  · refine Eq.trans (congrArg (ι Y ν) ?_) (hmap X Y μ ν W d _)
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.naturality W.toHom)) z
  · refine Eq.trans (congrArg (fun v => ι (X.tensor Y) ρ v c) ?_)
      (hprod X Y μ ν ρ a b c h₁ h₂ _ _)
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (NatTrans.IsMonoidal.tensor (τ := e.hom) X Y)) (y ⊗ₜ z)

/-- The sphere around a point is that of the state of its label. -/
theorem class_mk_eq_sphere {S : DefectObj (eulerRTData k)} {x : SignedPointDefect k} {s : ℤˣ}
    (h : Class.mk ((addPoints k).obj S).complex = (trivialRTData k).adjacency 0 x s) :
    Class.mk S.complex = (x.1 s).sphere := by
  obtain ⟨K, hK, -⟩ := (x.1 s).exists_isDefectSphere
  have h' : Class.mk (S.complex.mapLabel (addPoints k).label) =
      Class.mk (K.mapLabel (addPoints k).label) := h.trans (congrArg pointedClass hK.symm)
  exact (class_mk_eq_mk_iff.2 (equivalent_of_mapLabel DefectMap.AddsPoints.injective
    (class_mk_eq_mk_iff.1 h'))).trans hK

variable {Z₀ : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z₀.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    Z₀.obj X →ₗ[k] (EndColouring X.complex → k)}

/-- **The theory without points extends to the bordisms with points**, the balls around points
having the states of their labels. -/
theorem exists_extension_pointDefect (hι : IsEulerRTTheory Z₀ ι) :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) (_ : Z.Braided)
      (e : (addPoints k).functor ⋙ Z ≅ Z₀), NatTrans.IsMonoidal e.hom ∧
        ∀ (x : SignedPointDefect k) (ε : ℤˣ) (S : DefectObj (eulerRTData k))
          (B : DefectBordism (DefectObj.empty (trivialRTData k)) ((addPoints k).obj S)),
          FurtherTheory.IsPointBall B x ε → ∀ hS μ,
            ι S μ ((e.hom.app S).hom (stateOf Z B)) = (x.1 ε).state S hS μ := by
  choose ψ hψ hψ' using fun x : PointDefect k => x.exists_state_eq hι
  let Ψ (j : PointBall (addPoints k)) : 𝟙_ (ModuleCat.{u} k) ⟶ Z₀.obj j.sphere :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (ψ (j.label.1 j.sign) j.sphere
      (class_mk_eq_sphere (class_mk_eq_of_isPointBall j.isPointBall))))
  obtain ⟨Z, hZ, e, he, hst⟩ := exists_extension_of_addsPoints Z₀ Ψ fun i j f hx hs => by
    obtain ⟨S, x, ε, B, hB⟩ := i
    obtain ⟨S', x', ε', B', hB'⟩ := j
    obtain rfl : x = x' := hx
    obtain rfl : ε = ε' := hs
    obtain ⟨W, hW, hWf⟩ := exists_isShell f
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    refine (congrArg _ (one_smul k _)).trans (.trans ?_ (one_smul k _).symm)
    rw [← hWf]
    exact hψ' (x.1 ε) S S' _ _ W hW
  refine ⟨Z, hZ, e, he, fun x ε S B hB hS μ => (congrArg (ι S μ) ?_).trans (hψ _ S hS μ).symm⟩
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hst ⟨S, x, ε, B, hB⟩)) (1 : k)).trans
    (one_smul k _)

end DefectTQFT
