/-
The identifications of theta functions with vacua are natural under mapping classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Exists
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Translate
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherProofs.LaszloTransport.Markings

/-!
# Naturality of the identifications of theta functions with vacua

An automorphism `α` of the surface group moves a representation `ρ` to `ρ ∘ α` and a marking `h` to
`h ∘ α`.  A product of loops that glues the bundle of `ρ` for `h` glues that of `ρ ∘ α` for `h ∘ α`,
so that a lift of the mapping class to the line bundle carries an identification for `h ∘ α` to one
for `h`.  As these are unique up to a scalar, they agree up to a scalar.  The signs of the matrices
of the markings do not matter.

## Main results

* `LaszloTransport.exists_vacuaForm_translate_eq_smul`.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped MatrixGroups

namespace LaszloTransport

variable {g N : ℕ}

/-- A product of loops that glues the bundle of `ρ` for the marking `h` glues that of `ρ ∘ α` for
`h ∘ α`. -/
theorem isGluingOf_precompRep {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g N 0}
    {w : List (RootFactor N)} (hw : IsGluingOf h (fun x => ρ.holonomy (FreeGroup.of x)) w)
    (α : SurfaceGroupExtension.centreAut g) :
    IsGluingOf (h.comp α.1.toMonoidHom) (fun x => (precompRep α ρ).holonomy (FreeGroup.of x))
      w := by
  obtain ⟨A, B, hA, hdet, hρ, hB⟩ := hw
  refine ⟨A, B, fun i j => ?_, ?_, fun x z hz => ?_, hB⟩
  · rw [IsHolomorphicOffOrbit, markedOrbit_comp]
    exact hA i j
  · rwa [markedOrbit_comp]
  · rw [markedOrbit_comp] at hz
    have hθ : ∀ (x : Fin g × Fin 2) (ρ : IrreducibleRep g N 0),
        (extensionHom ρ.1 (PresentedGroup.of (some x))).1 = ρ.holonomy (FreeGroup.of x) :=
      fun x ρ => by
        rw [← coe_extensionHom_mk, FreeGroup.map.of]
        rfl
    have h1 := apply_smul_eq_smul (extensionHom ρ.1) (F := A)
      (fun x z hz => (hρ x z hz).trans (congrArg (· * A z) (hθ x ρ).symm))
      (α.1 (PresentedGroup.of (some x))) z hz
    refine h1.trans (congrArg (· * A z) (Eq.trans ?_ (hθ x (precompRep α ρ))))
    rw [← extensionHom_inv_smul]
    rfl

variable {hN : 2 ≤ N}

/-- Vacua of two markings with the same space of vacua. -/
def vacuaCongr {K : ℕ} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hv : vacuaFibre hN K h = vacuaFibre hN K h') : vacua hN K h ≃ₗ[ℂ] vacua hN K h' :=
  LinearEquiv.ofEq _ _ hv

/-- The identification does not change the linear form of a vacuum. -/
theorem vacuaForm_vacuaCongr {K : ℕ} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hv : vacuaFibre hN K h = vacuaFibre hN K h') (x : vacua hN K h) :
    vacuaForm hN K h' (vacuaCongr hv x) = vacuaForm hN K h x := by
  delta vacuaForm vacuaCongr
  exact LinearEquiv.coe_ofEq_apply hv x

variable {Q : QuantumModuli g N 0} {k : ℕ+} {α : SurfaceGroupExtension.centreAut g}
  (Ψ : Q.BundleLift fun m m' => m' = α • m) {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {hh' : IsTeichmullerPoint h'}
  (hα : projectiveHom h' = (projectiveHom h).comp
    (α : MulAut (SurfaceGroupExtension g)).toMonoidHom)

include hα in
/-- A lift of the mapping class to the line bundle carries the theta functions of the moved marking
to those of the marking. -/
theorem comp_symm_mem_verlindeFibre {s : IrrTotal Q → ℂ} :
    s ∘ Ψ.restrict.symm ∈ Q.verlindeFibre k h hh ↔ s ∈ Q.verlindeFibre k h' hh' := by
  have h1 := Marking.isTeichmullerPoint_comp hh α
  rw [comp_symm_mem_verlindeFibre_iff hh h1, verlindeFibre_congr h1 hh' fun m =>
    complexStructure_congr Q ⟨h1, hh', 1, fun x => by
      rw [one_mul, inv_one, mul_one]
      exact DFunLike.congr_fun hα x⟩ m]

/-- The theta functions of a marking carried to those of the moved one. -/
def verlindeTranslate : Q.verlindeFibre k h hh ≃ₗ[ℂ] Q.verlindeFibre k h' hh' :=
  LinearEquiv.ofLinearMap
    (LinearMap.restrict (LinearMap.funLeft ℂ ℂ Ψ.restrict) fun s hs =>
      (comp_symm_mem_verlindeFibre Ψ hα).1 (by
        rwa [show LinearMap.funLeft ℂ ℂ Ψ.restrict s ∘ Ψ.restrict.symm = s from
          funext fun p => congrArg s (Ψ.restrict.apply_symm_apply p)]))
    (LinearMap.restrict (LinearMap.funLeft ℂ ℂ Ψ.restrict.symm) fun s hs =>
      (comp_symm_mem_verlindeFibre Ψ hα).2 hs)
    (LinearMap.ext fun s => Subtype.ext (funext fun p =>
      congrArg s.1 (Ψ.restrict.symm_apply_apply p)))
    (LinearMap.ext fun s => Subtype.ext (funext fun p =>
      congrArg s.1 (Ψ.restrict.apply_symm_apply p)))

/-- The values of a carried theta function. -/
theorem verlindeTranslate_apply (s : Q.verlindeFibre k h hh) (p : IrrTotal Q) :
    (verlindeTranslate Ψ (hh' := hh') hα s).1 p = s.1 (Ψ.restrict p) := rfl

/-- An identification for the moved marking, read at the marking itself. -/
theorem isThetaIdentification_translate
    {e' : Q.verlindeFibre k h' hh' ≃ₗ[ℂ] vacua hN k (mirrorMarking h')}
    (he' : Q.IsThetaIdentification hN k h' hh' e')
    (hv : vacuaFibre hN k (mirrorMarking h') = vacuaFibre hN k (mirrorMarking h)) :
    Q.IsThetaIdentification hN k h hh
      (((verlindeTranslate Ψ (hh := hh) (hh' := hh') hα).trans e').trans (vacuaCongr hv)) := by
  intro ρ w hw p hp s
  have h1 := he' (precompRep α ρ) w
    ((isGluingOf_congr (mirrorMarking_smul_eq_smul hα)).2 (isGluingOf_precompRep hw α))
    (Ψ.restrict.symm p) (by rw [projIrr_restrict_symm, hp, toModuli_precompRep])
    (verlindeTranslate Ψ hα s)
  simp only [verlindeTranslate_apply, Equiv.apply_symm_apply] at h1
  simp only [LinearEquiv.trans_apply, vacuaForm_vacuaCongr]
  exact h1

include hα in
/-- **The identifications of theta functions with vacua are natural** under mapping classes, up to
a scalar. -/
theorem exists_vacuaForm_translate_eq_smul
    {e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}
    (huniq : ∀ e', Q.IsThetaIdentification hN k h hh e' → ∃ a : ℂ, a ≠ 0 ∧ ∀ s, e' s = a • e s)
    {e' : Q.verlindeFibre k h' hh' ≃ₗ[ℂ] vacua hN k (mirrorMarking h')}
    (he' : Q.IsThetaIdentification hN k h' hh' e') :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (s : Q.verlindeFibre k h' hh') (s' : Q.verlindeFibre k h hh),
      s'.1 = s.1 ∘ Ψ.restrict.symm →
        vacuaForm hN k (mirrorMarking h') (e' s) =
          a • vacuaForm hN k (mirrorMarking h) (e s') := by
  have hv : vacuaFibre hN k (mirrorMarking h') = vacuaFibre hN k (mirrorMarking h) :=
    (vacuaFibre_congr (mirrorMarking_smul_eq_smul hα) hN k).trans
      (vacuaFibre_comp (mirrorMarking h) α.1 hN k)
  obtain ⟨a, ha, h1⟩ := huniq _ (isThetaIdentification_translate Ψ hα he' hv)
  refine ⟨a, ha, fun s s' e => ?_⟩
  have e1 : verlindeTranslate Ψ hα s' = s := Subtype.ext (by
    show s'.1 ∘ Ψ.restrict = s.1
    rw [e, Function.comp_assoc, show Ψ.restrict.symm ∘ Ψ.restrict = id from
      funext Ψ.restrict.symm_apply_apply, Function.comp_id])
  have e2 := congrArg (vacuaForm hN k (mirrorMarking h)) (h1 s')
  rw [map_smul, LinearEquiv.trans_apply, LinearEquiv.trans_apply, vacuaForm_vacuaCongr, e1] at e2
  exact e2

end LaszloTransport

end
