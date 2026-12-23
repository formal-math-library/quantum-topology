/-
Mapping classes acting on the flat sections of the projectivised Verlinde bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Unique
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Lift
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Marking.MappingClass
import Canon.QuantumRep.SUn.MappingClassRep

/-!
# The action on flat sections

Where translations carry flat sections of the Verlinde bundle to flat sections, the mapping classes
act on the flat sections of the projectivised bundle: lifts are unique up to constants, and inner
automorphisms do not move the lines.

## Main results

* `FurtherTheory.Faithful.exists_action`
-/

open FurtherTheory.Faithful.Marking FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

section Translate

variable {hu : Q.IsHitchinOperator k u}

/-- Two translations of flat sections by automorphisms that differ by an inner one agree up to
scalars, whatever the lifts. -/
theorem exists_translate_eq_smul [PreconnectedSpace (IrrTotal Q)]
    {α β : SurfaceGroupExtension.centreAut g} {x : SurfaceGroupExtension g}
    (e : β = innerCentreAut g x * α)
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (Ψ' : Q.BundleLift fun m m' => m' = β • m)
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hT : Q.IsCovariantConstant k u hu T)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ a : ℂ, Q.translate β Ψ' T h = a • Q.translate α Ψ T h := by
  obtain ⟨c, hc⟩ := exists_lift_eq_smul (α := β)
    { Ψ with rel_proj := fun p => by rw [e, mul_smul, innerCentreAut_smul, Ψ.rel_proj] } Ψ'
  have hs := sameMarkedStructure_conj (isTeichmullerPoint_comp hh α) (h x)
  have hβ : h.comp β.1.toMonoidHom =
      (MulAut.conj (h x)).toMonoidHom.comp (h.comp α.1.toMonoidHom) := MonoidHom.ext fun y => by
    rw [e]
    exact (map_mul h _ _).trans (congrArg₂ (· * ·) (map_mul h _ _) (map_inv h _))
  obtain ⟨a, ha⟩ := hT.2.1 _ _ hs.1 hs.2.1 hs
  refine ⟨(c : ℂ) ^ (k : ℕ) * a, funext fun p => ?_⟩
  have h1 : c • (Ψ'.restrict.symm p).1 = (Ψ.restrict.symm p).1 := Ψ.toHomeomorph.injective (by
    rw [Ψ.map_smul, ← Ψ.restrict_apply, ← Ψ.restrict_apply, Equiv.apply_symm_apply]
    exact (congrArg Subtype.val (hc (Ψ'.restrict.symm p))).trans
      (congrArg Subtype.val (Ψ'.restrict.apply_symm_apply p)))
  change T (h.comp β.1.toMonoidHom) (Ψ'.restrict.symm p) =
    (c : ℂ) ^ (k : ℕ) * a * T (h.comp α.1.toMonoidHom) (Ψ.restrict.symm p)
  rw [hβ, ← (hT.1 _ hs.2.1).1.1.2 c _ _ h1, ha, Pi.smul_apply, smul_eq_mul]
  ring

/-- The identity lifts the trivial mapping class. -/
def idLift (Q : QuantumModuli g n d) :
    Q.BundleLift fun m m' => m' = (1 : SurfaceGroupExtension.centreAut g) • m where
  toHomeomorph := Homeomorph.refl _
  map_smul _ _ := rfl
  rel_proj p := (one_smul _ _).symm
  restrict := Equiv.refl _
  restrict_apply _ := rfl
  contMDiff_restrict := contMDiff_id
  contMDiff_restrict_symm := contMDiff_id
  map_θ p v := by
    rw [Equiv.coe_refl, mfderiv_id]
    rfl

/-- Translations compose. -/
theorem translate_translate {α β : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (Ψ' : Q.BundleLift fun m m' => m' = β • m)
    (Ψ'' : Q.BundleLift fun m m' => m' = (α * β) • m)
    (h : Ψ''.restrict = Ψ'.restrict.trans Ψ.restrict)
    (T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ) :
    Q.translate (α * β) Ψ'' T = Q.translate α Ψ (Q.translate β Ψ' T) := funext fun ι => by
  have e : ι.comp (α * β).1.toMonoidHom = (ι.comp α.1.toMonoidHom).comp β.1.toMonoidHom :=
    MonoidHom.ext fun x => rfl
  have h1 : Q.translate (α * β) Ψ'' T ι = T (ι.comp (α * β).1.toMonoidHom) ∘ Ψ''.restrict.symm :=
    rfl
  rw [h1, e, h]
  rfl

end Translate

section Action

variable (hu : Q.IsProjectiveHitchinConnection k u)
  (htr : ∀ α (Ψ : Q.BundleLift fun m m' => m' = α • m) T,
    Q.IsCovariantConstant k u hu.toIsHitchinOperator T →
      Q.IsCovariantConstant k u hu.toIsHitchinOperator (Q.translate α Ψ T))

/-- The translation of flat sections of the projectivised bundle. -/
def translateFlat (α : SurfaceGroupExtension.centreAut g)
    (Ψ : Q.BundleLift fun m m' => m' = α • m) :
    Q.FlatProjectiveSection k u hu → Q.FlatProjectiveSection k u hu :=
  Quotient.map (fun T => ⟨Q.translate α Ψ T.1, htr α Ψ T.1 T.2⟩) fun T T' e h hh => by
    obtain ⟨a, ha⟩ := e _ (isTeichmullerPoint_comp hh α)
    exact ⟨a, funext fun p => congrFun ha (Ψ.restrict.symm p)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}

/-- The mapping classes act on the flat sections. -/
theorem exists_action [PreconnectedSpace (IrrTotal Q)]
    (hlift : ∀ α : SurfaceGroupExtension.centreAut g,
      Nonempty (Q.BundleLift fun m m' => m' = α • m))
    (hind : ∀ φ : Surface.Mod Sg.orientation ({p} : Set S),
      ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α) :
    ∃ ρ : Surface.Mod Sg.orientation ({p} : Set S) →*
        Equiv.Perm (Q.FlatProjectiveSection k u hu),
      ∀ φ α, Surface.Mod.InducesExtensionAut Sg μ φ α →
        ∀ Ψ : Q.BundleLift fun m m' => m' = α • m, ∀ x, ρ φ x = translateFlat hu htr α Ψ x := by
  have key : ∀ {φ α β}, Surface.Mod.InducesExtensionAut Sg μ φ α →
      Surface.Mod.InducesExtensionAut Sg μ φ β → ∀ (Ψ : Q.BundleLift fun m m' => m' = α • m)
        (Ψ' : Q.BundleLift fun m m' => m' = β • m),
        translateFlat hu htr α Ψ = translateFlat hu htr β Ψ' := fun {φ α β} hα hβ Ψ Ψ' => by
    obtain ⟨x, hx⟩ := exists_conj hα hβ
    funext y
    induction y using Quotient.inductionOn with
    | _ T => exact Quotient.sound fun h hh => exists_translate_eq_smul hx Ψ Ψ' T.2 hh
  choose α hα using hind
  have Ψ := fun φ => (hlift (α φ)).some
  refine ⟨MonoidHom.toHomPerm
    { toFun := fun φ => translateFlat hu htr (α φ) (Ψ φ)
      map_one' := ?_
      map_mul' := fun φ ψ => ?_ }, fun φ β hβ Ψ' x => congrFun (key (hα φ) hβ (Ψ φ) Ψ') x⟩
  · rw [key (hα 1) inducesExtensionAut_one (Ψ 1) (idLift Q)]
    funext x
    induction x using Quotient.inductionOn with
    | _ T => exact congrArg (Quotient.mk _) (Subtype.ext (funext fun h => rfl))
  · rw [key (hα (φ * ψ)) (inducesExtensionAut_mul (hα φ) (hα ψ)) (Ψ (φ * ψ))
      (transLift (fun a b c h h' => by rw [h', h, mul_smul]) (Ψ ψ) (Ψ φ))]
    funext x
    induction x using Quotient.inductionOn with
    | _ T =>
      exact congrArg (Quotient.mk _) (Subtype.ext (translate_translate (Ψ φ) (Ψ ψ) _ rfl T.1))

end Action

end FurtherTheory.Faithful

end
