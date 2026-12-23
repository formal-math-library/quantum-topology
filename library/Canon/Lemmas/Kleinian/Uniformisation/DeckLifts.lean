/-
Deck transformations of simply connected coverings and lifts of maps of the base.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.Covering.SimplyConnectedCover
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Deck transformations and lifts

On a simply connected covering the fundamental group of the base acts by deck transformations,
freely and transitively on the fibres; a class takes the base point to the end of the lift of its
inverse.  A lift of a map of the base intertwines the two deck actions along the induced map of
fundamental groups.

## Main results

* `IsCoveringMap.exists_deckAction`: the deck action of the fundamental group.
* `IsCoveringMap.exists_lift_over`: lifts of maps of the base.
* `IsCoveringMap.lift_commute`: a lift commutes with corresponding deck transformations.
-/

open Function Set Topology
open scoped Manifold ContDiff

namespace IsCoveringMap

variable {E E' X Y : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [TopologicalSpace Y] {p : E → X} {q : E' → Y}

omit [TopologicalSpace X] in
/-- A lift of a map of the base commutes with two deck transformations which it matches at one
point. -/
theorem lift_commute [PreconnectedSpace E] (hq : IsCoveringMap q) {f : X → Y} {F : E → E'}
    (hF : Continuous F) (hFf : ∀ a, q (F a) = f (p a)) {s : E → E} (hs : Continuous s)
    (hsp : ∀ a, p (s a) = p a) {t : E' → E'} (ht : Continuous t) (htq : ∀ a, q (t a) = q a)
    {e : E} (he : F (s e) = t (F e)) (a : E) : F (s a) = t (F a) :=
  congrFun (hq.eq_of_comp_eq (hF.comp hs) (ht.comp hF) (funext fun b => by
    simp only [Function.comp_apply, hFf, hsp, htq]) e he) a

/-- A homeomorphism of the base lifts to a homeomorphism of simply connected coverings which
carries a given point to a given point over its image. -/
theorem exists_lift_over [SimplyConnectedSpace E] [SimplyConnectedSpace E']
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace E'] (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) (f : X ≃ₜ Y) {e : E} {e' : E'} (he : q e' = f (p e)) :
    ∃ F : E ≃ₜ E', F e = e' ∧ ∀ a, q (F a) = f (p a) := by
  obtain ⟨F, hF, hFe⟩ :=
    (hp.homeomorph_comp f).exists_homeomorph_of_simplyConnected hq e e' he.symm
  exact ⟨F, hFe, fun a => congrFun hF a⟩

/-- The fundamental group of the base acts on a simply connected covering by deck
transformations, freely and transitively on each fibre, and every deck transformation arises: a
class takes the point `e` to the end of the lift of its inverse. -/
theorem exists_deckAction [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) :
    ∃ δ : FundamentalGroup X x →* (E ≃ₜ E), Injective δ ∧ (∀ γ a, p (δ γ a) = p a) ∧
      (∀ γ a, δ γ a = a → γ = 1) ∧ (∀ a b, p a = p b → ∃ γ, δ γ a = b) ∧
      (∀ φ : E ≃ₜ E, (∀ a, p (φ a) = p a) → ∃ γ, δ γ = φ) ∧
      ∀ γ : FundamentalGroup X x,
        δ γ e = (hp.monodromy (γ⁻¹ : FundamentalGroup X x) e : E) := by
  have ext' : ∀ {S T : E ≃ₜ E}, (∀ a, p (S a) = p a) → (∀ a, p (T a) = p a) →
      ∀ {a : E}, S a = T a → S = T := fun {S T} hS hT a h =>
    Homeomorph.ext fun b => congrFun (hp.eq_of_comp_eq S.continuous T.continuous
      (funext fun c => (hS c).trans (hT c).symm) a h) b
  have hex : ∀ a b, p a = p b → ∃ T : E ≃ₜ E, T a = b ∧ ∀ c, p (T c) = p c := fun a b h =>
    hp.exists_lift_over hp (Homeomorph.refl X) h.symm
  choose T hT hTp using fun γ : FundamentalGroup X x =>
    hex e (hp.monodromy γ e) (e.2.trans (hp.monodromy γ e).2.symm)
  have hmul : ∀ α β, T (α * β) = T β * T α := fun α β => by
    refine ext' (hTp _) (fun a => (hTp β (T α a)).trans (hTp α a)) (a := (e : E)) ?_
    change T (α * β) (e : E) = T β (T α e)
    rw [hT, hT, FundamentalGroup.mul_def, hp.monodromy_trans_apply]
    refine Eq.trans ?_ (hp.map_monodromy hp (T β).continuous (hTp β) α e).symm
    exact congrArg (fun w => (hp.monodromy α w : E)) (Subtype.ext (hT β).symm)
  have hone : T 1 = 1 := ext' (hTp 1) (fun _ => rfl) (a := (e : E)) <| by
    rw [hT, FundamentalGroup.one_def, hp.monodromy_refl]
    rfl
  have hfree : ∀ γ a, T γ a = a → γ = 1 := fun γ a h => by
    have h1 : T γ = T 1 := (ext' (hTp γ) (fun _ => rfl) h).trans hone.symm
    exact (hp.monodromy_bijective_of_simplyConnected e).1 (Subtype.ext (by rw [← hT, ← hT, h1]))
  have hall : ∀ φ : E ≃ₜ E, (∀ a, p (φ a) = p a) → ∃ γ, T γ = φ := fun φ hφ => by
    obtain ⟨γ, hγ⟩ := hp.monodromy_surjective_of_pathConnected e ⟨φ e, (hφ e).trans e.2⟩
    exact ⟨γ, ext' (hTp γ) hφ ((hT γ).trans (congrArg Subtype.val hγ))⟩
  let δ : FundamentalGroup X x →* (E ≃ₜ E) :=
    { toFun := fun γ => T γ⁻¹
      map_one' := by rw [inv_one, hone]
      map_mul' := fun α β => by rw [mul_inv_rev, hmul] }
  have hδ : ∀ γ a, δ γ a = a → γ = 1 := fun γ a h => inv_eq_one.1 (hfree _ a h)
  refine ⟨δ, (injective_iff_map_eq_one δ).2 fun γ h => hδ γ e (by rw [h]; rfl),
    fun γ => hTp _, hδ, fun a b h => ?_, fun φ hφ => ?_, fun γ => hT _⟩
  · obtain ⟨φ, hφ, hφp⟩ := hex a b h
    obtain ⟨γ, rfl⟩ := hall φ hφp
    exact ⟨γ⁻¹, by change T γ⁻¹⁻¹ a = b; rw [inv_inv, hφ]⟩
  · obtain ⟨γ, rfl⟩ := hall φ hφ
    exact ⟨γ⁻¹, congrArg T (inv_inv γ)⟩

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {E E' X Y G H : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [TopologicalSpace Y] [Group G] [MulAction G E] [Group H] [MulAction H E'] {p : E → X}
  {q : E' → Y}

end IsQuotientCoveringMap

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup V']
  [NormedSpace 𝕜 V'] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {HV HV' HW : Type*} [TopologicalSpace HV] [TopologicalSpace HV'] [TopologicalSpace HW]
  {I : ModelWithCorners 𝕜 V HV} {J : ModelWithCorners 𝕜 V' HV'} {K : ModelWithCorners 𝕜 W HW}
  {Z E X : Type*} [TopologicalSpace Z] [ChartedSpace HV Z] [TopologicalSpace E]
  [ChartedSpace HV' E] [TopologicalSpace X] [ChartedSpace HW X] {n : WithTop ℕ∞}
  {q : E → X} {F : Z → E} {g : Z → X}

end Smooth
