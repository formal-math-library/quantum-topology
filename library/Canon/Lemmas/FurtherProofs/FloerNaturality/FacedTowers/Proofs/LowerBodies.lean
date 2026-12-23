/-
The first handlebody of the pair at the end of a tower of bends.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.BodyTowers
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryPairs

/-!
# The first handlebody at the end of a tower

Bends along a tower add the discs of the tower to the first handlebody of a pair. So a homomorphism
of the fundamental group of the last surface under which the circles of the tower die comes from one
of the first surface, and the first handlebody dies under the one if and only if it does under the
other. This determines the pair at the end of the tower when the Chern class is torsion.

## Main results

* `FurtherProofs.FloerNaturality.Tower.IsAlong.exists_hom`: homomorphisms under which the circles
  of a tower die;
* `FurtherProofs.FloerNaturality.Tower.IsAlong.bounds_lower`,
  `Tower.IsAlong.bounds_lower_of_disjoint`: circles that bound;
* `FurtherProofs.FloerNaturality.Tower.IsAlong.towerPair_eq`: the pair.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F : BasedSurface} {G : Type*} [Group G] {C : Type u} [Category.{v} C]
  (M : ModelTheory bodyPairs C)

/-- Bends keep torsion classes. -/
theorem BodyPair.IsTorsion.towerPair {P : BodyPair F₀} (h : P.IsTorsion) (t : Tower F₀ F) :
    BodyPair.IsTorsion (M.toBendTheory.towerPair t P) := by
  induction t with
  | refl => exact h
  | move g t ih => exact ih.move g
  | handle K e t ih => exact ih.bend K e

/-- Pairs with torsion classes are equal when the handlebodies are. -/
theorem BodyPair.IsTorsion.eq {P Q : BodyPair F} (hP : P.IsTorsion) (hQ : Q.IsTorsion)
    (hl : P.lower = Q.lower) (hu : P.upper = Q.upper) : P = Q :=
  BodyPair.ext hl hu (by rw [hP.label_eq, hQ.label_eq, hl, hu])

namespace Tower.IsAlong

variable {ι : FundamentalGroup F₀ F₀.point →* G} {X : Body F₀} {U : Body F} {c : Set (Set F)}
  {ρ : FundamentalGroup F F.point →* G} {t : Tower F₀ F} (h : t.IsAlong ι X ρ U c)
  (hc : F.IsCircleSystem c)
include h hc

/-- The circles of the tower bound in the first handlebody. -/
theorem bounds_lower (P : BodyPair F₀) {γ : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ∈ c) :
    (BodyPair.lower (M.toBendTheory.towerPair t P)).Bounds γ := by
  induction h with
  | move g h => exact absurd hγ (notMem_empty _)
  | @handle F ρ c K e ρ' U t hK _ _ ih =>
    by_cases hr : γ.range = K.curve.range
    · exact (K.bounds_addCut _).of_range_eq hr.symm
    · have hd : Disjoint γ.range K.curve.range := hc.disjoint hγ hK hr
      obtain ⟨γ', -, hγ'⟩ := K.exists_curve hd
      have h := K.bounds_add_of_bounds (b := none)
        (by rwa [show K.curve.range ∪ (K.rim none).range = K.curve.range from union_self _])
        hγ'.symm (ih (hc.after hK) ⟨_, ⟨hγ, hr⟩, hγ'.symm⟩)
      rwa [← Cut.addCut_eq_add] at h

/-- **Homomorphisms under which the circles of a tower die** come from the first surface. -/
theorem exists_hom {α : G →* FundamentalGroup F₀ F₀.point} (hα : α.comp ι = MonoidHom.id _)
    {A : Type*} [Group A] {θ : FundamentalGroup F F.point →* A}
    (hθ : ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.range ∈ c → Body.Bounds θ.ker γ) :
    ∃ ν : FundamentalGroup F₀ F₀.point →* A,
      (∀ P : BodyPair F₀, BodyPair.lower (M.toBendTheory.towerPair t P) ≤ θ.ker ↔
        P.lower ≤ ν.ker) ∧
      ∀ {γ : SimpleClosedCurve (𝓡 2) F}, Disjoint γ.range (⋃₀ c) →
        (Body.Bounds θ.ker γ ↔ Body.Bounds (ν.comp (α.comp ρ)).ker γ) := by
  induction h with
  | @move F ρ g h =>
    refine ⟨θ.comp g.loops, fun P => ?_, fun {γ} _ => ?_⟩
    · rw [← MonoidHom.comap_ker]
      exact Subgroup.map_le_iff_le_comap
    · have h1 : g.loops.comp (α.comp ρ) = MonoidHom.id _ := by
        refine MonoidHom.ext fun x => ?_
        obtain ⟨x, rfl⟩ := g.loops_surjective x
        exact congrArg g.loops (DFunLike.congr_fun
          ((congrArg α.comp h).trans hα : (α.comp ρ).comp g.loops = _) x)
      rw [MonoidHom.comp_assoc, h1, MonoidHom.comp_id]
  | @handle F ρ c K e ρ' U t hK hρ _ ih =>
    obtain ⟨θ₀, hθ₀⟩ := K.exists_lifts (hθ _ hK)
    obtain ⟨ν, h1, h2⟩ := ih (hc.after hK) (θ := θ₀) fun γ' hγ' => by
      obtain ⟨S, hS, hSγ⟩ := hγ'
      obtain ⟨γ, rfl⟩ := hc.exists_curve S hS.1
      exact (hθ₀.bounds_iff (hc.disjoint hS.1 hK hS.2) hSγ).2 (hθ γ hS.1)
    refine ⟨ν, fun P => ?_, fun {γ} hγ => ?_⟩
    · rw [← h1]
      show K.addCut _ ≤ θ.ker ↔ _
      rw [Cut.addCut_eq_add]
      exact ⟨hθ₀.le_ker, Cut.add_le_ker (b := none) hθ₀.bounds fun p q hp =>
        hθ₀.apply_eq p q fun t ht => hp t (.inl ht)⟩
    · have hd : Disjoint γ.range K.curve.range := hγ.mono_right (subset_sUnion_of_mem hK)
      obtain ⟨γ', -, hγ'⟩ := K.exists_curve hd
      rw [← hθ₀.bounds_iff hd hγ'.symm, h2, ((hρ.comp α).comp ν).bounds_iff hd hγ'.symm]
      refine disjoint_sUnion_right.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      rw [hγ']
      exact K.disjoint_image_toFun hd (hc.disjoint hS.1 hK hS.2)
        (hγ.mono_right (subset_sUnion_of_mem hS.1))

variable {α : G →* FundamentalGroup F₀ F₀.point} (hα : α.comp ι = MonoidHom.id _)
include hα

/-- Circles off those of the tower bound in the first handlebody when they did so before. -/
theorem bounds_lower_of_disjoint {P : BodyPair F₀} {γ : SimpleClosedCurve (𝓡 2) F}
    (hγ : Disjoint γ.range (⋃₀ c)) (hb : Body.Bounds (P.lower.comap (α.comp ρ)) γ) :
    (BodyPair.lower (M.toBendTheory.towerPair t P)).Bounds γ := by
  have hn := BodyPair.normal_lower (M.toBendTheory.towerPair t P)
  have hk := QuotientGroup.ker_mk' (BodyPair.lower (M.toBendTheory.towerPair t P))
  obtain ⟨ν, h1, h2⟩ := h.exists_hom M hc hα (θ := QuotientGroup.mk'
    (BodyPair.lower (M.toBendTheory.towerPair t P))) fun γ hγ => by
      rw [hk]
      exact h.bounds_lower M hc P hγ
  rw [hk] at h1 h2
  refine (h2 hγ).2 (hb.mono ?_)
  rw [← MonoidHom.comap_ker]
  exact Subgroup.comap_mono ((h1 P).1 le_rfl)

/-- **The pair at the end of a tower**, with a torsion class. Its first handlebody is every one in
which the circles of the tower bound and enough circles off them. -/
theorem towerPair_eq {P : BodyPair F₀} (hP : P.IsTorsion) (hX : P.upper = X) {Q : BodyPair F}
    (hQ : Q.IsTorsion) (hU : Q.upper = U)
    (hQc : ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.range ∈ c → Q.lower.Bounds γ)
    (hQP : ∀ W : Body F₀, W.Normal → (∀ γ : SimpleClosedCurve (𝓡 2) F, Disjoint γ.range (⋃₀ c) →
      Q.lower.Bounds γ → Body.Bounds (W.comap (α.comp ρ)) γ) → P.lower ≤ W) :
    M.toBendTheory.towerPair t P = Q := by
  refine (hP.towerPair M t).eq hQ ?_ ((h.upper_towerPair M hX).trans hU.symm)
  have hn := Q.normal_lower
  have hk := QuotientGroup.ker_mk' Q.lower
  obtain ⟨ν, h1, h2⟩ := h.exists_hom M hc hα (θ := QuotientGroup.mk' Q.lower) fun γ hγ => by
    rw [hk]
    exact hQc γ hγ
  rw [hk] at h1 h2
  refine Body.eq_of_le (BodyPair.exists_lower _) Q.exists_lower ((h1 P).2 (hQP _ inferInstance
    fun γ hγ hb => ?_))
  rw [MonoidHom.comap_ker]
  exact (h2 hγ).1 hb

end Tower.IsAlong

end FurtherProofs.FloerNaturality

end
