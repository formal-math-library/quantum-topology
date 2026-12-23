/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Average
import Canon.Lemmas.KTheory.Banach.Induction
import Canon.Lemmas.KTheory.Banach.RestrictedRep

/-!
# The induction isomorphism for algebras with continuous actions

For an action of `G` on an algebra `A`, one of `H` on an algebra `B` and a map `A → B`
equivariant along `φ : H → G`, the induced-algebra property needs only to be checked on matrices
over `A` and `B` fixed by the transforms `a ↦ π(g) α_g(a) ρ(g)⁻¹`.  Then the change of group
followed by the map is an isomorphism of the equivariant `K_0`.

## Main results

* `KTheory.AlgAction.isInducedMap_of_twist`: the criterion.
* `KTheory.AlgAction.k0Map_k0Restrict_bijective`: the isomorphism.
* `KTheory.RestrictedRep.hasRestrictedSummands`: the hypothesis on representations holds for a
  compact group inside a group with a faithful matrix representation.
-/

open Matrix

namespace KTheory

namespace AlgAction

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] {α : AlgAction G A} {β : AlgAction H B} {φ : H →* G} {f : A →ₙₐ[ℂ] B}

/-- A map that is equivariant along `φ` is induced when each fixed matrix over the target is
the image of exactly one fixed matrix over the source. -/
theorem isInducedMap_of_twist (hf : ∀ h a, f (α.toFun (φ h) a) = β.toFun h (f a))
    (hlift : ∀ (m n : ℕ) (π' : G →* Matrix (Fin m) (Fin m) ℂ)
      (π : G →* Matrix (Fin n) (Fin n) ℂ), Continuous π' → Continuous π →
        ∀ u : Matrix (Fin m) (Fin n) B, (∀ h, β.twist (π'.comp φ) (π.comp φ) h u = u) →
          ∃! a : Matrix (Fin m) (Fin n) A, (∀ g, α.twist π' π g a = a) ∧ a.map f = u) :
    IsInducedMap α.unitAction β.unitAction φ (unitMap f) (Unitization.fstHom ℂ A)
      (Unitization.fstHom ℂ B) where
  equivariant h x := by ext <;> simp [unitAction_apply, hf h]
  augmentation_comp x := by simp
  augmentation_source g x := by simp [unitAction_apply]
  augmentation_target h x := by simp [unitAction_apply]
  existsUnique_lift m n π' π hπ' hπ u hu hequ := by
    have hu0 : u = (u.map fun x => x.snd).map (fun b => (b : Unitization ℂ B)) := by
      ext i j
      · simpa using congrFun (congrFun hu i) j
      · simp
    obtain ⟨a, ⟨ha, haf⟩, huniq⟩ := hlift m n π' π hπ' hπ (u.map fun x => x.snd)
      ((intertwines_map_inr_iff β (π'.comp φ) (π.comp φ) _).1 (by rw [← hu0]; exact hequ))
    refine ⟨a.map fun x => (x : Unitization ℂ A),
      ⟨by ext i j; simp, (intertwines_map_inr_iff α π' π a).2 ha, ?_⟩, ?_⟩
    · rw [hu0, ← haf]
      ext i j <;> simp
    · rintro U ⟨hU, hUq, hUf⟩
      have hU0 : U = (U.map fun x => x.snd).map (fun x => (x : Unitization ℂ A)) := by
        ext i j
        · simpa using congrFun (congrFun hU i) j
        · simp
      rw [hU0, huniq (U.map fun x => x.snd) ⟨(intertwines_map_inr_iff α π' π _).1 (by
        rw [← hU0]; exact hUq), by
        ext i j
        simp [← hUf]⟩]

/-- For an induced map the change of group followed by the map is bijective on the equivariant
`K_0`. -/
theorem k0Map_k0Restrict_bijective (hφ : Continuous φ)
    (hf : (α.comap φ hφ).IsEquivariant β f)
    (hind : IsInducedMap α.unitAction β.unitAction φ (unitMap f) (Unitization.fstHom ℂ A)
      (Unitization.fstHom ℂ B))
    (hsum : HasRestrictedSummands φ) :
    Function.Bijective fun x => k0Map f hf (α.k0Restrict φ hφ x) := by
  have h : ∀ x : α.k0, k0Map f hf (α.k0Restrict φ hφ x) =
      (⟨(hind.k0Hom hφ x : equivariantK0 β.unitAction), (hind.k0Hom hφ x).2⟩ : β.k0) := by
    intro x
    refine Subtype.ext ?_
    rw [coe_k0Map]
    exact DFunLike.congr_fun (k0_hom_ext
      (φ := (unitK0Map f hf).comp (α.unitK0Restrict φ hφ))
      (ψ := restrictMap hind.equivariant hφ) fun P => by
        simp only [AddMonoidHom.comp_apply, unitK0Restrict, equivariantK0.lift_of, unitK0Map_of,
          restrictMap_of]
        rfl) (x : equivariantK0 α.unitAction)
  simp only [h]
  exact hind.k0_bijective hφ hsum

end AlgAction

namespace RestrictedRep

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H] {p : Type*} [Fintype p] [DecidableEq p] {φ : H →* G}

/-- A compact group inside a group with a faithful matrix representation has all its
representations as summands of restricted ones. -/
theorem hasRestrictedSummands (ι : G →* Matrix p p ℂ) (hι : Continuous ι)
    (hinj : Function.Injective ι) (hφ : Continuous φ) (hφinj : Function.Injective φ) :
    HasRestrictedSummands φ := fun _ _ hσ =>
  exists_summand ι hι hinj hφ hφinj hσ

end RestrictedRep

end KTheory
