/-
Free loops with the same image: an embedded circle determines its free homotopy class up to
direction.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Embedded circles with the same image

Two injective continuous maps of the circle into a Hausdorff space with the same image differ by
a homeomorphism of the circle, which is homotopic to the identity or to the inversion.  So the
image of an embedded circle determines the free homotopy class of the circle up to its direction.

* `Circle.homotopic_id_or_inv_of_injective`: an injective self-map of the circle is homotopic to
  the identity or to the inversion `z ↦ z⁻¹`.
* `FundamentalGroup.RepresentsLoop.of_range_eq`: if `g` represents an embedded circle `γ`, and
  `γ'` is an embedded circle with the same image, then `g` or `g⁻¹` represents `γ'`.
-/

namespace Circle

/-- An injective continuous self-map of the circle is homotopic to the identity or to the
inversion. -/
theorem homotopic_id_or_inv_of_injective (γ : C(Circle, Circle)) (hi : Function.Injective γ) :
    γ.Homotopic (ContinuousMap.id Circle) ∨ γ.Homotopic invMap := by
  rcases degree_eq_one_or_neg_one_of_injective γ hi with h | h
  · exact Or.inl (homotopic_of_degree_eq (by rw [h, degree_id]))
  · refine Or.inr (homotopic_of_degree_eq ?_)
    have h1 := degree_zpow (-1)
    have e : invMap = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
      ext z
      simp [invMap]
    rw [h, e, h1]

end Circle

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- The image of an embedded circle determines its free homotopy class up to direction: if `g`
represents the injective free loop `γ`, and `γ'` is an injective free loop with the same image in
a Hausdorff space, then `g` or `g⁻¹` represents `γ'`. -/
theorem RepresentsLoop.of_range_eq [T2Space X] {x₀ : X} {g : FundamentalGroup X x₀}
    {γ γ' : C(Circle, X)} (h : RepresentsLoop g γ) (hγ : Function.Injective γ)
    (hγ' : Function.Injective γ') (hr : Set.range γ = Set.range γ') :
    RepresentsLoop g γ' ∨ RepresentsLoop g⁻¹ γ' := by
  have hemb : Topology.IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  let e : Circle ≃ₜ Set.range γ := hemb.toHomeomorph
  have hmem : ∀ z, γ' z ∈ Set.range γ := fun z => hr ▸ Set.mem_range_self z
  let s : C(Circle, Circle) :=
    ⟨fun z => e.symm ⟨γ' z, hmem z⟩, e.symm.continuous.comp (γ'.continuous.subtype_mk hmem)⟩
  have hs : ∀ z, γ (s z) = γ' z := fun z => by
    have h1 : (e (s z) : X) = γ' z := by
      show (e (e.symm ⟨γ' z, hmem z⟩) : X) = γ' z
      rw [Homeomorph.apply_symm_apply]
    exact h1
  have hsi : Function.Injective s := fun a b hab => hγ' (by rw [← hs a, ← hs b, hab])
  have hcomp : γ' = γ.comp s := by
    ext z
    exact (hs z).symm
  rcases Circle.homotopic_id_or_inv_of_injective s hsi with h1 | h1
  · left
    refine h.of_homotopic ?_
    rw [hcomp]
    have h2 := (ContinuousMap.Homotopic.refl γ).comp h1
    rw [ContinuousMap.comp_id] at h2
    exact h2.symm
  · right
    have h2 : RepresentsLoop g⁻¹ (γ.comp Circle.invMap) := h.inv fun z => rfl
    refine h2.of_homotopic ?_
    rw [hcomp]
    exact ((ContinuousMap.Homotopic.refl γ).comp h1).symm

end FundamentalGroup
