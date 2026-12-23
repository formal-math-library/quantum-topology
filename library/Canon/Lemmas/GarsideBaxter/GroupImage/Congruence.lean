import Canon.GarsideBaxter.GroupImage
import Canon.Lemmas.FockGoncharov.GaugeSystem

/-!
# The group action on classes of framed local systems

The three factors of the group carry isomorphic framed local systems to isomorphic ones, so the
image of a class does not depend on the representative.

* `GarsideBaxter.isIsomorphic_pushforward`: homeomorphisms.
* `GarsideBaxter.exists_isWeylImage_of_isIsomorphic`: the Weyl groups at the punctures.
* `GarsideBaxter.exists_isDualSystem_of_isIsomorphic`: the involution.
* `GarsideBaxter.exists_isGroupImage_of_isIsomorphic`: the product.
-/

open Filter Topology FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {L L₀ L₁ : FramedLocalSystem K m P}

/-- A homeomorphism carries isomorphic systems to isomorphic ones. -/
theorem isIsomorphic_pushforward (h0 : L.IsIsomorphic L₀) (f : M ≃ₜ M)
    (hf : ∀ x, f x ∈ P ↔ x ∈ P) : (L.pushforward f hf).IsIsomorphic (L₀.pushforward f hf) := by
  obtain ⟨η, hT, hF⟩ := h0
  let r := (FramedLocalSystem.restrictHomeomorph f hf).symm
  refine ⟨fun x => η (r x), fun x y γ => hT _ _ (γ.map r.continuous), fun p => ?_⟩
  have ht : Tendsto r (comap Subtype.val (𝓝 (p : M))) (comap Subtype.val (𝓝 (f.symm p))) :=
    tendsto_comap_iff.2 ((f.symm.continuous.tendsto (p : M)).comp tendsto_comap)
  exact ht.eventually (hF ⟨f.symm p, (hf _).1 (by simp)⟩)

/-- An image under the Weyl groups gives one of every isomorphic system, isomorphic to it. -/
theorem exists_isWeylImage_of_isIsomorphic {w : P → Equiv.Perm (Fin m)} (h0 : L.IsIsomorphic L₀)
    (hw : IsWeylImage w L L₁) : ∃ L₂, IsWeylImage w L₀ L₂ ∧ L₁.IsIsomorphic L₂ := by
  obtain ⟨η, hT, hF⟩ := h0
  rw [← hw.1] at hT
  refine ⟨{
    localSystem := L₀.localSystem
    flag := fun p z => η z • L₁.flag p z
    flag_flat := fun p => ?_ }, ⟨rfl, fun p => ?_⟩, η, hT,
    fun p => Eventually.of_forall fun _ => rfl⟩
  · obtain ⟨U, hU, hflat⟩ := L₁.flag_flat p
    refine ⟨U, hU, fun x y γ hγ => ?_⟩
    rw [hT x y γ, hflat x y γ hγ, smul_smul, smul_smul]
    congr 1
    group
  · filter_upwards [hw.2 p, hF p] with z hz hη
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · exact (congrArg (η z • ·) (hz.1 hp)).trans hη.symm
    · rw [hη]
      exact (hz.2 hp).smul _

/-- A dual gives one of every isomorphic system, isomorphic to it. -/
theorem exists_isDualSystem_of_isIsomorphic (h0 : L.IsIsomorphic L₀) (hd : IsDualSystem L L₁) :
    ∃ L₂, IsDualSystem L₀ L₂ ∧ L₁.IsIsomorphic L₂ := by
  obtain ⟨η, hT, hF⟩ := h0
  have h2 := isDualSystem_dualSystem L₀
  refine ⟨_, h2, fun z => contragredient (η z), fun x y γ => ?_, fun p => ?_⟩
  · rw [h2.1 x y γ, hT x y γ, hd.1 x y γ, map_mul, map_mul, map_inv]
  · filter_upwards [hd.2 p, hF p, h2.2 p] with z hz hη hz2
    rw [hη] at hz2
    exact hz2.unique (hz.smul _)

/-- Under each element of the product isomorphic systems have isomorphic images. -/
theorem exists_isGroupImage_of_isIsomorphic {h : M ≃ₜ M} {hh : ∀ x, h x ∈ P ↔ x ∈ P}
    {w : P → Equiv.Perm (Fin m)} {dual : Bool} {L' : FramedLocalSystem K m P}
    (h0 : L.IsIsomorphic L₀) (hL : IsGroupImage h hh w dual L L') :
    ∃ L₀', IsGroupImage h hh w dual L₀ L₀' ∧ L'.IsIsomorphic L₀' := by
  obtain ⟨L₁, hw, hd⟩ := hL
  obtain ⟨L₂, hw₂, h12⟩ := exists_isWeylImage_of_isIsomorphic (isIsomorphic_pushforward h0 h hh) hw
  cases dual with
  | false =>
    obtain rfl : L' = L₁ := hd
    exact ⟨L₂, ⟨L₂, hw₂, rfl⟩, h12⟩
  | true =>
    obtain ⟨L₃, hd₃, h13⟩ := exists_isDualSystem_of_isIsomorphic h12 hd
    exact ⟨L₃, ⟨L₂, hw₂, hd₃⟩, h13⟩

end GarsideBaxter
