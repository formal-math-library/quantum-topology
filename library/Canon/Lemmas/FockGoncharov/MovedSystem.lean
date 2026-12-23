/-
Changes of trivialisation of framed local systems.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem

/-!
# Framed local systems moved by a change of trivialisation

## Main definitions and statements

* `FockGoncharov.FramedLocalSystem.moved L η`: the system `L` in the trivialisation changed by `η`.
* `FockGoncharov.FramedLocalSystem.IsIsomorphic.refl`, `.symm`, `.trans`: isomorphism is an
  equivalence relation.
-/

open CategoryTheory Filter Topology
open scoped MatrixGroups

namespace FockGoncharov.FramedLocalSystem

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {L L' L'' : FramedLocalSystem K m P} {η η' : ↥((P : Set M)ᶜ) → PGL(m, K)}

/-- The framed local system `L` read in the trivialisation changed by `η`. -/
def moved (L : FramedLocalSystem K m P) (η : ↥((P : Set M)ᶜ) → PGL(m, K)) :
    FramedLocalSystem K m P where
  localSystem :=
    { obj := fun _ => SingleObj.star _
      map := fun {x y} f => η y.as * (L.localSystem.map f : PGL(m, K)) * (η x.as)⁻¹
      map_id := fun x => by
        show η x.as * (L.localSystem.map (𝟙 x) : PGL(m, K)) * (η x.as)⁻¹ = 1
        rw [L.localSystem.map_id, SingleObj.id_as_one]
        exact (congrArg (· * (η x.as)⁻¹) (mul_one (η x.as))).trans (mul_inv_cancel _)
      map_comp := fun {x y z} f g => by
        let t {x y : FundamentalGroupoid ↥((P : Set M)ᶜ)} (f : x ⟶ y) : PGL(m, K) :=
          L.localSystem.map f
        show η z.as * t (f ≫ g) * (η x.as)⁻¹ =
          η z.as * t g * (η y.as)⁻¹ * (η y.as * t f * (η x.as)⁻¹)
        rw [show t (f ≫ g) = t g * t f from L.localSystem.map_comp f g]
        group }
  flag p z := η z • L.flag p z
  flag_flat p := by
    obtain ⟨U, hU, hflat⟩ := L.flag_flat p
    refine ⟨U, hU, fun x y γ hγ => ?_⟩
    show η y • L.flag p y = (η y * transport L.localSystem γ * (η x)⁻¹) • η x • L.flag p x
    rw [hflat x y γ hγ, smul_smul, smul_smul, inv_mul_cancel_right]

theorem transport_moved {x y : ↥((P : Set M)ᶜ)} (γ : Path x y) :
    transport (L.moved η).localSystem γ = η y * transport L.localSystem γ * (η x)⁻¹ :=
  rfl

theorem isIsomorphism_moved (L : FramedLocalSystem K m P) (η : ↥((P : Set M)ᶜ) → PGL(m, K)) :
    L.IsIsomorphism (L.moved η) η :=
  ⟨fun _ _ _ => rfl, fun _ => Eventually.of_forall fun _ => rfl⟩

theorem IsIsomorphism.inv (h : L.IsIsomorphism L' η) : L'.IsIsomorphism L η⁻¹ :=
  ⟨fun x y γ => by simp [h.1 x y γ, mul_assoc],
    fun p => (h.2 p).mono fun z hz => by simp [hz]⟩

theorem IsIsomorphism.mul (h : L.IsIsomorphism L' η) (h' : L'.IsIsomorphism L'' η') :
    L.IsIsomorphism L'' (η' * η) :=
  ⟨fun x y γ => by simp [h.1 x y γ, h'.1 x y γ, mul_assoc],
    fun p => ((h.2 p).and (h'.2 p)).mono fun z hz => by simp [hz.1, hz.2, mul_smul]⟩

theorem IsIsomorphic.refl (L : FramedLocalSystem K m P) : L.IsIsomorphic L :=
  ⟨1, fun _ _ _ => by simp, fun _ => Eventually.of_forall fun _ => by simp⟩

theorem IsIsomorphic.symm (h : L.IsIsomorphic L') : L'.IsIsomorphic L :=
  let ⟨_, hη⟩ := h
  ⟨_, hη.inv⟩

theorem IsIsomorphic.trans (h : L.IsIsomorphic L') (h' : L'.IsIsomorphic L'') :
    L.IsIsomorphic L'' :=
  let ⟨_, hη⟩ := h
  let ⟨_, hη'⟩ := h'
  ⟨_, hη.mul hη'⟩

end FockGoncharov.FramedLocalSystem
