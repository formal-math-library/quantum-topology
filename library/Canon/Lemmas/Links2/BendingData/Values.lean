import Canon.Lemmas.GroupTheory.Splitting
import Canon.Published2.BendingData

/-!
# The values of a bent representation

A bent representation is determined by its values on the subgroups of the splitting and on the
stable letter.

## Main results

* `Published2.Splitting.eq_bend_iff_amalgam`, `Published2.Splitting.eq_bend_iff_hnn`: the values.
* `Published2.BendingData.bend_zero`: the representation that is bent.
-/

open Monoid

namespace Published2

variable {G H : Type*} [Group G] [Group H]

namespace Splitting

theorem eq_bend_iff_amalgam {K : Bool → Subgroup G} {hK : ∀ i, K i ≠ ⊤}
    {h : Function.Bijective (Group.amalgamHom K)} {ρ ρ' : G →* H} {c : H}
    (hc : ∀ g ∈ (amalgam K hK h).edge, Commute c (ρ g)) :
    ρ' = (amalgam K hK h).bend ρ c hc ↔
      (∀ g ∈ K false, ρ' g = ρ g) ∧ ∀ g ∈ K true, ρ' g = c * ρ g * c⁻¹ := by
  have hof (i : Bool) (g : K i) : (MulEquiv.ofBijective (Group.amalgamHom K) h).symm g =
      PushoutI.of i g :=
    (MulEquiv.symm_apply_eq _).2 (PushoutI.lift_subtype_of K i g).symm
  have h₀ (g) (hg : g ∈ K false) : (amalgam K hK h).bend ρ c hc g = ρ g := by
    exact (congrArg (PushoutI.lift _ (ρ.comp (⨅ i, K i).subtype) (amalgam_relation hc))
      (hof false ⟨g, hg⟩)).trans (PushoutI.lift_of ..)
  have h₁ (g) (hg : g ∈ K true) : (amalgam K hK h).bend ρ c hc g = c * ρ g * c⁻¹ := by
    exact (congrArg (PushoutI.lift _ (ρ.comp (⨅ i, K i).subtype) (amalgam_relation hc))
      (hof true ⟨g, hg⟩)).trans (PushoutI.lift_of ..)
  refine ⟨fun e => e ▸ ⟨h₀, h₁⟩, fun h' => ?_⟩
  have key : ρ'.comp (Group.amalgamHom K) =
      ((amalgam K hK h).bend ρ c hc).comp (Group.amalgamHom K) :=
    PushoutI.hom_ext_nonempty (Bool.forall_bool.2
      ⟨MonoidHom.ext fun g => (h'.1 g g.2).trans (h₀ g g.2).symm,
        MonoidHom.ext fun g => (h'.2 g g.2).trans (h₁ g g.2).symm⟩)
  exact (MonoidHom.cancel_right h.surjective).1 key

theorem eq_bend_iff_hnn {A : Subgroup G} {C B : Subgroup A} {φ : C ≃* B} {s : G}
    {hs : ∀ a : C, s * A.subtype a = A.subtype (φ a) * s}
    {h : Function.Bijective (HNNExtension.lift A.subtype s hs)} {ρ ρ' : G →* H} {c : H}
    (hc : ∀ g ∈ (hnn A C B φ s hs h).edge, Commute c (ρ g)) :
    ρ' = (hnn A C B φ s hs h).bend ρ c hc ↔ (∀ g ∈ A, ρ' g = ρ g) ∧ ρ' s = ρ s * c := by
  let e := MulEquiv.ofBijective (HNNExtension.lift A.subtype s hs) h
  have h₀ (g) (hg : g ∈ A) : (hnn A C B φ s hs h).bend ρ c hc g = ρ g := by
    have : e.symm g = HNNExtension.of ⟨g, hg⟩ :=
      (MulEquiv.symm_apply_eq _).2 (HNNExtension.lift_of A.subtype s hs ⟨g, hg⟩).symm
    exact (congrArg (HNNExtension.lift _ (ρ s * c) (hnn_relation hs hc)) this).trans
      (HNNExtension.lift_of ..)
  have h₁ : (hnn A C B φ s hs h).bend ρ c hc s = ρ s * c := by
    have : e.symm s = HNNExtension.t :=
      (MulEquiv.symm_apply_eq _).2 (HNNExtension.lift_t A.subtype s hs).symm
    exact (congrArg (HNNExtension.lift _ (ρ s * c) (hnn_relation hs hc)) this).trans
      (HNNExtension.lift_t ..)
  refine ⟨fun e => e ▸ ⟨h₀, h₁⟩, fun h' => ?_⟩
  have key : ρ'.comp (HNNExtension.lift A.subtype s hs) =
      ((hnn A C B φ s hs h).bend ρ c hc).comp (HNNExtension.lift A.subtype s hs) := by
    refine HNNExtension.hom_ext (MonoidHom.ext fun g => ?_) ?_
    · change ρ' (HNNExtension.lift A.subtype s hs (HNNExtension.of g)) =
        (hnn A C B φ s hs h).bend ρ c hc (HNNExtension.lift A.subtype s hs (HNNExtension.of g))
      rw [HNNExtension.lift_of]
      exact (h'.1 g g.2).trans (h₀ g g.2).symm
    · change ρ' (HNNExtension.lift A.subtype s hs HNNExtension.t) =
        (hnn A C B φ s hs h).bend ρ c hc (HNNExtension.lift A.subtype s hs HNNExtension.t)
      rw [HNNExtension.lift_t]
      exact h'.2.trans h₁.symm
  exact (MonoidHom.cancel_right h.surjective).1 key

end Splitting

/-- At the parameter `0` the representation is not bent. -/
theorem BendingData.bend_zero [TopologicalSpace H] [IsTopologicalGroup H] (D : BendingData G H) :
    D.bend 0 = D.rep := by
  obtain ⟨S, ρ, c, hc⟩ := D
  change S.bend ρ (c 1) _ = ρ
  have h₁ : c 1 = 1 := map_one c
  cases S with
  | amalgam K hK h =>
    exact ((Splitting.eq_bend_iff_amalgam _).2 ⟨fun _ _ => rfl, fun g _ => by simp [h₁]⟩).symm
  | hnn A C B φ s hs h =>
    exact ((Splitting.eq_bend_iff_hnn _).2 ⟨fun _ _ => rfl, by rw [h₁, mul_one]⟩).symm

end Published2
