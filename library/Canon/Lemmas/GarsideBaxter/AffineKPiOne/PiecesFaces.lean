import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Lift
import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Pieces

/-!
# The faces of the parabolic complex

A chain of lifts lies in the parabolic complex exactly when the element that takes its least
vertex to its greatest is below a spherical parabolic Coxeter element: all the blocks of a chain
lie below the block from bottom to top.

* `GarsideBaxter.mem_parabolicComplex_iff`: the criterion.
-/

namespace GarsideBaxter

open CoxeterMatrix Polyhedron Module

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hl : l.Nodup) (hmem : ∀ b, b ∈ l) (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)
variable {L : M.Group → M.BraidGroup} (hL : IsArtinLift M (M.toCoxeterSystem.wordProd l) L)

include hl hmem hker hL in
/-- **The faces of the parabolic complex.**  They are the chains of lifts whose quotient from
bottom to top lifts an element below a spherical parabolic Coxeter element. -/
theorem mem_parabolicComplex_iff {σ : Finset M.BraidGroup} :
    σ ∈ (parabolicComplex M l L).faces ↔
      σ ∈ (flag (L '' reflectionInterval M.toCoxeterSystem
          (M.toCoxeterSystem.wordProd l))).faces ∧
        ∃ g ∈ σ, ∃ h ∈ σ,
          (∀ b ∈ σ,
            g⁻¹ * b ∈ L '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) ∧
            b⁻¹ * h ∈ L '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) ∧
          ∃ T ∈ sphericalTypes M, g⁻¹ * h ∈ parabolicSimples M l L T := by
  have hsub : ∀ T, parabolicSimples M l L T ⊆
      L '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) :=
    fun T => Set.image_mono (belowParabolic_subset hl hmem hker T)
  constructor
  · rintro ⟨T, hT, hσ⟩
    obtain ⟨g, hg, hmin⟩ := σ.exists_min_image (fun a => (BraidGroup.exponentSum M a).toAdd) hσ.1
    obtain ⟨h, hh, hmax⟩ := σ.exists_max_image (fun a => (BraidGroup.exponentSum M a).toAdd) hσ.1
    have h1 : (1 : M.BraidGroup) ∈ parabolicSimples M l L T :=
      (hσ.2 g hg g hg).elim (by simp) (by simp)
    have hle : ∀ a ∈ σ, ∀ b ∈ σ, (BraidGroup.exponentSum M a).toAdd ≤
        (BraidGroup.exponentSum M b).toAdd → a⁻¹ * b ∈ parabolicSimples M l L T :=
      fun a ha b hb => inv_mul_mem_of_deg_le h1
        (fun x hx hx1 => exponentSum_pos_of_mem_parabolicSimples hl hmem hker hL.graded hx hx1)
        hσ ha hb
    exact ⟨flag_mono (hsub T) hσ, g, hg, h, hh,
      fun b hb => ⟨hsub T (hle g hg b hb (hmin b hb)), hsub T (hle b hb h hh (hmax b hb))⟩,
      T, hT, hle g hg h hh (hmin h hh)⟩
  · rintro ⟨hσ, g, hg, h, hh, hgh, T, hT, u, hu, hue⟩
    refine ⟨T, hT, hσ.1, fun a ha b hb => ?_⟩
    obtain ⟨x, hx, hxe⟩ := (hgh a ha).1
    obtain ⟨x', hx', hxe'⟩ := (hgh b hb).1
    obtain ⟨y, hy, hye⟩ := (hgh b hb).2
    obtain ⟨y', hy', hye'⟩ := (hgh a ha).2
    suffices key : ∀ {a b : M.BraidGroup} {x v y : M.Group},
        x ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) →
        v ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) →
        y ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) →
        L x = g⁻¹ * a → L v = a⁻¹ * b → L y = b⁻¹ * h → v ∈ belowParabolic M l T by
      rcases hσ.2 a ha b hb with ⟨v, hv, hve⟩ | ⟨v, hv, hve⟩
      · exact .inl ⟨v, key hx hv hy hxe hve hye, hve⟩
      · exact .inr ⟨v, key hx' hv hy' hxe' hve hye', hve⟩
    intro a b x v y hx hv hy hxe hve hye
    have e : L u = L x * L v * L y := by rw [hue, hxe, hve, hye]; group
    have hu' := belowParabolic_subset hl hmem hker T hu
    have huv : u = x * v * y := by
      have := congrArg (BraidGroup.toCoxeterGroup M) e
      rwa [map_mul, map_mul, hL.toCoxeterGroup_apply u hu', hL.toCoxeterGroup_apply x hx,
        hL.toCoxeterGroup_apply v hv, hL.toCoxeterGroup_apply y hy] at this
    have hlen := congrArg (fun a => (BraidGroup.exponentSum M a).toAdd) e
    simp only [map_mul, toAdd_mul] at hlen
    rw [hL.graded.deg_map u hu', hL.graded.deg_map x hx, hL.graded.deg_map v hv,
      hL.graded.deg_map y hy] at hlen
    exact mem_reflectionInterval_of_mul M.toCoxeterSystem (a := x) (c := y) (huv ▸ hu)
      (by rw [← huv]; omega)

end GarsideBaxter
