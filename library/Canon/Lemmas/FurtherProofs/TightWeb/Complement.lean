import Canon.Lemmas.Port.Manifold.InjectiveLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.TightWeb.Turn

/-!
# The complement of a glued sphere

The complement of the glued sphere of radius `ρ` is the complement of the balls of radii `ρ` and
`1 / ρ` round the two removed vertices.

## Main results

* `FurtherProofs.TightWeb.IsGluing.exists_complementMap`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N] [TopologicalSpace N']
  [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'} {b : Bool → Space → N}
  {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

namespace IsGluing

variable (h : IsGluing K V K' V' b A q)

include h

theorem injective (s : Bool) : Function.Injective (b s) :=
  (h.isConeChart s).isOpenEmbedding.injective

theorem ne (x y : Space) : b false x ≠ b true y := fun e =>
  disjoint_left.1 h.disjoint (mem_range_self x) (e ▸ mem_range_self y)

theorem mem_outside_iff (s : Bool) (x : Space) : b s x ∈ outside b ↔ 1 / 2 < ‖x‖ := by
  simp only [outside, mem_compl_iff, mem_iUnion, Bool.exists_bool, not_or]
  cases s
  · rw [(h.injective false).mem_set_image, mem_closedBall_zero_iff, not_le]
    exact and_iff_left fun ⟨y, _, e⟩ => h.ne x y e.symm
  · rw [(h.injective true).mem_set_image, mem_closedBall_zero_iff, not_le]
    exact and_iff_right fun ⟨y, _, e⟩ => h.ne y x e

/-- Off the balls of radii `ρ` and `1 / ρ` the gluing map is a diffeomorphism onto the complement of
the glued sphere. -/
theorem exists_complementMap [T2Space N] {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2) :
    ∃ Q : OpenPartialHomeomorph N N', ContMDiffOn (𝓡 3) (𝓡 3) ∞ Q Q.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Q.symm Q.target ∧
      Q.source = (b false '' closedBall 0 ρ ∪ b true '' closedBall 0 ρ⁻¹)ᶜ ∧
      Q.target = (q '' (b false '' sphere 0 ρ))ᶜ ∧ Q.source ⊆ outside b ∧ ∀ x, Q x = q x := by
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hρ' : ρ⁻¹ ∈ Ioo (1 / 2 : ℝ) 2 :=
    ⟨by simpa using (inv_lt_inv₀ two_pos hρ0).2 hρ.2, by
      simpa using (inv_lt_inv₀ hρ0 (by norm_num : (0 : ℝ) < 1 / 2)).2 hρ.1⟩
  set U := (b false '' closedBall 0 ρ ∪ b true '' closedBall 0 ρ⁻¹)ᶜ
  have hcl : ∀ s r, IsClosed (b s '' closedBall 0 r) := fun s r =>
    ((isCompact_closedBall 0 r).image (h.isConeChart s).isOpenEmbedding.continuous).isClosed
  have hU : IsOpen U := ((hcl _ _).union (hcl _ _)).isOpen_compl
  have hUo : U ⊆ outside b := compl_subset_compl.2 <| iUnion_subset fun s => by
    cases s
    · exact (image_mono (closedBall_subset_closedBall hρ.1.le)).trans subset_union_left
    · exact (image_mono (closedBall_subset_closedBall hρ'.1.le)).trans subset_union_right
  have hfalse : ∀ z, b false z ∈ U ↔ ρ < ‖z‖ := fun z => by
    simp only [U, mem_compl_iff, mem_union, not_or, (h.injective false).mem_set_image,
      mem_closedBall_zero_iff, not_le]
    exact and_iff_left fun ⟨y, _, e⟩ => h.ne z y e.symm
  have htrue : ∀ z, b true z ∈ U ↔ ρ⁻¹ < ‖z‖ := fun z => by
    simp only [U, mem_compl_iff, mem_union, not_or, (h.injective true).mem_set_image,
      mem_closedBall_zero_iff, not_le]
    exact and_iff_right fun ⟨y, _, e⟩ => h.ne y z e
  have hturn : ∀ {z}, z ≠ 0 → (b true (turn A z) ∈ U ↔ ‖z‖ < ρ) := fun {z} hz => by
    rw [htrue, norm_turn, inv_lt_inv₀ hρ0 (norm_pos_iff.2 hz)]
  have hz0 : ∀ {z : Space}, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → z ≠ 0 := fun hz =>
    norm_pos_iff.1 (by linarith [hz.1])
  have hinj : InjOn q U := fun x hx y hy e => by
    obtain e | ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (h.eq_iff x (hUo hx) y (hUo hy)).1 e
    · exact e
    · exact absurd ((hfalse z).1 hx) ((hturn (hz0 hz)).1 hy).not_gt
    · exact absurd ((hfalse z).1 hy) ((hturn (hz0 hz)).1 hx).not_gt
  have himage : q '' U = (q '' (b false '' sphere 0 ρ))ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, e⟩
      rw [mem_sphere_zero_iff_norm] at hz
      obtain rfl | ⟨w, hw, ⟨-, e'⟩ | ⟨e', rfl⟩⟩ := (h.eq_iff x (hUo hx) (b false z)
        ((h.mem_outside_iff _ _).2 (hz ▸ hρ.1))).1 e.symm
      · exact ((hfalse z).1 hx).ne' hz
      · exact h.ne _ _ e'
      · exact ((hturn (hz0 hw)).1 hx).ne (h.injective _ e' ▸ hz)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := h.image_outside.superset (mem_univ y)
      by_cases hxU : x ∈ U
      · exact ⟨x, hxU, rfl⟩
      obtain ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩ := not_not.1 hxU
      · have hz' := (h.mem_outside_iff _ _).1 hx
        have hzρ : ‖z‖ < ρ := (mem_closedBall_zero_iff.1 hz).lt_of_ne fun e =>
          hy ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 e, rfl⟩, rfl⟩
        have hz2 : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 := ⟨hz', hzρ.trans hρ.2⟩
        have hU' := (hturn (hz0 hz2)).2 hzρ
        exact ⟨_, hU', (h.eq_iff _ (hUo hU') _ hx).2 (Or.inr ⟨z, hz2, Or.inr ⟨rfl, rfl⟩⟩)⟩
      · have hw' := (h.mem_outside_iff _ _).1 hx
        have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
        set z := turn A.symm w
        have hzw : turn A z = w := turn_turn_symm A hw0
        have hzn : ‖z‖ = ‖w‖⁻¹ := norm_turn _ _
        have hz2 : ‖z‖ < 2 := by
          rw [hzn]
          simpa using (inv_lt_inv₀ (norm_pos_iff.2 hw0) (by norm_num : (0 : ℝ) < 1 / 2)).2 hw'
        have hzρ : ρ ≤ ‖z‖ := by
          rw [hzn]
          exact (le_inv_comm₀ hρ0 (norm_pos_iff.2 hw0)).2 (mem_closedBall_zero_iff.1 hw)
        have hq : q (b false z) = q (b true w) := (h.eq_iff _ ((h.mem_outside_iff _ _).2
          (hρ.1.trans_le hzρ)) _ hx).2 (Or.inr ⟨z, ⟨hρ.1.trans_le hzρ, hz2⟩,
            Or.inl ⟨rfl, by rw [hzw]⟩⟩)
        exact ⟨_, (hfalse z).2 (hzρ.lt_of_ne fun e =>
          hy ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 e.symm, rfl⟩, hq⟩), hq⟩
  have : Nonempty N := ⟨b false 0⟩
  let Q := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn' (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
    (fun x => h.isLocalDiffeomorphOn ⟨x, hUo x.2⟩) hinj hU
  exact ⟨Q.toOpenPartialHomeomorph, Q.contMDiffOn_toFun, Q.contMDiffOn_invFun, rfl, himage, hUo,
    fun _ => rfl⟩

end IsGluing

end FurtherProofs.TightWeb
