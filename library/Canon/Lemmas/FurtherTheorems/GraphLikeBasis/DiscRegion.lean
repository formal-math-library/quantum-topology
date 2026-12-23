/-
The surface of a planar handlebody of genus zero is a closed disc.
-/
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlanarRim
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Connected regions without holes are closed discs

## Main results

* `FurtherTheorems.GraphLikeBasis.IsPlanarRim.surjective`: an open disc has no holes.
* `FurtherTheorems.GraphLikeBasis.IsPlanarRim.exists_nonneg_iff`: the surface `0 ≤ ρ` in a plane
  without holes.
* `FurtherTheorems.GraphLikeBasis.IsPlanarRim.exists_homeomorph_closedBall`: it is a closed disc.
-/

open Set Metric Topology Jordan

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] {ρ : F → ℝ} {e : F → ℂ} {𝒞 : Set (Set ℂ)} {J : Set ℂ}

/-- An open disc fills the plane. -/
theorem IsPlanarRim.surjective (h : IsPlanarRim ρ e 𝒞)
    (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 0))) : Function.Surjective e := by
  obtain ⟨ψ⟩ : Nonempty (F ≃ₜ ℂ) := by
    obtain ⟨ψ⟩ := hF
    exact ⟨ψ.trans ((Homeomorph.setCongr (by
      rw [Manifold3.discWithHoles_zero, interior_closedBall _ one_ne_zero])).trans
        Homeomorph.unitBall.symm)⟩
  have hr : IsDeformationRetract {ψ.symm 0} :=
    ⟨.const _ (ψ.symm 0), fun _ => rfl, ⟨{
      toFun := fun q => ψ.symm ((1 - (q.1 : ℝ)) • ψ q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := by rintro t _ rfl; simp }⟩⟩
  intro p
  by_contra hp
  refine h.notMem_outside isCompact_singleton hr (p := p) hp ?_
  rw [image_singleton]
  have hne : p - e (ψ.symm 0) ≠ 0 := sub_ne_zero.2 fun h' => hp ⟨_, h'.symm⟩
  refine mem_outside_of_forall_add_smul_notMem hne fun t ht h' => ?_
  have h1 : (1 + t) • (p - e (ψ.symm 0)) = 0 := by
    rw [add_smul, one_smul, sub_add_eq_add_sub, mem_singleton_iff.1 h', sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · linarith
  · exact hne h2


/-- If nothing is left out, the surface `0 ≤ ρ` is near each rim curve its closed inside. -/
theorem IsPlanarRim.mem_nhds (h : IsPlanarRim ρ e 𝒞) (he : Function.Surjective e) (hJ : J ∈ 𝒞)
    {x : F} (hx : e x ∈ J) : {y | 0 ≤ ρ y → e y ∈ cell J} ∈ 𝓝 x := by
  have hJc := h.isJordanCurve J hJ
  have hin : ∀ y, e y ∈ inside J → 0 < ρ y := fun y hy => h.pos_of_mem_inside hJc
    (fun z _ => he z) (fun z hz => (h.eq_zero hJ hz).ge) hy
  let S : Set ℂ := e '' {y | e y ∈ outside J ∧ 0 < ρ y}
  have hxS : e x ∉ closure S := fun hxS => by
    obtain ⟨ε, hε, hout⟩ := h.exists_pos_of_mem_closure hJ (Or.inr rfl)
      (S := S) (by rintro _ ⟨y, hy, rfl⟩; exact hy.1)
      (fun y ⟨z, hz, hzy⟩ => h.isOpenEmbedding.injective hzy ▸ hz.2) hx hxS
    exact h.not_forall_pos hJ hx hε (fun y hy => hin y hy.1) hout
  obtain ⟨ε, hε, -, hb⟩ := h.exists_ball hJ hx
  filter_upwards [h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
    (Filter.inter_mem (ball_mem_nhds _ hε) (isClosed_closure.isOpen_compl.mem_nhds hxS))]
    with y hy hy0
  by_contra hyJ
  have hyo : e y ∈ outside J :=
    (mem_inside_or_mem_outside fun h' => hyJ (Or.inr h')).resolve_left fun h' => hyJ (Or.inl h')
  rcases hy0.eq_or_lt with h0 | h0
  · exact hyJ (Or.inr (hb y hy.1 h0.symm))
  · exact hy.2 (subset_closure ⟨y, ⟨hyo, h0⟩, rfl⟩)

/-- **A connected region without holes** is the closed inside of one rim curve. -/
theorem IsPlanarRim.exists_nonneg_iff (h : IsPlanarRim ρ e 𝒞) (he : Function.Surjective e)
    (hρ : IsPreconnected {x | 0 ≤ ρ x}) (h0 : ∃ x, ρ x = 0) :
    ∃ J ∈ 𝒞, ∀ x, (0 ≤ ρ x ↔ e x ∈ cell J) ∧ (ρ x = 0 ↔ e x ∈ J) := by
  obtain ⟨x₀, hx₀⟩ := h0
  obtain ⟨J, hJ, hxJ⟩ : e x₀ ∈ ⋃₀ 𝒞 := h.sUnion ▸ mem_image_of_mem e hx₀
  have hJc := h.isJordanCurve J hJ
  have hin : ∀ y, e y ∈ inside J → 0 < ρ y := fun y hy => h.pos_of_mem_inside hJc
    (fun z _ => he z) (fun z hz => (h.eq_zero hJ hz).ge) hy
  have hcont := h.isOpenEmbedding.continuous
  have heq : ∀ x, 0 ≤ ρ x ↔ e x ∈ cell J := fun x => by
    refine ⟨fun hx => ?_, fun hx =>
      hx.elim (fun hx => (hin x hx).le) fun hx => (h.eq_zero hJ hx).ge⟩
    by_contra hxJ'
    have hcov : {x | 0 ≤ ρ x} ⊆ interior {y | 0 ≤ ρ y → e y ∈ cell J} ∪ e ⁻¹' (cell J)ᶜ :=
      fun y _ => by
        by_cases hyJ : e y ∈ cell J
        · refine Or.inl (mem_interior_iff_mem_nhds.2 (hyJ.elim (fun hyJ => ?_) (h.mem_nhds he hJ)))
          filter_upwards [hcont.continuousAt.preimage_mem_nhds (hJc.isOpen_inside.mem_nhds hyJ)]
            with z hz _ using Or.inl hz
        · exact Or.inr hyJ
    obtain ⟨y, hy, hy1, hy2⟩ := hρ _ _ isOpen_interior
      (hJc.isCompact_cell.isClosed.isOpen_compl.preimage hcont) hcov
      ⟨x₀, hx₀.ge, mem_interior_iff_mem_nhds.2 (h.mem_nhds he hJ hxJ)⟩ ⟨x, hx, hxJ'⟩
    exact hy2 (interior_subset hy1 hy)
  exact ⟨J, hJ, fun x => ⟨heq x, fun hx => ((heq x).1 hx.ge).resolve_left fun h' =>
    (hin x h').ne' hx, h.eq_zero hJ⟩⟩

/-- **The closed inside of a rim curve is a closed disc**, and the rim is the circle. -/
theorem IsPlanarRim.exists_homeomorph_closedBall (h : IsPlanarRim ρ e 𝒞)
    (he : Function.Surjective e) (hJ : J ∈ 𝒞)
    (hρ : ∀ x, (0 ≤ ρ x ↔ e x ∈ cell J) ∧ (ρ x = 0 ↔ e x ∈ J)) :
    ∃ φ : {x | 0 ≤ ρ x} ≃ₜ closedBall (0 : ℂ) 1,
      ∀ x : {x | 0 ≤ ρ x}, ρ x = 0 → ‖(φ x : ℂ)‖ = 1 := by
  have hJc := h.isJordanCurve J hJ
  obtain ⟨Ψ, hΨ⟩ := hJc.exists_homeomorph_image_eq_sphere
  have hΨc : Ψ '' cell J = closedBall 0 1 := by
    rw [(image_cell_eq hJc Ψ.continuous.continuousOn Ψ.injective.injOn).2, hΨ, cell_sphere one_pos]
  let E : F ≃ₜ ℂ := (h.isOpenEmbedding.isEmbedding.toHomeomorphOfSurjective he).trans Ψ
  have hE : ∀ x, 0 ≤ ρ x ↔ E x ∈ closedBall 0 1 := fun x => by
    rw [(hρ x).1, ← hΨc]
    exact (Ψ.injective.mem_set_image).symm
  exact ⟨E.subtype hE, fun x hx =>
    mem_sphere_zero_iff_norm.1 (hΨ ▸ mem_image_of_mem Ψ ((hρ x).2.1 hx))⟩

end FurtherTheorems.GraphLikeBasis
