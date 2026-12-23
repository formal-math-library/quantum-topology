/-
Changing a homeomorphism of the plane inside finitely many discs.
-/
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.Jordan.Tripods
import Canon.Lemmas.StatementNotions.StateSurface.LineMaps
import Canon.Lemmas.Topology.Isotopy

/-!
# Changing a homeomorphism of the plane inside discs

## Main results

* `Jordan.exists_homeomorph_replace`: a homeomorphism of the plane is changed inside finitely many
  disjoint discs.
* `Jordan.isotopicB_of_forall_one_le_norm`: a homeomorphism of the plane is isotopic to the identity
  if it agrees off the open unit disc with the end of an isotopy that keeps the distances from the
  origin.
-/

open Set Metric
open scoped unitInterval

namespace Jordan

/-- A homeomorphism of the plane can be changed inside finitely many disjoint discs, if the new
values agree with the old ones on the boundaries of the discs. -/
theorem exists_homeomorph_replace {Λ : Type*} [Finite Λ] (f : ℂ ≃ₜ ℂ) {e e' : Λ → ℂ ≃ₜ ℂ}
    (hd : Pairwise fun l m => Disjoint (e l '' closedBall 0 1) (e m '' closedBall 0 1))
    (h : ∀ l (t : Circle), f (e l t) = e' l t) :
    ∃ f' : ℂ ≃ₜ ℂ, (∀ z ∉ ⋃ l, e l '' ball 0 1, f' z = f z) ∧
      ∀ l w, ‖w‖ ≤ 1 → f' (e l w) = e' l w := by
  have hJ : IsJordanCurve (sphere (0 : ℂ) 1) := by
    rw [← range_coe_circle]
    exact ⟨_, continuous_subtype_val, Circle.coe_injective, rfl⟩
  have hcell : cell (sphere (0 : ℂ) 1) = closedBall 0 1 := by
    rw [cell, inside_sphere one_pos, ball_union_sphere]
  -- the change in one disc
  have key : ∀ l, ∃ k : ℂ ≃ₜ ℂ, (∀ z ∉ e l '' ball 0 1, k z = z) ∧
      ∀ w, ‖w‖ ≤ 1 → f (k (e l w)) = e' l w := fun l => by
    set H : ℂ ≃ₜ ℂ := ((e' l).trans f.symm).trans (e l).symm with hH
    have hfix : ∀ t : Circle, H t = t := fun t => by
      simp only [hH, Homeomorph.trans_apply]
      rw [← h, f.symm_apply_apply, (e l).symm_apply_apply]
    have himg : H '' sphere 0 1 = sphere 0 1 := by
      rw [← range_coe_circle, ← range_comp]
      exact congrArg range (funext hfix)
    obtain ⟨g, hg, hgH⟩ := hJ.exists_homeomorph_of_eqOn H.continuous.continuousOn H.injective.injOn
      (by rw [← cell_image, himg]) fun z hz => by
        obtain ⟨t, rfl⟩ := (range_coe_circle.symm ▸ hz : z ∈ range ((↑) : Circle → ℂ))
        exact hfix t
    rw [inside_sphere one_pos] at hg
    rw [hcell] at hgH
    refine ⟨((e l).symm.trans g).trans (e l), fun z hz => ?_, fun w hw => ?_⟩
    · simp only [Homeomorph.trans_apply]
      rw [hg _ fun hb => hz ⟨_, hb, (e l).apply_symm_apply z⟩, (e l).apply_symm_apply]
    · simp only [Homeomorph.trans_apply, (e l).symm_apply_apply]
      rw [hgH (mem_closedBall_zero_iff.2 hw)]
      simp only [hH, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  choose k hk hkw using key
  obtain ⟨K, hK, hK'⟩ := StatementNotions.StateSurfaceGuts.exists_homeomorph_of_disjoint hd k
    fun l z hz => hk l z fun hb => hz (image_mono ball_subset_closedBall hb)
  refine ⟨K.trans f, fun z hz => ?_, fun l w hw => ?_⟩
  · rw [Homeomorph.trans_apply]
    by_cases hc : ∃ l, z ∈ e l '' closedBall 0 1
    · obtain ⟨l, hl⟩ := hc
      rw [hK l z hl, hk l z fun hb => hz (mem_iUnion.2 ⟨l, hb⟩)]
    · rw [hK' z fun l hl => hc ⟨l, hl⟩]
  · rw [Homeomorph.trans_apply, hK l _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw)),
      hkw l w hw]

/-- A homeomorphism of the plane is isotopic to the identity if it agrees off the open unit disc
with the end of an isotopy that keeps the distances from the origin. -/
theorem isotopicB_of_forall_one_le_norm {S : I → ℂ ≃ₜ ℂ}
    (hS : Continuous fun p : I × ℂ => S p.1 p.2) (h0 : S 0 = Homeomorph.refl ℂ)
    (hn : ∀ u z, ‖S u z‖ = ‖z‖) {f : ℂ ≃ₜ ℂ} (hf : ∀ z, 1 ≤ ‖z‖ → f z = S 1 z) :
    (Homeomorph.refl ℂ).IsotopicB f := by
  have key : ∀ {S : I → ℂ ≃ₜ ℂ}, Continuous (fun p : I × ℂ => S p.1 p.2) →
      S 0 = Homeomorph.refl ℂ → (Homeomorph.refl ℂ).IsotopicB (S 1) := fun {S} hS h0 =>
    Homeomorph.isotopic_iff.2 ⟨⟨_, hS⟩, fun z => by simp [h0], fun z => rfl,
      fun u => (S u).isHomeomorph⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, -⟩ := exists_isotopy_of_forall_one_le_norm ((S 1).symm.trans f)
    fun z hz => by
      have : 1 ≤ ‖(S 1).symm z‖ := by rwa [← hn 1, (S 1).apply_symm_apply]
      rw [Homeomorph.trans_apply, hf _ this, (S 1).apply_symm_apply]
  have := (key hS h0).trans_homeomorph (key hΨ hΨ0)
  rwa [hΨ1, show (S 1).trans ((S 1).symm.trans f) = f from Homeomorph.ext fun z => by simp] at this

end Jordan
