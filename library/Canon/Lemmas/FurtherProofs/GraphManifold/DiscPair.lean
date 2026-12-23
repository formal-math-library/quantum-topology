/-
Two of finitely many discs of the sphere lie in a larger disc.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Surface.DiscTheorem

/-!
# Pairs of discs of the sphere

Of finitely many disjoint closed discs of the sphere any two lie in an open disc whose closure
misses the others, and the outside of that disc is a disc again: by the disc theorem it is enough
to see this for round discs.

## Main result

* `FurtherProofs.GraphManifold.exists_disc_of_pair`.
-/

open Topology Metric Set Canon.Models.RiemannSphereOnePoint
open scoped OnePoint

namespace FurtherProofs.GraphManifold

/-- The inversion of the sphere exchanges the open unit disc and the outside of the closed one. -/
theorem image_sphereInv_ball : sphereInv '' ((↑) '' ball (0 : ℂ) 1) =
    ((↑) '' closedBall (0 : ℂ) 1 : Set (OnePoint ℂ))ᶜ := by
  rw [(show Function.Involutive sphereInv from sphereInv_sphereInv).image_eq_preimage_symm]
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [sphereInv_coe_of_ne hz, inv_lt_one₀ (norm_pos_iff.2 hz)]

/-- Two of finitely many disjoint discs of the sphere lie in a disc, the others off it. -/
theorem exists_disc_of_pair {N : ℕ} {D : Fin N → ℂ → OnePoint ℂ} (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    {a b : Fin N} (hab : a ≠ b) :
    ∃ D' E : ℂ → OnePoint ℂ, IsOpenEmbedding D' ∧ IsOpenEmbedding E ∧
      E '' ball 0 1 = (D' '' closedBall 0 1)ᶜ ∧ E '' sphere 0 1 = D' '' sphere 0 1 ∧
      D a '' closedBall 0 1 ⊆ D' '' ball 0 1 ∧ D b '' closedBall 0 1 ⊆ D' '' ball 0 1 ∧
      ∀ i, i ≠ a → i ≠ b → D i '' closedBall 0 1 ⊆ E '' ball 0 1 := by
  let e := Complex.orthonormalBasisOneI.repr
  have hplane (z : ℂ) : Surface.IsPlanarAt z := ⟨e.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
  have hinv : IsOpenEmbedding fun z : ℂ => sphereInv z :=
    sphereInvHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hM (x : OnePoint ℂ) : Surface.IsPlanarAt x := by
    induction x using OnePoint.rec with
    | infty => simpa using (hplane 0).map hinv
    | coe z => exact (hplane z).map OnePoint.isOpenEmbedding_coe
  -- the round discs
  let p (i : Fin N) : ℤ := if i = a then 0 else if i = b then 1 else (i : ℕ) + 2
  have hpa : p a = 0 := if_pos rfl
  have hpb : p b = 1 := (if_neg hab.symm).trans (if_pos rfl)
  have hpi {i : Fin N} (ha : i ≠ a) (hb : i ≠ b) : 2 ≤ p i := by grind
  have hp (i j : Fin N) (h : p i = p j) : i = j := by grind
  let R (i : Fin N) (z : ℂ) : OnePoint ℂ := ((p i - 1 / 2 + z / 4 : ℂ) : OnePoint ℂ)
  have hR (i : Fin N) : IsOpenEmbedding (R i) :=
    OnePoint.isOpenEmbedding_coe.comp ((Homeomorph.mulRight₀ (4 : ℂ)⁻¹ (by norm_num)).trans
      (Homeomorph.addLeft (p i - 1 / 2 : ℂ))).isOpenEmbedding
  have hRdisj : Pairwise fun i j => Disjoint (R i '' closedBall 0 1) (R j '' closedBall 0 1) := by
    refine fun i j hij => disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have h1 : ((p i - p j : ℤ) : ℂ) = (w - z) / 4 := by
      push_cast
      linear_combination -(OnePoint.coe_injective hzw)
    have h2 : (1 : ℝ) ≤ |((p i - p j : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h => hij (hp i j h))
    have h3 := congrArg norm h1
    rw [Complex.norm_intCast, norm_div] at h3
    have h4 := norm_sub_le w z
    rw [mem_closedBall_zero_iff] at hz hw
    norm_num at h3
    push_cast at h2
    linarith
  have he (f : ℂ → OnePoint ℂ) : (f ∘ e.symm) '' closedBall 0 1 = f '' closedBall 0 1 := by
    rw [image_comp, e.symm.image_closedBall, map_zero]
  have he' (f : ℂ → OnePoint ℂ) : (f ∘ e.symm) '' ball 0 1 = f '' ball 0 1 := by
    rw [image_comp, e.symm.image_ball, map_zero]
  have hcl {f : ℂ → OnePoint ℂ} (hf : IsOpenEmbedding f) :
      f '' closedBall 0 1 = closure (f '' ball 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_of_isCompact (by simpa [closure_ball] using isCompact_closedBall (0 : ℂ) 1)
      hf.continuous.continuousOn
  obtain ⟨h, hh, -⟩ := Surface.exists_homeomorph_discs hM (D := fun j => D j ∘ e.symm)
    (D' := fun j => R j ∘ e.symm) (fun j => (hD j).comp e.symm.toHomeomorph.isOpenEmbedding)
    (fun j => (hR j).comp e.symm.toHomeomorph.isOpenEmbedding) (by simpa only [he] using hdisj)
    (by simpa only [he] using hRdisj) (P := ∅) (P' := ∅) (by simp) (by simp) rfl
  have hh' (j : Fin N) {z : ℂ} (hz : z ∈ closedBall 0 1) :
      ∃ w ∈ closedBall 0 1, h (D j z) = R j w := by
    have : h (D j z) ∈ R j '' closedBall 0 1 := by
      rw [hcl (hR j), ← he', ← hh, he', ← h.image_closure, ← hcl (hD j)]
      exact mem_image_of_mem _ (mem_image_of_mem _ hz)
    obtain ⟨w, hw, e⟩ := this
    exact ⟨w, hw, e.symm⟩
  have hpair (j : Fin N) (hj : p j = 0 ∨ p j = 1) :
      D j '' closedBall 0 1 ⊆ (fun z : ℂ => h.symm z) '' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hh' j hz
    refine ⟨_, mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), (h.symm_apply_eq.2 e.symm)⟩
    rw [mem_closedBall_zero_iff] at hw
    rcases hj with hj | hj <;> rw [hj, norm_div] <;> norm_num <;> linarith
  have hE : (fun z : ℂ => h.symm (sphereInv z)) '' ball 0 1 =
      h.symm '' ((↑) '' closedBall (0 : ℂ) 1)ᶜ := by
    rw [← image_sphereInv_ball, image_image, image_image]
  refine ⟨fun z => h.symm z, fun z => h.symm (sphereInv z),
    h.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe, h.symm.isOpenEmbedding.comp hinv, ?_,
    ?_, hpair a (.inl hpa), hpair b (.inr hpb), fun i hia hib => ?_⟩
  · rw [hE, image_compl_eq h.symm.bijective, image_image]
  · have hinv' (z : ℂ) (hz : z ∈ sphere 0 1) :
        z⁻¹ ∈ sphere (0 : ℂ) 1 ∧ sphereInv z = (z⁻¹ : ℂ) := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      exact ⟨by simp [hz], sphereInv_coe_of_ne (norm_ne_zero_iff.1 (by simp [hz]))⟩
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨z, hz, rfl⟩
    · exact ⟨_, (hinv' z hz).1, by simp only [(hinv' z hz).2]⟩
    · exact ⟨_, (hinv' z hz).1, by simp only [(hinv' _ (hinv' z hz).1).2, inv_inv]⟩
  · rw [hE]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hh' i hz
    refine ⟨_, ?_, h.symm_apply_eq.2 e.symm⟩
    rintro ⟨v, hv, hvw⟩
    have h1 : ((p i : ℤ) : ℂ) = v + 1 / 2 - w / 4 := by
      linear_combination -(OnePoint.coe_injective hvw)
    have h2 : (2 : ℝ) ≤ |((p i : ℤ) : ℝ)| := by
      exact_mod_cast (hpi hia hib).trans (le_abs_self _)
    have h3 := (congrArg norm h1).le.trans ((norm_sub_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _))
    rw [Complex.norm_intCast, norm_div] at h3
    rw [mem_closedBall_zero_iff] at hv hw
    norm_num at h3
    linarith

end FurtherProofs.GraphManifold
