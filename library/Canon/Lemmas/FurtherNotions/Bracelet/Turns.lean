/-
Closed curves that are freely homotopic off the marked points.
-/
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.FurtherNotions.Bracelet.TautLoop
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Free homotopies and the turns of closed curves

* `FurtherNotions.Bracelet.exists_trans_track_turns`: if a closed curve is freely homotopic off the
  marked points to `k` turns of another one, then the two are conjugate in the interior.
-/

open Set Function Path.Homotopic.Quotient
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

/-- Let a closed curve in the interior of a surface be freely homotopic, off the marks, to another
one run through `k` times.  Then one turn of the first and `k` turns of the second are conjugate in
the interior off the marks. -/
theorem exists_trans_track_turns {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {P : Finset S} {U : Set S}
    (hU : U = (𝓡∂ 2).interior S \ (P : Set S)) {f g : C(ℝ, U)} (hf : Periodic f 1)
    (hg : Periodic g 1) {k : ℕ} {F : unitInterval × unitInterval → S} (hF : Continuous F)
    (hF0 : ∀ s : unitInterval, F (0, s) = f s) (hF1 : ∀ s : unitInterval, F (1, s) = g (k * s))
    (hFp : ∀ t, F (t, 0) = F (t, 1)) (hFP : ∀ p, F p ∉ P) {x y : U} (h1 : f 0 = x) (h2 : f 1 = x)
    (h3 : g 0 = y) (h4 : g k = y) :
    ∃ q : Path.Homotopic.Quotient x y,
      (track f 0 1 h1 h2).trans q = q.trans (track g 0 k h3 h4) := by
  -- the homotopy is pushed into the interior
  have hcl : ∀ f : C(ℝ, U), Periodic f 1 → IsClosed (range fun r => (f r : S)) := fun f hf => by
    have h5 := (hf.comp Subtype.val).image_Icc one_pos 0
    rw [← (show _ = range fun r => (f r : S) from h5)]
    exact (isCompact_Icc.image (continuous_subtype_val.comp f.continuous)).isClosed
  have hi : ∀ u : U, (u : S) ∈ (𝓡∂ 2).interior S \ (P : Set S) := fun u => hU ▸ u.2
  set A := (range fun r => (f r : S)) ∪ (range fun r => (g r : S)) ∪ ((𝓡∂ 2).interior S ∩ P)
  obtain ⟨h, hc, -, hfix, hoff, -, hK⟩ := Manifold.exists_interiorPush_fixing (I := 𝓡∂ 2) (L := A)
    (((hcl f hf).union (hcl g hg)).union (P.finite_toSet.subset inter_subset_right).isClosed)
    (union_subset (union_subset (range_subset_iff.2 fun r => (hi _).1)
      (range_subset_iff.2 fun r => (hi _).1)) inter_subset_left) (isCompact_range hF)
  have hin : ∀ p, h (1, F p) ∈ U := fun p => by
    rw [hU]
    refine ⟨hK _ (mem_range_self p), fun h5 => ?_⟩
    by_cases h6 : F p ∈ A
    · rw [hfix 1 _ h6] at h5
      exact hFP p h5
    · exact hoff 1 _ h6 (Or.inr ⟨hK _ (mem_range_self p), h5⟩)
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hpr : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), pr u = ⟨u, hu⟩ := fun u hu => projIcc_of_mem _ hu
  have hprc : Continuous pr := continuous_projIcc
  let G : C(ℝ × ℝ, U) := ⟨fun p => ⟨h (1, F (pr p.1, pr p.2)), hin _⟩,
    (hc.comp (continuous_const.prodMk (hF.comp (by fun_prop)))).subtype_mk _⟩
  let gk : C(ℝ, U) := ⟨fun θ => g (k * θ), by fun_prop⟩
  have hG0 : ∀ u ∈ Icc (0 : ℝ) 1, G (0, u) = f u := fun u hu => Subtype.ext (by
    change h (1, F (pr 0, pr u)) = f u
    rw [hpr 0 ⟨le_rfl, zero_le_one⟩, hpr u hu]
    exact (hfix 1 _ (Or.inl (Or.inl ⟨u, (hF0 ⟨u, hu⟩).symm⟩))).trans (hF0 ⟨u, hu⟩))
  have hG1 : ∀ u ∈ Icc (0 : ℝ) 1, G (1, u) = gk u := fun u hu => Subtype.ext (by
    change h (1, F (pr 1, pr u)) = g (k * u)
    rw [hpr 1 ⟨zero_le_one, le_rfl⟩, hpr u hu]
    exact (hfix 1 _ (Or.inl (Or.inr ⟨k * u, (hF1 ⟨u, hu⟩).symm⟩))).trans (hF1 ⟨u, hu⟩))
  have hGp : ∀ r ∈ Icc (0 : ℝ) 1, G (r, 0) = G (r, 1) := fun r hr => Subtype.ext (by
    change h (1, F (pr r, pr 0)) = h (1, F (pr r, pr 1))
    rw [hpr 0 ⟨le_rfl, zero_le_one⟩, hpr 1 ⟨zero_le_one, le_rfl⟩]
    exact congrArg (fun z => h (1, z)) (hFp _))
  have e3 : gk 0 = y := by
    change g (k * 0) = y
    rw [mul_zero, h3]
  have e4 : gk 1 = y := by
    change g (k * 1) = y
    rw [mul_one, h4]
  obtain ⟨q, hq⟩ := exists_trans_track_eq hGp hG0 hG1 h1 h2 e3 e4
  refine ⟨q, hq.trans (congrArg q.trans ?_)⟩
  exact track_eq_of_forall (φ := fun u => u) (ψ := fun u => k * u) (by fun_prop) (by fun_prop) rfl
    rfl (mul_zero _) (mul_one _) _ _ _ _ fun u _ => rfl

end FurtherNotions.Bracelet
