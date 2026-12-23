/-
Immersed open sets of the plane are open in a page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.DoubleSurface
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Open subsets of a page

A smooth immersion of an open set of the plane with values in a page has an image that is open in
the page.

## Main results

* `FurtherProofs.ContactClass.exists_isOpen_image_eq`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L}

/-- The image of an open set under an immersion in a page is open in the page. -/
theorem exists_isOpen_image_eq (o : Manifold.Orientation (𝓡 3) M)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) {f : ℝ × ℝ → M} (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f O)
    (hd : ∀ p ∈ O, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p)) (hm : MapsTo f O (openPage L π)) :
    ∃ W, IsOpen W ∧ f '' O = W ∩ openPage L π := by
  obtain ⟨X, _, _, _, _, _, ι, -, -, hemb, hι, hιinj, hrange, -, -, -, -, -, hlift⟩ :=
    exists_doubleSurface o hsm hπ
  have hpage : openPage L π ⊆ range ι := fun x hx => hrange.ge (Or.inr (Or.inr hx.1))
  rcases O.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨∅, isOpen_empty, by simp⟩
  obtain ⟨x₀, -⟩ := hpage (hm hp₀)
  have : Nonempty X := ⟨x₀⟩
  let g : ℝ × ℝ → X := fun p => invFun ι (f p)
  have hg : ∀ p ∈ O, ι (g p) = f p := fun p hp => invFun_eq (hpage (hm hp))
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g O := hlift (hf.congr hg)
  have hopen : IsOpen (g '' O) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have hgd := (hgs.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p) := by
      have h1 := mfderiv_comp p ((hι (g p)).mdifferentiableAt (by simp)) hgd
      have h2 : ι ∘ g =ᶠ[𝓝 p] f := by filter_upwards [hO.mem_nhds hp] with q hq using hg q hq
      rw [h2.mfderiv_eq] at h1
      exact Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 3) ι (g p)) (by
        rw [← ContinuousLinearMap.coe_comp, ← h1]
        exact hd p hp)
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p) := ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g p).toLinearMap)) (by simp)).1 hinj⟩
    have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡 2)
      (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hO.mem_nhds hp) fun q hq => hgs.contMDiffAt (hO.mem_nhds hq)) hbij
    rw [← hloc.map_nhds_eq']
    exact image_mem_map (hO.mem_nhds hp)
  obtain ⟨W, hW, hWg⟩ := hemb.isInducing.isOpen_iff.1 hopen
  refine ⟨W, hW, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, hm hp⟩
    rw [← hg p hp, ← mem_preimage, hWg]
    exact mem_image_of_mem g hp
  · rintro x ⟨hxW, hx⟩
    obtain ⟨y, rfl⟩ := hpage hx
    rw [← mem_preimage, hWg] at hxW
    obtain ⟨p, hp, rfl⟩ := hxW
    exact ⟨p, hp, (hg p hp).symm⟩

end FurtherProofs.ContactClass

end
