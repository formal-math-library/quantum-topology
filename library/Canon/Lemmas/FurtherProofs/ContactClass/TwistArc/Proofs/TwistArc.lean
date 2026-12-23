/-
A basis of arcs one of which crosses a twist annulus.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.ArcCut
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.CrossingStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.FreeStrips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.LineComplement
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.OneMoreStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.AnnulusStrip

/-!
# A basis of arcs across a twist annulus

The page of an open book has a basis of arcs with straight strips one of which crosses a given twist
annulus once, along a radius, and the others of which miss the annulus.

## Main results

* `FurtherProofs.ContactClass.exists_twistArcBasis`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **A basis of arcs across a twist annulus.**  One strip crosses the annulus once along a radius
and the others miss it. -/
theorem exists_twistArcBasis {o : Manifold.Orientation (𝓡 3) M} (hn : 0 < n)
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {A : ℂ → M} (hA : IsTwistAnnulus o L π A) :
    ∃ (d : ℕ) (F : Fin d → ℝ × ℝ → M) (δ : ℝ) (Q : ℂ → M) (a : Fin d × Bool → ℝ → ℂ) (i₀ : Fin d)
      (e : ℝ), IsStripSystem π T δ F ∧
        IsPageCut (⋃ i, range (L i)) π Q a (fun i σ => F i ((σ + 1) / 2, 0)) ∧
        (∃ g, d + 1 = 2 * g + n ∧
          Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | π q = -1}) g n 0) ∧
        IsAnnulusStrip A F i₀ (1 / 3) (2 / 3) e (fun s => 3 * s) := by
  by_contra hG
  obtain ⟨-, -, -, -, -, -, -, g, -, hg⟩ := exists_arcBasis hn hT hsm hπ
  obtain ⟨k, F', δ', η, U, V, W, W', j, j', t, t', hk, hF', hF'A, hW, hUW, hU, hW', hVW, hV, hUV,
    hUVe, hη, hη2, hAU, hAV, hUT, hVT⟩ := exists_freeStrips hn hT hsm hπ hA hg
  obtain ⟨F₀, δ₀, e, he, he1, hF₀, hFX, hF2, hfar⟩ := hA.exists_crossingStrip hT hsm hπ hW hUW hU
    hW' hVW hV hUV (disjoint_left.2 fun x hx hx' => (hUVe.le (Or.inl hx)).2 (Or.inl hx'))
    (disjoint_left.2 fun x hx hx' => (hUVe.le (Or.inr hx)).2 (Or.inl hx')) hη hη2 hAU hAV hUT hVT
  set X : Set M := U ∪ V ∪ A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  have hRp : A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ⊆ openPage L π := by
    rintro _ ⟨z, hz, rfl⟩
    exact hA.mem_openPage ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩
  have hXp : X ⊆ openPage L π := union_subset
    (union_subset (hUW.trans_subset inter_subset_right) (hVW.trans_subset inter_subset_right)) hRp
  have hline : ∀ i, Disjoint (F' i '' (Icc 0 1 ×ˢ {0})) (A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) := fun i =>
    (hF'A i).mono_left (image_mono (prod_mono subset_rfl (by norm_num)))
  -- the strip across the annulus misses the middle lines of the others
  have hYX : Disjoint (openPage L π ∩ ⋃ i, F' i '' (Icc 0 1 ×ˢ {0})) X := by
    refine disjoint_union_right.2 ⟨disjoint_left.2 fun x hx hx' => (hUVe.le hx').2 (Or.inr hx.2),
      disjoint_left.2 ?_⟩
    rintro x ⟨-, hx⟩ hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (hline i) hi hx'
  obtain ⟨δ, μ, hμ, hμ1, hF⟩ := exists_isStripSystem_cons hF' hF₀ fun i => by
    refine (disjoint_withFeet (T := T) inter_subset_left hXp hYX).mono ?_ ?_
    · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      obtain rfl : u = 0 := hu
      refine mem_withFeet hF' (by norm_num) (fun s hs => ?_) hs
      exact ⟨hF'.mem_page i _ ⟨hs, by norm_num⟩,
        mem_iUnion.2 ⟨i, (s, 0), ⟨Ioo_subset_Icc_self hs, rfl⟩, rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_withFeet hF₀ (i := ()) hp.2 (fun s hs => hFX (s, p.2) ⟨hs, hp.2⟩) hp.1
  set F : Fin (k + 1) → ℝ × ℝ → M := Fin.cons F₀ fun i p => F' i (p.1, μ * p.2)
  -- the middle lines do not separate the page
  have hdiff : openPage L π \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0}) = X \ F₀ '' (Icc 0 1 ×ˢ {0}) := by
    have h1 : ∀ i, (fun p : ℝ × ℝ => F' i (p.1, μ * p.2)) '' (Icc 0 1 ×ˢ {0}) =
        F' i '' (Icc 0 1 ×ˢ {0}) := fun i => image_congr (by
      rintro ⟨s, u⟩ ⟨-, hu⟩
      obtain rfl : u = 0 := hu
      rw [mul_zero])
    ext x
    have h2 : ∀ i, x ∈ F' i '' (Icc 0 1 ×ˢ {0}) → x ∉ A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := fun i h =>
      disjoint_left.1 (hline i) h
    have h3 := @hRp x
    have h4 : x ∈ A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} → ¬ ∃ i, x ∈ F' i '' (Icc 0 1 ×ˢ {0}) :=
      fun h ⟨i, hi⟩ => h2 i hi h
    simp only [X, F, hUVe, Set.mem_sdiff, mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero,
      Fin.cons_succ, h1, mem_union, not_or]
    tauto
  have hcore : ∀ (j : Fin n) (x r : ℝ), r = 0 → T j (x, (r : ℂ)) ∉ X := by
    rintro j x _ rfl h
    exact (hXp h).2 (mem_iUnion.2 ⟨j, x, by rw [Complex.ofReal_zero]; exact (T.core' j x).symm⟩)
  obtain ⟨Q, a, hQ⟩ := exists_isPageCut_of_isPreconnected o hsm hπ hF hg (by omega) (by
    rw [hdiff]
    refine isPreconnected_sdiff_line hsm hπ hA (hA.isPreconnected_union hU hV hη hη2 hAU hAV) hXp
      (fun z hz => Or.inr ⟨z, by rw [mem_ofPred_eq, hz]; norm_num, rfl⟩) (hF₀.continuousOn ())
      (hF₀.injOn ()) (hF₀.contMDiffOn ()) (hF₀.mfderiv_injective ())
      (fun p hp => hFX p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩) ?_ ?_ he he1
      (fun u => hF2 _ (by norm_num) (by norm_num)) fun s hs z hz h => ?_
    · obtain ⟨j, t, c, k, -, -, -, h⟩ := hF₀.exists_end_zero ()
      rw [h 0 ⟨le_rfl, hF₀.pos.le⟩ 0 (by norm_num)]
      exact hcore _ _ _ (by ring)
    · obtain ⟨j, t, c, k, -, -, -, h⟩ := hF₀.exists_end_one ()
      rw [h 1 ⟨sub_le_self _ hF₀.pos.le, le_rfl⟩ 0 (by norm_num)]
      exact hcore _ _ _ (by ring)
    · have h1 := hfar (s, 0) ⟨hs, by norm_num⟩ z (by rw [hz]; norm_num) (by rw [hz]; norm_num) h
      rw [hF2 _ h1.1 h1.2] at h
      have h2 := norm_mul_exp (r := 0 + 3 * s) (by linarith [h1.1]) (e * 0)
      have h3 := hA.injOn (by rw [mem_ofPred_eq, h2]; constructor <;> linarith [h1.1, h1.2])
        (by rw [mem_ofPred_eq, hz]; norm_num) h
      rw [h3, hz] at h2
      linarith)
  refine hG ⟨k + 1, F, δ, Q, a, 0, e, hF, hQ, ⟨g, by omega, hg⟩, ⟨by norm_num, he,
    fun s _ t _ h => by simpa using h, by fun_prop, by norm_num, fun s hs u hu => ?_,
    fun s hs => ⟨by linarith [hs.1], mul_lt_of_lt_one_right zero_lt_three
        (hs.2.trans_lt (by norm_num))⟩, ?_⟩⟩
  · exact (hF2 (s, u) hs.1 hs.2).trans (by rw [polarStrip, zero_add])
  · refine Fin.cases (fun p hp z h1 h2 h => ⟨rfl, hfar p hp z h1 h2 h⟩) fun i p hp z h1 h2 h => ?_
    refine absurd ⟨z, ⟨h1, h2⟩, h.symm⟩ (disjoint_left.1 (hF'A i) ⟨(p.1, μ * p.2), ⟨hp.1, ?_⟩, rfl⟩)
    exact ⟨by nlinarith [hp.2.1, hp.2.2], (mul_le_of_le_one_right hμ.le hp.2.2).trans hμ1⟩

end FurtherProofs.ContactClass

end
