/-
Lemmas only: the closing data behind a closure diagram of rank one, and composition of isotopies.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Diagram
import Canon.Lemmas.FloerLinks.GrigsbyNi.Coefficients
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.Upward
import Canon.Lemmas.FloerLinks.GrigsbyNi.Straighten
import Canon.Lemmas.Knot.TangleClosure.Closing
import Canon.Lemmas.Knot.TangleClosure.Existence
import Canon.Lemmas.Knot.TangleClosure.Margins
import Canon.Lemmas.Knot.TangleClosure.Seam

/-!
# The start of braid detection

A closure diagram of an upward string link comes from closing data of an isotopic upward string
link, and rank one over the field with two elements gives rank one over `ℚ` on a diagram of every
link with the image of the closed strands.

## Main results

* `FloerLinks.GrigsbyNi.exists_closing_rank_one`
* `FloerLinks.GrigsbyNi.isotopicRelBoundary_comp`
-/

noncomputable section

open Set Module Knot Diagram KhovanovB
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

variable {n : ℕ}

/-- **Isotopies relative to the boundary compose**, stage by stage. -/
theorem isotopicRelBoundary_comp {c : ℕ} {R S T : BalancedTangle n c}
    (hRS : R.IsotopicRelBoundary S) (hST : S.IsotopicRelBoundary T) :
    R.IsotopicRelBoundary T := by
  obtain ⟨F, hF, hFd, hF0, hFfix, hFimg⟩ := hRS
  obtain ⟨G, hG, hGd, hG0, hGfix, hGimg⟩ := hST
  have hmap : MapsTo (fun z : (ℂ × ℝ) × ℝ => (F z, z.2)) (cylinder ×ˢ Icc 0 1)
      (cylinder ×ˢ Icc 0 1) := fun z hz => ⟨(hFd z.2 hz.2).2.1 hz.1, hz.2⟩
  refine ⟨fun z => G (F z, z.2), hG.comp (hF.prodMk contDiff_snd.contDiffOn) hmap,
    fun s hs => ?_, fun p hp => by simp only [hF0 p hp, hG0 p hp],
    fun s hs p hp => by simp only [hFfix s hs p hp, hGfix s hs p hp], ?_⟩
  · obtain ⟨hfs, hfm, f', hf', hfm', hfi⟩ := hFd s hs
    obtain ⟨hgs, hgm, g', hg', hgm', hgi⟩ := hGd s hs
    exact ⟨hgs.comp hfs hfm, hgm.comp hfm, f' ∘ g', hf'.comp hg' hgm', hfm'.comp hgm',
      hfi.comp hgi hfm hgm'⟩
  · rw [← hGimg, ← hFimg]
    exact (image_image (fun p => G (p, 1)) (fun p => F (p, 1)) R.carrier).symm

/-- **Closing data of rank one.**  An upward string link with a closure diagram of rank one over
the field with two elements is isotopic fixing the boundary to one with closing data such that
every link with the image of the closed strands has a diagram of rank one over `ℚ`. -/
theorem exists_closing_rank_one {T : BalancedTangle n 0} (hT : T.IsUpwardOriented)
    {A : AnnularPD} (hA : T.IsClosureDiagram A)
    (h : finrank (ZMod 2) (tangleSKh (ZMod 2) n A) = 1) :
    ∃ (T' : BalancedTangle n 0) (D : ClosingData n), T.IsotopicRelBoundary T' ∧
      T'.IsUpwardOriented ∧ D.family.carrier 0 = T'.carrier ∧
      ∀ {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        L.carrier = closureMap '' D.strandFamily.carrier 0 →
        ∃ (A' : AnnularPD) (o : A'.toPD.Orientation), A'.IsDiagramOf o L ∧
          finrank ℚ (skhWeightPiece ℚ A' n) = 1 := by
  obtain ⟨m, L₀, o, ⟨T₁, hrel, hcar⟩, hdiag⟩ := hA
  obtain ⟨T', hT', hT'c⟩ := Seam.exists_upward hT hrel
  have hrel' : T.IsotopicRelBoundary T' := by
    obtain ⟨H, a, b, c, d, he⟩ := hrel
    exact ⟨H, a, b, c, d, he.trans hT'c.symm⟩
  obtain ⟨β, k, η, hlin, hβ, -⟩ := (constFamily T' hT').exists_hasLinearEnds
  have hβ0 : β.carrier 0 = T'.carrier := by
    rw [hβ, BalancedTangle.carrier_eq_iUnion]
    rfl
  have hcar' : L₀.carrier = closureMap '' β.carrier 0 := by rw [hcar, hβ0, hT'c]
  obtain ⟨σ, hfeet, hseam⟩ := β.exists_seam hlin L₀ hcar'
  obtain ⟨ε, ζ, μ, ν, hmar⟩ := β.exists_margins hlin.zone_pos
  let D : ClosingData n := ⟨β, k, η, ε, ζ, μ, ν, hlin, hmar, σ, hfeet, hseam⟩
  refine ⟨T', D, hrel', hT', hβ0, fun {m'} L hL => ?_⟩
  have he : L₀.carrier = L.carrier :=
    hcar'.trans (D.image_carrier_zero.symm.trans hL.symm)
  obtain rfl : m = m' := Link.eq_of_carrier_eq L₀ L he
  have hann : L₀.IsAnnular := fun i t => by
    obtain ⟨p, hp, hpt⟩ : L₀ i t ∈ closureMap '' T'.carrier :=
      hT'c.symm ▸ hcar ▸ Link.apply_mem_carrier L₀ i t
    rw [BalancedTangle.carrier_eq_iUnion] at hp
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact hpt ▸ closureMap_mem_thickenedAnnulus (T'.norm_arc_lt j hs)
  obtain ⟨A', o', hA', hrank⟩ := exists_isDiagramOf_of_carrier_eq hdiag hann he
  exact ⟨A', o', hA', (hrank ℚ n).trans (finrank_tangleSKh_rat_eq_one A n h)⟩

end FloerLinks.GrigsbyNi

end
