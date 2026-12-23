/-
Unions of tracks on the two sides of a plane.
-/
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Lemmas.Lasagna.GlTwo.Split.Surfaces
import Canon.Lemmas.Lasagna.GlTwo.TrackFacts

/-!
# Unions of tracks

A union of two tracks that do not meet is a track, and so is a union of a track with the product
over another link.

## Main results

* `Lasagna.GlTwo.IsUnionOf.isTrack`;
* `Lasagna.GlTwo.IsUnionOf.isTrack_cylinder`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

variable {L L' K K' U' : SpaceLink} {h : IsSeparated L K}

/-- **A union of tracks that do not meet is a track.** -/
theorem IsUnionOf.isTrack {S : Knot.LinkCobordism L.2 L'.2} {S' : Knot.LinkCobordism K.2 K'.2}
    {T : Knot.LinkCobordism (L.join K h).2 U'.2} (hT : IsUnionOf T S S') (hS : S.IsTrack)
    (hS' : S'.IsTrack) (hd : Disjoint S.carrier S'.carrier) : T.IsTrack := by
  obtain ⟨A', f, -, hf⟩ := hS
  obtain ⟨B', g, -, hg⟩ := hS'
  have hdis : ∀ t i j s u, f.toFun t i s ≠ g.toFun t j u := fun t i j s u e =>
    disjoint_left.1 hd ((hf t _).2 (Knot.Link.apply_mem_carrier _ i s))
      ((hg t _).2 (e ▸ Knot.Link.apply_mem_carrier _ j u))
  set F : ℝ → Knot.Link (𝓡 3) R3 (L.1 + K.1) := fun t =>
    (f.toFun t).append (g.toFun t) (hdis t)
  have hF : ∀ {t t' : ℝ}, f.toFun t = f.toFun t' → g.toFun t = g.toFun t' → F t = F t' := by
    intro t t' e e'
    refine Knot.Link.ext fun k s => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [F, Knot.Link.append_castAdd, e]
    · simp only [F, Knot.Link.append_natAdd, e']
  obtain ⟨ε, hε, hf0⟩ := f.start'
  obtain ⟨ε', hε', hg0⟩ := g.start'
  obtain ⟨δ, hδ, hf1⟩ := f.finish'
  obtain ⟨δ', hδ', hg1⟩ := g.finish'
  let G : (L.join K h).2.Isotopy (F 1) :=
    { toFun := F
      contMDiff' := fun k => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · exact (f.contMDiff' i).congr fun p => Knot.Link.append_castAdd _ _ _ i p.2
        · exact (g.contMDiff' j).congr fun p => Knot.Link.append_natAdd _ _ _ j p.2
      start' := ⟨min ε ε', lt_min hε hε', fun t ht => Knot.Link.ext fun k s => by
        show F t k s = (L.2.append K.2 h.disjoint) k s
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp only [F, Knot.Link.append_castAdd, hf0 t (ht.trans_le (min_le_left _ _))]
        · simp only [F, Knot.Link.append_natAdd, hg0 t (ht.trans_le (min_le_right _ _))]⟩
      finish' := ⟨min δ δ', lt_min hδ hδ', fun t ht =>
        hF (hf1 t (by linarith [min_le_left δ δ'])) (hg1 t (by linarith [min_le_right δ δ']))⟩
      isReparametrization' := ⟨1, fun _ => id, fun _ => ⟨contDiff_id, fun t => by simp,
        fun _ => rfl, fun _ => rfl⟩⟩ }
  refine ⟨F 1, G, ⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => ?_⟩
  show (x, t) ∈ T.carrier ↔ x ∈ ((f.toFun t).append (g.toFun t) (hdis t)).carrier
  rw [hT.1, mem_union, Knot.Link.carrier_append, mem_union, hf, hg]

/-- The product over a link is a track. -/
theorem isTrack_cylinder (L : SpaceLink) :
    (Knot.LinkCobordism.cylinder L.2).IsTrack :=
  ⟨L.2, Knot.Link.Isotopy.refl L.2, isTrackOf_cylinder L.2⟩

/-- **A track beside the product over another link is a track.** -/
theorem IsUnionOf.isTrack_cylinder {S : Knot.LinkCobordism L.2 L'.2}
    {T : Knot.LinkCobordism (L.join K h).2 U'.2}
    (hT : IsUnionOf (K := K) (K' := K) T S (Knot.LinkCobordism.cylinder K.2)) (hS : S.IsTrack)
    (hd : ∀ p ∈ S.carrier, p.1 ∉ K.2.carrier) : T.IsTrack :=
  hT.isTrack hS (GlTwo.isTrack_cylinder K) (disjoint_left.2 fun p hp hp' => hd p hp hp')

end Lasagna.GlTwo

end
