/-
Lemmas only: a copy of the development in Detection/Proofs/Collar/SampledAssembly
over the quick check of stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarFed
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.NewRims
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.SampledBand
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.SampledCorners
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.SampledJoined

/-!
# A collar keeps a layout sampled

In a fine sampling of a sheet with an opposite rim the rank beside the rims keeps to bands and
every pass leaves from a falling column at rank `0`, and the subsquares of positive rank are joined
to entries.  As every component of new squares has a rim, the split is sampled with the slab
closed, hence with all regions over the region closed but the one beyond the sheet.

## Main results

* `FurtherTheory.GrigsbyNi.IsSampledAt.close_over`
* `FurtherTheory.GrigsbyNi.IsInsertable.collar_sampled`
-/

noncomputable section

open Set Grid.Cubical Relation Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Detection (refinedCurve refinedNext)
open scoped Manifold ContDiff

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Lattice FloerLinks.Lattice.Layout

/-- **A split sampled with the slab closed is sampled with all but one region over the region
closed.** -/
theorem Layout.IsSampledAt.close_over {L : Layout} {M : ℕ} {slab : Finset Vertex}
    {above : Vertex → Bool} {c₀ c₁ : Vertex} {K : Set Vertex} {S S' : Finset Vertex}
    {next next' : Equiv.Perm Vertex} (hM : 0 < M) (hK : L.IsSampledAt K S next)
    (hslab : ∀ c ∈ slab, SameRegion L.sheets c₀ (coarseCube M c)) (hc₁ : c₁ ∉ slab)
    (h : (L.split M slab above).IsSampledAt (coarseCube M ⁻¹' K ∪ ↑slab) S' next') :
    (L.split M slab above).IsSampledAt ({c | coarseCube M c ∈ K} ∪
      {c | SameRegion L.sheets c₀ (coarseCube M c) ∧
        ¬SameRegion (L.split M slab above).sheets c₁ c}) S' next' := by
  have hdown : ∀ {c c'}, SameRegion (L.split M slab above).sheets c c' →
      SameRegion L.sheets (coarseCube M c) (coarseCube M c') := fun hcc =>
    (sameRegion_refined_iff hM).1
      (ReflTransGen.mono (fun _ _ hs => (isRegionStep_split_iff.1 hs).1) _ _ hcc)
  refine h.mono ?_ ?_
  · rintro c (hc | hc)
    · exact .inl hc
    · exact .inr ⟨hslab c hc, fun hs => hc₁ (isRegion_slab.mem_of_sameRegion hs.symm hc)⟩
  · rintro c c' hcc (hc | ⟨hc, hne⟩)
    · exact .inl (hK.regions _ _ (hdown hcc) hc)
    · exact .inr ⟨hc.trans (hdown hcc), fun hs => hne (hs.trans hcc.symm)⟩

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ a : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

open Classical in
/-- **In fine samplings a collar keeps the layout sampled**: the region beyond the sheet has no
corner of the sign of the collar, and of the other sign none if the old region had none. -/
theorem IsInsertable.collar_sampled (hchild : ChildrenModelled)
    (hi : IsInsertable P φ ε N κ L c₀ e g)
    (ha : a = 1 ∨ a = -1) {d : ℝ} (hd : d ≤ 1 / 16) (hrim : HasOppositeRim N a d L c₀ g) :
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      let slab := slabCubes N M L c₀ g R δ l
      let L' := L.split M slab (sheetAbove N M g l)
      ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) → c₁ ∉ slab →
        (∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∃ y ∈ roundedPart (N * M) κ₁ L'.sheets c₁,
          (0 < (g y).im ↔ a < 0)) →
        ∀ K, c₀ ∉ K → ∀ S next, L.IsSampledAt K S next → ∃ S' next',
          L'.IsSampledAt ({c | coarseCube M c ∈ K} ∪
            {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ ¬SameRegion L'.sheets c₁ c}) S' next' ∧
          ∀ b, b = decide (a < 0) ∨ L.HasNoCornerAt S next c₀ b →
            L'.HasNoCornerAt S' next' c₁ b := by
  have hgood : HoldsForFineSamplings N L c₀ g (IsGoodSampling N · L c₀ g · · ·) :=
    ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ h => h⟩⟩⟩⟩
  refine (((((hrim.sampledBand hi.pos hi.regular hi.placed ha hd).and
    ((HasOppositeRim.exists_joined (hrim := hrim)) hi.pos hi.regular.acute hi.placed ha)).and
    (hi.placed.hasNoCornerAt_far hi.pos hi.regular ha hrim)).and
      (hi.newSquares_meet_old hchild)).and hgood).mono ?_
  rintro M R δ l ⟨⟨⟨⟨⟨hM, hband⟩, hjoined⟩, hcorner⟩, hrims⟩, hl⟩
    slab L' c₁ hc₁ hc₁s hfar K hK S next h
  -- the width of the bands
  have hw : 2 * (M / 8) < M := by omega
  obtain ⟨hrank, hK', -⟩ := hband (M / 8) (by omega) (by omega) c₁ hc₁
  have hzero := hK' K S next h
  have hslab : ∀ c ∈ slab, SameRegion L.sheets c₀ (coarseCube M c) := fun c hc =>
    ((mem_slabCubes hl.pos).1 hc).1
  exact ⟨_, _, Layout.IsSampledAt.close_over hl.pos h hslab hc₁s
    (Layout.isSampledAt_split_of_connected hw hi.regular h hK hc₁ hslab hl.unate
      (fun v a b c ha hb hc => hl.side v a b c ha hb hc) hl.line hrank hzero (fun f hf => by
        -- an entry from off the faces is one
        obtain ⟨f', hle, hentry, hpath⟩ := hjoined c₁ hc₁ K S next h hK f hf
        exact ⟨f', hle, hentry.imp_right fun ⟨x, s, hs, t, ht, hne, hf', hx, hpass, hoff⟩ =>
          ⟨x, s, hs, t, ht, hne, hf', hx, hpass, .inl hoff⟩, hpath⟩) hrims),
    hcorner c₁ hc₁ hc₁s hfar K S next h hK⟩

end FurtherTheory.GrigsbyNi

end
