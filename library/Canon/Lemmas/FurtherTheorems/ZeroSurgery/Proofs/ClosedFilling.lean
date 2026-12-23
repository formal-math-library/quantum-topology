/-
Sheets with taut children in pieces with onto germs that may have no sutures.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.SheetInjective
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.PartClass
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ProductChild

/-!
# Sheets in a filling

A filling may have no sutures, and then the parts of its edge are closed surfaces.  If it is taut
with both parts, a circle off the sutures that bounds a disc in it bounds one in the edge.  So discs
retreat from it into what is left off a sheet with taut children, as long as no circle of the rim
bounds a disc.  An annulus from one part of the edge to the other with a class that is not zero is
a product annulus if the germs are onto, and its taut children have onto germs.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_disc_edge_of_sign`
* `FurtherTheorems.ZeroSurgery.discsRetreat_cutInterior`
* `FurtherTheorems.ZeroSurgery.isProductAnnulus_of_isGermOnto`
* `FurtherTheorems.ZeroSurgery.hasNormalRim_of_isProductAnnulus`
* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isChild_of_isProductAnnulus`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {P P' : Piece M} {φ : M → ℂ}

/-- In a taut piece with points on both sides of the sutures a circle of the edge off the sutures
that bounds a disc in the piece bounds one in the edge off the sutures. -/
theorem exists_disc_edge_of_sign (hM : IsOrientableManifold 3 M) (hP : P.IsTaut)
    (hs : (∃ y ∈ P.edge, P.sign y < 0) ∧ ∃ y ∈ P.edge, 0 < P.sign y) {f : ℂ → M}
    (hf : ContinuousOn f (closedBall 0 1)) (hm : MapsTo f (closedBall 0 1) P.side)
    (hi : InjOn f (sphere 0 1)) (hb : MapsTo f (sphere 0 1) (P.edge \ P.sutures)) :
    ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.edge \ P.sutures) ∧
      D '' sphere 0 1 = f '' sphere 0 1 := by
  have key {R : Piece M} (hR : R.IsTaut) (hh : R.height = P.height)
      (h0 : ∀ y, R.sign y = 0 ↔ P.sign y = 0) (hneg : ∃ y ∈ P.edge, R.sign y < 0)
      (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < R.sign (f z)) :
      ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.edge \ P.sutures) ∧
        D '' sphere 0 1 = f '' sphere 0 1 := by
    have hE : R.edge = P.edge := by simp only [edge, hh]
    have hS : R.sutures = P.sutures := by simp only [sutures, hh, h0]
    rcases hR.exists_disc_rPlus hM hf hi (by simpa only [side, hh] using hm)
      (fun z hz => ⟨⟨hE.ge (hb hz).1, (hpos z hz).le⟩, fun h => (hpos z hz).ne' h.2⟩) with
      ⟨D, hD, hDm, hDr⟩ | ⟨hR', -, -⟩
    · exact ⟨D, hD, fun z hz => ⟨hE ▸ (hDm hz).1.1, hS ▸ (hDm hz).2⟩, hDr⟩
    · obtain ⟨y, hy, hys⟩ := hneg
      exact absurd (hR'.ge (hE.ge hy)).2 hys.not_ge
  have hcs : IsPreconnected (f '' sphere (0 : ℂ) 1) :=
    (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1).image f
      (hf.mono sphere_subset_closedBall)
  rcases hcs.subset_or_subset (isOpen_lt continuous_const P.continuous_sign)
    (isOpen_lt P.continuous_sign continuous_const)
    (disjoint_left.2 fun y (h : 0 < P.sign y) (h' : P.sign y < 0) => lt_asymm h h')
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact (lt_trichotomy (P.sign (f z)) 0).elim .inr fun h =>
        h.elim (fun h => absurd ⟨(hb hz).1, h⟩ (hb hz).2) .inl) with h | h
  · exact key hP rfl (fun _ => Iff.rfl) hs.1 fun z hz => h (mem_image_of_mem f hz)
  · obtain ⟨R, hR, hRh, hRs⟩ := hP.exists_reverse
    obtain ⟨y, hy, hys⟩ := hs.2
    exact key hR hRh (fun y => by simp [hRs]) ⟨y, hy, by simpa [hRs] using hys⟩ fun z hz => by
      simpa [hRs] using h (mem_image_of_mem f hz)

/-- **Discs retreat off a sheet with taut children.**  If the children of a sheet are taut with
points on both sides of their sutures, and no circle of the rim off the sutures bounds a disc in
the piece, then discs retreat from the open piece into what is left of it off the sheet. -/
theorem discsRetreat_cutInterior (hM : IsOrientableManifold 3 M) (hφ : P.IsSheet φ)
    (hrim : ∀ g : ℂ → M, ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) P.side →
      InjOn g (sphere 0 1) → g '' sphere 0 1 ⊆ P.rim φ ∩ {x | P.sign x ≠ 0} → False)
    (hc : ∀ P', P.IsChild φ P' → P'.IsTaut)
    (hs : ∀ P', P.IsChild φ P' →
      (∃ y ∈ P'.edge, P'.sign y < 0) ∧ ∃ y ∈ P'.edge, 0 < P'.sign y) :
    Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ) :=
  hφ.discsRetreat_sdiff (FloerLinks.Detection.injective_fundamentalGroup_sheet_of_discs hφ hrim
    fun Q hQ _ hf hm hi hb => exists_disc_edge_of_sign hM (hc Q hQ) (hs Q hQ) hf hm hi hb)

/-- Without filled sutures a product annulus has a normal rim. -/
theorem hasNormalRim_of_isProductAnnulus (h : IsProductAnnulus P φ) (hf : P.filled = ∅) :
    P.HasNormalRim φ := by
  have hno : ∀ x, ¬ P.IsParallelToFilled φ x := fun x ⟨_, c, _, _, _, _, h1, _⟩ =>
    hf.subset (h1 1)
  obtain ⟨x, hx, -⟩ := h.2.2.2.2.2.1
  rcases h.hasNormalRim fun h' => hno x (h' x hx) with h' | ⟨h1, h2, -⟩
  · exact h'
  · rw [rim_conj] at h1 h2
    exact ⟨h1, h2, fun x hx => (hno x hx).elim⟩

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A rim off the sutures in both parts of the edge has points on both sides of the sutures. -/
private theorem exists_sign_of_rim (hd : Disjoint (P.rim φ) P.sutures)
    (hp : (P.rim φ ∩ P.rPlus).Nonempty) (hm : (P.rim φ ∩ P.rMinus).Nonempty) :
    (∃ y ∈ P.edge, P.sign y < 0) ∧ ∃ y ∈ P.edge, 0 < P.sign y := by
  obtain ⟨y, hy, hys⟩ := hp
  obtain ⟨z, hz, hzs⟩ := hm
  exact ⟨⟨z, hz.1, hzs.2.lt_of_ne fun h => disjoint_left.1 hd hz ⟨hz.1, h⟩⟩,
    y, hy.1, hys.2.lt_of_ne fun h => disjoint_left.1 hd hy ⟨hy.1, h.symm⟩⟩

/-- **Annuli in pieces with onto germs.**  In a taut piece with onto germs an annulus off the
sutures from one part of the edge to the other with a class that is not zero is a product annulus:
if a circle of its rim bounded a disc, then both would bound discs in the edge, so the class would
have a lift on the edge and, as the parts of the edge are onto, on the piece. -/
theorem isProductAnnulus_of_isGermOnto (hM : IsOrientableManifold 3 M) (hP : P.IsTaut)
    (hG : IsGermOnto P.height P.sign) (hφ : P.IsSheet φ) (hc : IsConnected (P.sheet φ))
    (hne : ¬ IsNullSheet P φ) (hA : Nonempty (P.sheet φ ≃ₜ Circle × Icc (0 : ℝ) 1))
    (hd : Disjoint (P.rim φ) P.sutures) (hp : (P.rim φ ∩ P.rPlus).Nonempty)
    (hm : (P.rim φ ∩ P.rMinus).Nonempty) : IsProductAnnulus P φ := by
  refine ⟨hφ, hc, hne, hA, hd, hp, hm, fun x hx => ?_⟩
  rintro ⟨f, hf, hfs, hfi, hfx⟩
  obtain ⟨e, he, her, hrim, hsign, hcomp⟩ := hφ.exists_annulus_ends hA hd hp hm
  have hend : ∀ y ∈ P.rim φ, ∃ (b : Bool) (u : Circle), e (u, cond b 0 1) = y := fun y hy => by
    rcases hrim.le hy with ⟨u, rfl⟩ | ⟨u, rfl⟩
    exacts [⟨true, u, rfl⟩, ⟨false, u, rfl⟩]
  have hsub : ∀ (b : Bool) (u : Circle), e (u, cond b 0 1) ∈ P.rim φ ∧
      0 < cond b 1 (-1) * P.sign (e (u, cond b 0 1)) := by
    rintro (_ | _) u
    · exact ⟨hrim.ge (.inr ⟨u, rfl⟩), by simpa using (hsign u).2⟩
    · exact ⟨hrim.ge (.inl ⟨u, rfl⟩), by simpa using (hsign u).1⟩
  obtain ⟨i, hfe⟩ : ∃ i : I, f '' sphere 0 1 = range fun u => e (u, i) := by
    rcases hrim.le hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    exacts [⟨0, hfx.trans (hcomp u).1⟩, ⟨1, hfx.trans (hcomp u).2⟩]
  -- both circles bound discs in the edge
  have hdisc : ∀ b : Bool, ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.edge \ P.sutures) ∧
      D '' sphere 0 1 = range fun u => e (u, cond b 0 1) := fun b => by
    obtain ⟨g, hg, hgi, hgm, hgS⟩ :=
      exists_disc_other_end he.continuous he.injective hf hfi i (cond b 0 1) hfe
    obtain ⟨D, hD, hDm, hDS⟩ := exists_disc_edge_of_sign hM hP (exists_sign_of_rim hd hp hm) hg
      (fun w hw => (hgm (mem_image_of_mem g hw)).elim (fun ⟨v, hv, h⟩ => h ▸ hfs hv) fun h =>
        (her.le h).1) hgi fun w hw => by
          obtain ⟨u, hu⟩ := hgS.le (mem_image_of_mem g hw)
          rw [← hu]
          exact ⟨(hsub b u).1.1, disjoint_left.1 hd (hsub b u).1⟩
    exact ⟨D, hD, hDm, hDS.trans hgS⟩
  choose D hD hDm hDS using hdisc
  have hpos : ∀ b, ∀ z ∈ closedBall (0 : ℂ) 1,
      0 < cond b 1 (-1) * P.sign (D b z) := fun b z hz => by
    by_contra! hle
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
    obtain ⟨u, hu⟩ := (hDS b).le (mem_image_of_mem (D b) h1)
    obtain ⟨w, hw, hw0⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value hz
      (sphere_subset_closedBall h1) (f := fun v => cond b 1 (-1) * P.sign (D b v))
      (continuousOn_const.mul (P.continuous_sign.comp_continuousOn (hD b).continuousOn))
      ⟨hle, by
        have h := (hsub b u).2
        rw [show e (u, cond b 0 1) = D b 1 from hu] at h
        exact h.le⟩
    exact (hDm b hw).2 ⟨(hDm b hw).1, (mul_eq_zero.1 hw0).resolve_left (by cases b <;> simp)⟩
  have hsame : ∀ b c y, 0 < cond b 1 (-1) * P.sign y → 0 < cond c 1 (-1) * P.sign y → b = c := by
    rintro (_ | _) (_ | _) y h h' <;> simp at h h' ⊢ <;> linarith
  have hl : HasLiftOn (sheetClass φ) P.edge := by
    refine hφ.hasLiftOn_edge_of_discs hD (fun b z hz => (hDm b hz).1) (fun b z hz => ?_)
      (fun b z hz h => ?_) (fun b c hbc => disjoint_left.2 ?_) fun y hy => ?_
    · obtain ⟨u, hu⟩ := (hDS b).le (mem_image_of_mem (D b) hz)
      exact hu ▸ (hsub b u).1
    · have hz' := ball_subset_closedBall hz
      obtain ⟨c, u, hu⟩ := hend _ ⟨(hDm b hz').1, h⟩
      obtain rfl := hsame b c _ (hpos b z hz') (hu ▸ (hsub c u).2)
      obtain ⟨w, hw, hwz⟩ := (hDS b).ge ⟨u, hu⟩
      rw [(hD b).injOn (sphere_subset_closedBall hw) hz' hwz] at hw
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
    · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      exact hbc (hsame b c _ (hpos b z hz) (hwz ▸ hpos c w hw))
    · obtain ⟨b, u, rfl⟩ := hend y hy
      exact mem_iUnion.2 ⟨b, (hDS b).ge ⟨u, rfl⟩⟩
  exact hne (hφ.isNullSheet_iff.2 (hasLiftOn_side_of_isGroupoidOnto
    (isGroupoidOnto_parts_of_isGermOnto P hG).2 hφ.continuousOn_sheetClass
      (hl.mono fun y hy => hy.1)))

omit [SigmaCompactSpace M] in
/-- **The children of a product annulus.**  Let a taut piece with onto germs and no filled sutures
have a product annulus.  Its children have onto germs if they are taut with points on both sides of
their sutures. -/
theorem isGermOnto_of_isChild_of_isProductAnnulus [CompactSpace M] (hM : IsOrientableManifold 3 M)
    (hP : P.IsTaut) (h : IsProductAnnulus P φ) (hf : P.filled = ∅) (hG : IsGermOnto P.height P.sign)
    (hc : ∀ P', P.IsChild φ P' → P'.IsTaut)
    (hs : ∀ P', P.IsChild φ P' →
      (∃ y ∈ P'.edge, P'.sign y < 0) ∧ ∃ y ∈ P'.edge, 0 < P'.sign y)
    (hP' : P.IsChild φ P') : IsGermOnto P'.height P'.sign := by
  have hn := hasNormalRim_of_isProductAnnulus h hf
  obtain ⟨hφ, -, -, -, hd, hp, hm, -⟩ := id h
  refine isGermOnto_of_isChild_of_isProductSheet ⟨hn, .inl h⟩ hG
    (discsRetreat_cutInterior hM hφ (fun g hg hgs hgi hgr => ?_) hc hs) hP'
  obtain ⟨D, hD, hDm, hDS⟩ := exists_disc_edge_of_sign hM hP (exists_sign_of_rim hd hp hm) hg hgs
    hgi fun z hz =>
      ⟨(hgr (mem_image_of_mem g hz)).1.1, fun h => (hgr (mem_image_of_mem g hz)).2 h.2⟩
  exact hn.1 D hD (fun z hz => ⟨(hDm hz).1, by simp [hf]⟩) fun z hz =>
    (hgr (hDS.le (mem_image_of_mem D hz))).1

end FurtherTheorems.ZeroSurgery
