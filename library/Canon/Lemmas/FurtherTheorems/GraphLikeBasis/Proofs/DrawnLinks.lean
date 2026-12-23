/-
Links of closed 3-manifolds with a tangle drawn in the strips over banded points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Drawings
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PositiveEmbedding
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingLinks

/-!
# Links with drawn tangles

A 3-manifold with a tangle, the cylinder over a surface with banded points and a test are glued.
The cylinder carries tangles which are drawn in the strips over the points, and the drawings differ
at one point only.  In coordinates of the closed manifold round the strip over this point the links
are planar along the drawings, with straight tails, and they agree outside.

## Main results

* `FurtherTheorems.GraphLikeBasis.preimage_stripLines`: a drawing in the coordinates.
* `FurtherTheorems.GraphLikeBasis.exists_drawnLinks`: the links.
-/

noncomputable section

open BordismB Function Set Bundle GilmerMasbaum FurtherNotions.PointAction
open Canon (PlanarMatching)
open Canon.BHMVPlanar (slabMap)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding vertical)
open Canon.Skein.BoxAlgebra (IsPlanarOver flatPt)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.LineKink (Space framed)
open FurtherTheorems.IntegralForm (isPositiveEmbedding_change isPositiveEmbedding_slab)
open WRT (BandedPoints IsSwept PointFilling)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-! ### Drawings in the wide coordinates -/

/-- The strip in the wide coordinates of space round it. -/
def stripCoord (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 - 3) / 24, 2 / 11 * (p.2 - 7 / 2))

variable {m n k : ℕ} {g : ℝ → ℝ} {T : Set (ℝ × ℝ)} {D : PlanarMatching m n}

/-- A drawing is a tangle of the narrow rows in the wide coordinates. -/
theorem IsDrawing.isPlanarTangle_coord (h : IsDrawing D k T) :
    IsPlanarTangle (ringRow m) (ringRow n) (-1) 1 (stripCoord '' T) D k := by
  have hrow : ∀ {c : ℕ} (r : Fin c), (strandPlace c r 0 - 3) / 24 = ringRow c r := fun {c} r => by
    have h := (eq_ringRow_iff (x := (strandPlace c r 0 - 3) / 24) (r := r)).1 (by ring)
    exact h
  refine tangle_image h.isPlanarTangle (by unfold stripCoord; fun_prop) (fun p q e => ?_)
    (Sum.rec (fun i => Prod.ext (hrow i) (by norm_num : (2 / 11 * (-2 - 7 / 2) : ℝ) = -1))
      fun i => Prod.ext (hrow i) (by norm_num : (2 / 11 * (9 - 7 / 2) : ℝ) = 1)) fun p hp => ?_
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    simp only [stripCoord] at e₁ e₂
    exact Prod.ext (by linarith) (by linarith)
  · simp only [stripCoord, mem_Icc] at hp ⊢
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩,
      Or.imp (fun h => by linarith) fun h => by linarith⟩

/-- In the wide coordinates a drawing with the lines to the edges is a tangle with straight
tails. -/
theorem preimage_stripLines (hg : StrictMono g) (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y)
    (hgb : ∀ y, |g y| < 11) (hT : ∀ p ∈ T, p.2 ∈ Icc (-2 : ℝ) 9) :
    ringPlane g ⁻¹' stripLines m n T =
      stripCoord '' T ∪ stripTails (ringRow m) (ringRow n) := by
  have hlo : g (-1) = -2 := by rw [hgl _ (by norm_num)]; norm_num
  have hhi : g 1 = 9 := by rw [hgl _ (by norm_num)]; norm_num
  ext q
  simp only [stripLines, stripTails, mem_preimage, mem_union, union_assoc]
  obtain ⟨h1, h2⟩ := abs_lt.1 (hgb q.2)
  refine or_congr ⟨fun hq => ⟨_, hq, Prod.ext ?_ ?_⟩, ?_⟩ (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · simp [stripCoord, ringPlane]
  · have hv := hT _ hq
    simp only [ringPlane] at hv
    have hq2 : |q.2| ≤ 1 := abs_le.2
      ⟨hg.le_iff_le.1 (hlo.le.trans hv.1), hg.le_iff_le.1 (hv.2.trans hhi.ge)⟩
    simp only [stripCoord, ringPlane, hgl _ hq2]
    ring
  · rintro ⟨p, hp, rfl⟩
    have hv := hT p hp
    have : ringPlane g (stripCoord p) = p := by
      refine Prod.ext (by simp [stripCoord, ringPlane]; ring) ?_
      simp only [stripCoord, ringPlane]
      rw [hgl _ (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
      ring
    rwa [this]
  · rintro ⟨⟨-, h⟩, r, hr⟩
    exact ⟨hg.le_iff_le.1 (h.trans hlo.ge), r, eq_ringRow_iff.1 hr⟩
  · rintro ⟨h, r, hr⟩
    exact ⟨⟨by show -24 ≤ g q.2; linarith, (hg.monotone h).trans hlo.le⟩, r, eq_ringRow_iff.2 hr⟩
  · rintro ⟨⟨h, -⟩, r, hr⟩
    exact ⟨hg.le_iff_le.1 (hhi.le.trans h), r, eq_ringRow_iff.1 hr⟩
  · rintro ⟨h, r, hr⟩
    exact ⟨⟨hhi.ge.trans (hg.monotone h), by show g q.2 ≤ 24; linarith⟩, r, eq_ringRow_iff.2 hr⟩

/-! ### The links -/

variable {S : ExtendedSurface} {B : BandedPoints S}

/-- **Links with drawn tangles**, whose drawings differ at the point `i` only. -/
theorem exists_drawnLinks (i : Fin B.count) {c c' : Fin B.count → ℕ} {ι : Type*}
    {T : ι → Fin B.count → Set (ℝ × ℝ)} {V : ι → Set (cylinder S.surface).carrier}
    (hV : ∀ s, IsDrawnTangle B c c' (T s) (V s)) (hT : ∀ s l, ∀ p ∈ T s l, p.2 ∈ Icc (-2 : ℝ) 9)
    (hoff : ∀ s s', ∀ l ≠ i, T s l = T s' l) (F : PointFilling (B.recolour c'))
    (t : PointFilling.Test (B.recolour c)) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) (hX : WZ.IsGluing t.2.1 X g₁ g₂) :
    ∃ (ψ : Space → X.toBordismB.toOther.carrier)
      (L : ι → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
      IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ψ ∧
      (∀ s, IsSwept X (L s) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' V s) ∪ g₂ '' t.2.2.1)) ∧
      (∀ s, IsPlanarOver ψ (L s)
        (stripCoord '' T s i ∪ stripTails (ringRow (c i)) (ringRow (c' i)))) ∧
      ∀ s s', {z ∈ (L s).support | z.proj ∉ range ψ} =
        {z ∈ (L s').support | z.proj ∉ range ψ} := by
  classical
  choose N M b a hpic hVs using hV
  obtain ⟨hθ, hθτ⟩ := stripLevel_spec
  obtain ⟨E, hEs, hEi, hEd, hEo, hE⟩ := exists_intervalCharts B
  obtain ⟨g, hg, hg', hgl, hgb⟩ := exists_ringHeight
  have hgm := strictMono_of_deriv_pos hg'
  have hΦ := fun l => isPositiveEmbedding_spotMap (hEs l).contMDiff (hEi l) (hEo l)
  have hφ : ∀ l, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ (spotMap (E l) ∘ slabMap id)) := fun l =>
    isPositiveEmbedding_change (hΦ l) isPositiveEmbedding_slab
  obtain ⟨O, W, hO, hW, hlink⟩ := exists_throughLinks B (θ := fun _ => stripLevel) (fun _ => hθ) hφ
    (fun l l' h => (disjoint_range_spotMap (hEd h)).mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _))
    (fun l p => isInteriorPoint_spotMap _) (fun l z hz => spotMap_flatPt hθ hθτ (hE l) hz)
    c c' F t WZ hj hX
  set Ψ : (cylinder S.surface).carrier → X.toBordismB.toOther.carrier :=
    X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂
  have hΨi : Injective Ψ := X.toBordismB.toOtherDiffeomorph.injective.comp
    (hX.1.injective_left.comp hj.1.injective_right)
  have hΨp : IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
      (Ψ ∘ spotMap (E i)) :=
    (isPositiveEmbedding_through hj.1 hX.1 (hΦ i) fun p => isInteriorPoint_spotMap p).2
  have hH : ContDiff ℝ ∞ (ringPlane g) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (hg.comp contDiff_snd)
  let ψ : Space → X.toBordismB.toOther.carrier := Ψ ∘ ringChart (E i) g
  have hring := isPositiveEmbedding_ringPlane hg hg'
  have hψ : IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ψ :=
    isPositiveEmbedding_change hΨp hring
  -- the framed point over a point of the window
  let gr : Fin B.count → ℝ × ℝ →
      TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier :=
    fun l w => ⟨Ψ (pictureChart B stripLevel l w), W (Ψ (pictureChart B stripLevel l w))⟩
  have key : ∀ q, ringPlane g q ∈ pictureWindow →
      framed (Canon.collarModel 2) ψ (flatPt q, vertical) = gr i (ringPlane g q) := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hgb q.2)
    have hz : ringPlane g q ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2) :=
      ⟨hq.1, by show -(43 / 2) ≤ g q.2; linarith, by show g q.2 ≤ 43 / 2; linarith⟩
    have hz' : ringPlane g q ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22 :=
      ⟨hq.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have e : framed (Canon.collarModel 2) ψ (flatPt q, vertical) =
        framed (Canon.collarModel 2) ((Ψ ∘ spotMap (E i)) ∘ slabMap id)
          (flatPt (ringPlane g q), vertical) :=
      (tangentMap_comp_at (f := slabMap (ringPlane g)) _
        (hΨp.2.1.mdifferentiableAt (by simp)) (hring.2.1.mdifferentiableAt (by simp))).trans
        ((congrArg (tangentMap (𝓡 3) (Canon.collarModel 2) (Ψ ∘ spotMap (E i)))
          (framed_slabMap_flatPt hH q)).trans
          (tangentMap_comp_at (f := slabMap id) _ (hΨp.2.1.mdifferentiableAt (by simp))
            (isPositiveEmbedding_slab.2.1.mdifferentiableAt (by simp))).symm)
    have hs := spotMap_flatPt hθ hθτ (hE i) hz'
    refine e.trans (TotalSpace.ext (congrArg Ψ hs) (heq_of_eq ?_))
    exact (hW i _ hz).symm.trans (congrArg (fun x => W (Ψ x)) hs)
  have hst : ∀ s l, stripLines (c l) (c' l) (T s l) ⊆ pictureWindow := fun s l w hw =>
    (hpic s l).subset_window ((hpic s l).core_subset hw)
  have hgr : ∀ u : Fin B.count → Set (ℝ × ℝ), (fun z => (⟨z, W z⟩ :
      TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier)) ''
        (Ψ '' ⋃ l, pictureChart B stripLevel l '' u l) = ⋃ l, gr l '' u l := fun u => by
    simp only [image_iUnion, image_image]
    rfl
  have hedge : ∀ s l, ∀ z ∈ stripLines (c l) (c' l) (T s l), |z.2| ≤ 43 / 2 ∨
      z ∈ strandLines (c l) (Icc (-24) (-21)) ∪ strandLines (c' l) (Icc 21 24) := by
    rintro s l z ((hz | ⟨h, r, hr⟩) | ⟨h, r, hr⟩)
    · have := hT s l z hz
      exact .inl (abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩)
    · rcases le_total z.2 (-21) with h' | h'
      · exact .inr (.inl ⟨⟨h.1, h'⟩, r, hr⟩)
      · exact .inl (abs_le.2 ⟨by linarith, by linarith [h.2]⟩)
    · rcases le_total 21 z.2 with h' | h'
      · exact .inr (.inr ⟨⟨h', h.2⟩, r, hr⟩)
      · exact .inl (abs_le.2 ⟨by linarith [h.1], by linarith⟩)
  -- the links
  have hL : ∀ s, ∃ L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
      IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' V s) ∪ g₂ '' t.2.2.1) ∧
        L.support = O ∪ ⋃ l, gr l '' stripLines (c l) (c' l) (T s l) := fun s => by
    obtain ⟨L, h1, h2⟩ := hlink (hpic s) (hedge s) (b₀ := fun j : Fin 0 => j.elim0)
      (W₀ := fun _ => 0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) (fun j => j.elim0) fun l => disjoint_left.2 fun x ⟨j, _⟩ => j.elim0
    have h0 : _root_.Skein.bandSet
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
    have h0' : Canon.Skein.BoxAlgebra.coreSet
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
    rw [h0, empty_union, ← hVs] at h1
    rw [h0', image_empty, image_empty, union_empty, hgr] at h2
    exact ⟨L, h1, h2⟩
  choose L hLs hLsupp using hL
  refine ⟨ψ, L, hψ, hLs, fun s => ?_, ?_⟩
  · rw [IsPlanarOver, ← preimage_stripLines hgm hgl hgb (hT s i)]
    ext z
    constructor
    · rintro ⟨hz, hr⟩
      rw [hLsupp] at hz
      obtain ⟨p, hp⟩ := hr
      rcases hz with hz | hz
      · exact absurd hp.symm (hO _ ⟨z, hz, rfl⟩ _ (isInteriorPoint_spotMap _))
      · obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.1 hz
        obtain ⟨rfl, h1, -, h3⟩ := eq_of_spotMap_eq hθ hEi hEd hE (hst s l hw) (hΨi hp)
        obtain ⟨l, u⟩ := abs_lt.1 (hgb (p 1))
        have hw2 : ringPlane g (p 0, p 1) = w := Prod.ext h1 (hθ.bounds.2.2.1.injOn
          ⟨by show -24 ≤ g (p 1); linarith, by show g (p 1) ≤ 24; linarith⟩ (hst s _ hw).2
          ((hθτ (g (p 1)) ⟨by linarith, by linarith⟩).trans h3.symm))
        subst hw2
        exact ⟨(flatPt (p 0, p 1), vertical), ⟨hw, rfl, rfl⟩, key _ (hst s _ hw)⟩
    · rintro ⟨⟨q, v⟩, ⟨hw, h0, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w, flatPt w = q := ⟨(q 0, q 1), by
        ext m
        fin_cases m
        exacts [rfl, rfl, h0.symm]⟩
      refine ⟨?_, mem_range_self _⟩
      rw [key w (hst s _ hw), hLsupp]
      exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩)
  · have hsub : ∀ s s', {z ∈ (L s).support | z.proj ∉ range ψ} ⊆
        {z ∈ (L s').support | z.proj ∉ range ψ} := by
      rintro s s' z ⟨hz, hr⟩
      refine ⟨?_, hr⟩
      rw [hLsupp] at hz ⊢
      refine hz.imp_right fun hz => ?_
      obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.1 hz
      refine mem_iUnion.2 ⟨l, w, ?_, rfl⟩
      by_cases hl : l = i
      · subst hl
        have hr' : w ∉ range (ringPlane g) := by
          rintro ⟨q, rfl⟩
          exact hr ⟨flatPt q, congrArg TotalSpace.proj (key q (hst s _ hw))⟩
        refine (union_assoc _ _ _).ge
          (.inr (((union_assoc _ _ _).le hw).resolve_left fun hw' => ?_))
        have hv := hT s l w hw'
        refine hr' ⟨stripCoord w, Prod.ext (by simp [stripCoord, ringPlane]; ring) ?_⟩
        simp only [stripCoord, ringPlane]
        rw [hgl _ (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
        ring
      · rwa [← hoff s s' l hl]
    exact fun s s' => Subset.antisymm (hsub s s') (hsub s' s)

end FurtherTheorems.GraphLikeBasis
