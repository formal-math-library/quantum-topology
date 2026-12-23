/-
Pictures with an idempotent at a banded point, paired with turnbacks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackKills
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.BoxPictures
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Pairing
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PictureBands
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PictureField
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts

/-!
# Idempotents behind the boundary kill turnbacks

A 3-manifold with a tangle is continued by the cylinder over its surface with flat pictures of
planar matchings of the strands of the banded points.  With the opposite orientation these are test
manifolds which differ at one point only in a box next to the boundary, where they are flat.  So a
combination of matchings which a cap kills gives zero on every 3-manifold that turns back there.

## Main results

* `FurtherTheorems.IntegralForm.sum_testValue_pictures_eq_zero`
-/

noncomputable section

open BordismB Function Set Module CategoryTheory
open Canon (PlanarMatching)
open Canon.PlanarMatching (capAt)
open Canon.BHMVPlanar (stripRow)
open Canon.Skein (IsPlanarTangle vertical)
open Canon.Skein.BoxAlgebra (flatPt)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum FurtherNotions.PointAction
open WRT (BandedPoints PointFilling cableRow)
open _root_.Skein (coreLines cableStrand cableCentre productEnd)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.IntegralForm

/-- A combination of flat tangles read over a row of equal length above. -/
theorem exists_cast_top {δ : ℂ} {ι : Type*} [Fintype ι] {m M N : ℕ} (h : M = N)
    (f : ι → PlanarMatching m M) (x₀ : Fin m → ℝ) (x : Fin M → ℝ) (T : ι → Set (ℝ × ℝ))
    (r : ι → ℂ) (hT : ∀ j, IsPlanarTangle x₀ x (-1) 1 (T j) (f j) 0) :
    ∃ f' : ι → PlanarMatching m N,
      (∀ j, IsPlanarTangle x₀ (x ∘ Fin.cast h.symm) (-1) 1 (T j) (f' j) 0) ∧
      (∑ j, r j • Canon.TL.diagram δ (f j)) ≫ eqToHom (congrArg (Canon.TLCat.of δ) h) =
        ∑ j, r j • Canon.TL.diagram δ (f' j) := by
  subst h
  exact ⟨f, hT, by simp⟩

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- **Pictures at a point kill turnbacks**: a combination of matchings killed by the cap on two
neighbours kills the turnbacks between them. -/
theorem sum_testValue_pictures_eq_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0) {θ : ℝ → ℝ}
    (hθ : IsPictureLevels θ 1)
    (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
    {N M : ∀ l, PlanarMatching (P.colour l) (P.colour l) → ℕ}
    {b : ∀ l v, Fin (N l v) → ℝ × ℝ → ℝ × ℝ} {a : ∀ l v, Fin (M l v) → ℝ × ℝ → ℝ × ℝ}
    {W : ∀ l, PlanarMatching (P.colour l) (P.colour l) → Set (ℝ × ℝ)}
    (hpic : ∀ l v, IsFlatPicture (P.colour l) (P.colour l) (stickSet (P.colour l) (W l v)) (b l v)
      (a l v))
    (hW : ∀ l v, ∀ w ∈ W l v, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1)
    (hT : ∀ l v, IsPlanarTangle (stripRow (cableRow (3 / 2) (P.colour l)))
      (stripRow (cableRow (3 / 2) (P.colour l))) (-1) 1 (W l v) v 0)
    (G : PointFilling P) {X : ExtendedBordismB G.1.1 S}
    {j₁ : G.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : G.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      X j₁ j₂)
    {L : (∀ l, PlanarMatching (P.colour l) (P.colour l)) → Set X.toBordismB.carrier}
    (hLset : ∀ v, L v = j₁ '' G.2.2.1 ∪ j₂ '' ⋃ l, pictureChart P θ l ''
      (Skein.bandSet (b l (v l)) ∪ Skein.arcSet (a l (v l))))
    (hL : ∀ v, P.IsTangle X.toBordismB.outCollar (L v))
    (v : ∀ l, PlanarMatching (P.colour l) (P.colour l)) {i : Fin P.count}
    {k k' : Fin (P.colour i)} (hk : (k : ℕ) + 1 = k')
    {f : PlanarMatching (P.colour i) (P.colour i) → ℂ}
    (hf : ∀ (m : ℕ) (h : P.colour i = m + 2) (r : Fin (m + 1)), (r : ℕ) = k →
      (∑ D, f D • Canon.TL.diagram δ D) ≫ eqToHom (congrArg (Canon.TLCat.of δ) h) ≫
        Canon.TL.diagram δ (capAt r) = 0)
    (T : PointFilling P) {ρ : ℝ} (hρ : 0 < ρ)
    (hconn : IsConnected (T.2.2.1 ∩
      T.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) ρ))
    (hU : ∃ U, IsOpen U ∧ T.2.2.1 ∩ U = T.2.2.1 ∩
      T.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) ρ) :
    ∑ D, f D * PointFilling.testValue p A
      (reversedTest (⟨G.1, X, L (update v i D.reflect), hL _⟩ : PointFilling P)) T = 0 := by
  classical
  have hg := hj.1
  obtain ⟨E, hEl, hEi, hEd, hEo, hE⟩ := exists_intervalCharts P
  have hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i) := fun i => (hEl i).contMDiff
  obtain ⟨γ, hγ, hγ', hγl, hγb⟩ := exists_ringHeight
  -- the window
  have hc : (0 : ℝ) < P.colour i := by exact_mod_cast k.pos
  obtain ⟨n, hn⟩ : ∃ n, P.colour i = n + 2 := ⟨P.colour i - 2, by have := k'.isLt; omega⟩
  obtain ⟨hrm, hrb⟩ := ringRow_spec (P.colour i)
  set u := ringRow (P.colour i) k - 1 / (16 * P.colour i) with hu
  set u' := ringRow (P.colour i) k' + 1 / (16 * P.colour i) with hu'
  have hpos16 : 0 < 1 / (16 * (P.colour i : ℝ)) := by positivity
  have huu : u ≤ u' := by
    have := hrm (Fin.lt_def.2 (by omega : (k : ℕ) < k'))
    linarith
  have hstep : ∀ l l' : Fin (P.colour i), l < l' →
      ringRow (P.colour i) l + 2 * (1 / (16 * P.colour i)) ≤ ringRow (P.colour i) l' := by
    intro l l' hl
    have h1 : (l : ℝ) + 1 ≤ l' := by exact_mod_cast hl
    have h2 : ringRow (P.colour i) l' - (ringRow (P.colour i) l + 2 * (1 / (16 * P.colour i))) =
        2 * (l' - (l + 1)) / (16 * P.colour i) := by
      simp only [ringRow, cableCentre]
      field_simp
      ring
    have h3 : 0 ≤ 2 * ((l' : ℝ) - (l + 1)) / (16 * P.colour i) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hne : ∀ l, l ≠ k → l ≠ k' → ringRow (P.colour i) l ∉ Icc u u' := by
    rintro l hl hl' ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hl with h | h
    · linarith [hstep l k h]
    · have h3 : k' < l := lt_of_le_of_ne (Fin.le_def.2 (by have := Fin.lt_def.1 h; omega)) hl'.symm
      linarith [hstep k' l h3]
  have hu1 : -1 ≤ u ∧ u' ≤ 1 := by
    have h1 : 1 / (16 * (P.colour i : ℝ)) ≤ 1 / 16 := by
      have hc1 : (1 : ℝ) ≤ P.colour i := by exact_mod_cast k.pos
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 := abs_lt.1 (hrb k)
    have h3 := abs_lt.1 (hrb k')
    constructor <;> linarith [h2.1, h3.2]
  obtain ⟨hψ, hψi, hint, hpres, hpos, d, hd, hd2, hwin⟩ := boxMap_isChart hθ hγ hγ' hγb huu (hEs i)
    (hEi i) (hEo i) G hj
  set lev := boxLevel γ u u'
  have hlev : ∀ w : ℝ × ℝ, w.2 < 2 → lev w ∈ Ioo (-24 : ℝ) 24 := fun w hw => by
    obtain ⟨h1, h2⟩ := boxLevel_mem hγb huu (w := w) hw.le
    exact ⟨h2 (.inl hw), h1.2.trans (by norm_num)⟩
  -- the bands
  obtain ⟨⟨-, n₁, m₁, b₁, a₀, hp₀, hL₀⟩, εG, hεG, hprodG⟩ := G.2.2.2
  obtain ⟨a₁, δ₁, hδ₁, -, hp₁, hset₁, hend₁, hprod₁'⟩ := hp₀.exists_productEnds
    (isCollarMap_outCollar (W := G.2.1.toBordismB)) P.contMDiffOn_cable
    P.mfderivWithin_cable_ne_zero (fun _ _ _ ht _ ht' => BandedPoints.cable_eq_cable ht ht') hεG
    (hL₀ ▸ hprodG) one_pos
  have hprod₁ := fun j e l (hl : ∀ t ∈ Icc (-1 : ℝ) 1, Skein.endGerm (a₁ j) e (0, t) =
      G.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) =>
    hprod₁' j e l fun t ht => (hend₁ j e t ht).symm.trans (hl t ht)
  have hLG : Skein.bandSet b₁ ∪ Skein.arcSet a₁ = G.2.2.1 := by rw [hset₁]; exact hL₀.symm
  obtain ⟨Z, hZ₁, hZs, hZp, hZv⟩ := exists_pictureField hθ hθτ hEs hEi hEo hEd hE G hj hp₁ hδ₁
    hprod₁
  choose nb nm c r hcr hset hcore hprod hfield using fun D : PlanarMatching (P.colour i)
    (P.colour i) => exists_pictureBands (θ := fun _ => θ) (fun _ => hθ) G hj hp₁ hδ₁ hprod₁
      fun l => hpic l (update v i D.reflect l)
  choose δD hδD hprodD using hprod
  -- the coordinates at every point
  have hbox := fun l : Fin P.count => boxMap_isChart hθ hγ hγ' hγb (show (-1 : ℝ) ≤ 1 by norm_num)
    (hEs l) (hEi l) (hEo l) G hj
  choose hψ' _ _ hpres' _ d' hd' hd'2 hwin' using hbox
  have hdiff : ∀ (l : Fin P.count) {q : Space}, q 1 < 2 → MDifferentiableAt (𝓡 3) (𝓡∂ 3)
      (fun q => j₂ (boxMap (E l) θ (boxLevel γ (-1) 1) q)) q := fun l q hq =>
    ((hψ' l).contMDiffAt (Filter.mem_of_superset ((isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 3))
      continuous_const).mem_nhds hq) fun q (hq : q 1 < 2) => hq.le)).mdifferentiableAt (by simp)
  have hZψ : ∀ (l : Fin P.count) {x y : ℝ} (hxy : x ≤ y) {w : ℝ × ℝ}, 16 * w.1 ∈ Icc (-1 : ℝ) 1 →
      w.2 < 2 → MDifferentiableAt (𝓡 3) (𝓡∂ 3)
        (fun q => j₂ (boxMap (E l) θ (boxLevel γ x y) q)) (flatPt w) →
      Z (j₂ (boxMap (E l) θ (boxLevel γ x y) (flatPt w))) = mfderiv (𝓡 3) (𝓡∂ 3)
        (fun q => j₂ (boxMap (E l) θ (boxLevel γ x y) q)) (flatPt w) vertical := by
    intro l x y hxy w hw hw2 hm
    obtain ⟨h1, h2⟩ := boxLevel_mem hγb hxy hw2.le
    rw [boxMap_flatPt (hE l) hw, hZv l (3 + 24 * w.1, boxLevel γ x y w)
      ⟨by linarith [hw.1], by linarith [hw.2]⟩ ⟨h2 (.inl hw2), h1.2.trans (by norm_num)⟩]
    refine mfderiv_vertical hm fun t => ?_
    have e0 : (flatPt w + t • vertical : Space) = !₂[w.1, w.2, t] := by
      ext m
      fin_cases m <;> simp [flatPt, vertical]
    rw [e0]
    refine congrArg (fun x => j₂ ((cylinderDiffeomorph S.surface).symm
      (projIcc 0 1 zero_le_one (θ (boxLevel _ _ _ w)), E l !₂[x, t]))) ?_
    show (3 + 24 * w.1 - 3) / (3 / 2) = 16 * w.1
    ring
  -- the depth
  obtain ⟨δ₂, hδ₂, hδ₂D, hδ₂d, hδ₂r⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ (∀ D, δ₂ ≤ δD D) ∧ (∀ l, δ₂ ≤ d' l) ∧
      ∀ l, l ≠ k → l ≠ k' → δ₂ ≤ 24 + lev (ringRow (P.colour i) l, 2) := by
    have h1 : ∀ x : ℝ, 0 < x → ∀ᶠ δ₂ in 𝓝[>] (0 : ℝ), δ₂ ≤ x := fun x hx =>
      (eventually_le_nhds hx).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and ((Filter.eventually_all.2 fun D => h1 _ (hδD D)).and
      ((Filter.eventually_all.2 fun l => h1 _ (hd' l)).and (Filter.eventually_all.2 fun l =>
        Filter.eventually_imp_distrib_left.2 fun hl => Filter.eventually_imp_distrib_left.2
          fun hl' => h1 _ (by
            have := (boxLevel_mem hγb huu (w := (ringRow (P.colour i) l, 2)) le_rfl).2
              (.inr (hne l hl hl'))
            linarith))))).exists
  -- the strips at the seam
  have hstrip : ∀ l₀ r₀, ∀ s ∈ Ico (0 : ℝ) δ₂, ∀ t ∈ Icc (-1 : ℝ) 1,
      productEnd X.reverse.toBordismB.inCollar (P.cable (finSigmaFinEquiv ⟨l₀, r₀⟩)) 1 (s, t) =
        j₂ (boxMap (E l₀) θ (boxLevel γ (-1) 1) !₂[ringRow (P.colour l₀) r₀ +
          1 / (32 * P.colour l₀) * t, 2 - s, 0]) := by
    intro l₀ r₀ s hs t ht
    have hm := Skein.cableStrand_mem_Icc r₀ ht
    have hc₀ : (0 : ℝ) < P.colour l₀ := by exact_mod_cast r₀.pos
    have e0 : 16 * (ringRow (P.colour l₀) r₀ + 1 / (32 * P.colour l₀) * t) =
        cableStrand (P.colour l₀) r₀ t := by
      simp only [ringRow, cableStrand]
      field_simp
      ring
    set x := ringRow (P.colour l₀) r₀ + 1 / (32 * P.colour l₀) * t
    have h := hwin' l₀ !₂[x, 2 - s, 0] (show -1 < x by linarith [hm.1])
      (show x < 1 by linarith [hm.2]) (show 2 - d' l₀ < 2 - s by linarith [hs.2, hδ₂d l₀])
      (show 2 - s ≤ 2 by linarith [hs.1])
    rw [h, productEnd, one_mul, P.cable_finSigma, ← hE l₀ _ hm, ← e0]
    simp
  have hmiss : ∀ l, ¬P.IsCapped i k k' l → ∀ σ ∈ Ioo (0 : ℝ) δ₂,
      productEnd X.reverse.toBordismB.inCollar (P.cable l) 1 (σ, 0) ∉
        (fun q => j₂ (boxMap (E i) θ lev q)) '' {q : Space | q 1 < 2} := by
    rintro l hl σ hσ ⟨q, hq, e⟩
    obtain ⟨⟨l₀, r₀⟩, rfl⟩ := finSigmaFinEquiv.surjective l
    have hr := abs_lt.1 ((ringRow_spec (P.colour l₀)).2 r₀)
    have hσ2 : σ < 1 / 2 := hσ.2.trans_le ((hδ₂d l₀).trans (hd'2 l₀))
    rw [hstrip l₀ r₀ σ ⟨hσ.1.le, hσ.2⟩ 0 (by norm_num), mul_zero, add_zero] at e
    have hlv : boxLevel γ (-1) 1 (ringRow (P.colour l₀) r₀, 2 - σ) = -24 + σ := by
      rw [boxLevel_of_mem (by show 3 / 2 ≤ 2 - σ; linarith)
        ⟨by show -1 ≤ _; linarith [hr.1], by show _ ≤ (1 : ℝ); linarith [hr.2]⟩]
      ring
    have e1 := boxMap_flatPt (θ := θ) (lev := boxLevel γ (-1) 1) (hE l₀)
      (w := (ringRow (P.colour l₀) r₀, 2 - σ)) ⟨by dsimp only; linarith [hr.1],
        by dsimp only; linarith [hr.2]⟩
    obtain ⟨rfl, -, e2⟩ := eq_of_boxMap_eq hθ hEi hEd hE (Ioo_subset_Icc_self (hlev (q 0, q 1) hq))
      (z := (3 + 24 * ringRow (P.colour l₀) r₀,
        boxLevel γ (-1) 1 (ringRow (P.colour l₀) r₀, 2 - σ)))
      ⟨⟨by dsimp only; linarith [hr.1], by dsimp only; linarith [hr.2]⟩, by
        rw [hlv]; constructor <;> linarith [hσ.1]⟩ ((hg.2.1.2 e).trans e1)
    have e3 : ringRow (P.colour l₀) r₀ = q 0 := by linarith [congrArg Prod.fst e2]
    have e4 : -24 + σ = lev (q 0, q 1) := hlv.symm.trans (congrArg Prod.snd e2)
    have h5 := hδ₂r r₀ (fun h => hl (.inl (by rw [h]))) fun h => hl (.inr (by rw [h]))
    have h6 : lev (q 0, 2) < lev (q 0, q 1) := strictAnti_of_deriv_neg
      (fun y => deriv_boxLevel_neg hγ hγ' hγb huu (q 0) y) hq
    rw [e3] at h5
    linarith [hσ.2]
  -- the ends
  obtain ⟨D', hD', hsum⟩ := exists_cast_top (δ := δ) hn (fun D => D) (ringRow (P.colour i))
    (ringRow (P.colour i))
    (fun D => (fun z : ℝ × ℝ => (z.1 / 12, -z.2)) '' W i D.reflect) f fun D =>
      isPlanarTangle_flip_ringRow (hT i D.reflect)
  let j₀ : Fin (n + 1) := ⟨k, by have := k'.isLt; omega⟩
  have hrel : (∑ D, f D • Canon.TL.diagram δ (D' D)) ≫ Canon.TL.diagram δ (capAt j₀) = 0 := by
    rw [← hsum, Category.assoc]
    exact hf n hn j₀ rfl
  have hpw : ∀ l D, stickSet (P.colour l) (W l D) ⊆ pictureWindow := by
    intro l D z hz
    have h1 := abs_lt.1 (over_interval_of_mem (hpic l D) hz)
    refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
    rcases hz with (⟨w, hw, rfl⟩ | ⟨h, -⟩) | ⟨h, -⟩
    · obtain ⟨h2, h3⟩ := (hW l D w hw).2
      show 7 / 2 + 11 / 2 * w.2 ∈ Icc (-24 : ℝ) 24
      constructor <;> linarith
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2⟩
  have htails : stripTails (ringRow (P.colour i)) (ringRow (P.colour i) ∘ Fin.cast hn.symm) =
      stripTails (ringRow (P.colour i)) (ringRow (P.colour i)) := by
    ext z
    simp only [stripTails, mem_union, mem_ofPred_eq, comp_apply]
    exact or_congr_right (and_congr_right fun _ => (finCongr hn).symm.exists_congr_left.trans
      (exists_congr fun l => by simp))
  have hplane : ∀ D : PlanarMatching (P.colour i) (P.colour i), ∀ w : ℝ × ℝ, w.2 < 2 →
      ((3 + 24 * w.1, lev w) ∈ stickSet (P.colour i) (W i (update v i D.reflect i)) ↔
        w ∈ (fun z : ℝ × ℝ => (z.1 / 12, -z.2)) '' W i D.reflect ∪
          stripTails (ringRow (P.colour i)) (ringRow (P.colour i) ∘ Fin.cast hn.symm)) := by
    intro D w hw
    rw [update_self, htails]
    exact boxPlane_mem_stickSet_iff hγ hγ' hγl hγb huu (hW i _) hw.le
  have hagree : ∀ D D' : PlanarMatching (P.colour i) (P.colour i),
      coreLines (c D) (r D) \ (fun q => j₂ (boxMap (E i) θ lev q)) '' {q : Space | q 1 < 2} ⊆
        coreLines (c D') (r D') := by
    intro D D'
    rw [hcore, hcore]
    refine diff_boxMap_subset hE _ (fun l => hpw l _) (fun l hl => ?_) fun z hz h => ?_
    · rw [update_of_ne hl, update_of_ne hl]
    · exact mem_stickSet_of_notMem hγl (fun w hw => (hW i _ w hw).2) hz h
  let widen : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => !₂[16 * z 0, z 1]
      invFun := fun z => !₂[z 0 / 16, z 1]
      left_inv := fun z => by ext m; fin_cases m <;> simp
      right_inv := fun z => by ext m; fin_cases m <;> simp; ring
      contMDiff_toFun := (contDiff_piLp' 2 fun m => by
        fin_cases m
        · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contMDiff
      contMDiff_invFun := (contDiff_piLp' 2 fun m => by
        fin_cases m
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const _
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contMDiff }
  let B : WRT.TurnbackBox P X.reverse.toBordismB i k k' Finset.univ
      (fun D : PlanarMatching (P.colour i) (P.colour i) => L (update v i D.reflect)) D'
      (fun _ => 0) j₀ :=
    { χ := fun z => E i !₂[16 * z 0, z 1]
      chart := fun z => (widen.isLocalDiffeomorph z).comp _ _ (hEl i _)
      chart_injective := (hEi i).comp widen.injective
      u := u
      v := u'
      depth := d
      neg_one_le_u := hu1.1
      v_le_one := hu1.2
      depth_pos := hd
      α := 1 / 16
      β := 0
      α_ne_zero := by norm_num
      line := fun t ht => by
        have hm : t ∈ Icc (-1 : ℝ) 1 :=
          ⟨(Skein.cableStrand_mem_Icc k (by norm_num)).1.trans ht.1,
            ht.2.trans (Skein.cableStrand_mem_Icc k' (by norm_num)).2⟩
        refine ⟨?_, ?_⟩
        · rw [← hE i t hm]
          refine congrArg (E i) ?_
          ext m
          fin_cases m <;> simp
        · have h1 := ht.1
          have h2 := ht.2
          have h3 : 1 / (2 * (P.colour i : ℝ)) = 8 * (1 / (16 * P.colour i)) := by
            field_simp
            norm_num
          simp only [cableStrand, neg_div] at h1 h2
          constructor <;> simp only [hu, hu', ringRow] <;> linarith
      x₀ := ringRow (P.colour i)
      x := ringRow (P.colour i) ∘ Fin.cast hn.symm
      abs_x₀ := fun l => (hrb l).trans (by norm_num)
      abs_x := fun l => (hrb _).trans (by norm_num)
      x₀_injective := hrm.injective
      x_injective := hrm.injective.comp (Fin.cast_injective _)
      window_ends := by
        have e1 : Fin.cast hn.symm j₀.castSucc = k := Fin.ext rfl
        have e2 : Fin.cast hn.symm j₀.succ = k' := Fin.ext hk
        simp only [comp_apply, e1, e2, ringRow, add_zero, one_div_mul_eq_div]
      outside := fun l hl => by
        refine hne (Fin.cast hn.symm (PlanarMatching.skipEquiv j₀ (.inr l))) (fun h => ?_)
          (fun h => ?_) (Ioo_subset_Icc_self hl) <;>
          have h := congrArg Fin.val h <;>
          simp [j₀, PlanarMatching.skipEquiv] at h <;> split_ifs at h <;> simp at h <;> omega
      ψ := fun q => j₂ (boxMap (E i) θ lev q)
      contMDiffOn := hψ
      injOn := hψi
      interior_point := hint
      positive := hpos
      window := fun q h1 h2 h3 h4 => hwin q h1 h2 h3 h4
      κ := 1
      δ₂ := δ₂
      κ_pos := one_pos
      δ₂_pos := hδ₂
      T := fun D => (fun z : ℝ × ℝ => (z.1 / 12, -z.2)) '' W i D.reflect
      tangle := fun D _ => hD' D
      abs_fst_lt := fun D _ w hw => by
        obtain ⟨z, hz, rfl⟩ := hw
        have h := (hW i _ z hz).1
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 12 by norm_num), div_lt_one (by norm_num)]
        linarith
      nb := nb
      nm := nm
      b := c
      a := r
      param := fun D _ => hcr D
      set_eq := fun D _ => by
        rw [hLset, ← hLG]
        exact (hset D).symm
      product := fun D _ j e l hl σ hσ => hprodD D j e l hl σ ⟨hσ.1, hσ.2.trans (hδ₂D D)⟩
      flat := fun D _ => (congrArg (· ∩ _) (hcore D)).trans
        ((inter_boxMap hθ hEi hEd hE hj hlev _ fun l => hpw l _).trans
          (congrArg (image _) (Set.ext fun w => and_congr_left fun hw => hplane D w hw)))
      agree := fun D _ D' _ => (subset_sdiff.2 ⟨hagree D D', disjoint_sdiff_left⟩).antisymm
        (subset_sdiff.2 ⟨hagree D' D, disjoint_sdiff_left⟩)
      Z := Z
      field := fun D _ => hfield D Z hZ₁ hZs fun l y σ hσ => by
        obtain ⟨h1, h2, h3, h4⟩ := flatPicture_piece (hpic l (update v i D.reflect l)) y hσ
        have h5 := abs_lt.1 (over_interval_of_mem (hpic l _) h3)
        refine hZp l _ σ h1 h2 ⟨by linarith [h5.1], by linarith [h5.2]⟩ ?_
        rcases lt_or_ge (Sum.elim (b l _) (a l _) y (σ, 0)).2 (43 / 2) with h | h
        · exact .inl ⟨h4.1, h⟩
        · refine .inr ⟨⟨by linarith, h4.2⟩, ?_⟩
          rcases h3 with (⟨w, hw, e⟩ | ⟨h', -⟩) | ⟨-, h'⟩
          · have e2 : 7 / 2 + 11 / 2 * w.2 = _ := congrArg Prod.snd e
            linarith [(hW l _ w hw).2.2]
          · linarith [h'.2]
          · exact h'
      field_vertical := fun D _ w hw hw2 => by
        have h1 := (hpw i _ ((hplane D w hw2).2 hw)).1
        refine hZψ i huu ⟨by linarith [h1.1], by linarith [h1.2]⟩ hw2 ?_
        exact (hψ.contMDiffAt ((isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 3))
          continuous_const).mem_nhds hw2 |> Filter.mem_of_superset <| fun q hq =>
            le_of_lt hq)).mdifferentiableAt (by simp)
      ε := 1
      sign_sq := by norm_num
      field_side := fun l _ σ hσ => by
        obtain ⟨⟨l₀, r₀⟩, rfl⟩ := finSigmaFinEquiv.surjective l
        have hc₀ : (0 : ℝ) < P.colour l₀ := by exact_mod_cast r₀.pos
        have hr := abs_lt.1 ((ringRow_spec (P.colour l₀)).2 r₀)
        have hy : 2 - σ < 2 := by linarith [hσ.1]
        have hm := hdiff l₀ (q := !₂[ringRow (P.colour l₀) r₀, 2 - σ, 0]) hy
        have hs := hstrip l₀ r₀ σ ⟨hσ.1.le, hσ.2⟩ 0 (by norm_num)
        rw [mul_zero, add_zero] at hs
        have key := isPositiveFrame_strip hm (hpres' l₀ _ hy)
          (show 0 < 1 / (32 * (P.colour l₀ : ℝ)) by positivity)
          (r := productEnd X.reverse.toBordismB.inCollar (P.cable (finSigmaFinEquiv ⟨l₀, r₀⟩)) 1)
          (σ := σ) (by
            filter_upwards [prod_mem_nhds (Ioo_mem_nhds hσ.1 hσ.2)
              (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))]
              with q hq
            rw [show 2 - σ - (q.1 - σ) = 2 - q.1 by ring]
            exact hstrip l₀ r₀ q.1 ⟨hq.1.1.le, hq.1.2⟩ q.2 hq.2)
        rw [one_smul]
        refine (iff_of_eq (congrArg (fun z => Canon.IsPositiveFrame _ (Canon.frameTriple _ _ _ z))
          ?_)).1 key
        refine Eq.symm ((congrArg Z hs).trans (hZψ l₀ (by norm_num)
          (w := (ringRow (P.colour l₀) r₀, 2 - σ)) ⟨?_, ?_⟩ hy hm))
        · dsimp only
          linarith [hr.1]
        · dsimp only
          linarith [hr.2]
      miss := hmiss }
  have h := B.sum_testValue_eq_zero (E' := G.1) (N := X.reverse) (K := fun D => ⟨_, hL _⟩) hp hA
    hδA hδ hk f hrel T hρ hconn hU
  refine (Finset.sum_congr rfl fun D _ => ?_).trans h
  rw [pow_zero, inv_one, mul_one]
  rfl

end FurtherTheorems.IntegralForm

end
