/-
Generators at the other components on the levels of the bands at a site.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.DotClasses
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherGen
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteLevels

/-!
# Generators at the other components on the levels

A family of maps at the words on a site that commutes with the lifts from bands to straight
strands commutes up to units with the saddle that takes off all caps of a band.  A dot of the
straight level is one of each band, and passes the saddle with no scalar.

## Main results

* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_bandSaddle`: families pass the saddles out.
* `FoamCat.TangleMarking.IsBandSite.exists_bundles`: the strands on the two bundles.
* `FoamCat.TangleMarking.IsBandSite.exists_otherDot`: dots.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {i : Fin r}
  {P₀ : ℕ} {m m' : Fin r → ℕ} {a a' w : ℕ} {k : Type} [Field k]

/-- Without caps a level band is straight. -/
theorem levelBand_zero (N : ℕ) : M.levelBand i P₀ N w 0 = [] := by
  simp [levelBand]

/-- A level band is planar on the two bundles. -/
theorem planar_levelBand {N n : ℕ} (hn : n = N + w) (j : ℕ) :
    IsPlanarWord n n (M.levelBand i P₀ N w j) := by
  subst hn
  rw [levelBand]
  split_ifs with hj
  · refine isPlanarWord_bandWord ?_
    rw [bandStart]
    split_ifs <;> omega
  · exact IsOffSite.planar_nil _

variable (h : M.IsBandSite m i a P₀) (h' : M.IsBandSite m' i a' P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hw' : (M.siteLevel m' i)[M.besidePlace i P₀]? = some w)

/-- **A family that commutes with the lifts from bands to straight strands passes the saddles
out of the levels**, up to units. -/
theorem IsBandSite.eqUpToUnit_bandSaddle {N n₁ n₂ : ℕ}
    (H : IsOffSite u T.layers (cableBase (Function.update m i N)) (M.point i).1 P₀ n₁ n₂
      (segmentBase T.layers (Function.update m i N)) fun _ => [])
    (H' : IsOffSite u T.layers (cableBase (Function.update m' i N)) (M.point i).1 P₀ n₁ n₂
      (segmentBase T.layers (Function.update m' i N)) fun _ => [])
    (hn : n₁ + n₂ = N + w) {q q' p p' : ℕ → ℤ} {d : ℤ}
    (Φ : ∀ {g g' : ℤ}, g + d = g' → ∀ {β : List PlanarPiece}
      (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
      (h.colour N).siteArrow k q q' g ((h.colour N).isSiteWord H hβ) ⟶
        (h'.colour N).siteArrow k p p' g' ((h'.colour N).isSiteWord H' hβ))
    (hband : ∀ {l c : ℕ} (hc : c + 2 * l ≤ n₁ + n₂) {g g₁ g' g₁' : ℤ} (e : g + d = g')
      (e₁ : g₁ + d = g₁'), g - g₁ = -(l : ℤ) →
      ∀ {V : siteStage k g ((h.colour N).isSiteWord H (isPlanarWord_bandWord hc)) ⟶
          siteStage k g₁ ((h.colour N).isSiteWord H (IsOffSite.planar_nil (n₁ + n₂)))}
        {V' : siteStage k g' ((h'.colour N).isSiteWord H' (isPlanarWord_bandWord hc)) ⟶
          siteStage k g₁' ((h'.colour N).isSiteWord H' (IsOffSite.planar_nil (n₁ + n₂)))}
        {F : (h.colour N).siteArrow k q q' g
            ((h.colour N).isSiteWord H (isPlanarWord_bandWord hc)) ⟶
          (h.colour N).siteArrow k q q' g₁
            ((h.colour N).isSiteWord H (IsOffSite.planar_nil (n₁ + n₂)))}
        {F' : (h'.colour N).siteArrow k p p' g'
            ((h'.colour N).isSiteWord H' (isPlanarWord_bandWord hc)) ⟶
          (h'.colour N).siteArrow k p p' g₁'
            ((h'.colour N).isSiteWord H' (IsOffSite.planar_nil (n₁ + n₂)))},
      V ≠ 0 → V' ≠ 0 → IsLift (2 * (M.point i).1 + 1) V F →
      IsLift (2 * (M.point i).1 + 1) V' F' →
      EqUpToUnit k (Φ e (isPlanarWord_bandWord hc) ≫ F')
        (F ≫ Φ e₁ (IsOffSite.planar_nil (n₁ + n₂))))
    {j : ℕ} (hj : j ≤ N ∧ j ≤ w) {g g₁ g' g₁' : ℤ} (e : g + d = g') (e₁ : g₁ + d = g₁')
    (hg : g - g₁ = -(j : ℤ)) :
    EqUpToUnit k (Φ e (planar_levelBand hn j) ≫
        h'.bandSaddle hw' k p p' (rfl : N = N) j 0 g' g₁')
      (h.bandSaddle hw k q q' (rfl : N = N) j 0 g g₁ ≫ Φ e₁ (planar_levelBand hn 0)) := by
  have hc : M.bandStart i P₀ N w j + 2 * j ≤ n₁ + n₂ := by
    rw [bandStart]
    split_ifs <;> omega
  have gen : ∀ {β β₀ : List PlanarPiece} (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β)
      (hβ₀ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β₀),
      β = bandWord (M.bandStart i P₀ N w j) j → β₀ = [] →
      ∀ {V : siteStage k g ((h.colour N).isSiteWord H hβ) ⟶
          siteStage k g₁ ((h.colour N).isSiteWord H hβ₀)}
        {V' : siteStage k g' ((h'.colour N).isSiteWord H' hβ) ⟶
          siteStage k g₁' ((h'.colour N).isSiteWord H' hβ₀)}
        {F : (h.colour N).siteArrow k q q' g ((h.colour N).isSiteWord H hβ) ⟶
          (h.colour N).siteArrow k q q' g₁ ((h.colour N).isSiteWord H hβ₀)}
        {F' : (h'.colour N).siteArrow k p p' g' ((h'.colour N).isSiteWord H' hβ) ⟶
          (h'.colour N).siteArrow k p p' g₁' ((h'.colour N).isSiteWord H' hβ₀)},
      V ≠ 0 → V' ≠ 0 → IsLift (2 * (M.point i).1 + 1) V F →
      IsLift (2 * (M.point i).1 + 1) V' F' → EqUpToUnit k (Φ e hβ ≫ F') (F ≫ Φ e₁ hβ₀) := by
    rintro _ _ hβ hβ₀ rfl rfl V V' F F' hV hV' hF hF'
    exact hband hc e e₁ hg hV hV' hF hF'
  have ht := h.isTopPair_levelBand hw (k := k) hj ⟨Nat.zero_le N, Nat.zero_le w⟩
    (g := g) (g' := g₁) (by omega)
  have ht' := h'.isTopPair_levelBand hw' (k := k) hj ⟨Nat.zero_le N, Nat.zero_le w⟩
    (g := g') (g' := g₁') (by omega)
  exact gen (planar_levelBand hn j) (planar_levelBand hn 0) (by rw [levelBand, if_pos hj])
    (M.levelBand_zero N) (topClass_ne_zero 0 ht) (topClass_ne_zero 0 ht')
    (h.isLift_bandSaddle hw ht) (h'.isLift_bandSaddle hw' ht')

variable {c : Fin r} {N : ℕ}

include h in
omit [Field k] in
/-- The strands on the two bundles. -/
theorem IsBandSite.exists_bundles (hc : c ≠ i)
    (hb : ∀ y, (levelWord u T.layers (M.point i).1)[M.besidePlace i P₀]? = some y → y.1 ≠ some c)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) :
    ∃ y₁ y₂ : TangleStrand r, (levelWord u T.layers (M.point i).1)[P₀]? = some y₁ ∧
      (levelWord u T.layers (M.point i).1)[P₀ + 1]? = some y₂ ∧ y₁.1 ≠ some c ∧ y₂.1 ≠ some c ∧
      cableBase (Function.update m i N) y₁.1 + cableBase (Function.update m i N) y₂.1 = N + w := by
  obtain ⟨y, hy, hyi, -⟩ := M.exists_markStrand i
  obtain ⟨z, hz, hzw⟩ :
      ∃ z, (levelWord u T.layers (M.point i).1)[M.besidePlace i P₀]? = some z ∧
        cableBase m z.1 = w := by
    simpa [siteLevel] using hw
  have hyc : y.1 ≠ some c := by
    rw [hyi]
    exact fun e => hc (Option.some.inj e).symm
  have ey : cableBase (Function.update m i N) y.1 = N := by simp [hyi, cableBase]
  have bP : M.besidePlace i P₀ = P₀ ∨ M.besidePlace i P₀ = P₀ + 1 := by
    rw [besidePlace]
    split_ifs <;> omega
  have bne : M.besidePlace i P₀ ≠ (M.point i).2 := by
    rw [besidePlace]
    rcases h.mark with e | e <;> split_ifs <;> omega
  have ez : cableBase (Function.update m i N) z.1 = w := by
    have hne : z.1 ≠ some i := h.off _ _ bP bne hz
    rw [← hzw]
    match hzc : z.1 with
    | none => rfl
    | some l => simp [cableBase, show l ≠ i from fun e => hne (by rw [hzc, e])]
  rcases h.mark with e | e <;> rw [e] at hy
  · rw [besidePlace, if_pos e] at hz
    exact ⟨y, z, hy, hz, hyc, hb z (by rwa [besidePlace, if_pos e]), by rw [ey, ez]⟩
  · rw [besidePlace, if_neg (by omega)] at hz
    exact ⟨z, y, hz, hy, hb z (by rwa [besidePlace, if_neg (by omega)]), hyc,
      by rw [ey, ez, Nat.add_comm]⟩

omit hw in
include h in
/-- **The stage of the words in the towers of a site.** -/
theorem IsBandSite.exists_middleCut (q q' : ℕ → ℤ) :
    ∃ U V : List TowerStage, U.length = 2 * (M.point i).1 + 1 ∧
      towerAfter u.length U = M.siteStrands m i ∧ towerAfter (M.siteStrands m i) V = v.length ∧
      ∀ g β, M.siteTower m i P₀ q q' g β =
        U ++ (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))) :: V := by
  obtain ⟨pre, post, hl, hpre, hpost, e, -⟩ := h.exists_shiftWindow (q := q) (q' := q') (p := q)
    (p' := q') (fun _ _ => rfl) fun _ _ => rfl
  exact ⟨pre ++ [(0, q (M.point i).1, [])], (0, q' (M.point i).1, []) :: post, by simp [hl],
    by rw [towerAfter_append, hpre]; rfl, by rw [towerAfter_stage_cons]; exact hpost,
    fun g β => by simp [e]⟩

/-- **A dot of the straight level is one of each band**, and passes the saddle exactly. -/
theorem IsBandSite.exists_otherDot {N j : ℕ} (hN : j ≤ N) (hjw : j ≤ w) {q q' p p' : ℕ → ℤ}
    {g g₁ g' g₁' : ℤ} (hg : g - g₁ = -(j : ℤ)) {pos : ℕ} {P : ℕ ⊕ ℕ}
    (hpos : pos ≠ 2 * (M.point i).1 + 1 ∧ g' = g ∧ g₁' = g₁ ∨
      pos = 2 * (M.point i).1 + 1 ∧ g' = g + 2 ∧ g₁' = g₁ + 2)
    {D₀ : h.bandArrow hw k q q' N 0 g₁ ⟶ h.bandArrow hw k p p' N 0 g₁'}
    (hD₀ : IsPointDot pos P D₀) :
    ∃ D : h.bandArrow hw k q q' N j g ⟶ h.bandArrow hw k p p' N j g',
      IsPointDot pos P D ∧ D ≫ h.bandSaddle hw k p p' (rfl : N = N) j 0 g' g₁' =
        h.bandSaddle hw k q q' (rfl : N = N) j 0 g g₁ ≫ D₀ := by
  have hj : j ≤ N ∧ j ≤ w := ⟨hN, hjw⟩
  have ht := h.isTopPair_levelBand hw (k := k) hj ⟨Nat.zero_le N, Nat.zero_le w⟩ (g := g)
    (g' := g₁) (by omega)
  have ht' := h.isTopPair_levelBand hw (k := k) hj ⟨Nat.zero_le N, Nat.zero_le w⟩ (g := g')
    (g' := g₁') (by omega)
  suffices hD : ∃ D : h.bandArrow hw k q q' N j g ⟶ h.bandArrow hw k p p' N j g',
      IsPointDot pos P D by
    obtain ⟨D, hD⟩ := hD
    exact ⟨D, hD, (h.colour N).pointDot_siteLift ht ht' (s := 1) hpos hD hD₀
      (by rw [one_smul]; exact h.isLift_bandSaddle hw ht)
      (by rw [one_smul]; exact h.isLift_bandSaddle hw ht')⟩
  obtain ⟨U, V, hl, hU, hV, e⟩ := (h.colour N).exists_middleCut q q'
  obtain ⟨U', V', hl', hU', hV', e'⟩ := (h.colour N).exists_middleCut p p'
  have hβ := h.isSiteWord_levelBand hw N j
  have hβ₀ := h.isSiteWord_levelBand hw N 0
  rcases hpos with ⟨hne, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine hD₀.exists_replace (e _ _) (e' _ _) (e _ _) (e' _ _) (hl.trans hl'.symm)
      (by omega) ?_
    rw [hU]
    exact hβ.after.trans hβ₀.after.symm
  · obtain ⟨m₀, c₀, h₀, g₀, w₀, hw₀, x, hx, l⟩ := hD₀
    obtain ⟨A, R, hA, -, eA, eA', hlA, -⟩ := id l
    obtain ⟨rfl, k₀, rfl⟩ := cut_stage (eA.symm.trans (e _ _)) (hlA.trans hl.symm)
    obtain ⟨rfl, -, rfl⟩ := cut_stage (eA'.symm.trans (e' _ _)) (hlA.trans hl'.symm)
    obtain rfl : m₀ = M.siteStrands (Function.update m i N) i := hA.symm.trans hU
    obtain rfl : c₀ = M.siteStrands (Function.update m i N) i := by
      simp only [Prod.mk.injEq] at k₀
      rw [← hw₀, k₀.2.2]
      exact hβ₀.after
    obtain ⟨D, hD⟩ := exists_isPointDot (k := k) (P := P) (h := 0) (q := g)
      (hS := (h.colour N).towerAfter_siteTower q q' g hβ)
      (hS' := (h.colour N).towerAfter_siteTower p p' (g + 2) hβ) hβ.after hU hV (e _ _) (e' _ _)
      x hx
    exact ⟨D, hl ▸ hD⟩

end FoamCat.TangleMarking

end
