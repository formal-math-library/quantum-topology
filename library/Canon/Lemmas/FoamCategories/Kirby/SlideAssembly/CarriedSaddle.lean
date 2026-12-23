/-
Carried moves of the top level through the saddle out.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPairs
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.EndMoves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteCarried
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherLevels
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteShares

/-!
# Carried moves through the saddle

A move of the band sum that is carried, by a family natural in the word at the site, by a move of
the diagram has the band as its word and, through the sharings of shifts, commutes with the
saddle out of the band.  So at the straight level it is the move of the diagram, up to a unit if
it has a retraction or a section.

## Main results

* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_carried_saddle`: **carried moves through the
  saddle**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {i : Fin r}
  {P₀ : ℕ} {m m₂ : Fin r → ℕ} {a a₂ w N n₁ n₂ : ℕ} {k : Type} [Field k]

/-- **Carried moves pass the saddle out**: through the cuts `θA ≫ θ` of the top level and the
cuts `η` of the straight one a move of the band sum is a unit times the move carried with it, if
it splits. -/
theorem IsBandSite.eqUpToUnit_carried_saddle (h : M.IsBandSite m i a P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) (h₂ : M.IsBandSite m₂ i a₂ P₀)
    (hw₂ : (M.siteLevel m₂ i)[M.besidePlace i P₀]? = some w)
    (H : IsOffSite u T.layers (cableBase (Function.update m i N)) (M.point i).1 P₀ n₁ n₂
      (segmentBase T.layers (Function.update m i N)) fun _ => [])
    (H₂ : IsOffSite u T.layers (cableBase (Function.update m₂ i N)) (M.point i).1 P₀ n₁ n₂
      (segmentBase T.layers (Function.update m₂ i N)) fun _ => [])
    (hn : n₁ + n₂ = N + w) (hwN : w ≤ N) {qB qT qB₂ qT₂ p p' p₂ p₂' : ℕ → ℤ}
    (hlo : ∀ l < (M.point i).1, qB l = p l) (hhi : ∀ l, (M.point i).1 < l → qT l = p' l)
    (hlo₂ : ∀ l < (M.point i).1, qB₂ l = p₂ l) (hhi₂ : ∀ l, (M.point i).1 < l → qT₂ l = p₂' l)
    {g g₁ gS : ℤ} (hg : g - g₁ = -(w : ℤ)) (hgS : g + gS = g₁)
    {X X₂ : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
    {θA : h.bandArrow hw k qB qT N w 0 ⟶ X} {θ : X ⟶ h.bandArrow hw k p p' N w g} [IsIso θ]
    {θA₂ : h₂.bandArrow hw₂ k qB₂ qT₂ N w 0 ⟶ X₂}
    {θ₂ : X₂ ⟶ h₂.bandArrow hw₂ k p₂ p₂' N w g}
    (hθ : (h.colour N).IsSiteShare (θA ≫ θ)) (hθ₂ : (h₂.colour N).IsSiteShare (θA₂ ≫ θ₂))
    {τ τ₂ : Fin r → ℤ}
    {C : M.colourArrow k τ (Function.update m i N) ⟶ H.offArrow k false
      ((h.colour N).siteShifts qB qT) gS (qT (M.point i).1) (IsOffSite.planar_nil (n₁ + n₂))}
    {C₂ : M.colourArrow k τ₂ (Function.update m₂ i N) ⟶ H₂.offArrow k false
      ((h₂.colour N).siteShifts qB₂ qT₂) gS (qT₂ (M.point i).1)
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hC : IsWindowIso (2 * (M.point i).1) 1 3 C) (hC₂ : IsWindowIso (2 * (M.point i).1) 1 3 C₂)
    {F : X ⟶ X₂}
    {f : M.colourArrow k τ (Function.update m i N) ⟶ M.colourArrow k τ₂ (Function.update m₂ i N)}
    (hcar : IsOffSite.IsCarried (hβ := planar_levelBand hn w)
      (eqToHom (towerArrow_congr
        (M.siteTower_eq_offSiteTower (h.colour N).pos (h.colour N).lt qB qT 0 _).symm _ _) ≫ θA)
      (eqToHom (towerArrow_congr
        (M.siteTower_eq_offSiteTower (h₂.colour N).pos (h₂.colour N).lt qB₂ qT₂ 0 _).symm _ _) ≫
          θA₂) C C₂ F f)
    (hsplit : (∃ r, F ≫ r = 𝟙 X) ∨ ∃ r, r ≫ F = 𝟙 X₂)
    {η : M.colourArrow k τ (Function.update m i N) ⟶ h.bandArrow hw k p p' N 0 g₁} [IsIso η]
    {η₂ : M.colourArrow k τ₂ (Function.update m₂ i N) ⟶ h₂.bandArrow hw₂ k p₂ p₂' N 0 g₁}
    [IsIso η₂] (hη : IsWindowIso (2 * (M.point i).1) 1 3 η)
    (hη₂ : IsWindowIso (2 * (M.point i).1) 1 3 η₂) :
    EqUpToUnit k
      (F ≫ θ₂ ≫ h₂.bandSaddle hw₂ k p₂ p₂' (rfl : N = N) w 0 g g₁ ≫ inv η₂)
      (θ ≫ h.bandSaddle hw k p p' (rfl : N = N) w 0 g g₁ ≫ inv η ≫ f) := by
  obtain ⟨φ, hφ, hf, c, hF⟩ := hcar
  obtain ⟨eS, -⟩ := id hθ
  obtain ⟨eS₂, -⟩ := id hθ₂
  have := hθ.isIso
  have : IsIso θA := IsIso.of_isIso_comp_right θA θ
  have := hθ₂.isIso
  obtain ⟨Φ, hΦn, hΦe⟩ := (h.colour N).exists_shiftedFamily (h₂.colour N) H H₂ (q := p) (q' := p')
    (p := p₂) (p' := p₂') (d := 0) (d₁ := -g) (d₂ := g) hφ rfl rfl rfl rfl
    (fun l hl => (hlo l hl).symm) (fun l hl => (hhi l hl).symm) (by omega) hlo₂ hhi₂ (by omega)
    (by omega)
  -- at the band the family is the move through the sharings
  have hband : EqUpToUnit k (F ≫ θ₂) (θ ≫ Φ (add_zero g) (planar_levelBand hn w)) := by
    obtain ⟨A, A₂, e₃, e₄, hA, hA₂, eΦ⟩ :=
      hΦe (g₀ := 0) (by omega) (by omega) (add_zero g) (planar_levelBand hn w)
    have hcb : IsCapsCups (n₁ + n₂) (M.levelBand i P₀ N w w) := by
      rw [levelBand, if_pos ⟨hwN, le_rfl⟩]
      refine isCapsCups_bandWord ?_
      rw [bandStart]
      split_ifs <;> omega
    have free : HasFreeWindow k u.length (2 * (M.point i).1) 3
        (M.siteTower (Function.update m i N) i P₀ qB qT 0 (M.levelBand i P₀ N w w)) :=
      (M.siteTower_eq_offSiteTower (h.colour N).pos (h.colour N).lt qB qT 0 _).symm ▸
        H.hasFreeWindow false _ _ _ (planar_levelBand hn w) hcb
    have free₂ : HasFreeWindow k u.length (2 * (M.point i).1) 3
        (M.siteTower (Function.update m₂ i N) i P₀ p₂ p₂' g (M.levelBand i P₀ N w w)) :=
      (M.siteTower_eq_offSiteTower (h₂.colour N).pos (h₂.colour N).lt p₂ p₂' g _).symm ▸
        H₂.hasFreeWindow false _ _ _ (planar_levelBand hn w) hcb
    have a₁ := (free.eqUpToUnit hA hθ.isWindowIso.inv).comp_right
      (eqToHom e₃ ≫ φ 0 _ (planar_levelBand hn w) ≫ eqToHom e₄ ≫ θA₂ ≫ θ₂)
    have a₂ := (free₂.eqUpToUnit hA₂ hθ₂.isWindowIso).comp_left
      (A ≫ eqToHom e₃ ≫ φ 0 _ (planar_levelBand hn w) ≫ eqToHom e₄)
    simp only [Category.assoc] at a₁ a₂
    rw [eΦ]
    have unit : EqUpToUnit k F
        (inv θA ≫ eqToHom e₃ ≫ φ 0 _ (planar_levelBand hn w) ≫ eqToHom e₄ ≫ θA₂) := by
      refine eqUpToUnit_of_eq_smul (s := c) ?_ hsplit
      rw [← cancel_epi θA, Linear.comp_smul, IsIso.hom_inv_id_assoc]
      have := congrArg (eqToHom e₃ ≫ ·) hF
      simp only [Linear.comp_smul] at this
      simpa using this
    refine (unit.comp_right θ₂).trans ?_
    refine (EqUpToUnit.of_eq ?_).trans ((a₂.trans a₁).symm.comp_left θ)
    simp
  -- at the straight word it is the move of the diagram
  have hstraight : EqUpToUnit k (Φ (add_zero g₁) (planar_levelBand hn 0) ≫ inv η₂) (inv η ≫ f) := by
    have gen : ∀ {β : List PlanarPiece} (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β), β = [] →
        ∀ {η : M.colourArrow k τ (Function.update m i N) ⟶
            (h.colour N).siteArrow k p p' g₁ ((h.colour N).isSiteWord H hβ)}
          {η₂ : M.colourArrow k τ₂ (Function.update m₂ i N) ⟶
            (h₂.colour N).siteArrow k p₂ p₂' g₁ ((h₂.colour N).isSiteWord H₂ hβ)},
        IsWindowIso (2 * (M.point i).1) 1 3 η → IsWindowIso (2 * (M.point i).1) 1 3 η₂ →
          EqUpToUnit k (η ≫ Φ (add_zero g₁) hβ) (f ≫ η₂) := by
      rintro _ hβ rfl η η₂ hη hη₂
      obtain ⟨A, A₂, e₃, e₄, hA, hA₂, eΦ⟩ := hΦe (g₀ := gS) (by omega) (by omega) (add_zero g₁) hβ
      have w₁ := hC.conj_eqToHom rfl
        (M.siteTower_eq_offSiteTower (h.colour N).pos (h.colour N).lt qB qT gS []).symm
        (M.towerAfter_colourTower τ _) ((h.colour N).towerAfter_siteTower qB qT gS
          ((h.colour N).isSiteWord H hβ))
      have w₂ := hC₂.conj_eqToHom rfl
        (M.siteTower_eq_offSiteTower (h₂.colour N).pos (h₂.colour N).lt qB₂ qT₂ gS []).symm
        (M.towerAfter_colourTower τ₂ _) ((h₂.colour N).towerAfter_siteTower qB₂ qT₂ gS
          ((h₂.colour N).isSiteWord H₂ hβ))
      have a₁ := ((hη.comp hA).eqUpToUnit_straight w₁
        fun _ _ _ => (h.colour N).stagesWord_siteWindow_nil).comp_right
        (eqToHom e₃ ≫ φ gS [] hβ ≫ eqToHom e₄ ≫ A₂)
      have a₂ := hf.symm.comp_right (eqToHom e₄ ≫ A₂)
      have a₃ := ((w₂.comp hA₂).eqUpToUnit_straight hη₂
        fun _ _ _ => (h₂.colour N).stagesWord_siteWindow_nil).comp_left f
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at a₁ a₂ a₃
      rw [eΦ]
      exact a₁.trans (a₂.trans a₃)
    have := ((gen (planar_levelBand hn 0) (M.levelBand_zero N) hη hη₂).comp_left
      (inv η)).comp_right (inv η₂)
    simpa using this
  have a₁ := hband.comp_right
    (h₂.bandSaddle hw₂ k p₂ p₂' (rfl : N = N) w 0 g g₁ ≫ inv η₂)
  have a₂ := ((h.eqUpToUnit_bandSaddle h₂ hw hw₂ H H₂ hn @Φ @hΦn ⟨hwN, le_rfl⟩ (add_zero g)
    (add_zero g₁) hg).comp_left θ).comp_right (inv η₂)
  have a₃ := hstraight.comp_left (θ ≫ h.bandSaddle hw k p p' (rfl : N = N) w 0 g g₁)
  simp only [Category.assoc] at a₁ a₂ a₃ ⊢
  exact a₁.trans (a₂.trans a₃)

end FoamCat.TangleMarking

end
