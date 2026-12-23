/-
Carried moves between top cuts through the saddle out.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSetup
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CarriedSaddle
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.EndMoves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut

/-!
# Carried moves between top cuts

A top cut is a refinement followed by a sharing of shifts, and at tuples that differ at a component
off the band only the two bundles have the same widths.  So a move of the band sum between two top
cuts that is carried between their refinements passes the saddle out and is at the straight level
the move carried with it, up to a unit if it splits.

## Main results

* `FoamCat.BandFrame.eqUpToUnit_topCut_saddle`: **carried moves between top cuts**.
* `FoamCat.BandFrame.eqUpToUnit_otherAnnulus`: **the annuli of the other components**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))


include F hi hJ

/-- **Carried moves between top cuts pass the saddle out.** -/
theorem eqUpToUnit_topCut_saddle {c : Fin r} (hc : c ≠ i) (hcJ : some c ≠ J)
    {m m' : Fin r → ℕ} {a a' W l N : ℕ} (hne : ∀ x, x ≠ c → x ≠ i → m' x = m x)
    {h : M.IsBandSite m i a (min posZ posW)}
    {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
    {h' : M.IsBandSite m' i a' (min posZ posW)}
    {hw' : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some W} (hN : l + W = N)
    {k : Type} [Field k] {τ τ' τ₀ τ₀' : Fin r → ℤ} {p p' p₁ p₁' : ℕ → ℤ} {s s₀ : ℤ}
    (hp : M.IsCutShift i τ p p' s) (hp₁ : M.IsCutShift i τ' p₁ p₁' s)
    (hs₀ : s - s₀ = -(W : ℤ))
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
      h.bandArrow hw k p p' (l + W) W s} [IsIso θ]
    {θ' : (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m' i l) ⟶
      h'.bandArrow hw' k p₁ p₁' (l + W) W s}
    (hθ : F.IsTopCut M hi hJ h hw τ l θ) (hθ' : F.IsTopCut M hi hJ h' hw' τ' l θ')
    {η : M.colourArrow k τ₀ (Function.update m i N) ⟶ h.bandArrow hw k p p' N 0 s₀} [IsIso η]
    {η' : M.colourArrow k τ₀' (Function.update m' i N) ⟶ h'.bandArrow hw' k p₁ p₁' N 0 s₀}
    [IsIso η'] (hη : IsWindowIso (2 * (M.point i).1) 1 3 η)
    (hη' : IsWindowIso (2 * (M.point i).1) 1 3 η')
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m' i l)}
    (hsplit : (∃ r, f ≫ r = 𝟙 _) ∨ ∃ r, r ≫ f = 𝟙 _)
    {f₀ : M.colourArrow k τ₀ (Function.update m i N) ⟶
      M.colourArrow k τ₀' (Function.update m' i N)}
    (hcar : ∀ {n₁ n₂ : ℕ}
      (H : IsOffSite u T.layers (cableBase (Function.update m i (l + W))) (M.point i).1
        (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m i (l + W))) fun _ => [])
      (H' : IsOffSite u T.layers (cableBase (Function.update m' i (l + W))) (M.point i).1
        (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m' i (l + W))) fun _ => [])
      (hn : n₁ + n₂ = l + W + W) (mid : List (TangleLayer r)) (_ : mid.length = 2)
      {Ml Mu Ml' Mu' : List (List ℕ)} {q q' q₁ q₁' : ℕ → ℤ}
      (_ : q = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
        (blockBottom (pushOffStrands i J side flip) T.layers x))
      (_ : q₁ = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ' y)
        (blockBottom (pushOffStrands i J side flip) T.layers x))
      (_ : q' = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
        (blockBottom (pushOffStrands i J side flip) T.layers x + 2))
      (_ : q₁' = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ' y)
        (blockBottom (pushOffStrands i J side flip) T.layers x + 2))
      (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
        (cableBase (Function.update m i (l + W))) (cableBase (Function.update m i l))
        (grownMultiplicity T'.layers (Function.update m i l) []) 0
        ((F.pushedMarking M hi hJ).levelShift fun y => -τ y)
        (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i l) []))
        (chainTotal (pushOffStrands i J side flip) T.layers path
          (grownMultiplicity T'.layers (Function.update m i l) [])) q q' Ml Mu)
      (hs' : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
        (cableBase (Function.update m' i (l + W))) (cableBase (Function.update m' i l))
        (grownMultiplicity T'.layers (Function.update m' i l) []) 0
        ((F.pushedMarking M hi hJ).levelShift fun y => -τ' y)
        (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m' i l) []))
        (chainTotal (pushOffStrands i J side flip) T.layers path
          (grownMultiplicity T'.layers (Function.update m' i l) [])) q₁ q₁' Ml' Mu')
      {θA : h.bandArrow hw k q q' (l + W) W 0 ⟶
        (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l)}
      {θA' : h'.bandArrow hw' k q₁ q₁' (l + W) W 0 ⟶
        (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m' i l)},
      IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i (l + W)))
          hs.lowerBundles q 0) []
        (hs.items ((0, 0, (M.levelBand i (min posZ posW) (l + W) W W).map (PlanarPiece.move
          (M.siteOffset (Function.update m i (l + W)) i (min posZ posW)))) : TowerStage)) θA →
      IsRefinement u.length (stateStage T.layers (cableBase (Function.update m' i (l + W)))
          hs'.lowerBundles q₁ 0) []
        (hs'.items ((0, 0, (M.levelBand i (min posZ posW) (l + W) W W).map (PlanarPiece.move
          (M.siteOffset (Function.update m' i (l + W)) i (min posZ posW)))) : TowerStage)) θA' →
      ∃ (C : M.colourArrow k τ₀ (Function.update m i (l + W)) ⟶ H.offArrow k false
          ((h.colour (l + W)).siteShifts q q') W (q' (M.point i).1)
          (IsOffSite.planar_nil (n₁ + n₂)))
        (C' : M.colourArrow k τ₀' (Function.update m' i (l + W)) ⟶ H'.offArrow k false
          ((h'.colour (l + W)).siteShifts q₁ q₁') W (q₁' (M.point i).1)
          (IsOffSite.planar_nil (n₁ + n₂))),
        IsWindowIso (2 * (M.point i).1) 1 3 C ∧ IsWindowIso (2 * (M.point i).1) 1 3 C' ∧
        ∀ (e : H.offArrow k false ((h.colour (l + W)).siteShifts q q') 0 (q' (M.point i).1)
            (TangleMarking.planar_levelBand (M := M) (i := i) (P₀ := min posZ posW) hn W) =
              h.bandArrow hw k q q' (l + W) W 0)
          (e' : H'.offArrow k false ((h'.colour (l + W)).siteShifts q₁ q₁') 0 (q₁' (M.point i).1)
            (TangleMarking.planar_levelBand (M := M) (i := i) (P₀ := min posZ posW) hn W) =
              h'.bandArrow hw' k q₁ q₁' (l + W) W 0),
          IsOffSite.IsCarried (eqToHom e ≫ θA) (eqToHom e' ≫ θA') C C' f
            (eqToHom (by rw [hN]) ≫ f₀ ≫ eqToHom (by rw [hN]))) :
    EqUpToUnit k (f ≫ θ' ≫ h'.bandSaddle hw' k p₁ p₁' hN W 0 s s₀ ≫ inv η')
      (θ ≫ h.bandSaddle hw k p p' hN W 0 s s₀ ≫ inv η ≫ f₀) := by
  subst hN
  obtain ⟨mid, Ml, Mu, hs, θA, Φ, hmid, hA, hΦ, eθ⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', θA', Φ', hmid', hA', hΦ', eθ'⟩ := hθ'
  obtain rfl : mid' = mid :=
    (List.append_inj' ((List.append_inj' (hs'.layers.symm.trans hs.layers) rfl).1)
      (hmid'.trans hmid.symm)).2
  obtain ⟨y₁, y₂, hy₁, hy₂, g₁, g₂, hn⟩ :=
    h.exists_bundles (N := l + W) hc (F.beside_name_ne M hi hcJ) hw
  have H := M.isOffSite_straight (Function.update m i (l + W)) h.pos h.lt hy₁ hy₂
  have H' := M.isOffSite_straight (Function.update m' i (l + W)) h.pos h.lt hy₁ hy₂
  have same : ∀ y : TangleStrand r, y.1 ≠ some c →
      cableBase (Function.update m' i (l + W)) y.1 =
        cableBase (Function.update m i (l + W)) y.1 := by
    rintro ⟨_ | x, b⟩ hy
    · rfl
    · have hx : x ≠ c := fun e => hy (by rw [e])
      by_cases hxi : x = i
      · simp [cableBase, hxi]
      · simp [cableBase, hxi, hne x hx hxi]
  rw [same y₁ g₁, same y₂ g₂] at H'
  obtain ⟨C, C', hC, hC', hF⟩ := hcar H H' hn mid' hmid rfl rfl rfl rfl hs hs' hA hA'
  have low : ∀ (σ : Fin r → ℤ) {x}, x < (M.point i).1 →
      (F.pushedMarking M hi hJ).levelShift (fun y => -σ y)
      (blockBottom (pushOffStrands i J side flip) T.layers x) =
        M.levelShift (fun y => -σ y) x := fun σ x hx =>
    F.levelShift_pushedMarking_lower M hi hJ _ (by rwa [hi] at hx)
  have high : ∀ (σ : Fin r → ℤ) {x}, (M.point i).1 < x →
      (F.pushedMarking M hi hJ).levelShift (fun y => -σ y)
      (blockBottom (pushOffStrands i J side flip) T.layers x + 2) =
        M.levelShift (fun y => -σ y) x := fun σ x hx =>
    F.levelShift_pushedMarking_upper M hi hJ _ (by rwa [hi] at hx)
  subst eθ eθ'
  exact h.eqUpToUnit_carried_saddle hw h' hw' H H' hn (Nat.le_add_left W l)
    (fun x hx => (low τ hx).trans (hp.1 x hx).symm)
    (fun x hx => (high τ hx).trans (hp.2.1 x hx).symm)
    (fun x hx => (low τ' hx).trans (hp₁.1 x hx).symm)
    (fun x hx => (high τ' hx).trans (hp₁.2.1 x hx).symm) hs₀ (by omega) hΦ hΦ' hC hC'
    ((hF (towerArrow_congr (M.siteTower_eq_offSiteTower (h.colour (l + W)).pos
      (h.colour (l + W)).lt _ _ 0 _).symm _ _) (towerArrow_congr (M.siteTower_eq_offSiteTower
        (h'.colour (l + W)).pos (h'.colour (l + W)).lt _ _ 0 _).symm _ _)).congr rfl (by simp))
    hsplit hη hη'

/-- **The annuli of the other components through the saddle out**, from their carried moves. -/
theorem eqUpToUnit_otherAnnulus {k : Type} [Field k] [CharZero k]
    (hcar : ∀ {g : DottedTLGen}, g ≠ .dot → ∀ {c : Fin r}, c ≠ i → some c ≠ J → ∀ {b : ℕ}
      {m m' : Fin r → ℕ} {a a' W : ℕ} {h : M.IsBandSite m i a (min posZ posW)}
      {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
      {h' : M.IsBandSite m' i a' (min posZ posW)}
      {hw' : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some W}
      {τ τ₀ : Fin r → ℤ} {p p' : ℕ → ℤ} {s s₀ : ℤ}, M.IsCutShift i τ p p' s →
      M.IsCutShift i τ₀ p p' s₀ → s - s₀ = -(W : ℤ) → ∀ {l N : ℕ} (hN : l + W = N)
      {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
        (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m' i l)}
      {f₀ : M.colourArrow k τ₀ (Function.update m i N) ⟶
        M.colourArrow k τ₀ (Function.update m' i N)},
      (F.pushedMarking M hi hJ).IsGenMap g c b τ τ (Function.update m i l)
        (Function.update m' i l) f →
      M.IsGenMap g c b τ₀ τ₀ (Function.update m i N) (Function.update m' i N) f₀ →
      ∀ {n₁ n₂ : ℕ}
        (H : IsOffSite u T.layers (cableBase (Function.update m i (l + W))) (M.point i).1
          (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m i (l + W))) fun _ => [])
        (H' : IsOffSite u T.layers (cableBase (Function.update m' i (l + W))) (M.point i).1
          (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m' i (l + W))) fun _ => [])
        (hn : n₁ + n₂ = l + W + W) (mid : List (TangleLayer r)) (_ : mid.length = 2)
        {Ml Mu Ml' Mu' : List (List ℕ)} {q q' q₁ q₁' : ℕ → ℤ}
        (_ : q = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
          (blockBottom (pushOffStrands i J side flip) T.layers x))
        (_ : q₁ = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
          (blockBottom (pushOffStrands i J side flip) T.layers x))
        (_ : q' = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
          (blockBottom (pushOffStrands i J side flip) T.layers x + 2))
        (_ : q₁' = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
          (blockBottom (pushOffStrands i J side flip) T.layers x + 2))
        (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
          (cableBase (Function.update m i (l + W))) (cableBase (Function.update m i l))
          (grownMultiplicity T'.layers (Function.update m i l) []) 0
          ((F.pushedMarking M hi hJ).levelShift fun y => -τ y)
          (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i l) []))
          (chainTotal (pushOffStrands i J side flip) T.layers path
            (grownMultiplicity T'.layers (Function.update m i l) [])) q q' Ml Mu)
        (hs' : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
          (cableBase (Function.update m' i (l + W))) (cableBase (Function.update m' i l))
          (grownMultiplicity T'.layers (Function.update m' i l) []) 0
          ((F.pushedMarking M hi hJ).levelShift fun y => -τ y)
          (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m' i l) []))
          (chainTotal (pushOffStrands i J side flip) T.layers path
            (grownMultiplicity T'.layers (Function.update m' i l) [])) q₁ q₁' Ml' Mu')
        {θA : h.bandArrow hw k q q' (l + W) W 0 ⟶
          (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l)}
        {θA' : h'.bandArrow hw' k q₁ q₁' (l + W) W 0 ⟶
          (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m' i l)},
        IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i (l + W)))
            hs.lowerBundles q 0) []
          (hs.items ((0, 0, (M.levelBand i (min posZ posW) (l + W) W W).map (PlanarPiece.move
            (M.siteOffset (Function.update m i (l + W)) i (min posZ posW)))) : TowerStage)) θA →
        IsRefinement u.length (stateStage T.layers (cableBase (Function.update m' i (l + W)))
            hs'.lowerBundles q₁ 0) []
          (hs'.items ((0, 0, (M.levelBand i (min posZ posW) (l + W) W W).map (PlanarPiece.move
            (M.siteOffset (Function.update m' i (l + W)) i (min posZ posW)))) : TowerStage)) θA' →
        ∃ (C : M.colourArrow k τ₀ (Function.update m i (l + W)) ⟶ H.offArrow k false
            ((h.colour (l + W)).siteShifts q q') W (q' (M.point i).1)
            (IsOffSite.planar_nil (n₁ + n₂)))
          (C' : M.colourArrow k τ₀ (Function.update m' i (l + W)) ⟶ H'.offArrow k false
            ((h'.colour (l + W)).siteShifts q₁ q₁') W (q₁' (M.point i).1)
            (IsOffSite.planar_nil (n₁ + n₂))),
          IsWindowIso (2 * (M.point i).1) 1 3 C ∧ IsWindowIso (2 * (M.point i).1) 1 3 C' ∧
          ∀ (e : H.offArrow k false ((h.colour (l + W)).siteShifts q q') 0 (q' (M.point i).1)
              (TangleMarking.planar_levelBand (M := M) (i := i) (P₀ := min posZ posW) hn W) =
                h.bandArrow hw k q q' (l + W) W 0)
            (e' : H'.offArrow k false ((h'.colour (l + W)).siteShifts q₁ q₁') 0 (q₁' (M.point i).1)
              (TangleMarking.planar_levelBand (M := M) (i := i) (P₀ := min posZ posW) hn W) =
                h'.bandArrow hw' k q₁ q₁' (l + W) W 0),
            IsOffSite.IsCarried (eqToHom e ≫ θA) (eqToHom e' ≫ θA') C C' f
              (eqToHom (by rw [hN]) ≫ f₀ ≫ eqToHom (by rw [hN]))) :
    ∀ {m m' : Fin r → ℕ} {a a' W W' : ℕ}
    (h : M.IsBandSite m i a (min posZ posW))
    (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
    (h' : M.IsBandSite m' i a' (min posZ posW))
    (hw' : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some W') (_ : W' = W)
    {τ τ₀ : Fin r → ℤ} {p p' : ℕ → ℤ} {s s₀ : ℤ} (_ : M.IsCutShift i τ p p' s)
    (_ : M.IsCutShift i τ₀ p p' s₀) (_ : s - s₀ = -(W : ℤ))
    {l N : ℕ} (hN : l + W = N + 0) (hN' : l + W' = N + 0)
    {mX mX' mY mY' : Fin r → ℕ} (eX : mX = Function.update m i l)
    (eX' : mX' = Function.update m' i l) (_ : mY = Function.update m i N)
    (_ : mY' = Function.update m' i N)
    (θ : (F.pushedMarking M hi hJ).colourArrow k τ mX ≅ h.bandArrow hw k p p' (l + W) W s)
    (θ' : (F.pushedMarking M hi hJ).colourArrow k τ mX' ≅
      h'.bandArrow hw' k p p' (l + W') W' s)
    (η : M.colourArrow k τ₀ mY ≅ h.bandArrow hw k p p' (N + 0) 0 s₀)
    (η' : M.colourArrow k τ₀ mY' ≅ h'.bandArrow hw' k p p' (N + 0) 0 s₀),
    F.IsTopCut M hi hJ h hw τ l (eqToHom (by rw [eX]) ≫ θ.hom) →
    F.IsTopCut M hi hJ h' hw' τ l (eqToHom (by rw [eX']) ≫ θ'.hom) →
    IsWindowIso (2 * (M.point i).1) 1 3 η.hom → IsWindowIso (2 * (M.point i).1) 1 3 η'.hom →
    ∀ {g : DottedTLGen}, g ≠ .dot → ∀ {c : Fin r}, c ≠ i → some c ≠ J → ∀ {b : ℕ} f f₀,
      (F.pushedMarking M hi hJ).IsGenMap g c b τ τ mX mX' f →
      M.IsGenMap g c b τ₀ τ₀ mY mY' f₀ →
        EqUpToUnit k
          (f ≫ θ'.hom ≫ h'.bandSaddle hw' k p p' hN' W' 0 s s₀ ≫ η'.inv)
          (θ.hom ≫ h.bandSaddle hw k p p' hN W 0 s s₀ ≫ η.inv ≫ f₀) := by
  intro m m' a a' W W' h hw h' hw' eW τ τ₀ p p' s s₀ hp hp₀ hs l N hN hN' mX mX' mY mY'
    eX eX' eY eY' θ θ' η η' hθ hθ' hη hη' g hg c hc hcJ b f f₀ hf hf₀
  subst W' eX eX' eY eY'
  simp only [eqToHom_refl, Category.id_comp] at hθ hθ'
  have hne : ∀ x, x ≠ c → x ≠ i → m' x = m x := fun x hx hxi => by
    rcases g with ⟨⟩ | _ | _
    · exact absurd rfl hg
    · obtain ⟨-, -, e, -⟩ := hf
      simpa [hx, hxi] using congrFun e x
    · obtain ⟨-, -, e, -⟩ := hf
      simpa [hx, hxi] using (congrFun e x).symm
  have hsplit : (∃ r, f ≫ r = 𝟙 _) ∨ ∃ r, r ≫ f = 𝟙 _ := by
    rcases g with ⟨⟩ | _ | _
    · exact absurd rfl hg
    · obtain ⟨ha, -, e, -⟩ := id hf
      exact Or.inl ((F.pushedMarking M hi hJ).exists_retraction_of_isBirthMovie ha
        ⟨by rw [e, Function.update_self], fun x hx => by rw [e, Function.update_of_ne hx]⟩ hf)
    · obtain ⟨ha, -, e, -⟩ := id hf
      exact Or.inr ((F.pushedMarking M hi hJ).exists_section_of_isDeathMovie ha
        ⟨by rw [e, Function.update_self], fun x hx => by rw [e, Function.update_of_ne hx]⟩ hf)
  have := F.eqUpToUnit_topCut_saddle M hi hJ hc hcJ hne (N := N + 0) hN hp hp hs hθ hθ'
    (η := η.hom) (η' := η'.hom) hη hη' hsplit (f₀ := f₀) (hcar hg hc hcJ hp hp₀ hs hN hf hf₀)
  rw [IsIso.Iso.inv_hom, IsIso.Iso.inv_hom] at this
  exact this

end FoamCat.BandFrame

end
