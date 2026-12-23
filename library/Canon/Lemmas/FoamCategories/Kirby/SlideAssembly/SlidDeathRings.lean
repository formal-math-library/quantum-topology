/-
The cap at the slid component of a band sum is its ring closed at the levels of all caps.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapCases
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidDeathExit
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidDeathTop
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlideExistence

/-!
# The cap of the slid component at the levels of all caps

Where a cap of the band sum at the component slid over is the ring of the band sum closed between
the refinements of the straight cables, it is that ring closed through top cuts at the ladder
shifts, so at the levels of all caps of a slide.

## Main results

* `FoamCat.BandFrame.exists_deathRing_ladder`: **the cap is the ring closed on the levels**.
* `FoamCat.BandFrame.hasBandSumRingDeaths`: **so it is, if the band turns against the component**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool} {T T' : FramedTangle (n + 1) u v}
  {i : Fin (n + 1)} {J : Option (Fin (n + 1))} {side flip : Bool} {j₀ d : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand (n + 1)} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, J = some e → M.point e = (j₀, posZ))
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a (min posZ posW))
  (hwidth : ∀ m : Fin (n + 1) → ℕ,
    (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some (cableBase m J))
  (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
  (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
    (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))

include hcut

/-- **A map of the cables is the ring of the band sum closed at the levels of all caps** if it is
one between the refinements of the straight cables. -/
theorem exists_deathRing_ladder {c : Fin (n + 1)}
    (hc : M.point c = ((M.point i).1, M.besidePlace i (min posZ posW)))
    (t : Fin n → ℤ) (μ μ₁ : Fin n → ℕ)
    (eW : cableBase (i.insertNth (α := fun _ => ℕ) 0 μ) J =
      cableBase (i.insertNth (α := fun _ => ℕ) 0 μ₁) J + 2) (p : ℕ) (y : ℤ) (N : ℕ)
    (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t) (i.insertNth N μ) ⟶
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t) (i.insertNth N μ₁))
    (hexit : let qP := (F.pushedMarking M hi hJ).levelShift fun e =>
        -i.insertNth (α := fun _ => ℤ) y t e
      let bot := blockBottom (pushOffStrands i J side flip) T.layers
      let qB := fun l => qP (bot l)
      let qT := fun l => qP (bot l + 2)
      let W' := cableBase (i.insertNth (α := fun _ => ℕ) 0 μ) J
      let W := cableBase (i.insertNth (α := fun _ => ℕ) 0 μ₁) J
      ∀ {mid : List (TangleLayer (n + 1))} {Ml₁ Mu₁ Ml Mu : List (List ℕ)}
        (hs₁ : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
          (cableBase (Function.update (i.insertNth 0 μ) i (N + W')))
          (cableBase (Function.update (i.insertNth 0 μ) i N))
          (grownMultiplicity T'.layers (Function.update (i.insertNth 0 μ) i N) []) 0 qP
          (chainMultiplicity path
            (grownMultiplicity T'.layers (Function.update (i.insertNth 0 μ) i N) []))
          (chainTotal (pushOffStrands i J side flip) T.layers path
            (grownMultiplicity T'.layers (Function.update (i.insertNth 0 μ) i N) [])) qB qT Ml₁ Mu₁)
        (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
          (cableBase (Function.update (i.insertNth 0 μ₁) i (N + W)))
          (cableBase (Function.update (i.insertNth 0 μ₁) i N))
          (grownMultiplicity T'.layers (Function.update (i.insertNth 0 μ₁) i N) []) 0 qP
          (chainMultiplicity path
            (grownMultiplicity T'.layers (Function.update (i.insertNth 0 μ₁) i N) []))
          (chainTotal (pushOffStrands i J side flip) T.layers path
            (grownMultiplicity T'.layers (Function.update (i.insertNth 0 μ₁) i N) [])) qB qT Ml Mu)
        {θA₁ : (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow (hwidth _) k qB qT (N + W') W'
            0 ⟶ (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t)
              (Function.update (i.insertNth 0 μ) i N)}
        {θA : (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).bandArrow (hwidth _) k qB qT (N + W) W
            0 ⟶ (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t)
              (Function.update (i.insertNth 0 μ₁) i N)},
        mid.length = 2 →
        IsRefinement u.length (stateStage T.layers
            (cableBase (Function.update (i.insertNth 0 μ) i (N + W'))) hs₁.lowerBundles qB 0) []
          (hs₁.items ((0, 0, (M.levelBand i (min posZ posW) (N + W') W' W').map (PlanarPiece.move
            (M.siteOffset (Function.update (i.insertNth 0 μ) i (N + W')) i (min posZ posW)))) :
              TowerStage)) θA₁ →
        IsRefinement u.length (stateStage T.layers
            (cableBase (Function.update (i.insertNth 0 μ₁) i (N + W))) hs.lowerBundles qB 0) []
          (hs.items ((0, 0, (M.levelBand i (min posZ posW) (N + W) W W).map (PlanarPiece.move
            (M.siteOffset (Function.update (i.insertNth 0 μ₁) i (N + W)) i (min posZ posW)))) :
              TowerStage)) θA →
        ∀ (hw₂ : (M.siteLevel (i.insertNth 0 μ) i)[M.besidePlace i (min posZ posW)]? = some (W + 2))
          (e₂ : (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow hw₂ k qB qT (N + W + 2)
              (W + 2) 0 =
            (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow (hwidth _) k qB qT (N + W') W' 0),
        ∃ R, (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).IsBandSumRingDeath k (hwidth _)
            (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) hw₂ (c := c) qB qT p (N + W) R ∧
          EqUpToUnit k (eqToHom e₂ ≫ θA₁ ≫ eqToHom (by rw [Fin.update_insertNth]) ≫ f ≫
            eqToHom (by rw [Fin.update_insertNth])) (R ≫ θA))
    (hw₂ : (M.siteLevel (i.insertNth 0 μ) i)[M.besidePlace i (min posZ posW)]? =
      some (cableBase (i.insertNth (α := fun _ => ℕ) 0 μ₁) J + 2))
    (e : TangleMarking.ladderLevel (k := k) hsite hwidth t μ
        (cableBase (i.insertNth 0 μ) J) y N =
      (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow hw₂ k
        (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
        (N + cableBase (i.insertNth (α := fun _ => ℕ) 0 μ₁) J + 2)
        (cableBase (i.insertNth (α := fun _ => ℕ) 0 μ₁) J + 2) (0 - y)) :
    ∃ R, (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).IsBandSumRingDeath k (hwidth _)
        (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) hw₂ (c := c)
        (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) p
        (N + cableBase (i.insertNth (α := fun _ => ℕ) 0 μ₁) J) R ∧
      EqUpToUnit k (eqToHom e.symm ≫ (θ₁ t μ y N).inv ≫ f) (R ≫ (θ₁ t μ₁ y N).inv) := by
  obtain ⟨R, hR, hf⟩ := F.exists_deathRing_topCut M hi hJ
    (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidth _)
    (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _) hc eW
    (M.isCutShift_insertNth t y)
    (θ₁ := eqToIso (by rw [Fin.update_insertNth]) ≪≫ θ₁ t μ y N)
    (θ := eqToIso (by rw [Fin.update_insertNth]) ≪≫ θ₁ t μ₁ y N)
    (by simpa only [Iso.trans_hom, eqToIso.hom] using hcut t μ y N)
    (by simpa only [Iso.trans_hom, eqToIso.hom] using hcut t μ₁ y N)
    (f := eqToHom (by rw [Fin.update_insertNth]) ≫ f ≫ eqToHom (by rw [Fin.update_insertNth]))
    hexit hw₂ e
  refine ⟨R, hR, ?_⟩
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] at hf
  have s := hf.comp_right (eqToHom (show
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t)
        (Function.update (i.insertNth 0 μ₁) i N) =
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t) (i.insertNth N μ₁) by
    rw [Fin.update_insertNth]))
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using s

omit hcut in
/-- **The cap at the slid component is the ring of the band sum closed**, when the push-off runs
against the component slid over. -/
theorem hasBandSumRingDeaths [CharZero k]
    (F : BandFrame T T' i J side false j₀ d path z w posZ posW placeZ placeY)
    (hJ : ∀ e, J = some e → M.point e = (j₀, posZ)) : F.HasBandSumRingDeaths M hi hJ k := by
  intro hsite hwidth θ₁ hcut j hj t t₁ ht μ a b hn μ₁ W x m f hf hw₂ e
  subst ht
  have eW : cableBase (i.insertNth (α := fun _ => ℕ) 0 μ) J = W + 2 := by
    simp only [DottedTLGen.dom] at hn
    simp only [W, μ₁, TangleMarking.cableBase_insertNth_slid hj, Function.update_self,
      DottedTLGen.cod]
    omega
  have hab : a + b = W := by
    simp [W, μ₁, TangleMarking.cableBase_insertNth_slid hj, DottedTLGen.cod]
  have hm' : i.insertNth (α := fun _ => ℕ) 0 μ = Function.update (i.insertNth 0 μ₁) (i.succAbove j)
      (cableBase (i.insertNth 0 μ) J) := by
    simp [μ₁, TangleMarking.cableBase_insertNth_slid hj]
  refine F.exists_deathRing_ladder M hi hJ hsite hwidth θ₁ hcut (F.point_slid M hi hJ hj) t₁ μ μ₁
    eW _ x m f ?_ hw₂ e
  dsimp only
  intro mid Ml₁ Mu₁ Ml Mu hs₁ hs θA₁ θA hmid hA₁ hA hw₂' e₂
  have key : ∀ {A B : Fin (n + 1) → ℕ} (hA : A = i.insertNth m μ)
      (hB : B = i.insertNth m μ₁),
      (F.pushedMarking M hi hJ).IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth x t₁)
        (i.insertNth x t₁) A B
        (show (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t₁) A ⟶
          (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t₁) B from
          eqToHom (by rw [hA]) ≫ f ≫ eqToHom (by rw [hB])) := by
    rintro _ _ rfl rfl
    simpa using hf
  have hf' := key (Fin.update_insertNth (α := fun _ => ℕ) i 0 m μ)
    (Fin.update_insertNth (α := fun _ => ℕ) i 0 m μ₁)
  obtain rfl := hj
  exact F.exists_slidDeathExit M hi hJ (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidth _)
    (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _) (b := b) hm' hab eW hf' hs₁ hs hmid
    hA₁ hA hw₂' e₂

end FoamCat.BandFrame

end
