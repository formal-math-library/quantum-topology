/-
The way of a component off the band, and the towers of its annuli.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherLinks

/-!
# Ways off the band

The towers of an annulus born or dying are cables with pairs, by the segments reached, and at all
shifts of the diagram their steps are free.  The way of a component that is neither the slid one
nor the one slid over passes its stations in their order, the moves between them at the levels
of a block or of the band.  States that differ by their names alone are carried.

## Main results

* `FoamCat.IsOffSite.isCarried_of_eq`: other names for one state.
* `FoamCat.TangleMarking.birthTower_eq`, `FoamCat.TangleMarking.deathTower_eq`: the towers.
* `FoamCat.TangleMarking.exists_freeBirth`, `FoamCat.TangleMarking.exists_freeDeath`: the steps.
* `FoamCat.BandFrame.stations_spec`, `FoamCat.BandFrame.isStationList_take`,
  `FoamCat.BandFrame.level_piece`: **the stations of the way**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace IsOffSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {k : Type} [Field k]
  {base base' : Option (Fin r) → ℕ} {j P₀ n₁ n₂ : ℕ} {ν ν' : ℕ × ℕ → ℕ}
  {W W' : ℕ × ℕ → List PlanarPiece} {h : IsOffSite u T.layers base j P₀ n₁ n₂ ν W}
  {h' : IsOffSite u T.layers base' j P₀ n₁ n₂ ν' W'} {q q' : ℕ → ℤ} {g g₀ gS : ℤ}
  {β : List PlanarPiece} {hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β}

/-- **Other names for one state are carried**: equal towers with the words below an empty stage,
through maps that differ by renaming them. -/
theorem isCarried_of_eq
    (eS : stateTower T.layers base ν (configPieces u T.layers base ν W) q =
      stateTower T.layers base' ν' (configPieces u T.layers base' ν' W') q')
    (hmid : offSiteMid u T.layers base' ν' j false = offSiteMid u T.layers base ν j false)
    (eoff : h.offArrow k false q g g₀ hβ = h'.offArrow k false q' g g₀ hβ)
    {X X' : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩} {eX : X = X'}
    {θ : h.offArrow k false q g g₀ hβ ⟶ X} {θ' : h'.offArrow k false q' g g₀ hβ ⟶ X'}
    (hθ : θ ≫ eqToHom eX = eqToHom eoff ≫ θ')
    {S S' : List TowerStage} {hS : towerAfter u.length S = v.length}
    {hS' : towerAfter u.length S' = v.length} (eR : S = S')
    {C : towerArrow k u.length S hS ⟶ h.offArrow k false q gS g₀ (planar_nil (n₁ + n₂))}
    {C' : towerArrow k u.length S' hS' ⟶ h'.offArrow k false q' gS g₀ (planar_nil (n₁ + n₂))}
    (hC : IsWindowIso (2 * j) 1 3 C) (hC' : IsWindowIso (2 * j) 1 3 C') :
    IsCarried θ θ' C C' (eqToHom eX) (eqToHom (towerArrow_congr eR hS hS')) := by
  have key : IsLift (B := []) (B' := []) (m := u.length) (c := u.length) (hB := rfl) (hB' := rfl)
      0 (𝟙 (towerArrow k u.length [] rfl))
      (eqToHom (towerArrow_congr eS (h.config.towerAfter_stateTower T.isPath h.base_none q)
        (h'.config.towerAfter_stateTower T.isPath h'.base_none q'))) := by
    have gen : ∀ {S S' : List TowerStage} (e : S = S') (hS : towerAfter u.length S = v.length)
        (hS' : towerAfter u.length S' = v.length),
        IsLift (B := []) (B' := []) (m := u.length) (c := u.length) (hB := rfl) (hB' := rfl)
          0 (𝟙 (towerArrow k u.length [] rfl)) (eqToHom (towerArrow_congr e hS hS')) := by
      rintro S _ rfl hS hS'
      exact IsLift.id_lift (pre := []) (post := S) rfl rfl hS
    exact gen eS _ _
  obtain ⟨φ, hφ, -, hn⟩ := h.exists_liftFamily h' false key rfl (fun _ => by simp)
    (fun e => absurd e (by simp)) hmid g₀
  have esh : offSiteShift u T.layers base' ν' j P₀ false =
      offSiteShift u T.layers base ν j P₀ false := by rw [offSiteShift, offSiteShift, hmid]
  have eoff' : ∀ g' β', offSiteTower u T.layers base j P₀ ν W false q g' g₀ β' =
      offSiteTower u T.layers base' j P₀ ν' W' false q' g' g₀ β' := fun g' β' => by
    simp only [offSiteTower, eS, esh]
  have hid : ∀ {P P' : List TowerStage} (e : P = P') (hP : towerAfter u.length P = v.length)
      (hP' : towerAfter u.length P' = v.length)
      {f : towerArrow k u.length P hP ⟶ towerArrow k u.length P' hP'},
      IsLift (B := []) (B' := []) (m := u.length) (c := u.length) (hB := rfl) (hB' := rfl)
        0 (𝟙 (towerArrow k u.length [] rfl)) f → f = eqToHom (towerArrow_congr e hP hP') := by
    rintro P _ rfl hP hP' f hf
    exact hf.eq (IsLift.id_lift (pre := []) (post := P) rfl rfl hP)
  have eφ : ∀ g' β' hβ', φ g' β' hβ' = eqToHom (towerArrow_congr (eoff' g' β')
      (h.towerAfter_offSiteTower false T.isPath hβ' q g' g₀)
      (h'.towerAfter_offSiteTower false T.isPath hβ' q' g' g₀)) := fun g' β' hβ' =>
    hid (eoff' g' β') _ _ (hφ g' β' hβ')
  refine ⟨φ, hn, ?_, 1, ?_⟩
  · rw [eφ]
    subst eR
    have free := h'.hasFreeWindow (k := k) false q' gS g₀ (planar_nil (n₁ + n₂))
      (isCapsCups_nil _)
    have := free.eqUpToUnit hC' (hC.conj_eqToHom rfl (eoff' gS []) hS
      (h'.towerAfter_offSiteTower false T.isPath (planar_nil _) q' gS g₀))
    simpa using this
  · rw [eφ, one_smul, hθ]

end IsOffSite

/-- The shift at the mark while an annulus is born along a way of `L` segments, `n` of them
reached. -/
abbrev birthShift (L n : ℕ) : ℤ :=
  if n = 0 ∨ L ≤ n then 0 else -1

/-- The shift at the mark while an annulus dies along a way of `L` segments, `n` of them still
reached. -/
abbrev deathShift (L n : ℕ) : ℤ :=
  if n = 0 ∨ L ≤ n then 0 else 1

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {t : Fin r → ℤ} {m m' : Fin r → ℕ} {c : Fin r} {a : ℕ}

/-- A cable with pairs is a configuration. -/
theorem grownTower_eq_config (ha : a ≤ m c) (x : ℕ) (q : ℕ → ℤ) :
    levelTower u T.layers (cableBase m) (grownMultiplicity T.layers m ((M.path c).take x)) a q =
      stateTower T.layers (cableBase m) (grownMultiplicity T.layers m ((M.path c).take x))
        (configPieces u T.layers (cableBase m) (grownMultiplicity T.layers m ((M.path c).take x))
          (turnbackWords u T.layers (cableBase m)
            (grownMultiplicity T.layers m ((M.path c).take x)) a)) q := by
  refine (levelTower_eq_config fun j hj => isRow_grownMultiplicity (u := u) T.isPath
    (carriesPairs_of_name (i := c) ha fun s hs σ hσ => ?_) hj).1
  obtain ⟨σ', hσ', e⟩ := (M.isCircuit c).1.2.2.1 s (List.mem_of_mem_take hs)
  rwa [Option.some.inj (hσ.symm.trans hσ')]

variable (hm : m' = Function.update m c (m c + 2))

include hm

/-- **The towers of a birth** by the segments reached. -/
theorem birthTower_eq {x : ℕ} (hx : x ≤ (M.path c).length) :
    M.birthTower t t m m' c a x =
      levelTower u T.layers (cableBase m) (grownMultiplicity T.layers m ((M.path c).take x)) a
        (M.levelShift fun e => -t e + if e = c then birthShift (M.path c).length x else 0) := by
  have h2 := M.one_lt_length_path c
  rw [birthTower]
  split_ifs with h0 h1
  · subst h0
    rw [← M.turnbackTower_nil t m c a, turnbackTower_eq]
    simp [birthShift]
    rfl
  · obtain rfl : x = (M.path c).length := by omega
    rw [← M.turnbackTower_nil t m' c a, ← M.turnbackTower_path t m c a (δ := 0) (tY := t) (mY := m')
      (by simp [hm]) (fun e he => ⟨rfl, by simp [hm, he]⟩) (sub_self _).symm, turnbackTower_eq,
      List.take_length]
    simp [birthShift]
  · rw [turnbackTower_eq]
    simp [birthShift, h0, h1]

/-- **The towers of a death** by the segments still reached. -/
theorem deathTower_eq {p : ℕ} (hp : p ≤ (M.path c).length) :
    M.deathTower t t m' m c a p =
      levelTower u T.layers (cableBase m)
        (grownMultiplicity T.layers m ((M.path c).take ((M.path c).length - p))) a
        (M.levelShift fun e => -t e +
          if e = c then deathShift (M.path c).length ((M.path c).length - p) else 0) := by
  have h2 := M.one_lt_length_path c
  rw [deathTower]
  split_ifs with h0 h1
  · subst h0
    rw [← M.turnbackTower_nil t m' c a, ← M.turnbackTower_path t m c a (δ := 0) (tY := t) (mY := m')
      (by simp [hm]) (fun e he => ⟨rfl, by simp [hm, he]⟩) (sub_self _).symm, turnbackTower_eq,
      Nat.sub_zero, List.take_length]
    simp [deathShift]
  · rw [Nat.sub_eq_zero_of_le h1, ← M.turnbackTower_nil t m c a, turnbackTower_eq]
    simp [deathShift]
    rfl
  · rw [turnbackTower_eq]
    simp [deathShift, show ¬ ((M.path c).length - p = 0 ∨
      (M.path c).length ≤ (M.path c).length - p) by omega]

variable {k : Type} [Field k]

/-- **A free step of a birth**, at all shifts of the diagram. -/
theorem exists_freeBirth (ha : a ≤ m c) {x : ℕ} (hx : x < (M.path c).length) {q q' : ℕ → ℤ}
    (eq : q = M.levelShift fun e => -t e + if e = c then birthShift (M.path c).length x else 0)
    (eq' : q' =
      M.levelShift fun e => -t e + if e = c then birthShift (M.path c).length (x + 1) else 0)
    {n₁ n₂ j P₀ : ℕ}
    (K : IsOffSite u T.layers (cableBase m) j P₀ n₁ n₂
      (grownMultiplicity T.layers m ((M.path c).take x))
      (turnbackWords u T.layers (cableBase m) (grownMultiplicity T.layers m ((M.path c).take x)) a))
    (K' : IsOffSite u T.layers (cableBase m) j P₀ n₁ n₂
      (grownMultiplicity T.layers m ((M.path c).take (x + 1)))
      (turnbackWords u T.layers (cableBase m)
        (grownMultiplicity T.layers m ((M.path c).take (x + 1))) a)) :
    ∃ f : K.stateArrow k q ⟶ K'.stateArrow k q', IsFreeLift (2 * ((M.path c)[x]).1) 3 f := by
  subst eq eq'
  have hs : IsTurnStep c m m' := ⟨by simp [hm], fun e he => by simp [hm, he]⟩
  obtain ⟨-, -, -, _, _, F, _, _, ⟨hseq, -⟩, -⟩ := M.isBirthMovie_soloCup k (t := t) ha hs
  obtain ⟨g, hg, -⟩ :=
    IsMoveSequence.exists_seqComp (M.towerAfter_birthTower t t m m' c a) hseq
  have hpos : junctionPosition (((M.path c)[x]?).getD (0, 0)).1 = 2 * M.stepLevel c x := by
    rw [M.stepLevel_eq_getD]
  have hfree := M.isFreeLift_birthStep ha hs.self rfl (fun e he => ⟨rfl, hs.other e he⟩) hx
    (hpos ▸ hg x hx)
  rw [M.stepLevel_eq hx] at hfree
  exact ⟨_, hfree.conj_eqToHom
    ((M.birthTower_eq hm hx.le).trans (M.grownTower_eq_config ha _ _)).symm
    ((M.birthTower_eq hm hx).trans (M.grownTower_eq_config ha _ _))
    (hR := K.config.towerAfter_stateTower T.isPath K.base_none _)
    (hR' := K'.config.towerAfter_stateTower T.isPath K'.base_none _)⟩

/-- **A free step of a death**, at all shifts of the diagram. -/
theorem exists_freeDeath (ha : a ≤ m c) {x : ℕ} (hx : x < (M.path c).length) {q q' : ℕ → ℤ}
    (eq : q = M.levelShift fun e => -t e + if e = c then deathShift (M.path c).length x else 0)
    (eq' : q' =
      M.levelShift fun e => -t e + if e = c then deathShift (M.path c).length (x + 1) else 0)
    {n₁ n₂ j P₀ : ℕ}
    (K : IsOffSite u T.layers (cableBase m) j P₀ n₁ n₂
      (grownMultiplicity T.layers m ((M.path c).take x))
      (turnbackWords u T.layers (cableBase m) (grownMultiplicity T.layers m ((M.path c).take x)) a))
    (K' : IsOffSite u T.layers (cableBase m) j P₀ n₁ n₂
      (grownMultiplicity T.layers m ((M.path c).take (x + 1)))
      (turnbackWords u T.layers (cableBase m)
        (grownMultiplicity T.layers m ((M.path c).take (x + 1))) a)) :
    ∃ f : K'.stateArrow k q' ⟶ K.stateArrow k q, IsFreeLift (2 * ((M.path c)[x]).1) 3 f := by
  subst eq eq'
  obtain ⟨p, hp, e₀, e₁⟩ : ∃ p < (M.path c).length, (M.path c).length - p = x + 1 ∧
      (M.path c).length - 1 - p = x := ⟨(M.path c).length - 1 - x, by omega, by omega, by omega⟩
  have e₂ : (M.path c).length - (p + 1) = x := by omega
  have hs : IsTurnStep c m m' := ⟨by simp [hm], fun e he => by simp [hm, he]⟩
  obtain ⟨-, -, -, _, _, F, _, _, ⟨hseq, -⟩, -⟩ := M.isDeathMovie_soloCap k (t := t) ha hs
  obtain ⟨g, hg, -⟩ :=
    IsMoveSequence.exists_seqComp (M.towerAfter_deathTower t t m' m c a) hseq
  have hpos : junctionPosition (((M.path c)[(M.path c).length - 1 - p]?).getD (0, 0)).1 =
      2 * M.stepLevel c ((M.path c).length - 1 - p) := by
    rw [M.stepLevel_eq_getD]
  have hfree := M.isFreeLift_deathStep ha hs.self rfl (fun e he => ⟨rfl, hs.other e he⟩) hp
    (hpos ▸ hg p hp)
  simp only [e₁, M.stepLevel_eq hx] at hfree
  exact ⟨_, hfree.conj_eqToHom
    (((M.deathTower_eq hm hp.le).trans (M.grownTower_eq_config ha _ _)).trans (by rw [e₀])).symm
    (((M.deathTower_eq hm hp).trans (M.grownTower_eq_config ha _ _)).trans (by rw [e₂]))
    (hR := K'.config.towerAfter_stateTower T.isPath K'.base_none _)
    (hR' := K.config.towerAfter_stateTower T.isPath K.base_none _)⟩

end TangleMarking

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, J = some e → M.point e = (j₀, posZ))

section Way

variable {c : Fin r} (hci : c ≠ i) (hcJ : some c ≠ J) (hc₀ : (M.point c).1 ≠ j₀)

/-- Where the chain of a piece of the way of `c` ends. -/
abbrev pieceEnd (M : TangleMarking T) (i : Fin r) (J : Option (Fin r)) (side flip : Bool)
    (j₀ d : ℕ) (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (c : Fin r) (x : ℕ) : ℕ :=
  lanePieceStart M i J side flip j₀ d path c x + (path ((M.path c).getD x (0, 0)) 0).length

include hci hcJ

/-- The way of `c` in the band sum. -/
theorem path_offWay : (F.pushedMarking M hi hJ).path c =
    (M.path c).flatMap (lanePiece j₀ d path 0 T (pushOffStrands i J side flip)) := by
  simp [path_pushedMarking, pushedWay, originalLane, hci, hcJ]

include hc₀

omit hci hcJ in
/-- The last piece of the way has no bridge. -/
theorem laneBridge_last {x : ℕ} (hx : x + 1 = (M.path c).length) :
    laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0)
      ((M.path c)[x]'(by omega)) = [] := by
  obtain ⟨σ, hσ, -, -, e⟩ := M.exists_pathSegment c (show x < (M.path c).length by omega)
  rw [hx, M.pathPoint_length, M.pathPoint_zero] at e
  simp [laneBridge, hσ, e, hc₀]

omit hcJ hc₀ in
/-- A piece begins where the ones before it end. -/
theorem lanePieceStart_succ {x : ℕ} (hx : x < (M.path c).length) :
    lanePieceStart M i J side flip j₀ d path c (x + 1) = pieceEnd M i J side flip j₀ d path c x +
      (laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0)
        (M.path c)[x]).length := by
  simp only [lanePieceStart, List.take_succ_eq_append_getElem hx, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, lanePiece, pieceEnd,
    originalLane, hci, if_false, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hx, Option.getD_some]
  omega

include F in
omit hc₀ hcJ hi hJ in
/-- A chain is not empty. -/
theorem chain_pos {x : ℕ} (hx : x < (M.path c).length) :
    lanePieceStart M i J side flip j₀ d path c x < pieceEnd M i J side flip j₀ d path c x := by
  obtain ⟨σ, hσ, hc, -, -⟩ := M.exists_pathSegment c hx
  obtain ⟨hk, hz⟩ := pushOff_offLane (J := J) (side := side) (flip := flip) hci hc
  have := List.length_pos_iff.2 (F.lanes.joins _ σ hσ 0 _ hk hz).ne_nil
  simp only [pieceEnd, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hx, Option.getD_some]
  omega

omit hci hcJ hc₀ in
/-- Pieces begin in their order. -/
theorem lanePieceStart_mono {x y : ℕ} (hxy : x ≤ y) :
    lanePieceStart M i J side flip j₀ d path c x ≤
      lanePieceStart M i J side flip j₀ d path c y := by
  simp only [lanePieceStart]
  rw [← Nat.add_sub_of_le hxy, List.take_add, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- **The stations along the way**: where they are, and what has been passed there. -/
theorem stations_spec :
    lanePieceStart M i J side flip j₀ d path c 0 = 0 ∧
      lanePieceStart M i J side flip j₀ d path c (M.path c).length =
        ((F.pushedMarking M hi hJ).path c).length ∧
      (∀ x, x + 1 = (M.path c).length → pieceEnd M i J side flip j₀ d path c x =
        ((F.pushedMarking M hi hJ).path c).length) ∧
      (∀ x < (M.path c).length, pieceEnd M i J side flip j₀ d path c x ≤
          ((F.pushedMarking M hi hJ).path c).length ∧
        (pieceEnd M i J side flip j₀ d path c x = ((F.pushedMarking M hi hJ).path c).length ↔
          x + 1 = (M.path c).length)) ∧
      (∀ x ≤ (M.path c).length, lanePieceStart M i J side flip j₀ d path c x ≤
          ((F.pushedMarking M hi hJ).path c).length ∧
        (lanePieceStart M i J side flip j₀ d path c x = 0 ↔ x = 0) ∧
        (lanePieceStart M i J side flip j₀ d path c x =
            ((F.pushedMarking M hi hJ).path c).length ↔ x = (M.path c).length)) := by
  have h0 : lanePieceStart M i J side flip j₀ d path c 0 = 0 := by simp [lanePieceStart]
  have hL : lanePieceStart M i J side flip j₀ d path c (M.path c).length =
      ((F.pushedMarking M hi hJ).path c).length := by
    simp [lanePieceStart, F.path_offWay M hi hJ hci hcJ, originalLane, hci]
  have hlast : ∀ x, x + 1 = (M.path c).length → pieceEnd M i J side flip j₀ d path c x =
      ((F.pushedMarking M hi hJ).path c).length := fun x hx => by
    rw [← hL, ← hx, lanePieceStart_succ M hci (by omega),
      laneBridge_last M hc₀ hx, List.length_nil, Nat.add_zero]
  have hend : ∀ x < (M.path c).length, pieceEnd M i J side flip j₀ d path c x ≤
      lanePieceStart M i J side flip j₀ d path c (x + 1) := fun x hx => by
    rw [lanePieceStart_succ M hci hx]
    exact Nat.le_add_right _ _
  refine ⟨h0, hL, hlast, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [← hL]
    exact (hend x hx).trans (lanePieceStart_mono M hx)
  · refine ⟨fun e => ?_, hlast x⟩
    by_contra hne
    have hx' : x + 1 < (M.path c).length := by omega
    have := F.chain_pos M hci hx'
    have := (hend (x + 1) hx').trans (lanePieceStart_mono M (show x + 1 + 1 ≤ _ from hx'))
    have := hend x hx
    omega
  · rw [← hL]
    exact lanePieceStart_mono M hx
  · refine ⟨fun e => ?_, fun e => e ▸ h0⟩
    by_contra hne
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    have := F.chain_pos M hci (show y < (M.path c).length by omega)
    have := hend y (by omega)
    omega
  · refine ⟨fun e => ?_, fun e => e ▸ hL⟩
    by_contra hne
    have hx' : x < (M.path c).length := by omega
    have := F.chain_pos M hci hx'
    have := (hend x hx').trans (lanePieceStart_mono M (show x + 1 ≤ _ from hx'))
    omega

omit hcJ hc₀ in
/-- **The segments passed at the stations.** -/
theorem isStationList_take {x : ℕ} (hx : x ≤ (M.path c).length) :
    IsStationList (i := i) (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
        (path := path) M (c := c) x x
        (((F.pushedMarking M hi hJ).path c).take
          (lanePieceStart M i J side flip j₀ d path c x)) ∧
      (x < (M.path c).length →
        IsStationList (i := i) (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
          (path := path) M (c := c) (x + 1) x
          (((F.pushedMarking M hi hJ).path c).take (pieceEnd M i J side flip j₀ d path c x))) := by
  have hbegin : ((F.pushedMarking M hi hJ).path c).take
      (lanePieceStart M i J side flip j₀ d path c x) =
        ((M.path c).take x).flatMap (lanePiece j₀ d path 0 T (pushOffStrands i J side flip)) := by
    rw [path_pushedMarking, take_pushedWay]
    simp [originalLane, hci]
  have memPiece : ∀ y, ∀ t, (t ∈ ((M.path c).take y).flatMap
      (lanePiece j₀ d path 0 T (pushOffStrands i J side flip)) ↔
      ∃ (z : ℕ) (hz : z < (M.path c).length), z < y ∧ t ∈ path (M.path c)[z] 0 ∨
        z < y ∧ t ∈ laneBridge T.layers j₀
          (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0) (M.path c)[z]) :=
    fun y t => by
    simp only [List.mem_flatMap, lanePiece, List.mem_append]
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_take_iff_getElem.1 hs
      exact ⟨z, by omega, h.elim (fun h => .inl ⟨by omega, h⟩) fun h => .inr ⟨by omega, h⟩⟩
    · rintro ⟨z, hz, ⟨h, ht⟩ | ⟨h, ht⟩⟩
      exacts [⟨_, List.mem_take_iff_getElem.2 ⟨z, by omega, rfl⟩, .inl ht⟩,
        ⟨_, List.mem_take_iff_getElem.2 ⟨z, by omega, rfl⟩, .inr ht⟩]
  refine ⟨fun t => by rw [hbegin, memPiece], fun hx' t => ?_⟩
  obtain ⟨A, C, B, σ, e, hA, hC, -⟩ := F.exists_chain M hi hJ (k := c) hx'
  have hAt : A = ((M.path c).take x).flatMap
      (lanePiece j₀ d path 0 T (pushOffStrands i J side flip)) := by
    rw [← hbegin, e, List.append_assoc, List.take_left' hA]
  have hC' : C = path (M.path c)[x] 0 := by simpa [originalLane, hci] using hC
  have hend : ((F.pushedMarking M hi hJ).path c).take (pieceEnd M i J side flip j₀ d path c x) =
      A ++ C := by
    rw [e, List.take_left' (by simp [hA, hC', pieceEnd, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hx', Option.getD_some])]
  rw [hend, hAt, hC', List.mem_append, memPiece]
  constructor
  · rintro (⟨z, hz, ⟨h, ht⟩ | ⟨h, ht⟩⟩ | ht)
    exacts [⟨z, hz, .inl ⟨by omega, ht⟩⟩, ⟨z, hz, .inr ⟨h, ht⟩⟩, ⟨x, hx', .inl ⟨by omega, ht⟩⟩]
  · rintro ⟨z, hz, ⟨h, ht⟩ | ⟨h, ht⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      exacts [.inl ⟨z, hz, .inl ⟨h, ht⟩⟩, .inr ht]
    · exact .inl ⟨z, hz, .inr ⟨h, ht⟩⟩

omit hc₀ in
/-- **The levels of the moves of a piece.** -/
theorem level_piece {x p : ℕ} (hx : x < (M.path c).length)
    (hp : lanePieceStart M i J side flip j₀ d path c x ≤ p) :
    (p < pieceEnd M i J side flip j₀ d path c x →
      pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 ≤
          (((F.pushedMarking M hi hJ).path c).getD p (0, 0)).1 ∧
        (((F.pushedMarking M hi hJ).path c).getD p (0, 0)).1 <
          blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
            (if (M.path c)[x].1 < j₀ then 0 else 2)) ∧
      (pieceEnd M i J side flip j₀ d path c x ≤ p →
        p < lanePieceStart M i J side flip j₀ d path c (x + 1) →
        blockBottom (pushOffStrands i J side flip) T.layers j₀ ≤
            (((F.pushedMarking M hi hJ).path c).getD p (0, 0)).1 ∧
          (((F.pushedMarking M hi hJ).path c).getD p (0, 0)).1 <
            blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2) := by
  obtain ⟨A, C, B, σ, e, hA, hC, hσ, -, -, -⟩ := F.exists_chain M hi hJ (k := c) hx
  have hC' : C = path (M.path c)[x] 0 := by simpa [originalLane, hci] using hC
  have hce : pieceEnd M i J side flip j₀ d path c x = A.length + C.length := by
    simp [hA, hC', pieceEnd, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hx, Option.getD_some]
  obtain ⟨σ₁, hσ₁, hc, -, -⟩ := M.exists_pathSegment c hx
  constructor
  · intro hp'
    have hm : ((F.pushedMarking M hi hJ).path c).getD p (0, 0) ∈ C := by
      rw [List.getD_eq_getElem?_getD, e, List.append_assoc,
        List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    rw [hC'] at hm
    exact F.lanes.level _ σ₁ 0 hσ₁ (pushOff_offLane hci hc).1 _ hm
  · intro hp₁ hp₂
    obtain ⟨A', B', e', hA'⟩ : ∃ A' B', (F.pushedMarking M hi hJ).path c = A' ++
        laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0)
          (M.path c)[x] ++ B' ∧ A'.length = pieceEnd M i J side flip j₀ d path c x := by
      refine ⟨((M.path c).take x).flatMap
          (lanePiece j₀ d path 0 T (pushOffStrands i J side flip)) ++ path (M.path c)[x] 0,
        ((M.path c).drop (x + 1)).flatMap
          (lanePiece j₀ d path 0 T (pushOffStrands i J side flip)), ?_, ?_⟩
      · rw [F.path_offWay M hi hJ hci hcJ]
        conv_lhs => rw [← List.take_append_drop x (M.path c), List.drop_eq_getElem_cons hx]
        simp only [List.flatMap_append, List.flatMap_cons, lanePiece, List.append_assoc]
      · simp [pieceEnd, lanePieceStart, originalLane, hci, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hx, Option.getD_some]
    rw [lanePieceStart_succ M hci hx] at hp₂
    have hm : ((F.pushedMarking M hi hJ).path c).getD p (0, 0) ∈ laneBridge T.layers j₀
        (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0) (M.path c)[x] := by
      rw [List.getD_eq_getElem?_getD, e', List.append_assoc,
        List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨h₁, -⟩ := bridge_layers (l := 0) hm
    omega

omit hci hcJ in
/-- **The mark lies at an end of the first and of the last piece.** -/
theorem markLevel_piece {x : ℕ} (hx : x < (M.path c).length)
    (hend : x = 0 ∨ x + 1 = (M.path c).length) :
    ((F.pushedMarking M hi hJ).point c).1 =
        pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 ∨
      ((F.pushedMarking M hi hJ).point c).1 =
        blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
          (if (M.path c)[x].1 < j₀ then 0 else 2) := by
  have h0 : 0 < (M.path c).length := by omega
  obtain ⟨σ, hσ, -, ht, hh⟩ := M.exists_pathSegment c hx
  obtain ⟨τ, hτ, -, ht₀, -⟩ := M.exists_pathSegment c h0
  obtain ⟨⟨b₀, -, hb₀⟩, -⟩ := endStrand_level T.isPath hτ
  obtain ⟨⟨b₁, -, hb₁⟩, b₂, -, hb₂⟩ := endStrand_level T.isPath hσ
  rw [ht₀, M.pathPoint_zero] at hb₀
  have hmark : (M.point c).1 = (M.path c)[x].1 ∨ (M.point c).1 = (M.path c)[x].1 + 1 := by
    rcases hend with rfl | hl
    · rw [ht, M.pathPoint_zero] at hb₁
      split_ifs at hb₁ <;> omega
    · rw [hh, hl, M.pathPoint_length, M.pathPoint_zero] at hb₂
      split_ifs at hb₂ <;> omega
  have hside : ((M.path c)[0]'h0).1 < j₀ ↔ (M.path c)[x].1 < j₀ := by
    split_ifs at hb₀ <;> omega
  rw [F.point_pushedMarking M hi hJ c, lanePoint]
  simp only [pushedBottom, hside]
  rcases hmark with e | e <;> simp [e]

end Way

end BandFrame

end FoamCat

end
