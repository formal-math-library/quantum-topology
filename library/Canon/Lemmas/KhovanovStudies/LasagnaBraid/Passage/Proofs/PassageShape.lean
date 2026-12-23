/-
Twin shape of the maps of a passage of a signed pair.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedTangleMaps
import Canon.Lemmas.FoamCategories.Reidemeister.NormalizedMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PassageMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.Proofs.SwitchedFrame
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.Proofs.SwitchedPower

/-!
# Passages have twin shape

In affine coordinates the sides of a passage are switched sides of the standard third move, the
moving crossing first on one and last on the other.  The maps of the switched cubes give tangle
maps of power zero between them and between their twins, so the maps of the passage are homotopic
to these, which are made of one list of pieces where the moving crossing keeps its choice: they
have twin shape.

* `KhovanovStudies.LasagnaBraid.hasTwinShape_frame`: twin shape between switched sides.
* `KhovanovStudies.LasagnaBraid.hasTwinShape_passage`: **twin shape of a passage.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat FloerLinks FloerLinks.ThirdMove
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ}

/-- The maps of a passage between switched sides, moved, are tangle maps of power zero. -/
theorem isTangleMap_passage (hN : 2 ≤ N) (B : OrientedAffine) {l : Bool} {w w' : Fin 3 → Bool}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (huniv : ∀ {E E' : DrawnDiagram} {m : ℕ}, AgreeOutside E E' disc m →
      IsSwitchedSide l w E m → IsSwitchedSide (!l) w' E' m →
      ∃ f : GradedChainMap N E E' 0, IsLocalMapWith disc m tf f)
    {T : LocalTerm N} (hT : T.IsDiscs True)
    (htf : ∀ a b, (∀ k, a k = 0) → (∀ k, b k = 0) → tf a b = [T])
    {E E' : DrawnDiagram} {m : ℕ} (hA : AgreeOutside E E' disc m) (h : IsSwitchedSide l w E m)
    (h' : IsSwitchedSide (!l) w' E' m) {f : GradedChainMap N E E' 0}
    (hf : IsLocalMapWith disc m tf f) :
    TangleMaps.IsTangleMap (B.map '' disc) m (B.chainMap f) ∧
      LocalMaps.IsPowerNormal 0 (B.chainMap f) :=
  ⟨MorseFlat.isTangleMap_chainMap B ⟨hA, tf, hf, fun _ _ _ hA₁ hs hs' =>
      huniv hA₁ (h.of_sameInside hs) (h'.of_sameInside hs')⟩,
    isPowerNormal_of_thirdShape hN (B.agreeOutside_diagram hA)
      (B.isMoveShape_diagram (isMoveShape_of_sameInside_switchAt h))
      (B.isMoveShape_diagram (isMoveShape_of_sameInside_switchAt h'))
      (B.isLocalMapWith_chainMap hf) (isNormalized_of_isLocalMapWith
        (B.isLocalMapWith_chainMap hf) (B.isDiscs_term hT)
        (congrArg (List.map B.term) (htf 0 0 (fun _ => rfl) fun _ => rfl)))⟩

/-- **Twin shape between switched sides.** -/
theorem hasTwinShape_frame (hN : 2 ≤ N) (B : OrientedAffine) {l : Bool} {i j : Fin 3}
    {v v' : Bool → Fin 3 → Bool}
    {Φ : Bool → ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
      ∀ y, PlacedSpace P N (!l) o y}
    {Ψ : Bool → ∀ (P : Placed) o, (∀ y, PlacedSpace P N (!l) o y) →ₗ[SymPoly N ℤ]
      ∀ x, PlacedSpace P N l o x}
    {L : Bool → BraidCorner → BraidCorner → List (LocalTerm N)}
    (hp : IsPassagePair l i j v v' Φ Ψ L) {s : Bool} {E E' : DrawnDiagram} {m : ℕ}
    (hA : AgreeOutside E E' disc m) (h : IsSwitchedSide l (v s) E m)
    (h' : IsSwitchedSide (!l) (v' s) E' m) {x y : Fin E.numCrossings}
    {x' y' : Fin E'.numCrossings} (hx : (x : ℕ) = m + i) (hx' : (x' : ℕ) = m + j)
    (hy : (y : ℕ) < m) (hy' : (y' : ℕ) = y) (hpair : IsSignedPair E x y)
    (hpair' : IsSignedPair E' x' y') {P : GradedChainMap N (B.diagram E) (B.diagram E') 0}
    {P' : GradedChainMap N (switchAt (B.diagram E) {x, y}) (switchAt (B.diagram E') {x', y'}) 0}
    (huniq : ∀ G : GradedChainMap N (B.diagram E) (B.diagram E') 0,
      TangleMaps.IsTangleMap (B.map '' disc) m G → LocalMaps.IsPowerNormal 0 G →
        FoamKom.IsHomotopic G P)
    (huniq' : ∀ G : GradedChainMap N (switchAt (B.diagram E) {x, y})
        (switchAt (B.diagram E') {x', y'}) 0,
      TangleMaps.IsTangleMap (B.map '' disc) m G → LocalMaps.IsPowerNormal 0 G →
        FoamKom.IsHomotopic G P') :
    HasTwinShape (D := B.diagram E) (D' := B.diagram E') x y x' y' P P' := by
  obtain ⟨tf, hcut, ⟨T, hT, htf⟩, huniv⟩ := exists_passageMaps hp
  have hloc : ∀ t {F F' : DrawnDiagram} {k : ℕ}, AgreeOutside F F' disc k →
      IsSwitchedSide l (v t) F k → IsSwitchedSide (!l) (v' t) F' k →
      ∃ f : GradedChainMap N F F' 0, IsLocalMapWith disc k (tf t) f := fun t _ _ _ hA₁ h₁ h₁' =>
    let ⟨f, _, hf⟩ := huniv t hA₁ h₁ h₁'
    ⟨f, hf.isLocal⟩
  have hA₂ : AgreeOutside (switchAt E {x, y}) (switchAt E' {x', y'}) disc m :=
    agreeOutside_twins hA (by omega) (by omega) hy'
  have h₂ := h.twin hx hy
  have h₂' := h'.twin hx' (hy'.symm ▸ hy : (y' : ℕ) < m)
  rw [(hp.before s).1, ← (hp.before s).2] at h₂
  rw [(hp.after s).1, ← (hp.after s).2] at h₂'
  obtain ⟨f, f', hf⟩ := huniv s hA h h'
  obtain ⟨g, g', hg⟩ := huniv (!s) hA₂ h₂ h₂'
  have hsx := h.crossingSign hx
  have hsx' := h'.crossingSign hx'
  rw [(hp.before s).1] at hsx
  rw [(hp.after s).1] at hsx'
  have hsx₂ := h₂.crossingSign (c := x) hx
  have hsx₂' := h₂'.crossingSign (c := x') hx'
  rw [(hp.before (!s)).1] at hsx₂
  rw [(hp.after (!s)).1] at hsx₂'
  obtain ⟨hmf, hmf'⟩ := hf.isPairMonotone hA hx hx' hy hy' hsx hsx'
    (crossingSign_eq_of_agreeOutside hA hy' hy)
  have hmg := (hg.isPairMonotone (D := switchAt E {x, y}) (D' := switchAt E' {x', y'}) hA₂
    (x := x) (y := y) (x' := x') (y' := y') hx hx' hy hy' hsx₂ hsx₂'
    (crossingSign_eq_of_agreeOutside (E := switchAt E {x, y}) (F := switchAt E' {x', y'}) hA₂ hy'
      hy)).1
  obtain ⟨hft, hfp⟩ := isTangleMap_passage hN B (hloc s) hT (htf s) hA h h' hf.isLocal
  obtain ⟨hgt, hgp⟩ := isTangleMap_passage hN B (hloc (!s)) hT (htf (!s)) hA₂ h₂ h₂' hg.isLocal
  refine (hasTwinShape_chainMap B hA hpair hpair' hy hy' (by omega) (by omega) hf.isLocal
    hg.isLocal hmf hmg (fun a b e => hcut s a b ?_) hmf' fun r hr r'' hr'' => ?_).of_isHomotopic
    (huniq _ hft hfp) (huniq' _ hgt hgp)
  · rwa [hx, hx', Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at e
  · refine hf.there_back r r'' ?_ ?_ <;>
      rw [show (i : ℕ) = (x : ℕ) - m by omega, innerState_eq_choice (by omega)]
    · exact hr.1
    · exact hr''.1

/-- **Passages of signed pairs have twin shape.** -/
theorem hasTwinShape_passage (hN : 2 ≤ N) {A A' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}
    {u v : Fin A.numCrossings} {u' v' : Fin A'.numCrossings} {P : GradedChainMap N A A' 0}
    {P' : GradedChainMap N (switchAt A {u, v}) (switchAt A' {u', v'}) 0}
    (hT : TangleMaps.IsTangleMap U m P) (_ : TangleMaps.IsTangleMap U m P')
    (_ : LocalMaps.IsPowerNormal 0 P) (_ : LocalMaps.IsPowerNormal 0 P')
    (huniq : ∀ G : GradedChainMap N A A' 0, TangleMaps.IsTangleMap U m G →
      LocalMaps.IsPowerNormal 0 G → FoamKom.IsHomotopic G P)
    (huniq' : ∀ G : GradedChainMap N (switchAt A {u, v}) (switchAt A' {u', v'}) 0,
      TangleMaps.IsTangleMap U m G → LocalMaps.IsPowerNormal 0 G → FoamKom.IsHomotopic G P')
    (hP : IsPlacedTriangle U m A A') (hv : (v : ℕ) < m) (hv' : (v' : ℕ) = v) (hu : m ≤ (u : ℕ))
    (hu' : m ≤ (u' : ℕ))
    (huu' : (u : ℕ) = m ∧ (u' : ℕ) = m + 2 ∨ (u : ℕ) = m + 2 ∧ (u' : ℕ) = m)
    (hsign : ∀ (c : Fin A.numCrossings) (c' : Fin A'.numCrossings), m ≤ (c : ℕ) → m ≤ (c' : ℕ) →
      (c : ℕ) + c' = 2 * m + 2 → A.crossingSign c = A'.crossingSign c')
    (hothers : ∀ c₁ c₂ : Fin A.numCrossings, m ≤ (c₁ : ℕ) → m ≤ (c₂ : ℕ) → c₁ ≠ u → c₂ ≠ u →
      A.crossingSign c₁ = A.crossingSign c₂)
    (h : IsSignedPair A u v) : HasTwinShape u v u' v' P P' := by
  have h' := (h.passage hT.1 hv hv' hu hu' huu' hsign).1
  obtain ⟨B, E, E', l, s, b, rfl, rfl, rfl, hA, hcase⟩ :=
    exists_switchedFrame hT.1 hP huu' hsign hothers
  have back : ∀ {F : DrawnDiagram} {c d : Fin F.numCrossings},
      IsSignedPair (B.diagram F) c d → IsSignedPair F c d := fun {F c d} h =>
    ⟨h.uncoloured, h.ne, (crossingSign_diagram B F c).symm.trans
      (h.sign.trans (congrArg Neg.neg (crossingSign_diagram B F d)))⟩
  rcases hcase with ⟨hx, hx', hs, hs'⟩ | ⟨hx, hx', hs, hs'⟩
  · obtain ⟨Φ, Ψ, L, hp⟩ := exists_isPassagePair_first N l b
    exact hasTwinShape_frame hN B hp (s := s) hA hs hs' (by simpa using hx) (by simpa using hx')
      hv hv' (back h) (back h') huniq huniq'
  · obtain ⟨Φ, Ψ, L, hp⟩ := exists_isPassagePair_last N l b
    exact hasTwinShape_frame hN B hp (s := s) hA hs hs' (by simpa using hx) (by simpa using hx')
      hv hv' (back h) (back h') huniq huniq'

end KhovanovStudies.LasagnaBraid

end
