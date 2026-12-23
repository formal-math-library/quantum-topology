/-
The map of a first or second Reidemeister move is unique up to homotopy.
-/
import Canon.Lemmas.FloerLinks.Locality.RigidArcs
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Models
import Canon.Lemmas.FloerLinks.RootValue.MovePowers
import Canon.Lemmas.FloerLinks.RootValue.PowerPinning
import Canon.Lemmas.FloerLinks.TangleMaps.RootPowers

/-!
# Uniqueness of the maps of moves

Two maps of one first or second Reidemeister move are homotopic, when there are at least two
pigments.  On the side without crossings in the disc the one map followed by an inverse of the
other is diagonal on coloured resolutions, since arcs take their pigments from outside.  So it is
an integer times the identity, and the normalisation of the two maps makes the integer one.

## Main results

* `FurtherTheory.sameOuter_of_componentEntries_ne_zero`: an entry of a map made of pieces joins
  states and colourings that agree outside.
* `FurtherTheory.isHomotopic_of_isReidemeisterMap`: **the map of a move is unique up to homotopy**
  if one side has no crossing in the disc.
* `FurtherTheory.eq_one_of_isReidemeisterMap`: no other multiple of it is a map of the move.
-/

noncomputable section

open CategoryTheory GlFoam GlFoam.FoamBetween FoamCat FloerLinks
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.TangleMaps
open FloerLinks.Locality

namespace FurtherTheory

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {d d' : ℤ}

/-- An entry of a map made of pieces joins states and colourings that agree outside. -/
theorem sameOuter_of_componentEntries_ne_zero (hA : AgreeOutside D D' U m)
    {f : GradedChainMap N D D' d} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (hf : IsLocalMapWith U m tf f) {x : Sweep.Coloured N D} {y : Sweep.Coloured N D'}
    (h : Sweep.componentEntries f x y ≠ 0) :
    SameOuter D D' m x.1 y.1 ∧ SameOuterColours U x.2.1 y.2.1 := by
  by_cases ho : SameOuter D D' m x.1 y.1
  swap
  · exact absurd ((hf x.1 y.1).1 ho) (Sweep.component_ne_zero h)
  obtain ⟨W, hW, hfW⟩ := exists_component_listMatrix hf rfl rfl ho
  rw [Sweep.componentEntries, mapEntries_eq_listMatrix hfW] at h
  exact ⟨ho, (colours_of_listMatrix_ne_zero hA.1 hA.2.1.isClosed hW h).2.2⟩

/-- States that agree outside with one state between them agree outside. -/
theorem sameOuter_trans (hA : AgreeOutside D D' U m) {r : D.State} {r' : D'.State}
    {r'' : D''.State} (h : SameOuter D D' m r r') (h' : SameOuter D' D'' m r' r'') :
    SameOuter D D'' m r r'' := fun c c'' e hc =>
  have hc' : (c : ℕ) < D'.numCrossings := lt_of_lt_of_le hc hA.2.2.2.2.2.2.1.1
  (h c ⟨c, hc'⟩ rfl hc).trans (h' ⟨c, hc'⟩ c'' e hc)

/-- Colourings that agree outside with one colouring between them agree outside. -/
theorem sameOuterColours_trans (hA : AgreeOutside D D' U m) {r : D.State} {r' : D'.State}
    {r'' : D''.State} (h : SameOuter D D' m r r')
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (D'.resolution r').numEdges → Finset (Fin N)}
    {γ'' : Fin (D''.resolution r'').numEdges → Finset (Fin N)}
    (hγ : SameOuterColours U γ γ') (hγ' : SameOuterColours U γ' γ'') :
    SameOuterColours U γ γ'' := fun i i'' hi ht hh => by
  obtain ⟨i', hi', e⟩ : ((D.resolution r).tail i, (D.resolution r).head i) ∈
      outerSegments U (D'.resolution r') :=
    outerSegments_resolution_congr hA r r' h ▸ ⟨i, hi, rfl⟩
  obtain ⟨et, eh⟩ := Prod.mk.inj e
  exact (hγ i i' hi et.symm eh.symm).trans (hγ' i' i'' hi' (ht.trans et) (hh.trans eh))

/-- There and back by maps made of pieces, from a side with arcs without crossings: the composite
is diagonal on coloured resolutions. -/
theorem eq_of_componentEntries_compose_ne_zero (hA : AgreeOutside D D' U m)
    (hz : D.numCrossings = m) (hr : ∀ r, IsRankedInside U (D.resolution r))
    {f : GradedChainMap N D D' d} {g : GradedChainMap N D' D d'}
    {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hf : IsLocalMapWith U m tf f)
    (hg : IsLocalMapWith U m tg g) {x y : Sweep.Coloured N D}
    (h : Sweep.componentEntries (FoamKom.compose f g) x y ≠ 0) : x = y := by
  classical
  rw [Sweep.componentEntries_of_comp f g _ fun _ => rfl, Matrix.mul_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, c₁⟩ := sameOuter_of_componentEntries_ne_zero hA hf (left_ne_zero_of_mul hw)
  obtain ⟨h₂, c₂⟩ := sameOuter_of_componentEntries_ne_zero hA.symm hg (right_ne_zero_of_mul hw)
  have ho := sameOuter_trans hA h₁ h₂
  have hc := sameOuterColours_trans hA h₁ c₁ c₂
  obtain ⟨s, γ, hγ⟩ := x
  obtain ⟨s', γ', hγ'⟩ := y
  obtain rfl : s = s' := funext fun c => Fin.ext (ho c c rfl (hz ▸ c.2))
  exact congrArg _ (Subtype.ext (colours_eq_of_ranked
    (not_isVertex_resolution hA.1 hA.2.2.1 hA.2.2.2.2.2.1 hz s) (hr s)
    (Finset.mem_filter.1 hγ).2 (Finset.mem_filter.1 hγ').2 hc))

/-- Maps made of pieces with one root value, one of them with an inverse made of pieces, are
homotopic if the source has only arcs without crossings in the disc. -/
theorem isHomotopic_of_isRootBalanced (hN : 0 < N) (hA : AgreeOutside D D' U m)
    (hz : D.numCrossings = m) (hr : ∀ r, IsRankedInside U (D.resolution r)) {p : ℤ}
    {f f' : GradedChainMap N D D' 0} {g' : GradedChainMap N D' D 0}
    {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hf : IsLocalMapWith U m tf f)
    (hg : IsLocalMapWith U m tg g') (h' : f'.IsHomotopyInverse g') (hp : IsRootBalanced p f)
    (hp' : IsRootBalanced p f') : FoamKom.IsHomotopic f f' := by
  have hD := hA.2.2.2.1
  have hD' := hA.2.2.2.2.1
  obtain ⟨z, hF, hz'⟩ := Sweep.exists_toFun_eq_zsmul (F := FoamKom.compose f g') hD
    (fun x y h => eq_of_componentEntries_compose_ne_zero hA hz hr hf hg h)
    (ClassCyclic.isClassCyclic_resolution D N) (ClassCyclic.hasConnectedClasses_resolution D N)
    (Sweep.isStepConnected hD)
  have hone : z = 1 := by
    have e := (hp.compose hD' (hp'.inverse h')).isRootNormal hD hD ⟨0, hN⟩
    rw [add_neg_cancel, rootFactor_self hD] at e
    exact_mod_cast (hz' _).symm.trans e
  have hid : FoamKom.IsHomotopic (FoamKom.compose f g') (FoamKom.identity N D) :=
    FoamKom.isHomotopic_of_eq rfl fun i => by rw [hF, hone, one_smul]; rfl
  let X : FoamKom N := ⟨D⟩
  let Y : FoamKom N := ⟨D'⟩
  obtain ⟨-, e⟩ := FoamKom.homMk_comp_of_isHomotopyInverse (X := X) (Y := Y) h'
  refine FoamKom.homMk_eq_iff.1 (?_ : (FoamKom.homMk f : X ⟶ Y) = FoamKom.homMk f')
  have e' : (FoamKom.homMk f : X ⟶ Y) ≫ FoamKom.homMk g' = 𝟙 X := FoamKom.homMk_eq_iff.2 hid
  rw [← Category.comp_id (FoamKom.homMk f), ← e, ← Category.assoc, e', Category.id_comp]

/-- Homotopic maps with inverses have homotopic inverses. -/
theorem isHomotopic_of_isHomotopyInverse {f f' : GradedChainMap N D D' 0}
    {g g' : GradedChainMap N D' D 0} (h : f.IsHomotopyInverse g) (h' : f'.IsHomotopyInverse g')
    (hg : FoamKom.IsHomotopic g g') : FoamKom.IsHomotopic f f' := by
  let X : FoamKom N := ⟨D⟩
  let Y : FoamKom N := ⟨D'⟩
  obtain ⟨e, -⟩ := FoamKom.homMk_comp_of_isHomotopyInverse (X := X) (Y := Y) h
  obtain ⟨-, e'⟩ := FoamKom.homMk_comp_of_isHomotopyInverse (X := X) (Y := Y) h'
  have hc : (FoamKom.homMk g : Y ⟶ X) = FoamKom.homMk g' := FoamKom.homMk_eq_iff.2 hg
  refine FoamKom.homMk_eq_iff.1 (?_ : (FoamKom.homMk f : X ⟶ Y) = FoamKom.homMk f')
  rw [← Category.comp_id (FoamKom.homMk f), ← e', ← Category.assoc, ← hc, e, Category.id_comp]

/-- Two maps of moves between two diagrams have one power of the value of a sphere, whatever the
discs. -/
theorem exists_isRootBalanced_pair (hN : 2 ≤ N) {V : Set (ℝ × ℝ)} {f f' : GradedChainMap N D D' 0}
    (hf : IsReidemeisterMap U f) (hf' : IsReidemeisterMap V f') :
    ∃ p, IsRootBalanced p f ∧ IsRootBalanced p f' := by
  obtain ⟨p, hp⟩ := exists_isRootBalanced_of_isReidemeisterMap hf
  obtain ⟨q, hq⟩ := exists_isRootBalanced_of_isReidemeisterMap hf'
  obtain ⟨_, _, _, hA, -⟩ := hf
  have hD := hA.2.2.2.1
  have hD' := hA.2.2.2.2.1
  have e := two_mul_eq_of_isRootNormal hN hD hD' (d := 0) (by ring) (hp.isRootNormal hD')
  have e' := two_mul_eq_of_isRootNormal hN hD hD' (d := 0) (by ring) (hq.isRootNormal hD')
  obtain rfl : p = q := by omega
  exact ⟨p, hp, hq⟩

/-- Of the multiples of a map of a move only the map itself is one, whatever the disc. -/
theorem eq_one_of_isReidemeisterMap (hN : 2 ≤ N) {V : Set (ℝ × ℝ)}
    {f f' : GradedChainMap N D D' 0} (hf : IsReidemeisterMap U f) (hf' : IsReidemeisterMap V f')
    {a : ℤ} (h : ∀ i, f'.toFun i = a • f.toFun i) : a = 1 := by
  obtain ⟨p, hp, hp'⟩ := exists_isRootBalanced_pair hN hf hf'
  obtain ⟨_, _, _, hA, -⟩ := hf
  have hD := hA.2.2.2.1
  have hD' := hA.2.2.2.2.1
  let x : Fin N := ⟨0, by omega⟩
  have e := hp.isRootNormal hD' hD x
  have key : (a : SymPoly N ℤ) = 1 := by
    refine scalar_eq_one hD hD' x (f := f'.toFun 0) (g := f.toFun 0) ⟨0, 0, ?_⟩
      ((hp'.isRootNormal hD' hD x).trans e.symm) (e ▸ rootFactor_ne_zero hD hD' p x)
    rw [h, Int.cast_smul_eq_zsmul, sub_self, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
  exact_mod_cast key

/-- **The map of a first or second move is unique up to homotopy.** -/
theorem isHomotopic_of_isReidemeisterMap (hN : 2 ≤ N) (hne : D.numCrossings ≠ D'.numCrossings)
    {f f' : GradedChainMap N D D' 0} (hf : IsReidemeisterMap U f) (hf' : IsReidemeisterMap U f') :
    FoamKom.IsHomotopic f f' := by
  obtain ⟨p, hp, hp'⟩ := exists_isRootBalanced_pair hN hf hf'
  obtain ⟨m, a, k, k', g, tf, tg, hA, hk, hs, hs', hfl, hgl, hfg, -⟩ := hf.exists_pieces
  obtain ⟨n, b, l, l', g', tf', tg', hA', hl, ht, ht', hfl', hgl', hfg', -⟩ := hf'.exists_pieces
  have e₁ := hs.1.symm.trans ht.1
  have e₂ := hs'.1.symm.trans ht'.1
  have e₃ := hs.1
  have e₄ := hs'.1
  obtain rfl : m = n := by
    rcases hk with h | h | h | h | h <;> rcases hl with h' | h' | h' | h' | h' <;> omega
  have key : k = 0 ∨ k' = 0 := by
    rcases hk with h | h | h | h | h <;> omega
  have hN' : 0 < N := by omega
  rcases key with rfl | rfl
  · exact isHomotopic_of_isRootBalanced hN' hA hs.1
      (isRankedInside_of_crossingless hA.1 hA.2.2.1 hA.2.2.2.2.2.1 hs) hfl hgl' hfg' hp hp'
  · exact isHomotopic_of_isHomotopyInverse hfg hfg' (isHomotopic_of_isRootBalanced hN' hA.symm
      hs'.1 (isRankedInside_of_crossingless hA.1 hA.2.2.1 hA.2.2.2.2.2.2.1 hs') hgl hfl'
      (isHomotopyInverse_symm hfg') (hp.inverse hfg) (hp'.inverse hfg'))

end FurtherTheory

end
