/-
The maps of a second move are exactly the source's matrices.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.BigonEntries
import Canon.Lemmas.FoamCategories.Reidemeister.RigidComponents
import Canon.Lemmas.FoamCategories.Reidemeister.RoundTrip

/-!
# The maps of a second move are the source's matrices

Two strands that run the same way are replaced by a standard bigon.  A map of the move is the
source's between the resolutions without thick edges, so it differs from the source's map at most
in the resolution with two thick edges.  The difference is killed by the unzip at the positive
crossing, and by the source's map back, since there and back is the identity.  As maps in the disc
keep the colours outside, this leaves nothing.  The same holds for the maps back.

* `FoamCat.HasSecondMatrix.component_thick_eq`, `FoamCat.HasSecondMatrix.component_thick_eq_back`:
  the entries with thick edges.
* `FoamCat.HasSecondMatrix.isReidemeisterMap_iff`: **a second move has just one map each way.**
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks FloerLinks.Sweep FloerLinks.RootValue
open FloerLinks.Monochrome FloerLinks.TangleMaps FloerLinks.Locality
open FurtherTheory KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open StandardBigon

variable {N m : ℕ} {E E' : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- A move between a diagram with `m` crossings and one with two more is a second one, outside the
first `m`, and its foams join only equal choices at the two. -/
theorem entries_of_isMoveMatrix (hE : E.numCrossings = m) (hE' : E'.numCrossings = m + 2) {n : ℕ}
    {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (h : IsMoveMatrix E E' U n tf tg) :
    n = m ∧ ∀ s, s 0 ≠ s 1 → tf 0 s = [] ∧ tg s 0 = [] := by
  rcases h with ⟨⟨h, h'⟩, -⟩ | ⟨⟨h, h'⟩, -⟩ | ⟨⟨h, h', -⟩, he⟩ | ⟨⟨h, h', -⟩, -⟩ |
    ⟨-, -, ⟨h, h', -⟩, -⟩
  all_goals
    have e₁ := h.1
    have e₂ := h'.1
  · omega
  · omega
  · exact ⟨by omega, he.2.2.2⟩
  · omega
  · omega

/-- The map joins only states and colourings that agree outside the disc. -/
def KeepsOuter (m : ℕ) {D D' : DrawnDiagram} {r : D.State} {s : D'.State}
    (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution s)) : Prop :=
  ∀ γ δ, mapEntries φ γ δ ≠ 0 → SameOuter D D' m r s ∧ SameOuterColours disc γ.1 δ.1

/-- The components of a map made of pieces do so, and their differences. -/
theorem keepsOuter_sub {d : ℤ} {D D' : DrawnDiagram} (hA : AgreeOutside D D' disc m)
    {a b : GradedChainMap N D D' d} {ta tb : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (ha : IsLocalMapWith disc m ta a) (hb : IsLocalMapWith disc m tb b) (r : D.State)
    (s : D'.State) : KeepsOuter m (a.component r s - b.component r s) := fun γ δ h => by
  have e : mapEntries (a.component r s - b.component r s) =
      mapEntries (a.component r s) - mapEntries (b.component r s) := mapEntries_eq fun v γ' => by
    simp only [LinearMap.sub_apply, map_sub, Pi.sub_apply, stateVector_map, Matrix.sub_apply,
      mul_sub, Finset.sum_sub_distrib]
  rw [e, Matrix.sub_apply] at h
  by_cases q : mapEntries (a.component r s) γ δ = 0
  · rw [q, zero_sub] at h
    exact sameOuter_of_componentEntries_ne_zero hA hb (x := ⟨r, γ⟩) (y := ⟨s, δ⟩) (neg_ne_zero.1 h)
  · exact sameOuter_of_componentEntries_ne_zero hA ha (x := ⟨r, γ⟩) (y := ⟨s, δ⟩) q

/-- Out of a bigon in the disc and back into it such maps keep the colours off the bigon. -/
theorem KeepsOuter.keepsOff {pos : Bool} (hs : SameInside (bigon pos) E' disc 0 m)
    (hA : AgreeOutside E' E disc m) {s s' : E'.State} {r : E.State}
    {φ : StateSpace N ℤ (E'.resolution s) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E.resolution r)}
    {ψ : StateSpace N ℤ (E.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E'.resolution s')}
    (hψ : KeepsOuter m ψ) (hφ : KeepsOuter m φ) :
    KeepsOff (crossingIndex hs 0) (crossingIndex hs 1) (ψ ∘ₗ φ) := fun γ η h => by
  rw [mapEntries_comp, Matrix.mul_apply] at h
  obtain ⟨δ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨o₁, k₁⟩ := hφ γ δ (left_ne_zero_of_mul h)
  obtain ⟨o₂, k₂⟩ := hψ δ η (right_ne_zero_of_mul h)
  exact eqOn_pigments hs hA.2.2.2.2.2.1 hA.2.2.2.1 (x := ⟨s, γ⟩) (y := ⟨s', η⟩)
    (fun c hc => Fin.ext (sameOuter_trans hA o₁ o₂ c c rfl hc)) (sameOuterColours_trans hA o₁ k₁ k₂)

/-- The corner maps of a bigon keep the colours off it. -/
theorem keepsOff_corner {D : DrawnDiagram} {A B : Fin D.numCrossings} (h : D.IsParallelBigon A B)
    (hD : ∀ x, D.colour x = 1) (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings) (hA : e (.inr 0) = A)
    (hB : e (.inr 1) = B) (i : Fin 2) (o : Fin m → Fin 2) :
    KeepsOff A B (h.cornerUp N hD e hA hB i o) ∧ KeepsOff A B (h.cornerDown N hD e hA hB i o) := by
  obtain ⟨up, down⟩ := keepsOff_step (N := N) hD (IsParallelBigon.corner_eq e hA hB i)
    (splitState_update hD e i o).1 (splitState_update hD e i o).2
  have pinch := keepsOff_of_keepsOutside (keepsOutside_pinch (N := N) h hD
    (IsParallelBigon.splitState_thick hD e hA hB o).1
    (IsParallelBigon.splitState_thick hD e hA hB o).2)
  rw [h.cornerUp_eq hD e hA hB i o, h.cornerDown_eq hD e hA hB i o]
  exact ⟨pinch.comp up, down.comp pinch⟩

/-- A map from both crossings smoothed to both thick is zero if it keeps the colours off the bigon
and is killed by the two ways down. -/
theorem eq_zero_of_falls {D : DrawnDiagram} {A B : Fin D.numCrossings} (h : D.IsParallelBigon A B)
    (hD : ∀ x, D.colour x = 1) (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings) (hA : e (.inr 0) = A)
    (hB : e (.inr 1) = B) {i j : Fin 2} (hij : j ≠ i) (o : Fin m → Fin 2)
    (hs : ∀ d, d ≠ e (.inr i) → splitState hD e (o, oneSmooth j) d =
      splitState hD e (o, fun _ => 0) d)
    (vs : (splitState hD e (o, oneSmooth j) (e (.inr i)) : ℕ) =
      splitState hD e (o, fun _ => 0) (e (.inr i)) + 1)
    {φ : StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 0))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 1)))} (hφ : KeepsOff A B φ)
    (fall : ∀ v, fallMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2 (φ v) = 0)
    (lower : ∀ v, fallMap N hs vs (h.cornerDown N hD e hA hB j o (φ v)) = 0) : φ = 0 := by
  have thick := IsParallelBigon.splitState_thick hD e hA hB o
  have step := splitState_update hD e j o
  have key := eq_zero_of_fallMap_comp (N := N) h hD thick.1 thick.2
    (IsParallelBigon.corner_eq e hA hB j) (IsParallelBigon.corner_eq e hA hB i)
    (fun q => hij (Sum.inr_injective (e.injective q))) step.1 step.2 hs vs
    ((keepsOff_corner h hD e hA hB j o).2.comp hφ) (LinearMap.ext lower)
  exact LinearMap.ext fun v => h.eq_zero_of_corner hD e hA hB i j o (fall v)
    (LinearMap.congr_fun key v)

/-- A map from both crossings thick to both smoothed is zero if it keeps the colours off the bigon
and kills what comes by the two ways up. -/
theorem eq_zero_of_rises {D : DrawnDiagram} {A B : Fin D.numCrossings} (h : D.IsParallelBigon A B)
    (hD : ∀ x, D.colour x = 1) (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings) (hA : e (.inr 0) = A)
    (hB : e (.inr 1) = B) {i j : Fin 2} (hij : i ≠ j) (o : Fin m → Fin 2)
    (hs : ∀ d, d ≠ e (.inr j) → splitState hD e (o, oneSmooth i) d =
      splitState hD e (o, fun _ => 0) d)
    (vs : (splitState hD e (o, oneSmooth i) (e (.inr j)) : ℕ) =
      splitState hD e (o, fun _ => 0) (e (.inr j)) + 1)
    {φ : StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 1))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 0)))} (hφ : KeepsOff A B φ)
    (rise : ∀ v, φ (riseMap N (splitState_update hD e j o).1 (splitState_update hD e j o).2 v) = 0)
    (upper : ∀ v, φ (h.cornerUp N hD e hA hB i o (riseMap N hs vs v)) = 0) : φ = 0 := by
  have thick := IsParallelBigon.splitState_thick hD e hA hB o
  have step := splitState_update hD e i o
  have key := eq_zero_of_comp_riseMap (N := N) h hD thick.1 thick.2
    (IsParallelBigon.corner_eq e hA hB i) (IsParallelBigon.corner_eq e hA hB j)
    (fun q => hij (Sum.inr_injective (e.injective q))) step.1 step.2 hs vs
    (hφ.comp (keepsOff_corner h hD e hA hB i o).1) (LinearMap.ext upper)
  refine LinearMap.ext fun x => ?_
  -- every class comes up by the two ways
  set y := riseMap N (splitState_update hD e j o).1 (splitState_update hD e j o).2
    (h.cornerDown N hD e hA hB j o x)
  set z := h.cornerUp N hD e hA hB i o (fallMap N step.1 step.2 (x - y))
  have hz : x - y - z = 0 := h.eq_zero_of_corner hD e hA hB i j o
    (by rw [map_sub, h.fallMap_cornerUp hD e hA hB i o, sub_self])
    (by rw [map_sub, map_sub, h.cornerDown_cornerUp hD e hA hB i j o,
      h.cornerDown_riseMap hD e hA hB j o, sub_self, sub_zero])
  rw [sub_sub, sub_eq_zero] at hz
  rw [hz, map_add, rise, LinearMap.zero_apply, zero_add]
  exact LinearMap.congr_fun key _

/-- A sign that is put before a vector. -/
theorem eq_zero_of_sign_smul {M : Type*} [AddCommGroup M] (b : Bool) {x : M}
    (h : (bif b then (1 : ℤ) else -1) • x = 0) : x = 0 := by
  cases b <;> simpa using h

section Exact

variable {f f' : GradedChainMap N E E' 0} {g g' : GradedChainMap N E' E 0}

/-- Without thick edges in the disc a state is over one before the move. -/
theorem HasSecondMatrix.isThinPair (h : HasSecondMatrix m f g) {r : E.State} {s : E'.State}
    (hs : SameOuter E E' m r s) (h₀ : innerState E' m s 0 = 0) (h₁ : innerState E' m s 1 = 0) :
    IsThinPair m r s := by
  obtain ⟨hE, hn⟩ := h.numCrossings_eq
  refine ⟨hs, fun c hc => absurd c.2 (by omega), fun c hc => ?_⟩
  rw [innerState, dif_pos (by omega)] at h₀ h₁
  rcases (by omega : (c : ℕ) = m + 0 ∨ (c : ℕ) = m + 1) with q | q
  · rwa [← show c = ⟨m + 0, by omega⟩ from Fin.ext q] at h₀
  · rwa [← show c = ⟨m + 1, by omega⟩ from Fin.ext q] at h₁

/-- Maps of the move join only equal choices at the two crossings. -/
theorem HasSecondMatrix.component_eq_zero (h : HasSecondMatrix m f g) {r : E.State} {s : E'.State}
    (hrs : ¬(SameOuter E E' m r s ∧ innerState E' m s 0 = innerState E' m s 1)) :
    (IsReidemeisterMap disc f' → f'.component r s = 0) ∧
      (IsReidemeisterMap disc g' → g'.component s r = 0) := by
  obtain ⟨hE, hE'⟩ := h.numCrossings_eq
  have empty : innerState E m r = 0 := funext fun i => dif_neg (by omega)
  constructor
  · rintro ⟨n, tf, tg, -, hl, -, hM⟩
    obtain ⟨rfl, nil⟩ := entries_of_isMoveMatrix hE hE' hM
    refine component_eq_zero_of_nil hl fun ho => ?_
    rw [empty]
    exact (nil _ fun q => hrs ⟨ho, q⟩).1
  · rintro ⟨n, tg, tf, -, hl, -, hM⟩
    obtain ⟨rfl, nil⟩ := entries_of_isMoveMatrix hE hE' hM.symm
    refine component_eq_zero_of_nil hl fun ho => ?_
    rw [empty]
    exact (nil _ fun q => hrs ⟨fun c c' e hc => (ho c' c e.symm (e ▸ hc)).symm, q⟩).2

/-- Two maps of the move differ at most where both crossings of the bigon are thick. -/
theorem HasSecondMatrix.component_eq_of_not_thick (hN : 2 ≤ N) (h : HasSecondMatrix m f g)
    {r : E.State} {s : E'.State} (hrs : SameOuter E E' m r s →
      innerState E' m s 0 = innerState E' m s 1 → innerState E' m s 0 = 0) :
    (IsReidemeisterMap disc f' → f'.component r s = f.component r s) ∧
      (IsReidemeisterMap disc g' → g'.component s r = g.component s r) := by
  by_cases q : SameOuter E E' m r s ∧ innerState E' m s 0 = innerState E' m s 1
  · have h₀ := hrs q.1 q.2
    exact h.component_eq_of_isThinPair hN (h.isThinPair q.1 h₀ (q.2 ▸ h₀))
  · obtain ⟨h₁, h₂⟩ := h.eq_zero r s q
    rw [h₁, h₂]
    exact h.component_eq_zero q

section Thick

variable {pos : Bool} (hs' : SameInside (bigon pos) E' disc 0 m) (hu' : ∀ x, E'.colour x = 1)
  (e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings) (hec : ∀ c, e (.inr c) = crossingIndex hs' c)
  {r : E.State} {o : Fin m → Fin 2}
  (hro : ∀ o' l, SameOuter E E' m r (splitState hu' e (o', l)) ↔ o' = o)

include hec hro in
/-- So they differ at most at one state over a given one. -/
theorem HasSecondMatrix.component_eq_of_ne (hN : 2 ≤ N) (h : HasSecondMatrix m f g)
    {s : E'.State} (hs : s ≠ splitState hu' e (o, fun _ => 1)) :
    (IsReidemeisterMap disc f' → f'.component r s = f.component r s) ∧
      (IsReidemeisterMap disc g' → g'.component s r = g.component s r) := by
  refine h.component_eq_of_not_thick hN fun ho hi => ?_
  obtain ⟨⟨o', l⟩, rfl⟩ := (splitState hu' e).surjective s
  obtain rfl := (hro o' l).1 ho
  have inner := innerState_splitState hs' hu' e hec o' l
  rw [inner.1, inner.2] at hi
  rw [inner.1]
  rcases (by decide : ∀ l : Fin 2 → Fin 2, (l 0 : ℕ) = l 1 → l = (fun _ => 0) ∨ l = fun _ => 1)
    l hi with rfl | rfl
  exacts [rfl, absurd rfl hs]

include hec hro in
-- the state spaces at the resolutions are slow to unify
set_option maxHeartbeats 1000000 in
/-- **Into the resolution with two thick edges** a map of the move is the source's. -/
theorem HasSecondMatrix.component_thick_eq (hN : 2 ≤ N) (h : HasSecondMatrix m f g)
    (h' : IsReidemeisterMap disc f') : f'.component r (splitState hu' e (o, fun _ => 1)) =
      f.component r (splitState hu' e (o, fun _ => 1)) := by
  classical
  have hA := h.agreeOutside
  have hf' : FitsDisc E' disc m := hA.2.2.2.2.2.2.1
  have hE := h.numCrossings_eq.1
  obtain ⟨hl, hg⟩ := h.isLocalMapWith hs'
  obtain ⟨⟨tf, hl'⟩, ranked⟩ := h.exists_isLocalMapWith h'
  obtain ⟨p, hp, hp'⟩ := exists_isRootBalanced_pair hN h.isReidemeisterMap.1 h'
  have inner := innerState_splitState hs' hu' e hec
  have same := fun s hs => (h.component_eq_of_ne (g' := g) hs' hu' e hec hro hN (s := s) hs).1 h'
  set u := splitState hu' e (o, fun _ => 1) with hudef
  set s₀ := splitState hu' e (o, fun _ => 0) with hs₀
  have P := isParallelBigon' hs' hf'
  have hpos := (isPositive_inr_iff hs' e hec (posIndex pos)).2 rfl
  -- the difference is killed by the unzip at the positive crossing
  have fall : ∀ v, fallMap N (splitState_update hu' e (posIndex pos) o).1
      (splitState_update hu' e (posIndex pos) o).2
        ((f'.component r u - f.component r u) v) = 0 := by
    have unzip : E'.IsStepAt (e (.inr (posIndex pos))) u
        (splitState hu' e (o, oneSmooth (posIndex pos))) :=
      ⟨fun d hd => ((splitState_update hu' e (posIndex pos) o).1 d hd).symm,
        (if_pos hpos).mpr (splitState_update hu' e (posIndex pos) o).2⟩
    have none : ∀ r', f'.component r' (splitState hu' e (o, oneSmooth (posIndex pos))) = 0 ∧
        f.component r' (splitState hu' e (o, oneSmooth (posIndex pos))) = 0 := fun r' => by
      have q : ¬(SameOuter E E' m r' (splitState hu' e (o, oneSmooth (posIndex pos))) ∧
          innerState E' m (splitState hu' e (o, oneSmooth (posIndex pos))) 0 =
            innerState E' m (splitState hu' e (o, oneSmooth (posIndex pos))) 1) := fun q => by
        rw [(inner _ _).1, (inner _ _).2] at q
        revert q
        cases pos <;> simp [posIndex, oneSmooth]
      exact ⟨(h.component_eq_zero (g' := g) q).1 h', (h.eq_zero _ _ q).1⟩
    have c₁ := sum_transition_component f' r (splitState hu' e (o, oneSmooth (posIndex pos)))
    have c₂ := sum_transition_component f r (splitState hu' e (o, oneSmooth (posIndex pos)))
    replace c₁ := c₁.trans (Finset.sum_eq_zero fun r' _ => by rw [(none r').1, LinearMap.zero_comp])
    replace c₂ := c₂.trans (Finset.sum_eq_zero fun r' _ => by rw [(none r').2, LinearMap.zero_comp])
    have c := sub_eq_zero.2 (c₁.trans c₂.symm)
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u
      (fun s _ hs => by rw [same s hs, sub_self]) fun hn => absurd (Finset.mem_univ _) hn,
      ← LinearMap.comp_sub, transition_of_step N ℤ unzip, foamMap_stepFoam_eq_fallMap hpos] at c
    intro v
    have c' := LinearMap.congr_fun c v
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.zero_apply, stepSign] at c'
    rcases Int.units_eq_one_or (∑ d ∈ Finset.univ.filter (· < e (.inr (posIndex pos))),
      ((u d : ℕ) : ℤ)).negOnePow with q | q <;> rw [q] at c'
    · rwa [Units.val_one, one_smul] at c'
    · rwa [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_eq_zero] at c'
  -- and by the map back
  have back : (g.component u r).comp (f'.component r u - f.component r u) = 0 := by
    have hq := hp.inverse h.isHomotopyInverse
    have c := (sum_component_comp_eq_id (by omega) hA hE ranked hl' hg hp' hq r).trans
      (sum_component_comp_eq_id (by omega) hA hE ranked hl hg hp hq r).symm
    rwa [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single u
      (fun s _ hs => by rw [same s hs, sub_self]) fun hn => absurd (Finset.mem_univ _) hn,
      ← LinearMap.comp_sub] at c
  have hrs₀ : SameOuter E E' m r s₀ := (hro _ _).2 rfl
  -- the map back between the resolutions without thick edges is invertible
  obtain ⟨parent, hsub, -⟩ := exists_straight hA h.sameInside_strands hs' (N := N) hrs₀ fun c =>
    (val_splitState_crossingIndex hs' hu' e hec o (fun _ => 0) c).trans rfl
  obtain ⟨V₀, hV₀, hVe⟩ := exists_traceFoam_back hsub
  obtain ⟨-, V, hV, hgV⟩ := h.identity r s₀ hrs₀ (inner _ _).1 (inner _ _).2
  have hg₀ : g.component s₀ r = (hsub.stateSpaceEquiv (N := N) (k := ℤ)).symm.toLinearMap :=
    hgV.trans ((Trace.foamMap_eq_of_isTraceFoam _ hV hV₀).trans (hVe N))
  have down := splitState_local hu' e o (step_smooth (posIndex_ne pos).symm).1 rfl
    (step_smooth (posIndex_ne pos).symm).2.1
  have unzip : E'.IsStepAt (e (.inr (posIndex pos)))
      (splitState hu' e (o, oneSmooth (negIndex pos))) s₀ :=
    ⟨fun d hd => (down.1 d hd).symm, (if_pos hpos).mpr down.2⟩
  have le : ∀ i, m ≤ (e (.inr i) : ℕ) := fun i => by
    rw [hec]
    exact Nat.le_add_right _ _
  have ha : (e (.inr 0) : ℕ) = m := by
    rw [hec]
    rfl
  rw [h.closes unzip hrs₀ (inner _ _).1 (inner _ _).2 ha (le _)
    (closesDigon_cornerDown (N := N) hs' hf' hu' e hec (negIndex pos) o),
    crossingSign_first hs' ha, foamMap_stepFoam_eq_fallMap hpos] at back
  have lower : ∀ v, fallMap N down.1 down.2 (P.cornerDown N hu' e (hec 0) (hec 1) (negIndex pos) o
      ((f'.component r u - f.component r u) v)) = 0 := fun v => by
    have b := eq_zero_of_sign_smul pos (LinearMap.congr_fun back v)
    rw [hg₀] at b
    exact (LinearEquiv.map_eq_zero_iff (hsub.stateSpaceEquiv (N := N) (k := ℤ)).symm).1 b
  have keep : KeepsOff (crossingIndex hs' 0) (crossingIndex hs' 1)
      ((f'.component r u - f.component r u) ∘ₗ g.component s₀ r) :=
    KeepsOuter.keepsOff hs' hA.symm (keepsOuter_sub hA hl' hl r u) fun γ δ q =>
      sameOuter_of_componentEntries_ne_zero hA.symm hg (x := ⟨s₀, γ⟩) (y := ⟨r, δ⟩) q
  have key := eq_zero_of_falls P hu' e (hec 0) (hec 1) (posIndex_ne pos).symm o down.1 down.2 keep
    (fun v => fall _) fun v => lower _
  refine LinearMap.ext fun v => ?_
  have k := LinearMap.congr_fun key (hsub.stateSpaceEquiv v)
  rw [LinearMap.comp_apply, hg₀, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at k
  exact sub_eq_zero.1 k

include hec hro in
-- the state spaces at the resolutions are slow to unify
set_option maxHeartbeats 1000000 in
/-- **Out of the resolution with two thick edges** a map back is the source's. -/
theorem HasSecondMatrix.component_thick_eq_back (hN : 2 ≤ N) (h : HasSecondMatrix m f g)
    (h' : IsReidemeisterMap disc g') : g'.component (splitState hu' e (o, fun _ => 1)) r =
      g.component (splitState hu' e (o, fun _ => 1)) r := by
  classical
  have hA := h.agreeOutside
  have hf' : FitsDisc E' disc m := hA.2.2.2.2.2.2.1
  have hE := h.numCrossings_eq.1
  obtain ⟨hl, hg⟩ := h.isLocalMapWith hs'
  obtain ⟨-, ranked⟩ := h.exists_isLocalMapWith h.isReidemeisterMap.1
  obtain ⟨tg, hl'⟩ := h.exists_isLocalMapWith_back h'
  obtain ⟨k, hk, hgk⟩ := h'.exists_inverse
  obtain ⟨p, hp, hp'⟩ := exists_isRootBalanced_pair hN h.isReidemeisterMap.1 hk
  have inner := innerState_splitState hs' hu' e hec
  have same := fun s hs => (h.component_eq_of_ne (f' := f) hs' hu' e hec hro hN (s := s) hs).2 h'
  set u := splitState hu' e (o, fun _ => 1) with hudef
  set s₀ := splitState hu' e (o, fun _ => 0) with hs₀
  have P := isParallelBigon' hs' hf'
  have hneg := mt (isPositive_inr_iff hs' e hec (negIndex pos)).1 (posIndex_ne pos).symm
  -- the difference kills what comes up at the negative crossing
  have rise : ∀ v, (g'.component u r - g.component u r) (riseMap N
      (splitState_update hu' e (negIndex pos) o).1 (splitState_update hu' e (negIndex pos) o).2
        v) = 0 := by
    have zip : E'.IsStepAt (e (.inr (negIndex pos)))
        (splitState hu' e (o, oneSmooth (negIndex pos))) u :=
      ⟨(splitState_update hu' e (negIndex pos) o).1,
        (if_neg hneg).mpr (splitState_update hu' e (negIndex pos) o).2⟩
    have none : ∀ r', g'.component (splitState hu' e (o, oneSmooth (negIndex pos))) r' = 0 ∧
        g.component (splitState hu' e (o, oneSmooth (negIndex pos))) r' = 0 := fun r' => by
      have q : ¬(SameOuter E E' m r' (splitState hu' e (o, oneSmooth (negIndex pos))) ∧
          innerState E' m (splitState hu' e (o, oneSmooth (negIndex pos))) 0 =
            innerState E' m (splitState hu' e (o, oneSmooth (negIndex pos))) 1) := fun q => by
        rw [(inner _ _).1, (inner _ _).2] at q
        revert q
        cases pos <;> simp [negIndex, oneSmooth]
      exact ⟨(h.component_eq_zero (f' := f) q).2 h', (h.eq_zero _ _ q).2⟩
    have c₁ := sum_transition_component g' (splitState hu' e (o, oneSmooth (negIndex pos))) r
    have c₂ := sum_transition_component g (splitState hu' e (o, oneSmooth (negIndex pos))) r
    replace c₁ := c₁.symm.trans
      (Finset.sum_eq_zero fun r' _ => by rw [(none r').1, LinearMap.comp_zero])
    replace c₂ := c₂.symm.trans
      (Finset.sum_eq_zero fun r' _ => by rw [(none r').2, LinearMap.comp_zero])
    have c := sub_eq_zero.2 (c₁.trans c₂.symm)
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u
      (fun s _ hs => by rw [same s hs, sub_self]) fun hn => absurd (Finset.mem_univ _) hn,
      ← LinearMap.sub_comp, transition_of_step N ℤ zip, foamMap_stepFoam_eq_riseMap hneg] at c
    intro v
    have c' := LinearMap.congr_fun c v
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_zsmul, stepSign] at c'
    rcases Int.units_eq_one_or (∑ d ∈ Finset.univ.filter (· < e (.inr (negIndex pos))),
      ((splitState hu' e (o, oneSmooth (negIndex pos)) d : ℕ) : ℤ)).negOnePow with q | q <;>
        rw [q] at c'
    · rwa [Units.val_one, one_smul] at c'
    · rwa [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_eq_zero] at c'
  -- and what the map there brings
  have forth : (g'.component u r - g.component u r).comp (f.component r u) = 0 := by
    have c := (sum_component_comp_eq_id (by omega) hA hE ranked hl hl' hp
        (hp'.inverse (isHomotopyInverse_symm hgk)) r).trans
      (sum_component_comp_eq_id (by omega) hA hE ranked hl hg hp
        (hp.inverse h.isHomotopyInverse) r).symm
    rwa [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single u
      (fun s _ hs => by rw [same s hs, sub_self]) fun hn => absurd (Finset.mem_univ _) hn,
      ← LinearMap.sub_comp] at c
  have hrs₀ : SameOuter E E' m r s₀ := (hro _ _).2 rfl
  -- the map there between the resolutions without thick edges is invertible
  obtain ⟨parent, hsub, -⟩ := exists_straight hA h.sameInside_strands hs' (N := N) hrs₀ fun c =>
    (val_splitState_crossingIndex hs' hu' e hec o (fun _ => 0) c).trans rfl
  obtain ⟨⟨V, hV, hfV⟩, -⟩ := h.identity r s₀ hrs₀ (inner _ _).1 (inner _ _).2
  have hf₀ : f.component r s₀ = (hsub.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap :=
    hfV.trans (Trace.foamMap_eq_of_isTraceFoam _ hV (InnerMoves.isTraceFoam_straight hsub).1)
  have up := splitState_local hu' e o (step_smooth (posIndex_ne pos)).1 rfl
    (step_smooth (posIndex_ne pos)).2.1
  have zip : E'.IsStepAt (e (.inr (negIndex pos))) s₀
      (splitState hu' e (o, oneSmooth (posIndex pos))) := ⟨up.1, (if_neg hneg).mpr up.2⟩
  have le : ∀ i, m ≤ (e (.inr i) : ℕ) := fun i => by
    rw [hec]
    exact Nat.le_add_right _ _
  have ha : (e (.inr 0) : ℕ) = m := by
    rw [hec]
    rfl
  rw [h.opens zip hrs₀ (inner _ _).1 (inner _ _).2 ha (le _)
    (opensDigon_cornerUp (N := N) hs' hf' hu' e hec (posIndex pos) o),
    crossingSign_first hs' ha, foamMap_stepFoam_eq_riseMap hneg] at forth
  have upper : ∀ v, (g'.component u r - g.component u r) (P.cornerUp N hu' e (hec 0) (hec 1)
      (posIndex pos) o (riseMap N up.1 up.2 v)) = 0 := fun v => by
    have b := LinearMap.congr_fun forth (hsub.stateSpaceEquiv.symm v)
    rw [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, neg_smul, LinearMap.zero_apply,
      neg_eq_zero] at b
    replace b := eq_zero_of_sign_smul pos b
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf₀, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at b
    exact b
  have keep : KeepsOff (crossingIndex hs' 0) (crossingIndex hs' 1)
      (f.component r s₀ ∘ₗ (g'.component u r - g.component u r)) :=
    KeepsOuter.keepsOff hs' hA.symm (fun γ δ q => sameOuter_of_componentEntries_ne_zero hA hl
      (x := ⟨r, γ⟩) (y := ⟨s₀, δ⟩) q) (keepsOuter_sub hA.symm hl' hg u r)
  have key := eq_zero_of_rises P hu' e (hec 0) (hec 1) (posIndex_ne pos) o up.1 up.2 keep
    (fun v => by rw [LinearMap.comp_apply, rise, map_zero])
    fun v => by rw [LinearMap.comp_apply, upper, map_zero]
  refine LinearMap.ext fun v => ?_
  have k := LinearMap.congr_fun key v
  rw [LinearMap.comp_apply, hf₀] at k
  exact sub_eq_zero.1 ((LinearEquiv.map_eq_zero_iff (hsub.stateSpaceEquiv (N := N) (k := ℤ))).1 k)

end Thick

/-- The states over one before the move, by their choices outside and at the bigon. -/
theorem HasSecondMatrix.exists_splitState (h : HasSecondMatrix m f g) {pos : Bool}
    (hs' : SameInside (bigon pos) E' disc 0 m) (r : E.State) :
    ∃ (e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings) (o : Fin m → Fin 2),
      (∀ c, e (.inr c) = crossingIndex hs' c) ∧ ∀ o' l,
        SameOuter E E' m r (splitState h.agreeOutside.2.2.2.2.1 e (o', l)) ↔ o' = o := by
  have hu : ∀ x, E.colour x = 1 := h.agreeOutside.2.2.2.1
  obtain ⟨hE, hE'⟩ := h.numCrossings_eq
  let eD : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings := finSumFinEquiv.trans (finCongr hE.symm)
  let e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings := finSumFinEquiv.trans (finCongr hE'.symm)
  obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hu eD).surjective r
  obtain rfl : l = Fin.elim0 := funext fun b => b.elim0
  exact ⟨e, o, fun _ => rfl, fun o' l =>
    sameOuter_iff hu h.agreeOutside.2.2.2.2.1 eD e (fun _ => rfl) (fun _ => rfl) o o' l⟩

/-- **A second move has just one map each way, the source's matrix**: between two strands that run
the same way and a bigon in their place, the maps of a move in this disc are the source's matrices
and no others. -/
theorem HasSecondMatrix.isReidemeisterMap_iff (hN : 2 ≤ N) (h : HasSecondMatrix m f g) :
    (IsReidemeisterMap disc f' ↔ f' = f) ∧ (IsReidemeisterMap disc g' ↔ g' = g) := by
  classical
  obtain ⟨hf, hg⟩ := h.isReidemeisterMap
  obtain ⟨pos, hs'⟩ := h.sameInside_bigon
  refine ⟨⟨fun h' => eq_of_component fun r s => ?_, fun e => e ▸ hf⟩,
    fun h' => eq_of_component fun s r => ?_, fun e => e ▸ hg⟩ <;>
  obtain ⟨e, o, hec, hro⟩ := h.exists_splitState hs' r <;>
  by_cases hs : s = splitState h.agreeOutside.2.2.2.2.1 e (o, fun _ => 1)
  · exact hs ▸ h.component_thick_eq hs' _ e hec hro hN h'
  · exact (h.component_eq_of_ne (g' := g) hs' _ e hec hro hN hs).1 h'
  · exact hs ▸ h.component_thick_eq_back hs' _ e hec hro hN h'
  · exact (h.component_eq_of_ne (f' := f) hs' _ e hec hro hN hs).2 h'

end Exact

end FoamCat
