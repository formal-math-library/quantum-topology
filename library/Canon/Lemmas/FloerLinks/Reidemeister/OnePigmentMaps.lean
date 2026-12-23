/-
Chain maps with one pigment.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.OnePigmentSteps
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces
import Canon.Lemmas.FoamCategories.CrossinglessChains
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComponentHomotopy

/-!
# Chain maps with one pigment

With one pigment a resolution with a thick rung has no states, so the complex of an uncoloured
diagram is the state space of its oriented resolution.  So two isomorphisms of these state spaces
that keep degrees, inverse to one another, are a homotopy equivalence, and they are maps of pieces
if, between the oriented resolutions, they are sums of pieces that also fit every choice outside.

* `FloerLinks.OnePigment.subsingleton_stateSpace`: the other resolutions have no states.
* `FloerLinks.OnePigment.exists_isHomotopyInverse_of_inverse`: the equivalence.
* `FloerLinks.OnePigment.exists_tangleMaps`: the maps made of pieces.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' : DrawnDiagram}

/-- A resolution with a thick rung has no states. -/
theorem subsingleton_stateSpace (hD : D.IsUncoloured) {r : D.State} {c : Fin D.numCrossings}
    (h : (r c : ℕ) ≠ 0) : Subsingleton (StateSpace 1 ℤ (D.resolution r)) := by
  have h2 : (r c : ℕ) < 2 := by
    have := (r c).2
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _] at this
    omega
  have hth : D.pieceThickness r (.inr (c, 2)) = 2 := by
    rw [pieceThickness_ladder hD, show (r c : ℕ) = 1 by omega]
    rfl
  obtain ⟨e, he⟩ := D.exists_pieceAt (r := r) (x := .inr (c, 2)) (by omega)
  refine Crossingless.subsingleton_stateSpace 1 ℤ (Γ := D.resolution r) e ?_
  show 1 < D.pieceThickness r (D.pieceAt r e)
  rw [he, hth]
  norm_num

/-- The oriented resolution has thickness one. -/
theorem thickness_resolution_zero (hD : D.IsUncoloured) (e) :
    (D.resolution fun _ => 0).thickness e = 1 := by
  have hne := D.pieceThickness_pieceAt (fun _ => 0) e
  show D.pieceThickness (fun _ => 0) (D.pieceAt (fun _ => 0) e) = 1
  revert hne
  rcases D.pieceAt (fun _ => 0) e with x | ⟨c, x⟩
  · simp only [pieceThickness, Sum.elim_inl]
    split_ifs <;> simp [hD x]
  · rw [pieceThickness_ladder hD]
    simp only [Fin.val_zero]
    revert x
    decide

/-- The oriented resolution is in homological degree zero. -/
theorem stateDegree_zero : D.stateDegree (fun _ => 0) = 0 := by
  simp [stateDegree]

/-- The oriented resolution is not shifted. -/
theorem stateShift_zero (hD : D.IsUncoloured) : D.stateShift 1 (fun _ => 0) = 0 := by
  simp [stateShift, baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]

/-- A state other than the oriented one has a thick rung. -/
theorem subsingleton_of_ne (hD : D.IsUncoloured) {r : D.State} (h : r ≠ fun _ => 0) :
    Subsingleton (StateSpace 1 ℤ (D.resolution r)) := by
  obtain ⟨c, hc⟩ : ∃ c, r c ≠ 0 := Function.ne_iff.1 h
  exact subsingleton_stateSpace hD fun e => hc (Fin.ext e)

/-- The differentials vanish. -/
theorem differential_eq_zero (hD : D.IsUncoloured) (i i' : ℤ) :
    D.differential 1 ℤ i i' = 0 := by
  by_cases hi : i' = i + 1
  · subst hi
    refine LinearMap.ext fun x => funext fun r' => ?_
    by_cases hr' : r'.1 = fun _ => 0
    · have hi : i + 1 = 0 := by rw [← r'.2, hr', stateDegree_zero]
      have : ∀ r : {r : D.State // D.stateDegree r = i}, x r = 0 := fun r => by
        have := subsingleton_of_ne hD (r := r.1) fun e => by
          have := r.2
          rw [e, stateDegree_zero] at this
          omega
        exact Subsingleton.elim _ _
      rw [show x = 0 from funext this, map_zero, LinearMap.zero_apply]
    · have := subsingleton_of_ne hD hr'
      exact Subsingleton.elim _ _
  · exact D.differential_eq_zero 1 ℤ hi

open Classical in
/-- The map of the oriented resolutions, between all states. -/
noncomputable def zeroComponent
    (φ : StateSpace 1 ℤ (D.resolution fun _ => 0) →ₗ[SymPoly 1 ℤ]
      StateSpace 1 ℤ (D'.resolution fun _ => 0)) (r : D.State) (r' : D'.State) :
    StateSpace 1 ℤ (D.resolution r) →ₗ[SymPoly 1 ℤ] StateSpace 1 ℤ (D'.resolution r') :=
  if h : r = (fun _ => 0) ∧ r' = (fun _ => 0) then by
    obtain ⟨rfl, rfl⟩ := h
    exact φ
  else 0

variable {φ : StateSpace 1 ℤ (D.resolution fun _ => 0) →ₗ[SymPoly 1 ℤ]
  StateSpace 1 ℤ (D'.resolution fun _ => 0)}

/-- Its value between the oriented resolutions. -/
theorem zeroComponent_zero : zeroComponent φ (fun _ => 0) (fun _ => 0) = φ := by
  rw [zeroComponent, dif_pos ⟨rfl, rfl⟩]

/-- Only the oriented state goes into a component of the image. -/
theorem componentMap_zero_apply (hD : D.IsUncoloured) {i : ℤ} (x : D.Chain 1 ℤ i)
    (r' : {r : D'.State // D'.stateDegree r = i}) (hi : i = 0) :
    componentMap (zeroComponent φ) i i x r' =
      zeroComponent φ (fun _ => 0) r'.1 (x ⟨fun _ => 0, by rw [stateDegree_zero, hi]⟩) := by
  rw [componentMap_apply]
  refine Fintype.sum_eq_single (f := fun r : {r : D.State // D.stateDegree r = i} =>
    zeroComponent φ r.1 r'.1 (x r)) ⟨fun _ => 0, by rw [stateDegree_zero, hi]⟩ fun r hr => ?_
  have := subsingleton_of_ne hD (r := r.1) fun e => hr (Subtype.ext e)
  rw [Subsingleton.elim (x r) 0, map_zero]

/-- A map of the oriented resolutions that keeps degrees is a chain map. -/
theorem exists_gradedChainMap (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hφ : ∀ j, ∀ x ∈ StateSpace.part 1 ℤ (D.resolution fun _ => 0) j,
      φ x ∈ StateSpace.part 1 ℤ (D'.resolution fun _ => 0) j) :
    ∃ F : GradedChainMap 1 D D' 0, F.toFun = (fun i => componentMap (zeroComponent φ) i i) ∧
      F.component (fun _ => 0) (fun _ => 0) = φ := by
  refine ⟨⟨fun i => componentMap (zeroComponent φ) i i, fun i i' => ?_, fun i j x hx r' _ => ?_⟩,
    rfl, ?_⟩
  · rw [differential_eq_zero hD, differential_eq_zero hD', LinearMap.zero_comp, LinearMap.comp_zero]
  · by_cases hr' : r'.1 = fun _ => 0
    · have hi : i = 0 := by rw [← r'.2, hr', stateDegree_zero]
      rw [componentMap_zero_apply hD x r' hi]
      obtain ⟨r', hr⟩ := r'
      obtain rfl : r' = fun _ => 0 := hr'
      rw [zeroComponent_zero, SetLike.mem_coe]
      have h₀ : D.stateDegree (fun _ => 0) = i := by rw [stateDegree_zero, hi]
      have hx' := Submodule.mem_pi.1 hx ⟨fun _ => 0, h₀⟩ (Set.mem_univ _)
      dsimp only at hx' ⊢
      rw [add_zero, stateShift_zero hD']
      rw [stateShift_zero hD] at hx'
      exact hφ _ _ hx'
    · have := subsingleton_of_ne hD' hr'
      rw [Subsingleton.elim (componentMap _ i i x r') 0]
      exact zero_mem _
  · have h : D'.stateDegree (fun _ => 0) = D.stateDegree (fun _ => 0) :=
      stateDegree_zero.trans stateDegree_zero.symm
    rw [GradedChainMap.component, dif_pos h]
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    rw [componentMap_zero_apply hD _ ⟨fun _ => 0, h⟩ stateDegree_zero, zeroComponent_zero]
    simp

variable {ψ : StateSpace 1 ℤ (D'.resolution fun _ => 0) →ₗ[SymPoly 1 ℤ]
  StateSpace 1 ℤ (D.resolution fun _ => 0)}

/-- A map of the oriented resolutions and one back that undo it give the identity of the chains. -/
theorem comp_componentMap (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (h : ψ.comp φ = LinearMap.id) (i : ℤ) :
    (componentMap (zeroComponent ψ) i i).comp (componentMap (zeroComponent φ) i i) =
      LinearMap.id := by
  refine LinearMap.ext fun x => funext fun r => ?_
  by_cases hr : r.1 = fun _ => 0
  · have hi : i = 0 := by rw [← r.2, hr, stateDegree_zero]
    rw [LinearMap.comp_apply, componentMap_zero_apply hD' _ r hi,
      componentMap_zero_apply hD _ _ hi]
    obtain ⟨r, hr₀⟩ := r
    obtain rfl : r = fun _ => 0 := hr
    rw [zeroComponent_zero, zeroComponent_zero]
    exact LinearMap.congr_fun h _
  · have := subsingleton_of_ne hD hr
    exact Subsingleton.elim _ _

/-- **Inverse maps of the oriented resolutions give an equivalence.** -/
theorem exists_isHomotopyInverse_of_inverse (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hφ : ∀ j, ∀ x ∈ StateSpace.part 1 ℤ (D.resolution fun _ => 0) j,
      φ x ∈ StateSpace.part 1 ℤ (D'.resolution fun _ => 0) j)
    (hψ : ∀ j, ∀ x ∈ StateSpace.part 1 ℤ (D'.resolution fun _ => 0) j,
      ψ x ∈ StateSpace.part 1 ℤ (D.resolution fun _ => 0) j)
    (h : ψ.comp φ = LinearMap.id) (h' : φ.comp ψ = LinearMap.id) :
    ∃ (F : GradedChainMap 1 D D' 0) (G : GradedChainMap 1 D' D 0), F.IsHomotopyInverse G ∧
      F.component (fun _ => 0) (fun _ => 0) = φ ∧ G.component (fun _ => 0) (fun _ => 0) = ψ := by
  obtain ⟨F, hF, hFc⟩ := exists_gradedChainMap hD hD' hφ
  obtain ⟨G, hG, hGc⟩ := exists_gradedChainMap hD' hD hψ
  refine ⟨F, G, ⟨?_, ?_⟩, hFc, hGc⟩ <;>
    refine ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ _ => zero_mem _, fun i => ?_⟩ <;>
    rw [hF, hG]
  · simp [comp_componentMap hD hD' h i]
  · simp [comp_componentMap hD' hD h' i]

variable {U : Set (ℝ × ℝ)} {m : ℕ}

open Classical in
/-- The pieces between the choices oriented in the disc, and none otherwise. -/
noncomputable def zeroTerms (L : List (LocalTerm 1)) : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm 1) :=
  fun a b => if (∀ i, a i = 0) ∧ ∀ i, b i = 0 then L else []

/-- Their value between such choices. -/
theorem zeroTerms_of_zero (L : List (LocalTerm 1)) {a b : ℕ → ℕ} (ha : ∀ i, a i = 0)
    (hb : ∀ i, b i = 0) : zeroTerms L a b = L :=
  if_pos ⟨ha, hb⟩

/-- The inner choices of the oriented state. -/
theorem innerState_zero (i : ℕ) : innerState D m (fun _ => 0) i = 0 := by
  simp [innerState]

/-- Outside the disc and oriented inside, a state is determined by what it goes with. -/
theorem eq_of_sameOuter (hm : m ≤ D.numCrossings) {r : D.State} {r' r'' : D'.State}
    (ho : SameOuter D D' m r r') (ho' : SameOuter D D' m r r'')
    (hi : ∀ i, innerState D' m r' i = 0) (hi' : ∀ i, innerState D' m r'' i = 0) :
    r' = r'' := by
  funext c
  refine Fin.ext ?_
  by_cases hc : (c : ℕ) < m
  · exact (ho ⟨c, by omega⟩ c rfl hc).symm.trans (ho' ⟨c, by omega⟩ c rfl hc)
  · have h := hi ((c : ℕ) - m)
    have h' := hi' ((c : ℕ) - m)
    rw [innerState, dif_pos (by omega)] at h h'
    rw [show c = (⟨m + ((c : ℕ) - m), by omega⟩ : Fin D'.numCrossings) from
      Fin.ext (by simp only; omega), h, h']

/-- A map with the given part between the oriented resolutions is made of given pieces, if these fit
every choice and give that part. -/
theorem isLocalMapWith_of_component (hA : AgreeOutside D D' U m)
    {t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm 1)}
    (hreal : ∀ r r', SameOuter D D' m r r' → ∃ χ : StateSpace 1 ℤ (D.resolution r) →ₗ[SymPoly 1 ℤ]
      StateSpace 1 ℤ (D'.resolution r'), IsPieceSum U (t (innerState D m r) (innerState D' m r')) χ)
    (hφ : IsPieceSum U (t 0 0) φ) {F : GradedChainMap 1 D D' 0}
    (hF : F.component (fun _ => 0) (fun _ => 0) = φ) : IsLocalMapWith U m t F := by
  have trivialMaps : ∀ r r', ¬(r = (fun _ => 0) ∧ r' = (fun _ => 0)) →
      ∀ χ χ' : StateSpace 1 ℤ (D.resolution r) →ₗ[SymPoly 1 ℤ]
        StateSpace 1 ℤ (D'.resolution r'), χ = χ' := fun r r' h χ χ' => by
    by_cases hr : r = fun _ => 0
    · have := subsingleton_of_ne hA.2.2.2.2.1 fun e => h ⟨hr, e⟩
      exact LinearMap.ext fun x => Subsingleton.elim _ _
    · have := subsingleton_of_ne hA.2.2.2.1 hr
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  refine fun r r' => ⟨fun h => trivialMaps r r' (fun e => h fun c c' _ _ => by
    rw [e.1, e.2]; rfl) _ _, fun h => ?_⟩
  by_cases h₀ : r = (fun _ => 0) ∧ r' = fun _ => 0
  · obtain ⟨rfl, rfl⟩ := h₀
    rw [show innerState D m (fun _ => 0) = 0 from funext innerState_zero,
      show innerState D' m (fun _ => 0) = 0 from funext innerState_zero, hF]
    exact hφ.2
  · obtain ⟨χ, -, W, hW, hχ⟩ := hreal r r' h
    exact ⟨W, hW, (trivialMaps r r' h₀ _ _).trans hχ⟩

/-- A map with the given part between the oriented resolutions is made of the pieces of that
part, if these fit every choice outside. -/
theorem isLocalMapWith_zeroTerms (hA : AgreeOutside D D' U m) {L : List (LocalTerm 1)}
    (hreal : ∀ r r', (∀ i, innerState D m r i = 0) → (∀ i, innerState D' m r' i = 0) →
      SameOuter D D' m r r' → ∃ χ : StateSpace 1 ℤ (D.resolution r) →ₗ[SymPoly 1 ℤ]
        StateSpace 1 ℤ (D'.resolution r'), IsPieceSum U L χ)
    (hφ : IsPieceSum U L φ) {F : GradedChainMap 1 D D' 0}
    (hF : F.component (fun _ => 0) (fun _ => 0) = φ) :
    IsLocalMapWith U m (zeroTerms L) F := by
  refine isLocalMapWith_of_component hA (fun r r' h => ?_)
    (by rwa [zeroTerms_of_zero (a := 0) (b := 0) L (fun _ => rfl) fun _ => rfl]) hF
  by_cases hz : (∀ i, innerState D m r i = 0) ∧ ∀ i, innerState D' m r' i = 0
  · rw [zeroTerms_of_zero L hz.1 hz.2]
    exact hreal r r' hz.1 hz.2 h
  · rw [zeroTerms, if_neg hz]
    exact ⟨0, IsPieceSum.nil⟩

/-- **The maps made of pieces.**  Pieces that fit every choice outside and between the oriented
resolutions give maps inverse to one another that keep degrees are inverse equivalences. -/
theorem exists_tangleMaps (hA : AgreeOutside D D' U m) (hA' : AgreeOutside D' D U m)
    {L L' : List (LocalTerm 1)}
    (hreal : ∀ r r', (∀ i, innerState D m r i = 0) → (∀ i, innerState D' m r' i = 0) →
      SameOuter D D' m r r' → ∃ χ : StateSpace 1 ℤ (D.resolution r) →ₗ[SymPoly 1 ℤ]
        StateSpace 1 ℤ (D'.resolution r'), IsPieceSum U L χ)
    (hreal' : ∀ r r', (∀ i, innerState D' m r i = 0) → (∀ i, innerState D m r' i = 0) →
      SameOuter D' D m r r' → ∃ χ : StateSpace 1 ℤ (D'.resolution r) →ₗ[SymPoly 1 ℤ]
        StateSpace 1 ℤ (D.resolution r'), IsPieceSum U L' χ)
    (hL : IsPieceSum U L φ) (hL' : IsPieceSum U L' ψ)
    (hφ : ∀ j, ∀ x ∈ StateSpace.part 1 ℤ (D.resolution fun _ => 0) j,
      φ x ∈ StateSpace.part 1 ℤ (D'.resolution fun _ => 0) j)
    (hψ : ∀ j, ∀ x ∈ StateSpace.part 1 ℤ (D'.resolution fun _ => 0) j,
      ψ x ∈ StateSpace.part 1 ℤ (D.resolution fun _ => 0) j)
    (h : ψ.comp φ = LinearMap.id) (h' : φ.comp ψ = LinearMap.id) :
    ∃ (F : GradedChainMap 1 D D' 0) (G : GradedChainMap 1 D' D 0),
      IsLocalMapWith U m (zeroTerms L) F ∧ IsLocalMapWith U m (zeroTerms L') G ∧
        F.IsHomotopyInverse G := by
  obtain ⟨F, G, hFG, hF, hG⟩ :=
    exists_isHomotopyInverse_of_inverse hA.2.2.2.1 hA.2.2.2.2.1 hφ hψ h h'
  exact ⟨F, G, isLocalMapWith_zeroTerms hA hreal hL hF,
    isLocalMapWith_zeroTerms hA' hreal' hL' hG, hFG⟩

end FloerLinks.OnePigment
