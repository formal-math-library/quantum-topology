/-
The maps of an isotopy that carries a pair of crossings and its switched twin.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.TraceColours
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.TwinPart
import Canon.Lemmas.FurtherProofs.LasagnaBraid.IsotopyParts

/-!
# Isotopies that carry twins

The entries of the map of an isotopy do not vanish exactly at matched coloured resolutions.  So
their matrix has an inverse, the map keeps the pigments at the ends of every crossing, and its
part at every pair is split.  With the switched diagrams it has one part at every choice of a pair
of opposite signs, so it has twin shape.

* `KhovanovStudies.LasagnaBraid.cut_comp_twinPart`: maps with the same components have one part.
* `KhovanovStudies.LasagnaBraid.keepsEnds_of_isTracingMap`: the ends are kept.
* `KhovanovStudies.LasagnaBraid.IsSplitPart.of_inverse`: monomial parts of invertible maps are split.
* `KhovanovStudies.LasagnaBraid.hasTwinShape_of_isTracingMap`: **twin shape.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat FloerLinks FloerLinks.Sweep
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D D' : DrawnDiagram}

/-- Equal maps between equal webs, applied. -/
theorem spaceCast_of_heq {Γ Γ' Δ Δ' : PlaneWeb} (e : Δ = Γ) (e' : Δ' = Γ')
    {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    {χ : StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ'} (h : HEq χ φ)
    (v : StateSpace N ℤ Γ) : χ (spaceCast e v) = spaceCast e' (φ v) := by
  subst e e'
  obtain rfl := eq_of_heq h
  rfl

variable {E E' : DrawnDiagram} {S : Set D.State} {S' : Set D'.State} {Q : Set E.State}
  {Q' : Set E'.State}

/-- Between parts with the same resolutions, maps with proportional components have proportional
parts. -/
theorem gate_comp_webPart (τ : D.State ≃ E.State) (τ' : D'.State ≃ E'.State)
    {hres : ∀ r, E.resolution (τ r) = D.resolution r}
    {hres' : ∀ r, E'.resolution (τ' r) = D'.resolution r}
    {hdeg : ∀ r ∈ S, E.stateDegree (τ r) = D.stateDegree r}
    {hdeg' : ∀ r ∈ S', E'.stateDegree (τ' r) = D'.stateDegree r}
    (hS : ∀ r, τ r ∈ Q ↔ r ∈ S) (hS' : ∀ r, τ' r ∈ Q' ↔ r ∈ S')
    (f : GradedChainMap N D D' 0) (g : GradedChainMap N E E' 0) (z : ℤ)
    (hcomp : ∀ r ∈ S, ∀ s ∈ S', ∀ v : StateSpace N ℤ (D.resolution r),
      g.component (τ r) (τ' s) (spaceCast (hres r) v) =
        z • spaceCast (hres' s) (f.component r s v)) (i : ℤ) :
    z • (webChain τ' hres' hdeg' i).comp
        ((gate D' S' i).comp ((f.toFun i).comp (gate D S i))) =
      ((gate E' Q' i).comp ((g.toFun i).comp (gate E Q i))).comp (webChain τ hres hdeg i) :=
  LinearMap.pi_ext fun r v => funext fun s => by
  classical
  obtain ⟨s, hsd⟩ := s
  obtain ⟨t, rfl⟩ := τ'.surjective s
  obtain ⟨r, hr⟩ := r
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply]
  by_cases ht : t ∈ S'
  swap
  · rw [webChain_apply_of_notMem _ ht, smul_zero, gate_apply, if_neg fun h => ht ((hS' t).1 h)]
  have htd : D'.stateDegree t = i := (hdeg' t ht).symm.trans hsd
  rw [webChain_apply_of_mem _ ht htd, gate_apply, gate_apply, if_pos ht, if_pos ((hS' t).2 ht)]
  by_cases hrS : r ∈ S
  · rw [webChain_single hrS, gate_single, if_pos hrS, gate_single, if_pos ((hS r).2 hrS),
      ← component_apply f hr htd v, ← component_apply g _ hsd]
    exact (hcomp r hrS t ht v).symm
  · rw [webChain_single_of_notMem hrS, gate_single, if_neg hrS, map_zero, map_zero, map_zero,
      Pi.zero_apply, Pi.zero_apply, map_zero, smul_zero]

/-- The switched states of a choice of the pair are those of the choice. -/
theorem switchState_mem_iff {x y : Fin D.numCrossings} {b : ℕ} (r : D.State) :
    switchState D {x, y} r ∈ pairStates (switchAt D {x, y}) x y b ↔ r ∈ pairStates D x y b :=
  Iff.rfl

/-- **Maps with the same components have one part.** -/
theorem cut_comp_twinPart {x y : Fin D.numCrossings} {x' y' : Fin D'.numCrossings}
    (h : IsSignedPair D x y) (h' : IsSignedPair D' x' y') {f : GradedChainMap N D D' 0}
    {g : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    (hf : IsPairMonotone x y x' y' f)
    (hg : IsPairMonotone (D := switchAt D {x, y}) (D' := switchAt D' {x', y'}) x y x' y' g)
    {b : ℕ} (hcomp : ∀ r ∈ pairStates D x y b, ∀ s ∈ pairStates D' x' y' b,
      ∀ v : StateSpace N ℤ (D.resolution r),
        g.component (switchState D {x, y} r) (switchState D' {x', y'} s)
            (spaceCast (resolution_twin r) v) =
          spaceCast (resolution_twin s) (f.component r s v)) (i : ℤ) :
    ((hf.cut b).comp (twinPart N h' b)).toFun i = ((twinPart N h b).comp (hg.cut b)).toFun i :=
  (one_zsmul _).symm.trans <| gate_comp_webPart (E := switchAt D {x, y})
    (E' := switchAt D' {x', y'})
    (switchState D {x, y}) (switchState D' {x', y'}) (hres := @resolution_twin D x y)
    (hres' := @resolution_twin D' x' y') (hdeg := fun _ hr => stateDegree_twin h hr)
    (hdeg' := fun _ hr => stateDegree_twin h' hr) (@switchState_mem_iff D x y b)
    (@switchState_mem_iff D' x' y' b) f g 1
    (fun r hr s hs v => (hcomp r hr s hs v).trans (one_zsmul _).symm) i

/-- The entries of the gate. -/
theorem gateEntries_apply (P : Set D.State) [DecidablePred (· ∈ P)] (u w : Coloured N D) :
    gateEntries N D P u w = if u = w ∧ u.1 ∈ P then 1 else 0 := by
  classical
  simp only [gateEntries, familyEntries, chainEntries_gate, true_and]
  rcases eq_or_ne u w with rfl | huw <;> simp [*]

open Classical in
/-- **The part of an invertible matrix between matched sets is split.** -/
theorem IsSplitPart.of_inverse {P : Set D.State} {P' : Set D'.State} {f : GradedChainMap N D D' 0}
    {u : PartMap N D D' P P' 0}
    (hu : ∀ i, u.toFun i = (gate D' P' i).comp ((f.toFun i).comp (gate D P i)))
    {T : Matrix (Coloured N D') (Coloured N D) (RatFunInt N)}
    (hMT : componentEntries f * T = 1) (hTM : T * componentEntries f = 1)
    (hP : ∀ a w, componentEntries f a w ≠ 0 → (a.1 ∈ P ↔ w.1 ∈ P')) : IsSplitPart u := by
  set M := componentEntries f
  set G := gateEntries N D P
  set G' := gateEntries N D' P'
  set S := ∑ c, stepEntries N D c
  set S' := ∑ c, stepEntries N D' c
  have hGM : G * M = M * G' := by
    ext a w
    simp only [G, G', Matrix.mul_apply, gateEntries_apply, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hne : M a w = 0
    · simp [hne]
    · exact if_congr (hP a w hne) rfl rfl
  have hTG : T * G = G' * T := by
    calc T * G = T * (G * M) * T := by simp only [Matrix.mul_assoc, hMT, Matrix.mul_one]
      _ = G' * T := by rw [hGM, ← Matrix.mul_assoc T M G', hTM, Matrix.one_mul]
  have hTS : T * S = S' * T := by
    calc T * S = T * (S * M) * T := by simp only [Matrix.mul_assoc, hMT, Matrix.mul_one]
      _ = S' * T := by
        rw [← componentEntries_comm, ← Matrix.mul_assoc T M S', hTM, Matrix.one_mul]
  have hGG : G * G = G := by
    ext a w
    simp only [G, Matrix.mul_apply, gateEntries_apply, ite_mul, one_mul, zero_mul, ite_and,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> rfl
  refine ⟨T, 0, ?_, ?_⟩
  · show T * (G * S * G) = G' * S' * G' * T
    calc T * (G * S * G) = G' * (T * S) * G := by simp only [← Matrix.mul_assoc, hTG]
      _ = G' * S' * (T * G) := by rw [hTS]; simp only [Matrix.mul_assoc]
      _ = G' * S' * G' * T := by rw [hTG]; simp only [Matrix.mul_assoc]
  · rw [familyEntries_cut f u hu, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
    calc G * M * G' * T = G * M * (T * G) := by rw [hTG, Matrix.mul_assoc]
      _ = G * (M * T) * G := by simp only [Matrix.mul_assoc]
      _ = G := by rw [hMT, Matrix.mul_one, hGG]

variable {ψ : PlaneIsotopy} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {F : GradedChainMap N D D' 0}

/-- **The entries of an isotopy map** do not vanish exactly at matched coloured resolutions. -/
theorem componentEntries_ne_zero_iff_of_isTracingMap (hF : IsTracingMap ψ σ F)
    (u : Coloured N D) (w : Coloured N D') :
    componentEntries F u w ≠ 0 ↔ IsMatched ψ σ u w := by
  obtain ⟨hD, hD', hc, hcomp⟩ := hF
  by_cases hs : ∀ c, (u.1 c : ℕ) = w.1 (σ c)
  swap
  · exact iff_of_false (fun h => component_ne_zero h ((hcomp u.1 w.1).1 (not_forall.1 hs)))
      fun h => hs h.1
  obtain ⟨W, hW, he⟩ := (hcomp u.1 w.1).2 hs
  rw [componentEntries, he, mapEntries_zsmul, mapEntries_foamMap]
  have hsign : ((renumberSign σ u.1 : ℤ) : RatFunInt N) ≠ 0 := by
    rw [Int.cast_ne_zero]
    exact Units.ne_zero _
  show renumberSign σ u.1 • colourMatrix N W u.2.1 w.2.1 ≠ 0 ↔ _
  rw [zsmul_eq_mul, mul_ne_zero_iff]
  exact (and_iff_right hsign).trans (colourMatrix_ne_zero_iff hc hD hD' hs hW u.2 w.2)

/-- An isotopy map keeps the pigments at the ends of each crossing. -/
theorem keepsEnds_of_isTracingMap (hF : IsTracingMap ψ σ F) (y : Fin D.numCrossings) :
    KeepsEnds y (σ y) F := fun u w hne _ hk =>
  ((componentEntries_ne_zero_iff_of_isTracingMap hF u w).1 hne).pigments_end hF.2.2.1 hF.1 hF.2.1
    y hk

open Classical in
/-- **The matrix of an isotopy map has an inverse.** -/
theorem exists_inverse_of_isTracingMap (hF : IsTracingMap ψ σ F) :
    ∃ T : Matrix (Coloured N D') (Coloured N D) (RatFunInt N),
      componentEntries F * T = 1 ∧ T * componentEntries F = 1 := by
  obtain ⟨hD, hD', hc, hcomp⟩ := id hF
  have hiff := componentEntries_ne_zero_iff_of_isTracingMap hF
  have hright : ∀ u : Coloured N D, ∃ w, IsMatched ψ σ u w := fun u => by
    have hlt : ∀ c', (u.1 (σ.symm c') : ℕ) < min (D'.leftColour c') (D'.rightColour c') + 1 :=
      fun c' => by
      have := choice_le_one hD u.1 (σ.symm c')
      simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD' _]
      omega
    let s : D'.State := fun c' => ⟨u.1 (σ.symm c'), hlt c'⟩
    have hs : ∀ c, (u.1 c : ℕ) = s (σ c) := fun c =>
      show (u.1 c : ℕ) = u.1 (σ.symm (σ c)) by rw [σ.symm_apply_apply]
    obtain ⟨W, hW, -⟩ := (hcomp u.1 s).2 hs
    let Y := TraceMatching.spreadColouring (Trace.polyhedron_of_isTraceFoam ψ hW)
      (Finset.mem_filter.1 u.2.2).2
    exact ⟨⟨s, W.topPigments Y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      W.isColouring_topPigments Y⟩⟩, isMatched_of_colouring hD hs hW Y
        (TraceMatching.bottomPigments_spreadColouring _ _) rfl⟩
  choose e he using hright
  refine ⟨Matrix.of fun w u => (componentEntries F u w)⁻¹, ?_, ?_⟩
  · ext u u'
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (e u) (fun w _ hw => ?_) (by simp)]
    · by_cases huu : u = u'
      · subst huu
        rw [Matrix.one_apply_eq, mul_inv_cancel₀ ((hiff u _).2 (he u))]
      · rw [Matrix.one_apply_ne huu, mul_eq_zero_of_right]
        rw [inv_eq_zero]
        by_contra hne
        exact huu (((he u).unique hc hD hD' ((hiff u' _).1 hne)).2 rfl)
    · refine mul_eq_zero_of_left (not_not.1 fun hne => hw ?_) _
      exact (((hiff u w).1 hne).unique hc hD hD' (he u)).1 rfl
  · ext w w'
    obtain ⟨u, hu⟩ := exists_matched_left hc hD hD' w
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single u (fun v _ hv => ?_) (by simp)]
    · by_cases hww : w = w'
      · subst hww
        rw [Matrix.one_apply_eq, inv_mul_cancel₀ ((hiff u _).2 hu)]
      · rw [Matrix.one_apply_ne hww, mul_eq_zero_of_right]
        by_contra hne
        exact hww ((hu.unique hc hD hD' ((hiff u w').1 hne)).1 rfl)
    · refine mul_eq_zero_of_left (inv_eq_zero.2 (not_not.1 fun hne => hv ?_)) _
      exact (((hiff v w).1 hne).unique hc hD hD' hu).2 rfl

/-- **Twin shape of the maps of an isotopy.** -/
theorem hasTwinShape_of_isTracingMap {x y : Fin D.numCrossings} (h : IsSignedPair D x y)
    {G : GradedChainMap N (switchAt D {x, y}) (switchAt D' {σ x, σ y}) 0}
    (hF : IsTracingMap ψ σ F)
    (hG : IsTracingMap (D := switchAt D {x, y}) (D' := switchAt D' {σ x, σ y}) ψ σ G) :
    HasTwinShape x y (σ x) (σ y) F G := by
  have h' : IsSignedPair D' (σ x) (σ y) :=
    ⟨hF.2.1, σ.injective.ne h.ne, by
      rw [crossingSign_eq_of_isTracingMap hF, crossingSign_eq_of_isTracingMap hF, h.sign]⟩
  have hf := isPairMonotone_of_isTracingMap hF x y
  have hg := isPairMonotone_of_isTracingMap (D := switchAt D {x, y})
    (D' := switchAt D' {σ x, σ y}) hG x y
  have heq : ∀ b i, ((hf.cut b).comp (twinPart N h' b)).toFun i =
      ((twinPart N h b).comp (hg.cut b)).toFun i := fun b i =>
    cut_comp_twinPart h h' hf hg (fun r _ s _ v => spaceCast_of_heq (resolution_twin r)
      (resolution_twin s) (component_switchAt_of_isTracingMap hF hG r s) v) i
  obtain ⟨T, hMT, hTM⟩ := exists_inverse_of_isTracingMap hF
  refine ⟨h, h', F, G, hf, hg, .refl F, .refl G, keepsEnds_of_isTracingMap hF y,
    keepsEnds_of_isTracingMap (D := switchAt D {x, y}) (D' := switchAt D' {σ x, σ y}) hG y,
    ⟨1, .of_eq fun i => by rw [PartMap.zsmul_toFun, one_smul, heq 1 i]⟩, .of_eq (heq 0),
    .of_inverse (f := F) (fun i => rfl) hMT hTM fun a w hne => ?_⟩
  have hs := ((componentEntries_ne_zero_iff_of_isTracingMap hF a w).1 hne).1
  show (a.1 x : ℕ) = 0 ∧ (a.1 y : ℕ) = 0 ↔ (w.1 (σ x) : ℕ) = 0 ∧ (w.1 (σ y) : ℕ) = 0
  rw [hs x, hs y]

end KhovanovStudies.LasagnaBraid

end
