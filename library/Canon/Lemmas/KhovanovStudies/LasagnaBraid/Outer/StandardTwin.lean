/-
Twin second moves at a standard parallel bigon.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.BigonComponents
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.BigonTwin
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.MoveTwin
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.MovedTwin
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.SwitchedCorners
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.BigonModel

/-!
# Twin moves at a standard bigon

The maps of a second move at the standard parallel bigon and of the move at the bigon with the
other strand on top are twins at the two crossings.  Where both are smoothed the two maps are
one straight map, and where both are thick the two corrections differ by a sign alone, as the two
corners of a bigon agree.

* `KhovanovStudies.LasagnaBraid.gate_toFun_inverse`: maps with inverse components through a part.
* `KhovanovStudies.LasagnaBraid.cornerUp_twin`, `KhovanovStudies.LasagnaBraid.cornerDown_twin`: the
  corrections of twins.
* `KhovanovStudies.LasagnaBraid.exists_isTwinMove_bigon`: **the twins at a standard bigon.**
* `KhovanovStudies.LasagnaBraid.exists_isTwinMove`: **the twins at a placed bigon.**
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep FoamCat.StandardBigon
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ}

/-- Subdivisions into equal webs along the same segments have one isomorphism. -/
theorem stateSpaceEquiv_spaceCast {Γ Δ Δ' : PlaneWeb} (e : Δ' = Δ)
    {par : Fin Δ.numEdges → Fin Γ.numEdges} {par' : Fin Δ'.numEdges → Fin Γ.numEdges}
    (h : IsSubdivision Γ Δ par) (h' : IsSubdivision Γ Δ' par')
    (hp : ∀ i, Δ.tail i = Γ.tail (par i) ∧ Δ.head i = Γ.head (par i))
    (hp' : ∀ i, Δ'.tail i = Γ.tail (par' i) ∧ Δ'.head i = Γ.head (par' i)) :
    (∀ x : StateSpace N ℤ Γ, h'.stateSpaceEquiv (N := N) (k := ℤ) x =
        spaceCast e (h.stateSpaceEquiv (N := N) (k := ℤ) x)) ∧
      ∀ y : StateSpace N ℤ Δ, (h'.stateSpaceEquiv (N := N) (k := ℤ)).symm (spaceCast e y) =
        (h.stateSpaceEquiv (N := N) (k := ℤ)).symm y := by
  subst e
  obtain rfl : par' = par := funext fun i =>
    Γ.eq_of_ends (by rw [← (hp i).1, ← (hp i).2, ← (hp' i).1, ← (hp' i).2])
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Maps whose components through a part are inverse** are inverse through it. -/
theorem gate_toFun_inverse {E D : DrawnDiagram} {f : GradedChainMap N E D 0}
    {f' : GradedChainMap N D E 0} (P : Set D.State) (τ : E.State → D.State)
    (hdeg : ∀ r, D.stateDegree (τ r) = E.stateDegree r) (hmem : ∀ r, τ r ∈ P)
    (honto : ∀ t ∈ P, ∃ r, τ r = t) (hinj : Function.Injective τ)
    (hf : ∀ r, ∀ t ∈ P, t ≠ τ r → f.component r t = 0 ∧ f'.component t r = 0)
    (hcomp : ∀ r, (∀ v, f'.component (τ r) r (f.component r (τ r) v) = v) ∧
      ∀ v, f.component r (τ r) (f'.component (τ r) r v) = v) (i : ℤ) :
    (f'.toFun i).comp ((gate D P i).comp (f.toFun i)) = LinearMap.id ∧
      (gate D P i).comp ((f.toFun i).comp ((f'.toFun i).comp (gate D P i))) = gate D P i := by
  classical
  constructor
  · refine LinearMap.pi_ext fun r v => funext fun s => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, toFun_apply_eq_sum,
      Finset.sum_eq_single (⟨τ r.1, (hdeg r.1).trans r.2⟩ : {t : D.State // D.stateDegree t = i})
        (fun t _ ht => ?_) (by simp), gate_apply, if_pos (hmem r.1),
      ← component_apply f r.2 ((hdeg r.1).trans r.2) v]
    · by_cases hs : s = r
      · subst hs
        rw [Pi.single_eq_same]
        exact (hcomp s.1).1 v
      · rw [Pi.single_eq_of_ne hs, (hf s.1 _ (hmem r.1)
          fun q => hs (Subtype.ext (hinj q).symm)).2, LinearMap.zero_apply]
    · rw [gate_apply]
      split_ifs with hP
      · rw [← component_apply f r.2 t.2 v, (hf r.1 t.1 hP fun q => ht (Subtype.ext q)).1,
          LinearMap.zero_apply, map_zero]
      · exact map_zero _
  · refine LinearMap.pi_ext fun t v => funext fun u => ?_
    obtain ⟨t, htd⟩ := t
    obtain ⟨u, hud⟩ := u
    simp only [LinearMap.comp_apply]
    rw [gate_single]
    split_ifs with hP
    swap
    · simp only [map_zero]
    rw [gate_apply]
    split_ifs with hu
    swap
    · exact (Pi.single_eq_of_ne
        (M := fun q : {q : D.State // D.stateDegree q = i} => StateSpace N ℤ (D.resolution q.1))
        (fun q => hu (by rw [q]; exact hP)) v).symm
    obtain ⟨r, rfl⟩ := honto u hu
    rw [toFun_apply_eq_sum,
      Finset.sum_eq_single (⟨r, (hdeg r).symm.trans hud⟩ : {r : E.State // E.stateDegree r = i})
        (fun r' _ hr' => ?_) (by simp),
      ← component_apply f' htd ((hdeg r).symm.trans hud) v]
    · by_cases ht : t = τ r
      · subst ht
        rw [Pi.single_eq_same]
        exact (hcomp r).2 v
      · rw [(hf r t hP ht).2, LinearMap.zero_apply, map_zero,
          Pi.single_eq_of_ne fun q => ht (congrArg Subtype.val q).symm]
    · rw [(hf r'.1 (τ r) hu fun q => hr' (Subtype.ext (hinj q).symm)).1, LinearMap.zero_apply]

section Twin

variable {D E : DrawnDiagram} {m : ℕ} {pos pos' : Bool} (hs : SameInside (bigon pos) D disc 0 m)
  (hf : FitsDisc D disc m) (hu : D.IsUncoloured)
  (hs' : SameInside (bigon pos') E disc 0 m) (hf' : FitsDisc E disc m) (hu' : E.IsUncoloured)
  (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings) (hec : ∀ c, e (.inr c) = crossingIndex hs c)
  (e' : Fin m ⊕ Fin 2 ≃ Fin E.numCrossings) (hec' : ∀ c, e' (.inr c) = crossingIndex hs' c)
  (hn : ∀ c : Fin 2, E.node (e' (.inr c)) = D.node (e (.inr c)))
  (hres : ∀ o l, E.resolution (splitState hu' e' (o, l)) = D.resolution (splitState hu e (o, l)))
  {i j i' j' : Fin 2} (hij : i ≠ j) (hij' : i' ≠ j') (hi : i' = j) (hj : j' = i)
  (o : Fin m → Fin 2)
  (eT : collapsedWeb hs' hf' hu' (IsParallelBigon.splitState_thick hu' e' (hec' 0) (hec' 1) o).1
      (IsParallelBigon.splitState_thick hu' e' (hec' 0) (hec' 1) o).2 =
    collapsedWeb hs hf hu (IsParallelBigon.splitState_thick hu e (hec 0) (hec 1) o).1
      (IsParallelBigon.splitState_thick hu e (hec 0) (hec 1) o).2)

include hn hi hj hij eT in
/-- **The corrections into both thick of twins** agree. -/
theorem cornerUp_twin
    (x : StateSpace N ℤ (D.resolution (splitState hu e (o, fun _ => 0)))) :
    (isParallelBigon' hs' hf').cornerUp N hu' e' (hec' 0) (hec' 1) i' o
        (riseMap N (splitState_local hu' e' o (step_smooth hij').1 rfl (step_smooth hij').2.1).1
          (splitState_local hu' e' o (step_smooth hij').1 rfl (step_smooth hij').2.1).2
          (spaceCast (hres o _) x)) =
      spaceCast (hres o _) ((isParallelBigon' hs hf).cornerUp N hu e (hec 0) (hec 1) i o
        (riseMap N (splitState_local hu e o (step_smooth hij).1 rfl (step_smooth hij).2.1).1
          (splitState_local hu e o (step_smooth hij).1 rfl (step_smooth hij).2.1).2 x)) := by
  subst hi hj
  rw [riseMap_spaceCast (hn _) _ (hres o _)
      (splitState_local hu e o (step_smooth hij').1 rfl (step_smooth hij').2.1).1
      (splitState_local hu e o (step_smooth hij').1 rfl (step_smooth hij').2.1).2,
    cornerUp_spaceCast hs hf hu hs' hf' hu' e hec e' hec' hn hres _ o eT]
  exact congrArg _ (cornerUp_riseMap_comm (isParallelBigon' hs hf) hu e (hec 0) (hec 1) o
    (step_smooth hij').1 (step_smooth hij').2.1 (step_smooth hij).1 (step_smooth hij).2.1 x)

include hn hi hj hij eT in
/-- **The corrections out of both thick of twins** agree. -/
theorem cornerDown_twin
    (x : StateSpace N ℤ (D.resolution (splitState hu e (o, fun _ => 1)))) :
    fallMap N (splitState_local hu' e' o (step_smooth hij').1 rfl (step_smooth hij').2.1).1
        (splitState_local hu' e' o (step_smooth hij').1 rfl (step_smooth hij').2.1).2
        ((isParallelBigon' hs' hf').cornerDown N hu' e' (hec' 0) (hec' 1) i' o
          (spaceCast (hres o _) x)) =
      spaceCast (hres o _)
        (fallMap N (splitState_local hu e o (step_smooth hij).1 rfl (step_smooth hij).2.1).1
          (splitState_local hu e o (step_smooth hij).1 rfl (step_smooth hij).2.1).2
          ((isParallelBigon' hs hf).cornerDown N hu e (hec 0) (hec 1) i o x)) := by
  subst hi hj
  rw [cornerDown_spaceCast hs hf hu hs' hf' hu' e hec e' hec' hn hres _ o eT,
    fallMap_spaceCast (hn _) (hres o _) _
      (splitState_local hu e o (step_smooth hij').1 rfl (step_smooth hij').2.1).1
      (splitState_local hu e o (step_smooth hij').1 rfl (step_smooth hij').2.1).2]
  exact congrArg _ (fallMap_cornerDown_comm (isParallelBigon' hs hf) hu e (hec 0) (hec 1) o
    (step_smooth hij').1 (step_smooth hij').2.1 (step_smooth hij).1 (step_smooth hij).2.1 x)

end Twin

/-- The state with equal choices at the pair lies in that part. -/
theorem splitState_mem_pairStates {D : DrawnDiagram} {m : ℕ} (hu : ∀ z, D.colour z = 1)
    (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings) {i j : Fin 2} (o : Fin m → Fin 2) (k : Fin 2) :
    splitState hu e (o, fun _ => k) ∈ pairStates D (e (.inr i)) (e (.inr j)) (k : ℕ) :=
  ⟨val_splitState hu e _ _, val_splitState hu e _ _⟩

/-- The states of a part have equal choices at the pair. -/
theorem eq_const_of_mem_pairStates {D : DrawnDiagram} {m : ℕ} (hu : ∀ z, D.colour z = 1)
    (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings) {i j : Fin 2} (hij : i ≠ j) {o : Fin m → Fin 2}
    {l : Fin 2 → Fin 2} {k : ℕ}
    (h : splitState hu e (o, l) ∈ pairStates D (e (.inr i)) (e (.inr j)) k) :
    l = (fun _ => 0) ∧ k = 0 ∨ l = (fun _ => 1) ∧ k = 1 := by
  obtain ⟨hi, hj⟩ := h
  rw [val_splitState] at hi hj
  simp only [Sum.elim_inr] at hi hj
  have all : ∀ (i j : Fin 2), i ≠ j → ∀ c : Fin 2, c = i ∨ c = j := by decide
  have eq : ∀ c, (l c : ℕ) = k := fun c => by
    rcases all i j hij c with rfl | rfl
    exacts [hi, hj]
  have := (l i).isLt
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  exacts [.inl ⟨funext fun c => Fin.ext (eq c), rfl⟩, .inr ⟨funext fun c => Fin.ext (eq c), rfl⟩]

/-- Smoothing both crossings of a bigon keeps the degree. -/
theorem stateDegree_splitState_smooth {D E : DrawnDiagram} {m : ℕ} (hu : ∀ z, E.colour z = 1)
    (hu' : ∀ z, D.colour z = 1) (eE : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings)
    (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings)
    (hsign : ∀ c, D.IsPositive (e (.inl c)) ↔ E.IsPositive (eE (.inl c))) (o : Fin m → Fin 2) :
    D.stateDegree (splitState hu' e (o, fun _ => 0)) =
      E.stateDegree (splitState hu eE (o, Fin.elim0)) := by
  classical
  have hcs : ∀ c, D.crossingSign (e (.inl c)) = E.crossingSign (eE (.inl c)) := fun c =>
    if_congr (hsign c) rfl rfl
  rw [stateDegree, stateDegree, ← e.sum_comp, ← eE.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [val_splitState, Sum.elim_inl, Sum.elim_inr, hcs, Finset.univ_eq_empty,
    Finset.sum_empty, Fin.val_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero]

section Components

variable {a b W : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside a b disc m)
  (hs : SameInside strands a disc 0 m) (hs' : SameInside (bigon pos) b disc 0 m)
  (hu : ∀ z, a.colour z = 1) (hu' : ∀ z, b.colour z = 1)
  (eD : Fin m ⊕ Fin 0 ≃ Fin a.numCrossings) (e : Fin m ⊕ Fin 2 ≃ Fin b.numCrossings)
  (hD : ∀ z, (eD z : ℕ) = finSumFinEquiv z) (he : ∀ z, (e z : ℕ) = finSumFinEquiv z)
  (hec : ∀ c, e (.inr c) = crossingIndex hs' c)
  {F : GradedChainMap N a b 0} {F' : GradedChainMap N b a 0}
  (hF : IsLocalMapWith disc m (forth N pos) F) (hF' : IsLocalMapWith disc m (back N pos) F')
  (hAW : AgreeOutside a W disc m) (hsW : SameInside (bigon (!pos)) W disc 0 m)
  (huW : ∀ z, W.colour z = 1) (eW : Fin m ⊕ Fin 2 ≃ Fin W.numCrossings)
  (heW : ∀ z, (eW z : ℕ) = finSumFinEquiv z) (hecW : ∀ c, eW (.inr c) = crossingIndex hsW c)
  {G : GradedChainMap N a W 0} {G' : GradedChainMap N W a 0}
  (hG : IsLocalMapWith disc m (forth N (!pos)) G) (hG' : IsLocalMapWith disc m (back N (!pos)) G')
  (hn : ∀ c : Fin 2, W.node (eW (.inr c)) = b.node (e (.inr c)))
  (hres : ∀ o l, W.resolution (splitState huW eW (o, l)) = b.resolution (splitState hu' e (o, l)))
  (eT : ∀ o, collapsedWeb hsW hAW.2.2.2.2.2.2.1 huW
      (IsParallelBigon.splitState_thick huW eW (hecW 0) (hecW 1) o).1
      (IsParallelBigon.splitState_thick huW eW (hecW 0) (hecW 1) o).2 =
    collapsedWeb hs' hA.2.2.2.2.2.2.1 hu'
      (IsParallelBigon.splitState_thick hu' e (hec 0) (hec 1) o).1
      (IsParallelBigon.splitState_thick hu' e (hec 0) (hec 1) o).2)

include hA hs hD he hec hF hAW heW hecW hG hn eT in
/-- **The components of twins that make a bigon** are one where both crossings are smoothed and
in one proportion where both are thick. -/
theorem exists_twin_forth : ∃ z : ℤ, ∀ o,
    (∀ v, G.component (splitState hu eD (o, Fin.elim0)) (splitState huW eW (o, fun _ => 0)) v =
      spaceCast (hres o _) (F.component (splitState hu eD (o, Fin.elim0))
        (splitState hu' e (o, fun _ => 0)) v)) ∧
      ∀ v, G.component (splitState hu eD (o, Fin.elim0)) (splitState huW eW (o, fun _ => 1)) v =
        z • spaceCast (hres o _) (F.component (splitState hu eD (o, Fin.elim0))
          (splitState hu' e (o, fun _ => 1)) v) := by
  have hpos : posIndex (!pos) = negIndex pos ∧ negIndex (!pos) = posIndex pos := by
    cases pos <;> exact ⟨rfl, rfl⟩
  refine ⟨-(outerSign (posIndex (!pos)) (fun _ : Fin 2 => (1 : Fin 2)) *
      outerSign (negIndex (!pos)) (fun _ : Fin 2 => (0 : Fin 2))) *
    -(outerSign (posIndex pos) (fun _ : Fin 2 => (1 : Fin 2)) *
      outerSign (negIndex pos) (fun _ : Fin 2 => (0 : Fin 2))), fun o => ?_⟩
  obtain ⟨par, hsub, hends, supp, straight, -⟩ := exists_straight hA hs hs' (N := N)
    ((sameOuter_iff hu hu' eD e (fun z => hD _) (fun z => he _) o o fun _ => 0).2 rfl)
    (fun c => (val_splitState_crossingIndex hs' hu' e hec o (fun _ => 0) c).trans rfl)
  obtain ⟨parW, hsubW, hendsW, suppW, straightW, -⟩ := exists_straight hAW hs hsW (N := N)
    ((sameOuter_iff hu huW eD eW (fun z => hD _) (fun z => heW _) o o fun _ => 0).2 rfl)
    (fun c => (val_splitState_crossingIndex hsW huW eW hecW o (fun _ => 0) c).trans rfl)
  obtain ⟨hφ, -⟩ := stateSpaceEquiv_spaceCast (N := N) (hres o fun _ => 0) hsub hsubW hends hendsW
  obtain ⟨F₀, F₁⟩ := forth_component hA hs' hu hu' eD e (fun z => hD _) (fun z => he _) hec hF o
    supp straight
  obtain ⟨G₀, G₁⟩ := forth_component hAW hsW hu huW eD eW (fun z => hD _) (fun z => heW _) hecW hG
    o suppW straightW
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [F₀, G₀]
    exact hφ v
  · rw [F₁, G₁, map_zsmul, smul_smul, mul_assoc, neg_mul_neg, mul_mul_mul_comm,
      outerSign_mul_self, outerSign_mul_self, one_mul, mul_one, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, hφ v]
    exact congrArg _ (cornerUp_twin hs' hA.2.2.2.2.2.2.1 hu' hsW hAW.2.2.2.2.2.2.1 huW e hec eW
      hecW hn hres (posIndex_ne pos) (posIndex_ne (!pos)) hpos.1 hpos.2 o (eT o) _)

include hA hs hD he hec hF' hAW heW hecW hG' hn eT in
/-- **The components of twins that remove a bigon** are one where both crossings are smoothed and
in one proportion where both are thick. -/
theorem exists_twin_back : ∃ z : ℤ, ∀ o,
    (∀ v, G'.component (splitState huW eW (o, fun _ => 0)) (splitState hu eD (o, Fin.elim0))
        (spaceCast (hres o _) v) =
      F'.component (splitState hu' e (o, fun _ => 0)) (splitState hu eD (o, Fin.elim0)) v) ∧
      ∀ v, G'.component (splitState huW eW (o, fun _ => 1)) (splitState hu eD (o, Fin.elim0))
          (spaceCast (hres o _) v) = z •
        F'.component (splitState hu' e (o, fun _ => 1)) (splitState hu eD (o, Fin.elim0)) v := by
  have hpos : posIndex (!pos) = negIndex pos ∧ negIndex (!pos) = posIndex pos := by
    cases pos <;> exact ⟨rfl, rfl⟩
  refine ⟨-(outerSign (negIndex (!pos)) (oneSmooth (negIndex (!pos))) *
      outerSign (posIndex (!pos)) (oneSmooth (negIndex (!pos)))) *
    -(outerSign (negIndex pos) (oneSmooth (negIndex pos)) *
      outerSign (posIndex pos) (oneSmooth (negIndex pos))), fun o => ?_⟩
  obtain ⟨par, hsub, hends, -, -, unstraight⟩ := exists_straight hA hs hs' (N := N)
    ((sameOuter_iff hu hu' eD e (fun z => hD _) (fun z => he _) o o fun _ => 0).2 rfl)
    (fun c => (val_splitState_crossingIndex hs' hu' e hec o (fun _ => 0) c).trans rfl)
  obtain ⟨parW, hsubW, hendsW, -, -, unstraightW⟩ := exists_straight hAW hs hsW (N := N)
    ((sameOuter_iff hu huW eD eW (fun z => hD _) (fun z => heW _) o o fun _ => 0).2 rfl)
    (fun c => (val_splitState_crossingIndex hsW huW eW hecW o (fun _ => 0) c).trans rfl)
  obtain ⟨-, hψ⟩ := stateSpaceEquiv_spaceCast (N := N) (hres o fun _ => 0) hsub hsubW hends hendsW
  obtain ⟨F₀, F₁⟩ := back_component hA hs' hu hu' eD e (fun z => hD _) (fun z => he _) hec hF' o
    unstraight
  obtain ⟨G₀, G₁⟩ := back_component hAW hsW hu huW eD eW (fun z => hD _) (fun z => heW _) hecW hG'
    o unstraightW
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [F₀, G₀]
    exact hψ v
  · rw [F₁, G₁, smul_smul, mul_assoc, neg_mul_neg, mul_mul_mul_comm, outerSign_mul_self,
      outerSign_mul_self, one_mul, mul_one,
      cornerDown_twin hs' hA.2.2.2.2.2.2.1 hu' hsW hAW.2.2.2.2.2.2.1 huW e hec eW hecW hn hres
        (posIndex_ne pos).symm (posIndex_ne (!pos)).symm hpos.2 hpos.1 o (eT o)]
    exact congrArg _ (hψ _)

include hA hs hu hu' eD hD he hec hF hF' in
/-- **Through both crossings smoothed** the two maps of a move are inverse. -/
theorem bigon_inverse {ix iy : Fin 2} (hne : ix ≠ iy) (i : ℤ) :
    (F'.toFun i).comp ((gate b (pairStates b (e (.inr ix)) (e (.inr iy)) 0) i).comp (F.toFun i)) =
        LinearMap.id ∧
      (gate b (pairStates b (e (.inr ix)) (e (.inr iy)) 0) i).comp ((F.toFun i).comp
          ((F'.toFun i).comp (gate b (pairStates b (e (.inr ix)) (e (.inr iy)) 0) i))) =
        gate b (pairStates b (e (.inr ix)) (e (.inr iy)) 0) i := by
  have hD' : ∀ c, (eD (.inl c) : ℕ) = c := fun c => hD _
  have he' : ∀ c, (e (.inl c) : ℕ) = c := fun c => he _
  have split : ∀ r : a.State, ∃ o, splitState hu eD (o, Fin.elim0) = r := fun r => by
    obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hu eD).surjective r
    exact ⟨o, congrArg (fun l => splitState hu eD (o, l)) (funext fun c => c.elim0)⟩
  refine gate_toFun_inverse _
    (fun r => splitState hu' e (((splitState hu eD).symm r).1, fun _ => 0)) (fun r => ?_)
    (fun r => splitState_mem_pairStates hu' e _ 0) (fun t ht => ?_) (fun r r' h => ?_)
    (fun r t ht hnt => ?_) (fun r => ?_) i
  · obtain ⟨o, rfl⟩ := split r
    simp only [Equiv.symm_apply_apply]
    exact stateDegree_splitState_smooth hu hu' eD e
      (fun c => (node_outer hA eD e hD he c).2) o
  · obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hu' e).surjective t
    rcases eq_const_of_mem_pairStates hu' e hne ht with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact ⟨splitState hu eD (o, Fin.elim0), by simp only [Equiv.symm_apply_apply]⟩
    · exact absurd h (by norm_num)
  · obtain ⟨o, rfl⟩ := split r
    obtain ⟨o', rfl⟩ := split r'
    simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true] at h
    rw [h]
  · obtain ⟨o, rfl⟩ := split r
    obtain ⟨⟨o', l⟩, rfl⟩ := (splitState hu' e).surjective t
    simp only [Equiv.symm_apply_apply] at hnt
    rcases eq_const_of_mem_pairStates hu' e hne ht with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact ⟨forth_component_eq_zero hs' hu hu' eD e hD' he' hec hF fun q => hnt (by rw [q.1]),
        back_component_eq_zero hs' hu hu' eD e hD' he' hec hF' fun q => hnt (by rw [q.1])⟩
    · exact absurd h (by norm_num)
  · obtain ⟨o, rfl⟩ := split r
    obtain ⟨par, hsub, hends, supp, straight, unstraight⟩ := exists_straight hA hs hs' (N := N)
      ((sameOuter_iff hu hu' eD e hD' he' o o fun _ => 0).2 rfl)
      (fun c => (val_splitState_crossingIndex hs' hu' e hec o (fun _ => 0) c).trans rfl)
    rw [show ((splitState hu eD).symm (splitState hu eD (o, Fin.elim0))).1 = o by
        rw [Equiv.symm_apply_apply],
      (forth_component hA hs' hu hu' eD e hD' he' hec hF o supp straight).1,
      (back_component hA hs' hu hu' eD e hD' he' hec hF' o unstraight).1]
    exact ⟨hsub.stateSpaceEquiv.symm_apply_apply, hsub.stateSpaceEquiv.apply_symm_apply⟩

variable {τ : b.State ≃ W.State} (hq : ∀ s, W.resolution (τ s) = b.resolution s)
  (hτ : ∀ o l, splitState huW eW (o, l) = τ (splitState hu' e (o, l)))

include hA hs hs' hu hu' eD hD he hec hAW hsW huW eW heW hecW hn hres eT hτ in
/-- **The maps of twin moves at a bigon**, with what their components are. -/
theorem exists_bigon_twins :
    ∃ (f : GradedChainMap N a b 0) (f' : GradedChainMap N b a 0) (g : GradedChainMap N a W 0)
      (g' : GradedChainMap N W a 0),
      (IsReidemeisterMap disc f ∧ IsReidemeisterMap disc f' ∧ IsReidemeisterMap disc g ∧
        IsReidemeisterMap disc g') ∧
      (∀ o o' l, ¬(o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1)) →
        f.component (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o', l)) = 0 ∧
        f'.component (splitState hu' e (o', l)) (splitState hu eD (o, Fin.elim0)) = 0 ∧
        g.component (splitState hu eD (o, Fin.elim0)) (τ (splitState hu' e (o', l))) = 0 ∧
        g'.component (τ (splitState hu' e (o', l))) (splitState hu eD (o, Fin.elim0)) = 0) ∧
      (∀ {ix iy : Fin 2}, ix ≠ iy → ∀ i,
        (f'.toFun i).comp ((gate b (pairStates b (e (.inr ix)) (e (.inr iy)) 0) i).comp
            (f.toFun i)) = LinearMap.id ∧
          (gate b (pairStates b (e (.inr ix)) (e (.inr iy)) 0) i).comp ((f.toFun i).comp
              ((f'.toFun i).comp (gate b (pairStates b (e (.inr ix)) (e (.inr iy)) 0) i))) =
            gate b (pairStates b (e (.inr ix)) (e (.inr iy)) 0) i) ∧
      ∀ k : Fin 2, (∃ z : ℤ, (k = 0 → z = 1) ∧ ∀ o v,
        g.component (splitState hu eD (o, Fin.elim0)) (τ (splitState hu' e (o, fun _ => k))) v =
          z • spaceCast (hq _) (f.component (splitState hu eD (o, Fin.elim0))
            (splitState hu' e (o, fun _ => k)) v)) ∧
        ∃ z : ℤ, (k = 0 → z = 1) ∧ ∀ o v,
          g'.component (τ (splitState hu' e (o, fun _ => k))) (splitState hu eD (o, Fin.elim0))
              (spaceCast (hq _) v) =
            z • f'.component (splitState hu' e (o, fun _ => k)) (splitState hu eD (o, Fin.elim0))
              v := by
  obtain ⟨F, F', hF, hF', hFF⟩ := StandardBigon.exists_isHomotopyInverse (N := N) hA hs hs'
  obtain ⟨G, G', hG, hG', hGG⟩ := StandardBigon.exists_isHomotopyInverse (N := N) hAW hs hsW
  obtain ⟨iF, iF'⟩ := isReidemeisterMap_bigon hA hF hF' hs hs'
  obtain ⟨iG, iG'⟩ := isReidemeisterMap_bigon hAW hG hG' hs hsW
  obtain ⟨z, hz⟩ := exists_twin_forth hA hs hs' hu hu' eD e hD he hec hF hAW hsW huW eW heW hecW hG
    hn hres eT
  obtain ⟨z', hz'⟩ := exists_twin_back hA hs hs' hu hu' eD e hD he hec hF' hAW hsW huW eW heW hecW
    hG' hn hres eT
  refine ⟨F, F', G, G', ⟨iF, iF', iG, iG'⟩, fun o o' l h => ?_,
    fun hne i => bigon_inverse hA hs hs' hu hu' eD e hD he hec hF hF' hne i, fun k => ?_⟩
  · rw [← hτ]
    exact ⟨forth_component_eq_zero hs' hu hu' eD e (fun c => hD _) (fun c => he _) hec hF h,
      back_component_eq_zero hs' hu hu' eD e (fun c => hD _) (fun c => he _) hec hF' h,
      forth_component_eq_zero hsW hu huW eD eW (fun c => hD _) (fun c => heW _) hecW hG h,
      back_component_eq_zero hsW hu huW eD eW (fun c => hD _) (fun c => heW _) hecW hG' h⟩
  · refine ⟨⟨if k = 0 then 1 else z, fun h => if_pos h, fun o v => ?_⟩,
      if k = 0 then 1 else z', fun h => if_pos h, fun o v => ?_⟩
    all_goals
      generalize hq (splitState hu' e (o, fun _ => k)) = q at *
      revert q v
      rw [← hτ]
      intros
      fin_cases k
    · exact ((hz o).1 _).trans (one_smul ℤ _).symm
    · exact (hz o).2 _
    · exact ((hz' o).1 _).trans (one_smul ℤ _).symm
    · exact (hz' o).2 _

end Components

variable {a b : DrawnDiagram} {m : ℕ} {pos : Bool}

section Criterion

variable {W : DrawnDiagram} {τ : b.State ≃ W.State} (hq : ∀ s, W.resolution (τ s) = b.resolution s)
  (hu : ∀ z, a.colour z = 1) (hu' : ∀ z, b.colour z = 1)
  (eD : Fin m ⊕ Fin 0 ≃ Fin a.numCrossings) (e : Fin m ⊕ Fin 2 ≃ Fin b.numCrossings)
  {ix iy : Fin 2}

/-- A state without crossings inside is its choices outside. -/
theorem exists_splitState (r : a.State) : ∃ o, splitState hu eD (o, Fin.elim0) = r := by
  obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hu eD).surjective r
  exact ⟨o, congrArg (fun l => splitState hu eD (o, l)) (funext fun c => c.elim0)⟩

/-- Where nothing leads unless both crossings are smoothed or both thick, what leads to a state
finds it in one of the parts. -/
theorem exists_mem_of_zero (C : a.State → b.State → Prop)
    (h : ∀ o o' l, ¬(o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1)) →
      C (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o', l)))
    {r : a.State} {s : b.State} (hC : ¬C r s) :
    ∃ k : ℕ, s ∈ pairStates b (e (.inr ix)) (e (.inr iy)) k := by
  obtain ⟨o, rfl⟩ := exists_splitState hu eD r
  obtain ⟨⟨o', l⟩, rfl⟩ := (splitState hu' e).surjective s
  obtain ⟨-, rfl | rfl⟩ := not_not.1 fun q => hC (h o o' l q)
  exacts [⟨_, splitState_mem_pairStates hu' e o' 0⟩, ⟨_, splitState_mem_pairStates hu' e o' 1⟩]

include hu hu' eD in
/-- The components into the parts are in proportion. -/
theorem exists_into (hne : ix ≠ iy) {f : GradedChainMap N a b 0} {g : GradedChainMap N a W 0}
    (hz : ∀ o o' l, ¬(o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1)) →
      f.component (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o', l)) = 0 ∧
      g.component (splitState hu eD (o, Fin.elim0)) (τ (splitState hu' e (o', l))) = 0)
    (hp : ∀ k : Fin 2, ∃ z : ℤ, (k = 0 → z = 1) ∧ ∀ o v,
      g.component (splitState hu eD (o, Fin.elim0)) (τ (splitState hu' e (o, fun _ => k))) v =
        z • spaceCast (hq _) (f.component (splitState hu eD (o, Fin.elim0))
          (splitState hu' e (o, fun _ => k)) v)) (k : ℕ) :
    ∃ z : ℤ, (k = 0 → z = 1) ∧ ∀ r, ∀ s ∈ pairStates b (e (.inr ix)) (e (.inr iy)) k,
      ∀ v : StateSpace N ℤ (a.resolution r),
        g.component r (τ s) v = z • spaceCast (hq s) (f.component r s v) := by
  obtain ⟨z₀, hz₀, hv₀⟩ := hp 0
  obtain ⟨z₁, -, hv₁⟩ := hp 1
  refine ⟨if k = 0 then z₀ else z₁, fun h => (if_pos h).trans (hz₀ rfl), fun r s hs v => ?_⟩
  obtain ⟨o, rfl⟩ := exists_splitState hu eD r
  obtain ⟨⟨o', l⟩, rfl⟩ := (splitState hu' e).surjective s
  by_cases ho : o' = o
  · subst ho
    rcases eq_const_of_mem_pairStates hu' e hne hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos rfl]
      exact hv₀ o' v
    · rw [if_neg one_ne_zero]
      exact hv₁ o' v
  · obtain ⟨h, h'⟩ := hz o o' l fun q => ho q.1
    rw [h, h', LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]

include hu hu' eD in
/-- The components out of the parts are in proportion. -/
theorem exists_outOf (hne : ix ≠ iy) {f' : GradedChainMap N b a 0} {g' : GradedChainMap N W a 0}
    (hz : ∀ o o' l, ¬(o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1)) →
      f'.component (splitState hu' e (o', l)) (splitState hu eD (o, Fin.elim0)) = 0 ∧
      g'.component (τ (splitState hu' e (o', l))) (splitState hu eD (o, Fin.elim0)) = 0)
    (hp : ∀ k : Fin 2, ∃ z : ℤ, (k = 0 → z = 1) ∧ ∀ o v,
      g'.component (τ (splitState hu' e (o, fun _ => k))) (splitState hu eD (o, Fin.elim0))
          (spaceCast (hq _) v) =
        z • f'.component (splitState hu' e (o, fun _ => k)) (splitState hu eD (o, Fin.elim0)) v)
    (k : ℕ) :
    ∃ z : ℤ, (k = 0 → z = 1) ∧ ∀ s ∈ pairStates b (e (.inr ix)) (e (.inr iy)) k, ∀ r,
      ∀ v : StateSpace N ℤ (b.resolution s),
        g'.component (τ s) r (spaceCast (hq s) v) = z • f'.component s r v := by
  obtain ⟨z₀, hz₀, hv₀⟩ := hp 0
  obtain ⟨z₁, -, hv₁⟩ := hp 1
  refine ⟨if k = 0 then z₀ else z₁, fun h => (if_pos h).trans (hz₀ rfl), fun s hs r v => ?_⟩
  obtain ⟨o, rfl⟩ := exists_splitState hu eD r
  obtain ⟨⟨o', l⟩, rfl⟩ := (splitState hu' e).surjective s
  by_cases ho : o' = o
  · subst ho
    rcases eq_const_of_mem_pairStates hu' e hne hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos rfl]
      exact hv₀ o' v
    · rw [if_neg one_ne_zero]
      exact hv₁ o' v
  · obtain ⟨h, h'⟩ := hz o o' l fun q => ho q.1
    rw [h, h', LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]

end Criterion

/-- **Twins at a standard bigon.**  Between the straight strands and a standard parallel bigon,
and between them and the bigon switched at both crossings, there are maps of second moves that are
twins at the two crossings. -/
theorem exists_isTwinMove_bigon (hA : AgreeOutside a b disc m)
    (hs : SameInside strands a disc 0 m) (hs' : SameInside (bigon pos) b disc 0 m)
    {x y : Fin b.numCrossings} (hxy : x ≠ y) (hx : m ≤ (x : ℕ)) (hy : m ≤ (y : ℕ)) :
    ∃ (f : GradedChainMap N a b 0) (f' : GradedChainMap N b a 0)
      (g : GradedChainMap N a (switchAt b {x, y}) 0)
      (g' : GradedChainMap N (switchAt b {x, y}) a 0),
      IsTwinMove x y f f' g g' ∧ IsReidemeisterMap disc f ∧ IsReidemeisterMap disc f' ∧
        IsReidemeisterMap disc g ∧ IsReidemeisterMap disc g' := by
  classical
  have hu : ∀ z, a.colour z = 1 := hA.2.2.2.1
  have hu' : ∀ z, b.colour z = 1 := hA.2.2.2.2.1
  have huW : ∀ z, (switchAt b {x, y}).colour z = 1 := isUncoloured_switchAt hu' _
  have hf : FitsDisc b disc m := hA.2.2.2.2.2.2.1
  have hb := numCrossings_bigon hs'
  -- the switched bigon
  have hsW : SameInside (bigon (!pos)) (switchAt b {x, y}) disc 0 m := by
    have h := sameInside_switchAt_bigon
      ⟨AffineEquiv.refl ℝ _, 1, one_pos, fun u v => (one_mul (det2 u v)).symm⟩ hs'
    rwa [innerCrossings_eq_pair hb hx hy hxy] at h
  have hAW : AgreeOutside a (switchAt b {x, y}) disc m := by
    have := agreeOutside_switchAt hA (P := (∅ : Finset (Fin a.numCrossings))) (P' := {x, y})
      fun c d hcd hlt => iff_of_false (Finset.notMem_empty c) fun hd => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> omega
    rwa [switchAt_empty] at this
  have hm : m = a.numCrossings := by
    have h : (0 : ℕ) + m = a.numCrossings + 0 := hs.2.1
    omega
  let eD : Fin m ⊕ Fin 0 ≃ Fin a.numCrossings := finSumFinEquiv.trans (finCongr hm)
  let e : Fin m ⊕ Fin 2 ≃ Fin b.numCrossings := finSumFinEquiv.trans (finCongr hb.symm)
  let eW : Fin m ⊕ Fin 2 ≃ Fin (switchAt b {x, y}).numCrossings :=
    finSumFinEquiv.trans (finCongr hb.symm)
  have hec : ∀ c, e (.inr c) = crossingIndex hs' c := fun _ => rfl
  have hecW : ∀ c, eW (.inr c) = crossingIndex hsW c := fun _ => rfl
  have hsplit : ∀ o l, splitState huW eW (o, l) = switchState b {x, y} (splitState hu' e (o, l)) :=
    splitState_switchAt_of_val _ hu' huW e eW fun _ => rfl
  obtain ⟨f, f', g, g', ⟨iF, iF', iG, iG'⟩, hzero, hinv, hprop⟩ :=
    exists_bigon_twins (N := N) hA hs hs' hu hu' eD e (fun _ => rfl) (fun _ => rfl) hec hAW hsW huW
      eW (fun _ => rfl) hecW (fun c => node_switchAt _ _)
      (fun o l => (congrArg _ (hsplit o l)).trans (resolution_switchAt _ _))
      (fun o => collapsedWeb_switchAt _ hs' hf hu' hsW hAW.2.2.2.2.2.2.1 huW
        (hsplit o fun _ => 1)
        (IsParallelBigon.splitState_thick hu' e (hec 0) (hec 1) o).1
        (IsParallelBigon.splitState_thick hu' e (hec 0) (hec 1) o).2
        (IsParallelBigon.splitState_thick huW eW (hecW 0) (hecW 1) o).1
        (IsParallelBigon.splitState_thick huW eW (hecW 0) (hecW 1) o).2)
      (@resolution_twin b x y) hsplit
  obtain ⟨ix, iy, hixy, hxe, hye⟩ :
      ∃ ix iy : Fin 2, ix ≠ iy ∧ e (.inr ix) = x ∧ e (.inr iy) = y := by
    have vx : ∀ c : Fin 2, (e (.inr c) : ℕ) = m + c := fun _ => rfl
    have hx' := x.isLt
    have hy' := y.isLt
    have hne : (x : ℕ) ≠ y := Fin.val_ne_of_ne hxy
    refine ⟨⟨x - m, by omega⟩, ⟨y - m, by omega⟩, fun q => ?_,
      Fin.ext ((vx _).trans (by show m + (x - m : ℕ) = x; omega)),
      Fin.ext ((vx _).trans (by show m + (y - m : ℕ) = y; omega))⟩
    have q' : (x : ℕ) - m = y - m := congrArg Fin.val q
    omega
  have hsign : b.crossingSign x = -b.crossingSign y := by
    rw [← hxe, ← hye]
    simp only [DrawnDiagram.crossingSign, hec, (exists_crossing hs' _).2]
    fin_cases ix <;> fin_cases iy <;> cases pos <;> simp at hixy ⊢
  subst hxe hye
  have hsigned : IsSignedPair b (e (.inr ix)) (e (.inr iy)) := ⟨hu', hxy, hsign⟩
  refine ⟨f, f', g, g',
    { signed := hsigned
      born := fun r s hn => (exists_mem_of_zero hu hu' eD e (fun r s => f.component r s = 0)
        (fun o o' l h => (hzero o o' l h).1) hn).elim fun _ h => pairDegree_eq_zero hsign h
      read := fun s r hn => (exists_mem_of_zero hu hu' eD e (fun r s => f'.component s r = 0)
        (fun o o' l h => (hzero o o' l h).2.1) hn).elim fun _ h => pairDegree_eq_zero hsign h
      born_twin := fun r => ((switchState b _).surjective.forall).2 fun s hn =>
        (exists_mem_of_zero hu hu' eD e (fun r s => g.component r (switchState b _ s) = 0)
          (fun o o' l h => (hzero o o' l h).2.2.1) hn).elim fun k h =>
            pairDegree_eq_zero (b := k) hsigned.sign_twin ((switchState_mem_iff s).2 h)
      read_twin := ((switchState b _).surjective.forall).2 fun s r hn =>
        (exists_mem_of_zero hu hu' eD e (fun r s => g'.component (switchState b _ s) r = 0)
          (fun o o' l h => (hzero o o' l h).2.2.2) hn).elim fun k h =>
            pairDegree_eq_zero (b := k) hsigned.sign_twin ((switchState_mem_iff s).2 h)
      into := exists_into (@resolution_twin b _ _) hu hu' eD e hixy
        (fun o o' l h => ⟨(hzero o o' l h).1, (hzero o o' l h).2.2.1⟩) fun k => (hprop k).1
      outOf := exists_outOf (@resolution_twin b _ _) hu hu' eD e hixy
        (fun o o' l h => ⟨(hzero o o' l h).2.1, (hzero o o' l h).2.2.2⟩) fun k => (hprop k).2
      inverse := fun i => (hinv hixy i).1
      inverse_gate := fun i => (hinv hixy i).2 }, iF, iF', iG, iG'⟩

/-- **Twins at a placed bigon.**  Between straight strands and a parallel bigon in the image of
the standard disc under an affine map, and between them and the bigon switched at its two
crossings, there are maps of second moves that are twins at the crossings. -/
theorem exists_isTwinMove (N : ℕ) (A : OrientedAffine) (pos : Bool) {a b : DrawnDiagram} {m : ℕ}
    (hag : AgreeOutside a b (A.map '' disc) m)
    (hin : SameInside (A.diagram strands) a (A.map '' disc) 0 m)
    (hin' : SameInside (A.diagram (bigon pos)) b (A.map '' disc) 0 m)
    {x y : Fin b.numCrossings} (hxy : x ≠ y) (hx : m ≤ (x : ℕ)) (hy : m ≤ (y : ℕ)) :
    ∃ (f : GradedChainMap N a b 0) (f' : GradedChainMap N b a 0)
      (g : GradedChainMap N a (switchAt b {x, y}) 0)
      (g' : GradedChainMap N (switchAt b {x, y}) a 0),
      IsTwinMove x y f f' g g' ∧ IsReidemeisterMap (A.map '' disc) f ∧
        IsReidemeisterMap (A.map '' disc) f' ∧ IsReidemeisterMap (A.map '' disc) g ∧
        IsReidemeisterMap (A.map '' disc) g' := by
  obtain ⟨a₀, rfl⟩ : ∃ a₀, A.diagram a₀ = a := ⟨A.symm.diagram a, A.diagram_diagram_symm a⟩
  obtain ⟨b₀, rfl⟩ : ∃ b₀, A.diagram b₀ = b := ⟨A.symm.diagram b, A.diagram_diagram_symm b⟩
  have hU : A.symm.map '' (A.map '' disc) = disc := by
    rw [Set.image_image]
    simp only [OrientedAffine.symm, AffineEquiv.symm_apply_apply, Set.image_id']
  have h₁ := A.symm.agreeOutside_diagram hag
  have h₂ := A.symm.sameInside_diagram hin
  have h₃ := A.symm.sameInside_diagram hin'
  rw [hU] at h₁ h₂ h₃
  simp only [A.diagram_symm_diagram] at h₁ h₂ h₃
  obtain ⟨f, f', g, g', htwin, iF, iF', iG, iG'⟩ :=
    exists_isTwinMove_bigon (N := N) h₁ h₂ h₃ (x := x) (y := y) hxy hx hy
  exact htwin.exists_moved A iF iF' iG iG'

end KhovanovStudies.LasagnaBraid

end
