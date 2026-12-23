/-
The smoothed parts of a sweep and of the opposite sweep.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SweepParts
import Canon.Lemmas.FloerLinks.Monochrome.Survivors
import Canon.Lemmas.FloerLinks.Sweep.LocalStep
import Canon.Lemmas.FoamCategories.Lasagna.OuterCrossing

/-!
# Smoothed parts

The two sweeps have one part through the pair smoothed, this part has an inverse on one side, and
its entries keep the pigments at the ends of the waiting crossing.  So at every survivor it has an
entry at a survivor with the same pigment beside the waiting crossing, where a map that carries
the other strand there has none.  This is what the test of twins needs.

* `FurtherProofs.LasagnaBraid.IsSmoothTwin`: one part with a left inverse, with `comp`.
* `FurtherProofs.LasagnaBraid.KeepsEnds`: the pigments at the ends of a crossing are kept.
* `FurtherProofs.LasagnaBraid.exists_survivor_entry`: an entry at a survivor.
* `FurtherProofs.LasagnaBraid.isHomotopic_of_smoothParts`: **twins with one smoothed part**.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D D' D'' E E' E'' : DrawnDiagram} {P : Set D.State} {P' : Set D'.State}
  {P'' : Set D''.State} {Q : Set E.State} {Q' : Set E'.State} {Q'' : Set E''.State}

/-- The identity of a part. -/
def idPart (N : ℕ) (D : DrawnDiagram) (P : Set D.State) : PartMap N D D P P 0 where
  toFun i := gate D P i
  gate_comp _ := LinearMap.ext fun _ => gate_gate _
  comp_gate _ := LinearMap.ext fun _ => gate_gate _
  comm _ _ := rfl
  shifts i j _ hx := by
    rw [add_zero]
    exact gate_mem hx

theorem idPart_toFun (i : ℤ) : (idPart N D P).toFun i = gate D P i :=
  rfl

/-- A map of parts with an inverse after it, up to a homotopy inside the part. -/
def IsLeftInvertible (u : PartMap N D D' P P' 0) : Prop :=
  ∃ T : PartMap N D' D P' P 0, PartMap.IsHomotopic (u.comp T) (idPart N D P)

/-- Such maps compose. -/
theorem IsLeftInvertible.comp {u : PartMap N D D' P P' 0} {u' : PartMap N D' D'' P' P'' 0}
    (h : IsLeftInvertible u) (h' : IsLeftInvertible u') : IsLeftInvertible (u.comp u') := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  refine ⟨T'.comp T, .trans (.of_eq fun i => ?_) (((hT'.comp_right T).comp_left u).trans
    (.trans (.of_eq fun i => ?_) hT))⟩
  · simp only [PartMap.comp_toFun, LinearMap.comp_assoc]
  · simp only [PartMap.comp_toFun, idPart_toFun]
    rw [T.comp_gate]

/-- Twins have one part, matched by `ι` and `ι'`, and it has a left inverse. -/
def IsSmoothTwin (ι : PartMap N D E P Q 0) (ι' : PartMap N D' E' P' Q' 0)
    (u : PartMap N D D' P P' 0) (v : PartMap N E E' Q Q' 0) : Prop :=
  PartMap.IsHomotopic (u.comp ι') (ι.comp v) ∧ IsLeftInvertible u

/-- **One part composes to one part.** -/
theorem IsSmoothTwin.comp {ι : PartMap N D E P Q 0} {ι' : PartMap N D' E' P' Q' 0}
    {ι'' : PartMap N D'' E'' P'' Q'' 0} {u : PartMap N D D' P P' 0} {v : PartMap N E E' Q Q' 0}
    {u' : PartMap N D' D'' P' P'' 0} {v' : PartMap N E' E'' Q' Q'' 0}
    (h : IsSmoothTwin ι ι' u v) (h' : IsSmoothTwin ι' ι'' u' v') :
    IsSmoothTwin ι ι'' (u.comp u') (v.comp v') :=
  ⟨.trans (.of_eq fun i => by simp only [PartMap.comp_toFun, LinearMap.comp_assoc])
      ((h'.1.comp_left u).trans (.trans
        (.of_eq fun i => by simp only [PartMap.comp_toFun, LinearMap.comp_assoc])
        ((h.1.comp_right v').trans
          (.of_eq fun i => by simp only [PartMap.comp_toFun, LinearMap.comp_assoc])))),
    h.2.comp h'.2⟩

/-- One part read at equal maps. -/
theorem IsSmoothTwin.of_eq {ι : PartMap N D E P Q 0} {ι' : PartMap N D' E' P' Q' 0}
    {u w : PartMap N D D' P P' 0} {v t : PartMap N E E' Q Q' 0} (h : IsSmoothTwin ι ι' u v)
    (hu : ∀ i, w.toFun i = u.toFun i) (hv : ∀ i, t.toFun i = v.toFun i) :
    IsSmoothTwin ι ι' w t := by
  obtain ⟨h, T, hT⟩ := h
  exact ⟨.trans (.of_eq fun i => by simp only [PartMap.comp_toFun, hu])
      (h.trans (.of_eq fun i => by simp only [PartMap.comp_toFun, hv])),
    T, .trans (.of_eq fun i => by simp only [PartMap.comp_toFun, hu]) hT⟩

/-- The pieces at the four ends of a crossing. -/
def IsEnd (k : Fin 8) : Prop := k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7

/-- Along the entries the pigments at the ends of a crossing are kept. -/
def KeepsEnds (y : Fin D.numCrossings) (y' : Fin D'.numCrossings) {d : ℤ}
    (f : GradedChainMap N D D' d) : Prop :=
  ∀ u w, componentEntries f u w ≠ 0 → ∀ k, IsEnd k →
    pigments u (.inr (y, k)) = pigments w (.inr (y', k))

/-- Such maps compose. -/
theorem KeepsEnds.comp {y : Fin D.numCrossings} {y' : Fin D'.numCrossings}
    {y'' : Fin D''.numCrossings} {f : GradedChainMap N D D' 0} {g : GradedChainMap N D' D'' 0}
    {h : GradedChainMap N D D'' 0} (hf : KeepsEnds y y' f) (hg : KeepsEnds y' y'' g)
    (hh : ∀ i, h.toFun i = (g.toFun i).comp (f.toFun i)) : KeepsEnds y y'' h := by
  intro u w hne k hk
  rw [componentEntries_of_comp f g h hh] at hne
  obtain ⟨v, hv, hv'⟩ := exists_of_mul_ne_zero hne
  exact (hf u v hv k hk).trans (hg v w hv' k hk)

/-- **A map made of pieces keeps the ends of a crossing outside.** -/
theorem keepsEnds_of_isLocalMapWith (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {U : Set (ℝ × ℝ)} {m : ℕ} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {d : ℤ}
    {f : GradedChainMap N D D' d} (hA : AgreeOutside D D' U m) (hf : IsLocalMapWith U m tf f)
    {y : Fin D.numCrossings} {y' : Fin D'.numCrossings} (e : (y : ℕ) = y') (hy : (y : ℕ) < m) :
    KeepsEnds y y' f := fun _ _ hne k hk =>
  pigments_eq_of_componentEntries_ne_zero hA hf hne
    ⟨fun r => thickness_end hD r y hk, fun r => thickness_end hD' r y' hk,
      congrFun (hA.node_eq e hy) _, congrFun (hA.node_eq e hy) _,
      hA.2.2.2.2.2.1.pieceTail_notMem_or_pieceHead_notMem hA.1 hy k⟩

open Classical in
/-- **A map with a left inverse has an entry from each survivor to some survivor.** -/
theorem exists_survivor_entry (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {S : GradedChainMap N D D' 0} {T : GradedChainMap N D' D 0}
    (h : FoamKom.IsHomotopic (FoamKom.compose S T) (FoamKom.identity N D)) {u : Coloured N D}
    (hu : IsSurvivor u) : ∃ w, IsSurvivor w ∧ componentEntries S u w ≠ 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨K, -, hK⟩ := FloerLinks.Monochrome.exists_contraction (N := N) hD'
  have hcyc : Matrix.vecMul (componentEntries S u) (∑ c, stepEntries N D' c) = 0 := by
    funext w
    show (componentEntries S * ∑ c, stepEntries N D' c) u w = 0
    rw [componentEntries_comm S, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun v _ => mul_eq_zero_of_left (hu.sum_stepEntries_eq_zero hD v).1 _
  have hbdry : Matrix.vecMul (Matrix.vecMul (componentEntries S u) K)
      (∑ c, stepEntries N D' c) = componentEntries S u := by
    have e := congrArg (Matrix.vecMul (componentEntries S u)) hK
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hcyc,
      Matrix.zero_vecMul, zero_add] at e
    rw [e]
    funext w
    rw [Matrix.vecMul_diagonal]
    split_ifs with hw
    · rw [mul_zero, hnone w hw]
    · rw [mul_one]
  have h0 : componentEntries (FoamKom.compose S T) u u = 0 := by
    rw [componentEntries_compose, Matrix.mul_apply]
    show Matrix.vecMul (componentEntries S u) (componentEntries T) u = 0
    rw [← hbdry, Matrix.vecMul_vecMul, ← componentEntries_comm, ← Matrix.vecMul_vecMul]
    exact Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ (hu.sum_stepEntries_eq_zero hD v).2
  rw [componentEntries_eq_of_isHomotopic hD hD h hu hu, componentEntries_identity,
    Matrix.one_apply_eq] at h0
  exact one_ne_zero h0

/-- **Twins with one smoothed part.**  Two maps that are, up to homotopy, one map plus proportional
parts are homotopic if the one map has a left inverse and keeps the pigment of a piece from a
piece `e`, and both maps carry to it the dot of a piece with another pigment than `e`. -/
theorem isHomotopic_of_smoothParts (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {f g f' g' S S₂ P Q zP : GradedChainMap N D D' 0} {T : GradedChainMap N D' D 0} {z : ℤ}
    (hf : FoamKom.IsHomotopic f f') (hg : FoamKom.IsHomotopic g g')
    (hf' : ∀ i, f'.toFun i = S.toFun i + P.toFun i)
    (hg' : ∀ i, g'.toFun i = S₂.toFun i + Q.toFun i) (hS : FoamKom.IsHomotopic S S₂)
    (hzP : ∀ i, zP.toFun i = z • P.toFun i) (hQ : FoamKom.IsHomotopic zP Q)
    (hT : FoamKom.IsHomotopic (FoamKom.compose S T) (FoamKom.identity N D))
    {α α' ι : Type*} {m₁ : α → Fin D.numCrossings} {m₂ : α → Fin D'.numCrossings}
    {n₁ : α' → Fin D.numCrossings} {n₂ : α' → Fin D'.numCrossings}
    {π : ι → D.Piece} {π' : ι → D'.Piece} (hcf : IsCarried f m₁ m₂ π π')
    (hcg : IsCarried g n₁ n₂ π π') {p : ι} {e : D.Piece}
    (hkeep : ∀ u v, componentEntries S u v ≠ 0 → dotValue u e = dotValue v (π' p))
    {x : Coloured N D} (hx : IsSurvivor x) (hne : dotValue x (π p) ≠ dotValue x e) :
    FoamKom.IsHomotopic f g := by
  let g'' : GradedChainMap N D D' 0 :=
    { toFun := fun i => S.toFun i + z • P.toFun i
      comm := fun i i' => by
        rw [LinearMap.comp_add, LinearMap.add_comp, S.comm, LinearMap.comp_smul,
          LinearMap.smul_comp, P.comm]
      shifts := fun i j y hy => by
        rw [LinearMap.add_apply, LinearMap.smul_apply]
        exact add_mem (S.shifts i j y hy) (zsmul_mem (P.shifts i j y hy) z) }
  have hgg : FoamKom.IsHomotopic g'' g' := by
    obtain ⟨-, h, h0, hs, he⟩ := hQ
    obtain ⟨-, l, l0, ls, le⟩ := hS
    refine ⟨rfl, fun i i' => l i i' + h i i', fun i i' hi => by simp [h0 i i' hi, l0 i i' hi],
      fun i i' j y hy => add_mem (ls i i' j y hy) (hs i i' j y hy), fun i => ?_⟩
    rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ← le, ← he, hg' i, hzP i]
    show _ - (S.toFun i + z • P.toFun i) = _
    abel
  obtain ⟨w, hw, hSw⟩ := exists_survivor_entry hD hD' hT hx
  have hdot : dotValue x (π p) ≠ dotValue w (π' p) := fun eq => hne (eq.trans (hkeep x w hSw).symm)
  exact isHomotopic_of_twins hD hD' (e := S) (p := P) hf (hg.trans hgg.symm) hf' (fun _ => rfl)
    hx hw (componentEntries_eq_zero_of_isCarried hD hD' hcf hx hw hdot)
    (componentEntries_eq_zero_of_isCarried hD hD' hcg hx hw hdot) hSw

end FurtherProofs.LasagnaBraid
