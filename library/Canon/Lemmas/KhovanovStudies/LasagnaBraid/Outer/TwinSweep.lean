/-
Twin moves joined by twin shapes give homotopic composites.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.MoveTwin
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SmoothPart
import Canon.Lemmas.FloerLinks.Sweep.MarkedStep

/-!
# Twin sweeps

A birth, maps of twin shape and a death make two composites.  Each is a part through the smoothed
pairs plus a part through the pairs of webs.  The two smoothed parts are one split part and the
two web parts are proportional up to homotopy.  If at a survivor where the smoothed part has an
entry to a survivor both composites have none, the proportion is one and the composites are
homotopic.

* `KhovanovStudies.LasagnaBraid.commutes_comp`: commuting squares of parts compose.
* `KhovanovStudies.LasagnaBraid.isHomotopic_of_twinShape`: **the composites are homotopic.**
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D D' D'' E E' E'' : DrawnDiagram} {P : Set D.State} {P' : Set D'.State}
  {P'' : Set D''.State} {Q : Set E.State} {Q' : Set E'.State} {Q'' : Set E''.State}

/-- Squares of parts that commute up to homotopy compose. -/
theorem commutes_comp {ι : PartMap N D E P Q 0} {ι' : PartMap N D' E' P' Q' 0}
    {ι'' : PartMap N D'' E'' P'' Q'' 0} {u : PartMap N D D' P P' 0} {v : PartMap N E E' Q Q' 0}
    {u' : PartMap N D' D'' P' P'' 0} {v' : PartMap N E' E'' Q' Q'' 0}
    (h : PartMap.IsHomotopic (u.comp ι') (ι.comp v))
    (h' : PartMap.IsHomotopic (u'.comp ι'') (ι'.comp v')) :
    PartMap.IsHomotopic ((u.comp u').comp ι'') (ι.comp (v.comp v')) :=
  .trans (.of_eq fun i => by simp only [PartMap.comp_toFun, LinearMap.comp_assoc])
    ((h'.comp_left u).trans (.trans
      (.of_eq fun i => by simp only [PartMap.comp_toFun, LinearMap.comp_assoc])
      ((h.comp_right v').trans
        (.of_eq fun i => by simp only [PartMap.comp_toFun, LinearMap.comp_assoc]))))

variable {D₀ D₁ : DrawnDiagram} {x y : Fin D.numCrossings} {x' y' : Fin D'.numCrossings}

/-- **The composites of twins are homotopic** if at one survivor both have no entry wherever the
smoothed part has one at a survivor. -/
theorem isHomotopic_of_twinShape (hD₀ : D₀.IsUncoloured) (hD₁ : D₁.IsUncoloured)
    {B : GradedChainMap N D₀ D 0} {B' : GradedChainMap N D D₀ 0}
    {B₂ : GradedChainMap N D₀ (switchAt D {x, y}) 0}
    {B₂' : GradedChainMap N (switchAt D {x, y}) D₀ 0}
    (hB : IsTwinMove x y B B' B₂ B₂')
    {C : GradedChainMap N D' D₁ 0} {C' : GradedChainMap N D₁ D' 0}
    {C₂ : GradedChainMap N (switchAt D' {x', y'}) D₁ 0}
    {C₂' : GradedChainMap N D₁ (switchAt D' {x', y'}) 0}
    (hC : IsTwinMove x' y' C' C C₂' C₂) {H : GradedChainMap N D D' 0}
    {H' : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    (hH : HasTwinShape x y x' y' H H') {u : Coloured N D₀} (hu : IsSurvivor u)
    (hdot : ∀ f : GradedChainMap N D D' 0, KeepsEnds y y' f → ∀ v v' w, IsSurvivor w →
      componentEntries B u v ≠ 0 → v.1 ∈ pairStates D x y 0 → componentEntries f v v' ≠ 0 →
      v'.1 ∈ pairStates D' x' y' 0 → componentEntries C v' w ≠ 0 →
      componentEntries (FoamKom.compose (FoamKom.compose B H) C) u w = 0 ∧
        componentEntries (FoamKom.compose (FoamKom.compose B₂ H') C₂) u w = 0) :
    FoamKom.IsHomotopic (FoamKom.compose (FoamKom.compose B H) C)
      (FoamKom.compose (FoamKom.compose B₂ H') C₂) := by
  obtain ⟨h, h', f, g, hf, hg, hHf, hHg, hkf, -, hp, hu0, hsp⟩ := hH
  -- the parts of the births and of the deaths
  obtain ⟨z₁, -, e₁⟩ := hB.exists_born 1
  obtain ⟨z₂, -, e₂⟩ := hC.exists_read 1
  obtain ⟨z₃, hz₃, e₃⟩ := hB.exists_born 0
  obtain ⟨z₄, hz₄, e₄⟩ := hC.exists_read 0
  obtain rfl := hz₃ rfl
  obtain rfl := hz₄ rfl
  simp only [one_zsmul] at e₃ e₄
  let bB := fun b : ℕ => cutBorn (b := b) hB.signed.ne hB.born
    fun _ hr => pairDegree_eq_zero hB.signed.sign hr
  let bB₂ := fun b : ℕ => cutBorn (D := switchAt D {x, y}) (b := b) hB.signed.ne_twin hB.born_twin
    fun _ hr => pairDegree_eq_zero hB.signed.sign_twin hr
  let bC := fun b : ℕ => cutRead (b := b) hC.signed.ne hC.read
    fun _ hr => pairDegree_eq_zero hC.signed.sign hr
  let bC₂ := fun b : ℕ => cutRead (D := switchAt D' {x', y'}) (b := b) hC.signed.ne_twin
    hC.read_twin fun _ hr => pairDegree_eq_zero hC.signed.sign_twin hr
  let U : ℕ → PartMap N D₀ D₁ Set.univ Set.univ 0 :=
    fun b => ((bB b).comp (hf.cut b)).comp (bC b)
  let V : ℕ → PartMap N D₀ D₁ Set.univ Set.univ 0 :=
    fun b => ((bB₂ b).comp (hg.cut b)).comp (bC₂ b)
  -- the smoothed parts are one split part
  have h0 : PartMap.IsHomotopic (U 0) (V 0) :=
    .trans (.of_eq fun i => by
        simp only [PartMap.comp_toFun, wholePart_toFun]
        rfl)
      ((commutes_comp (ι := wholePart N D₀) (ι'' := wholePart N D₁)
        (commutes_comp (.of_eq e₃) hu0) (.of_eq e₄)).trans
          (.of_eq fun i => by simp only [PartMap.comp_toFun, wholePart_toFun, LinearMap.comp_id, V,
            bB₂, bC₂]))
  have hsplit : IsSplitPart (U 0) := (hB.isSplitPart_born.comp hsp).comp hC.isSplitPart_read
  -- the web parts are proportional
  obtain ⟨z, hz⟩ := ((IsProportional.comp (ι := wholePart N D₀) ⟨z₁, .of_eq e₁⟩ hp).comp
    (ι'' := wholePart N D₁) ⟨z₂, .of_eq e₂⟩)
  have h1 : PartMap.IsHomotopic (PartMap.zsmul z (U 1)) (V 1) :=
    .trans (.of_eq fun i => by
        simp only [PartMap.zsmul_toFun, PartMap.comp_toFun, wholePart_toFun, LinearMap.id_comp, U,
          bB, bC])
      (hz.trans (.of_eq fun i => by
        simp only [PartMap.comp_toFun, wholePart_toFun, LinearMap.comp_id, V, bB₂, bC₂]))
  -- the composites of the monotone representatives are the sums of the two parts
  let S := (U 0).toChainMap
  let p := (U 1).toChainMap
  let f' := FoamKom.compose (FoamKom.compose B f) C
  let g' := FoamKom.compose (FoamKom.compose B₂ g) C₂
  have hf' : ∀ i, f'.toFun i = S.toFun i + p.toFun i := fun i => by
    obtain ⟨S', P', he, hS', hP'⟩ := exists_pairSplit hB.signed.uncoloured hB.signed.ne
      hB.signed.sign hB.born hC.read hf.monotone hf.keep
    refine (he i).trans (congrArg₂ (· + ·) ((hS' i).trans ?_) ((hP' i).trans ?_)) <;>
      exact sweep_part hB.signed.ne hC.signed.ne hB.signed.sign hB.born hC.read hf i
  have hg' : ∀ i, g'.toFun i = (V 0).toChainMap.toFun i + (V 1).toChainMap.toFun i := fun i => by
    obtain ⟨S', P', he, hS', hP'⟩ := exists_pairSplit (B := switchAt D {x, y})
      (B' := switchAt D' {x', y'}) hB.signed.uncoloured hB.signed.ne_twin hB.signed.sign_twin
      hB.born_twin hC.read_twin hg.monotone hg.keep
    refine (he i).trans (congrArg₂ (· + ·) ((hS' i).trans ?_) ((hP' i).trans ?_)) <;>
      exact sweep_part (D := switchAt D {x, y}) (D' := switchAt D' {x', y'}) hB.signed.ne_twin
        hC.signed.ne_twin hB.signed.sign_twin hB.born_twin hC.read_twin hg i
  let g'' : GradedChainMap N D₀ D₁ 0 :=
    { toFun := fun i => S.toFun i + z • p.toFun i
      comm := fun i i' => by
        rw [LinearMap.comp_add, LinearMap.add_comp, S.comm, LinearMap.comp_smul,
          LinearMap.smul_comp, p.comm]
      shifts := fun i j w hw => by
        rw [LinearMap.add_apply, LinearMap.smul_apply]
        exact add_mem (S.shifts i j w hw) (zsmul_mem (p.shifts i j w hw) z) }
  have hgg : FoamKom.IsHomotopic g'' g' := by
    obtain ⟨-, l, l0, ls, le⟩ := PartMap.isHomotopic_iff.1 h0
    obtain ⟨-, k, k0, ks, ke⟩ := PartMap.isHomotopic_iff.1 h1
    refine ⟨rfl, fun i i' => l i i' + k i i', fun i i' hi => by simp [k0 i i' hi, l0 i i' hi],
      fun i i' j w hw => add_mem (ls i i' j w hw) (ks i i' j w hw), fun i => ?_⟩
    rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ← le, ← ke, hg' i]
    show _ - (S.toFun i + z • p.toFun i) = (_ - S.toFun i) + (_ - z • p.toFun i)
    abel
  -- a survivor to which the smoothed part has an entry
  obtain ⟨w, hw, hSw⟩ := exists_survivor_entry_of_split hD₀ hD₁ hsplit hu
  have hne : familyEntries (U 0).toFun u w ≠ 0 := by
    rwa [show componentEntries (U 0).toChainMap = familyEntries (U 0).toFun from
      (familyEntries_toFun _).symm] at hSw
  have hmul : familyEntries (U 0).toFun = familyEntries (bB 0).toFun *
      familyEntries (hf.cut 0).toFun * familyEntries (bC 0).toFun := by
    rw [← familyEntries_comp, ← familyEntries_comp]
    rfl
  rw [hmul, familyEntries_cut B (bB 0) fun i => rfl,
    familyEntries_cut f (hf.cut 0) fun i => rfl, familyEntries_cut C (bC 0) fun i => rfl,
    gateEntries_univ, gateEntries_univ, Matrix.one_mul, Matrix.mul_one] at hne
  obtain ⟨v', h₁, h₂⟩ := exists_of_mul_ne_zero hne
  obtain ⟨v, h₃, h₄⟩ := exists_of_mul_ne_zero h₁
  classical
  simp only [Matrix.mul_apply, gateEntries_apply, mul_ite, ite_mul, one_mul, mul_one, zero_mul,
    mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ne_eq, ite_eq_right_iff, Classical.not_imp] at h₂ h₃ h₄
  obtain ⟨hf0, hg0⟩ := hdot f hkf v v' w hw h₃.2 h₃.1 h₄.2.2 h₄.1 h₂.2
  exact isHomotopic_of_twins hD₀ hD₁ (e := S) (p := p)
    ((hHf.compose_left B).compose_right C)
    (((hHg.compose_left B₂).compose_right C₂).trans hgg.symm) hf' (fun _ => rfl) hu hw hf0 hg0 hSw

end KhovanovStudies.LasagnaBraid

end
