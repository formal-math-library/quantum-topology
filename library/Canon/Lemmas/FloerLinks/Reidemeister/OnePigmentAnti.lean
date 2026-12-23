/-
The maps of an antiparallel second move with one pigment.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.OnePigmentMaps
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.AntiparallelDigon

/-!
# Antiparallel second moves with one pigment

With one pigment only the oriented resolutions have states.  There the saddle and the cup after it
go from the straight strands to the smoothed bigon, and the cap and the saddle back return: a
circle taken out and the two saddles are minus the identity each, so the two composites are the
identity.  So the pieces of the move make maps of it, whatever lies outside.

* `FloerLinks.StandardAntiBigon.exists_isHomotopyInverse_one`: the maps.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram LinkPoly.FoamEvaluation

namespace FloerLinks.StandardAntiBigon

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FoamCat
open FoamCat.StandardBigon (disc InRound intPoint_mem_disc)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {l : Bool}

/-- Along the saddle the strands run backwards or rest and change four times; along the circle
the web without it rests.  All these corners are in the disc. -/
theorem one_flow_table : ∀ l : Bool,
    let f := fun w x y => intFlowAt w (fun e => (frameEdge e).1) (fun e => (frameEdge e).2) x y
    (∀ k, InRound ((saddlePoints l).get k) ∧
      (f (strandWeight l) ((saddlePoints l).get k) ((saddlePoints l).get (k + 1)) = 0 ∨
        f (strandWeight l) ((saddlePoints l).get k) ((saddlePoints l).get (k + 1)) = -1)) ∧
    4 ∣ (Finset.univ.filter fun k =>
      f (strandWeight l) ((saddlePoints l).get (k - 1)) ((saddlePoints l).get k) ≠
        f (strandWeight l) ((saddlePoints l).get k) ((saddlePoints l).get (k + 1))).card ∧
    ∀ k, InRound ((loopPoints l false).get k) ∧
      f (strandWeight l + cycleWeight (saddlePoints l)) ((loopPoints l false).get k)
        ((loopPoints l false).get (k + 1)) = 0 := by
  decide +kernel

/-- The flows of the strands along the saddle are those of the table. -/
theorem netFlow_saddle_side (i : Surrounding l) (x y : Fin (saddlePoints l).length) :
    i.straight.netFlow (intPoint ((saddlePoints l).get x)) (intPoint ((saddlePoints l).get y)) =
      intFlowAt (strandWeight l) (fun e => (frameEdge e).1) (fun e => (frameEdge e).2)
        ((saddlePoints l).get x) ((saddlePoints l).get y) := by
  rw [netFlow_strands_inner i.inside i.agree.2.2.2.2.2.1 i.agree.2.2.2.1 _
    ((intPoint_mem_disc _).2 ((one_flow_table l).1 x).1)
    ((intPoint_mem_disc _).2 ((one_flow_table l).1 y).1)]
  exact intFlow_intPoint ..

/-- Along the circle the web without it rests. -/
theorem netFlow_circle_side (i : Surrounding l) (k) :
    i.circle.netFlow
      (i.top.bigonLoop l false (crossingAt i.inside' 0) (crossingAt i.inside' 1) k)
      (i.top.bigonLoop l false (crossingAt i.inside' 0) (crossingAt i.inside' 1) (k + 1)) = 0 := by
  obtain ⟨e, he, -⟩ := exists_loop_eq i false
  have key : ∀ {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (j : Fin n),
      Fin.cast h (j + 1) = Fin.cast h j + 1 := by
    rintro n n' _ _ rfl j
    rfl
  rw [he, he, key]
  obtain ⟨h₁, h₀⟩ := (one_flow_table l).2.2 (Fin.cast e k)
  obtain ⟨h₂, -⟩ := (one_flow_table l).2.2 (Fin.cast e k + 1)
  rw [netFlow_circleWeb i.agree i.inside i.inside' i.choices,
    polygonTurns_eq_frameFlow (cycle_table l).2.2,
    netFlow_strands_inner i.inside i.agree.2.2.2.2.2.1 i.agree.2.2.2.1 _
      ((intPoint_mem_disc _).2 h₁) ((intPoint_mem_disc _).2 h₂), ← frameFlow_add,
    ← h₀]
  exact intFlow_intPoint ..

/-- **Over the oriented choice outside the two maps are inverse and keep degrees.** -/
theorem one_inverse (i : Surrounding l) (hi : i.choices = fun _ => 0) :
    let φ := (AntiSquare.circleCup 1 i.straightened i.uncoloured 0 i.choices).comp (saddleMap 1 i)
    let ψ := (saddleBack 1 i).comp
      (AntiSquare.circleCap 1 i.straightened i.uncoloured 0 i.choices)
    ψ.comp φ = LinearMap.id ∧ φ.comp ψ = LinearMap.id ∧
      (∀ j, ∀ x ∈ StateSpace.part 1 ℤ i.straight j,
        φ x ∈ StateSpace.part 1 ℤ (i.web ![0, 0]) j) ∧
      ∀ j, ∀ x ∈ StateSpace.part 1 ℤ (i.web ![0, 0]) j,
        ψ x ∈ StateSpace.part 1 ℤ i.straight j := by
  intro φ ψ
  have hs := isCycleStep_saddle i.agree i.inside i.inside' i.choices
  have hc := AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices
  have hzero : AntiSquare.straightChoice i.straightened i.uncoloured i.choices = fun _ => 0 := by
    funext c
    refine Fin.ext ?_
    refine (val_splitState (i.straightened.colour_eq i.uncoloured) (Equiv.sumEmpty _ (Fin 0))
      (i.choices, Fin.elim0) (.inl c)).trans ?_
    rw [hi]
    rfl
  have hne : (i.straight.colourings 1).Nonempty := by
    refine OnePigment.colourings_nonempty fun e => ?_
    revert e
    show ∀ e, (i.bottom.resolution _).thickness e = 1
    rw [hzero]
    exact OnePigment.thickness_resolution_zero i.agree.2.2.2.1
  have flowS : ∀ k, i.straight.netFlow (intPoint ((saddlePoints l).get k))
      (intPoint ((saddlePoints l).get (k + 1))) = 0 ∨
      i.straight.netFlow (intPoint ((saddlePoints l).get k))
        (intPoint ((saddlePoints l).get (k + 1))) = -1 := fun k => by
    rw [netFlow_saddle_side]
    exact ((one_flow_table l).1 k).2
  have flowC := netFlow_circle_side i
  have legsS : 4 ∣ (Finset.univ.filter fun k =>
      i.straight.netFlow (intPoint ((saddlePoints l).get (k - 1)))
          (intPoint ((saddlePoints l).get k)) ≠
        i.straight.netFlow (intPoint ((saddlePoints l).get k))
          (intPoint ((saddlePoints l).get (k + 1)))).card := by
    simp only [netFlow_saddle_side]
    exact (one_flow_table l).2.1
  have hleS := fun k => (flowS k).elim (fun e => e.le) fun e => e.le.trans (by norm_num)
  have hneC := OnePigment.exists_colourings_step hs hne hleS
  obtain ⟨s₀, s₁⟩ := OnePigment.map_symm_comp_map hs (i.bottom.isDualWeb_resolution 1 _)
    (isDualWeb_pieceWeb _ 1) hne hleS legsS
  obtain ⟨c₀, c₁⟩ := OnePigment.map_symm_comp_map hc (isDualWeb_pieceWeb _ 1)
    (i.top.isDualWeb_resolution 1 _) hneC (fun k => (flowC k).le) (by
      rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ => ?_)]
      · exact dvd_zero 4
      have := flowC (k - 1)
      rw [sub_add_cancel] at this
      rw [this, flowC k]
      exact fun h => h rfl)
  have hdot : (dotPower 0 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ) = 1 :=
    Subtype.ext (by simp [dotPower])
  have hcup : AntiSquare.circleCup 1 i.straightened i.uncoloured 0 i.choices =
      (hc.slab 1).map (isDualWeb_pieceWeb _ 1) (i.top.isDualWeb_resolution 1 _) := by
    rw [← hdot]
    rfl
  have hcap : AntiSquare.circleCap 1 i.straightened i.uncoloured 0 i.choices =
      (hc.symm.slab 1).map (i.top.isDualWeb_resolution 1 _) (isDualWeb_pieceWeb _ 1) := by
    rw [← hdot]
    rfl
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, fun j x hx => ?_,
    fun j x hx => ?_⟩
  · have hc' := LinearMap.congr_fun c₀ (saddleMap 1 i x)
    have hs' := LinearMap.congr_fun s₀ x
    simp only [φ, ψ, saddleMap, saddleBack, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.id_coe, id_eq, hcup, hcap] at hc' hs' ⊢
    rw [hc', map_neg, hs', neg_neg]
  · have hs' := LinearMap.congr_fun s₁
      (AntiSquare.circleCap 1 i.straightened i.uncoloured 0 i.choices x)
    have hc' := LinearMap.congr_fun c₁ x
    simp only [φ, ψ, saddleMap, saddleBack, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.id_coe, id_eq, hcup, hcap] at hc' hs' ⊢
    rw [hs', map_neg, hc', neg_neg]
  · simp only [φ, LinearMap.comp_apply, hcup]
    exact OnePigment.map_mem_part hc _ _ (fun k => .inl (flowC k))
      (OnePigment.map_mem_part hs _ _ flowS hx)
  · simp only [ψ, LinearMap.comp_apply, hcap]
    exact OnePigment.map_symm_mem_part hs _ _ flowS
      (OnePigment.map_symm_mem_part hc _ _ (fun k => .inl (flowC k)) hx)

/-- **The maps of a standard antiparallel second move with one pigment are made of the pieces of the
move**, whatever lies outside. -/
theorem exists_isHomotopyInverse_one {E E' : DrawnDiagram} {m : ℕ} (hA : AgreeOutside E E' disc m)
    (hs : SameInside (strands l) E disc 0 m) (hs' : SameInside (bigon l false) E' disc 0 m) :
    ∃ (F : GradedChainMap 1 E E' 0) (G : GradedChainMap 1 E' E 0),
      IsLocalMapWith disc m (forth 1 l) F ∧ IsLocalMapWith disc m (back 1 l) G ∧
        F.IsHomotopyInverse G := by
  have key : ∀ r R, r = (fun _ => 0) → R = (fun _ => 0) → SameOuter E E' m r R →
      ∃ (φ : StateSpace 1 ℤ (E.resolution r) →ₗ[SymPoly 1 ℤ] StateSpace 1 ℤ (E'.resolution R))
        (ψ : StateSpace 1 ℤ (E'.resolution R) →ₗ[SymPoly 1 ℤ] StateSpace 1 ℤ (E.resolution r)),
        IsPieceSum disc [foldTerm 1 l] φ ∧ IsPieceSum disc [unfoldTerm 1 l] ψ ∧
          ψ.comp φ = LinearMap.id ∧ φ.comp ψ = LinearMap.id ∧
          (∀ j, ∀ x ∈ StateSpace.part 1 ℤ (E.resolution r) j,
            φ x ∈ StateSpace.part 1 ℤ (E'.resolution R) j) ∧
          ∀ j, ∀ x ∈ StateSpace.part 1 ℤ (E'.resolution R) j,
            ψ x ∈ StateSpace.part 1 ℤ (E.resolution r) j := by
    intro r R hr hR h
    obtain ⟨o, a, rfl, rfl⟩ := exists_choices hA hs hs' h
    let i : Surrounding l := ⟨E, E', m, hA, hs, hs', o⟩
    obtain rfl : a = ![0, 0] := funext fun c => Fin.ext <|
      (AntiSquare.val_choice i.straightened i.uncoloured o a c).symm.trans (by
        rw [hR]
        fin_cases c <;> rfl)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := one_inverse i <| funext fun c => Fin.ext <|
      (AntiSquare.val_choice_crossing i.straightened i.uncoloured o _ c).symm.trans (by
        rw [hR]
        rfl)
    exact ⟨_, _, isPieceSum_foldTerm i, isPieceSum_unfoldTerm i, h₁, h₂, h₃, h₄⟩
  obtain ⟨φ, ψ, hφ, hψ, h, h', d, d'⟩ := key _ _ rfl rfl fun _ _ _ _ => rfl
  obtain ⟨F, G, hFG, hF, hG⟩ :=
    OnePigment.exists_isHomotopyInverse_of_inverse hA.2.2.2.1 hA.2.2.2.2.1 d d' h h'
  have hzero := forth_back_zero (N := 1) (l := l)
  refine ⟨F, G, OnePigment.isLocalMapWith_of_component hA (fun r R ho => ?_) (hzero.1 ▸ hφ) hF,
    OnePigment.isLocalMapWith_of_component hA.symm (fun R r ho => ?_) (hzero.2 ▸ hψ) hG, hFG⟩
  · obtain ⟨o, a, rfl, rfl⟩ := exists_choices hA hs hs' ho
    let i : Surrounding l := ⟨E, E', m, hA, hs, hs', o⟩
    rw [(forth_back_innerState hA hs hs' _ o a).1]
    split_ifs with h₀ h₁
    · subst h₀
      exact ⟨_, isPieceSum_foldTerm i⟩
    · subst h₁
      exact ⟨_, isPieceSum_upTerm i⟩
    · exact ⟨0, IsPieceSum.nil⟩
  · obtain ⟨o, a, rfl, rfl⟩ := exists_choices hA hs hs' (FoamCat.StandardBigon.sameOuter_comm.1 ho)
    let i : Surrounding l := ⟨E, E', m, hA, hs, hs', o⟩
    rw [(forth_back_innerState hA hs hs' _ o a).2]
    split_ifs with h₀ h₁
    · subst h₀
      exact ⟨_, isPieceSum_unfoldTerm i⟩
    · subst h₁
      exact ⟨_, (isPieceSum_downTerm i).neg⟩
    · exact ⟨0, IsPieceSum.nil⟩

end FloerLinks.StandardAntiBigon
