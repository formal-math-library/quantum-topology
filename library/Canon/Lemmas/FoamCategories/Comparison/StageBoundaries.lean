/-
A step of a stage at tuples of states that do not fit.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageInstance
import Canon.Lemmas.FoamCategories.Comparison.VanishingStates

/-!
# Steps of a stage into or out of states that do not fit

A step between the terms of two tuples of states commutes with the differential of the
factorizations, so it takes cycles to cycles and boundaries to boundaries.  At a tuple that does
not fit every cycle is a boundary.  So a step into or out of such a tuple takes every cycle to a
boundary.

* `FoamCat.ColouredKR.totalD_splitStep`: a step commutes with the differential.
* `FoamCat.ColouredKR.mk_splitStep_eq_zero`: a step at a tuple without homology.
* `FoamCat.mk_splitStep_stage_eq_zero`: **the steps at tuples that do not fit**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

namespace ColouredKR

variable {k σ : Type} [CommRing k] {m : ℕ} {F : Fin m → Factor k σ} {S : Fin m → Type}
  {P : ∀ l, StateSplit (F l) (S l)}

/-- **A step between two tuples of states commutes with the differential** of the
factorizations, if that commutes with `δ` and flips parities. -/
theorem totalD_splitStep [∀ l, Fintype (S l)]
    (hcomm : totalD F ∘ₗ totalDelta F = totalDelta F ∘ₗ totalD F)
    (hflip : ∀ l g h, (F l).d g h ≠ 0 → (F l).parity h = (F l).parity g + 1) (s s' : ∀ l, S l)
    (x : Total (splitTerms P s)) :
    totalD (splitTerms P s') (splitStep P s s' x) =
      splitStep P s s' (totalD (splitTerms P s) x) := by
  classical
  let p : Fin m → ZMod 2 := fun l => (P l).parityShift
  let st := fun l => (P l).state
  have hst : ∀ l g h, (F l).d g h ≠ 0 → st l h = st l g := fun l => (P l).state_d
  have hflip' : ∀ (t : ∀ l, S l) l g h, (stateFamily F st t l).d g h ≠ 0 →
      (stateFamily F st t l).parity h = (stateFamily F st t l).parity g + 1 :=
    fun t l g h hne => hflip l g.1 h.1 hne
  have hR : ∀ (t : ∀ l, S l) z, totalReindex (F' := splitTerms P t) (fun l => (P l).equiv (t l)) p
        (totalD (stateFamily F st t) z) =
      totalD (splitTerms P t) (totalReindex (fun l => (P l).equiv (t l)) p z) := fun t =>
    totalReindex_totalD _ p (fun l g => ((P l).equiv_spec (t l) g).1)
      (fun l g => ((P l).equiv_spec (t l) g).2.1) (hflip' t)
  let T := LinearEquiv.ofBijective _ (totalReindex_bijective
    (F := stateFamily F st s) (F' := splitTerms P s) (fun l => (P l).equiv (s l)) p)
  obtain ⟨z, rfl⟩ := T.surjective x
  have hT : totalD (splitTerms P s) (T z) = T (totalD (stateFamily F st s) z) := (hR s z).symm
  have hstep : ∀ z, splitStep P s s' (T z) = totalReindex (fun l => (P l).equiv (s' l)) p
      (stateProj F st s' (totalDelta F (stateIncl F st s z))) := fun z =>
    congrArg (fun w => totalReindex (fun l => (P l).equiv (s' l)) p
      (stateProj F st s' (totalDelta F (stateIncl F st s w)))) (T.symm_apply_apply z)
  rw [hT, hstep, hstep, ← hR, ← stateProj_totalD hst, stateIncl_totalD hst]
  exact congrArg (fun w => totalReindex _ p (stateProj F st s' w))
    (LinearMap.congr_fun hcomm _)

/-- **A step takes a cycle to a boundary**, modulo the boundaries, if at either of its two tuples
every cycle is a boundary. -/
theorem mk_splitStep_eq_zero [∀ l, Fintype (S l)]
    (hcomm : totalD F ∘ₗ totalDelta F = totalDelta F ∘ₗ totalD F)
    (hflip : ∀ l g h, (F l).d g h ≠ 0 → (F l).parity h = (F l).parity g + 1) {s s' : ∀ l, S l}
    (hexact : LinearMap.ker (totalD (splitTerms P s)) ≤ LinearMap.range (totalD (splitTerms P s)) ∨
      LinearMap.ker (totalD (splitTerms P s')) ≤ LinearMap.range (totalD (splitTerms P s')))
    {wt : σ → ℤ} {ε : ZMod 2} {i j : ℤ} (q : homologyPart (splitTerms P s) wt ε i j)
    {x : Total (splitTerms P s)} (hx : q.1 = Submodule.Quotient.mk x) (a : k) :
    (Submodule.Quotient.mk (a • splitStep P s s' x) :
      Total (splitTerms P s') ⧸ boundaryPart (splitTerms P s')) = 0 := by
  have hstep := totalD_splitStep (P := P) hcomm hflip s s'
  obtain ⟨x₀, ⟨-, hx₀⟩, hq⟩ := q.2
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).1 (hx.symm.trans hq.symm)
  have hx' : x = x₀ + totalD (splitTerms P s) z := eq_add_of_sub_eq' hz.symm
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem _ a ?_)
  obtain ⟨y, hy⟩ : ∃ y, totalD (splitTerms P s') y = splitStep P s s' x₀ := by
    rcases hexact with h | h
    · obtain ⟨y, rfl⟩ := h hx₀
      exact ⟨_, hstep y⟩
    · exact h (LinearMap.mem_ker.2 ((hstep x₀).trans
        ((congrArg _ (show totalD _ x₀ = 0 from hx₀)).trans (map_zero _))))
  refine ⟨y + splitStep P s s' z, ?_⟩
  show totalD (splitTerms P s') (y + splitStep P s s' z) = _
  rw [map_add, hy, hstep, ← map_add, hx']

end ColouredKR

variable {n s : ℕ} {k : Type} [Field k] [CharZero k]

/-- The two differentials of the family of a stage commute. -/
theorem totalD_totalDelta_stage {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
    (h : IsTokenPath u ls v) (hL : 0 < ls.length)
    (hf : ∀ i : Fin ls.length, ∃ t : TokenLayer.State ls[(i : ℕ)], TokenLayer.Fitting _ t)
    {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) :
    let F := mappedFamily n χ
      (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf k n)
    totalD F ∘ₗ totalDelta F = totalDelta F ∘ₗ totalD F := by
  choose τ _ using id hf
  exact totalD_totalDelta fun j =>
    TokenLayer.isMorphic_piecePlace n (fun _ _ => isWeightedHomogeneous_killEnds) hχ _
      (τ _) (stagePieceEquiv ls j).2 (pieceMark h hL _) _

/-- **A step into or out of a tuple of states that does not fit takes every cycle to a
boundary.** -/
theorem mk_splitStep_stage_eq_zero {D : LinkDiagram n} (hD : ∀ l ∈ D.1, IsForwardLayer l)
    (hf : FitsStage s D.1) (hL : 0 < (stageLayers s D.1).length)
    {τ τ' : PathState (mirrorDiagram D).1}
    (hnot : (¬ ∀ i, TokenLayer.Fitting _
        (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i)) ∨
      ¬ ∀ i, TokenLayer.Fitting _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ') i))
    {ε : ZMod 2} {d : ℤ}
    (q : homologyPart (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))
      MarkedWeb.varDegree ε 0 d)
    {x : Total (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))}
    (hx : q.1 = Submodule.Quotient.mk x) (a : k) :
    (Submodule.Quotient.mk (a • splitStep (stageSplit D hD hf hL k)
        (stageTupleEquiv D hD hf hL k τ) (stageTupleEquiv D hD hf hL k τ') x) :
      _ ⧸ boundaryPart (splitTerms (stageSplit D hD hf hL k)
        (stageTupleEquiv D hD hf hL k τ'))) = 0 := by
  have hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (crossingDifferential k n a b positive t t') 1 :=
    fun a b positive t t' h =>
      ((isCrossingDifferential_crossingDifferential k n a b positive).1 t t' h).1
  refine mk_splitStep_eq_zero (totalD_totalDelta_stage _ hL _ hχ)
    (parity_d_mappedFamily (parity_d_stagePlaces _ hL _ k n)) (hnot.imp (fun h => ?_) fun h => ?_)
    q hx a
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact ker_totalD_stage_le_range (isTokenPath_stageLayers D.2 hf) hL
      (exists_fitting_stageLayers s D.1 hD) _ hi
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact ker_totalD_stage_le_range (isTokenPath_stageLayers D.2 hf) hL
      (exists_fitting_stageLayers s D.1 hD) _ hi

end FoamCat

end
