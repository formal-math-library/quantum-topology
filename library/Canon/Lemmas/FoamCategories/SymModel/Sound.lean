/-
All relations of sl_n foams hold in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.DecorationSound
import Canon.Lemmas.FoamCategories.SymModel.IsotopySound
import Canon.Lemmas.FoamCategories.SymModel.PitchforkSound

/-!
# Soundness of the colouring model

For distinct values of the pigments the colouring model satisfies every relation of
`FoamCat.foamRel`, so relations between foams act by zero on the paths of their webs.

* `FoamCat.SymModel.stateOp_foamRel`: the relations vanish on the paths.
* `FoamCat.SymModel.stateOp_eq_zero_of_mem_ideal`: so do their consequences.
* `FoamCat.SymModel.notMem_ideal_foamRel`: a foam with a non-zero value is not zero.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}

/-- **The colouring model is sound.** -/
theorem stateOp_foamRel (hx : Function.Injective x) {o : Option (List ℕ)} {u v : List WebStep}
    {ρ : FoamCell K} (hρ : ρ ∈ foamRel K n o u v) {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : webOk o c)
    (hs : IsPath (succStep webSucc) u c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  rcases hρ with ((((⟨h, -, -⟩ | h) | h) | (h | h)) | h) | h
  · obtain ⟨l, hl, -⟩ := stepsAllowed_webSucc.ok_of_isPath hc hs
    rw [h] at hl
    cases hl
  · exact stateOp_isotopyRel hx h hc hs
  · exact stateOp_seamRel h hc hs
  · exact stateOp_decorationRel hx h hc hs
  · exact stateOp_nilHeckeFoamRel hx h hc hs
  · exact stateOp_klrFoamRel hx h hc hs
  · exact stateOp_pitchforkRel hx h hc hs

/-- The consequences of the relations act by zero on the states of their webs. -/
theorem stateOp_eq_zero_of_mem_ideal (hx : Function.Injective x) {a : Option (List ℕ)}
    {u v : List WebStep} {m : FoamCell K}
    (hm : m ∈ ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel K n) a u v)
    {w : List (List (Finset (Fin n))) →₀ K}
    (hw : w ∈ Finsupp.supported K K
      {s | IsPathState (succStep webSucc) webOk a u s}) :
    stateOp (foamLoc x) m w = 0 :=
  pathOp_eq_zero_of_mem_ideal stepsAllowed_webSucc (keepsEnds_foamLoc x)
    (fun _ _ _ _ hρ _ _ _ _ hc hs => stateOp_foamRel hx hρ hc hs) hm hw

/-- A combination of foams with a non-zero value on a coloured path is not zero. -/
theorem notMem_ideal_foamRel (hx : Function.Injective x) {a : Option (List ℕ)}
    {u v : List WebStep} {m : FoamCell K} {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : webOk a c)
    (hs : IsPath (succStep webSucc) u c c' s) (h : stateOp (foamLoc x) m (single s 1) ≠ 0) :
    m ∉ ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel K n) a u v :=
  fun hm => h (stateOp_eq_zero_of_mem_ideal hx hm
    (Finsupp.single_mem_supported K 1 ⟨c, c', hc, hs⟩))

end FoamCat.SymModel
