/-
The lists of pieces of the maps of switched cubes at a passage.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveStandard
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ConeCuts
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedInverse

/-!
# The pieces of a passage

Whether the moving crossing is switched or not, the chain maps of the matched switched cubes are
equivalences that do not lower the degree there, have one list of pieces where the edge there
stays, are the identification at the smoothed corners and are inverse on the smooth face.  Read
back by straight foams the lists become those of maps between switched sides.

* `KhovanovStudies.LasagnaBraid.passageTerms`: the lists read back.
* `KhovanovStudies.LasagnaBraid.exists_cutTerms`: one list where the edge stays.
* `KhovanovStudies.LasagnaBraid.IsPassagePair`: the maps, with `exists_isPassagePair_first` and
  `exists_isPassagePair_last`.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FoamCat
open FloerLinks FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the corner spaces are state spaces, whose instances are slow to unify

variable {N : ℕ} {l : Bool}

/-- The lists `L` of corners read back by the pieces `R` and `R'` of straight foams, but one piece
`T` between the smoothed corners. -/
def passageTerms (R R' : BraidCorner → List (LocalTerm N)) (T : LocalTerm N)
    (L : BraidCorner → BraidCorner → List (LocalTerm N)) (a b : ℕ → ℕ) : List (LocalTerm N) :=
  if cornerOf a = .none ∧ cornerOf b = .none then [T] else
    stackTerms (stackTerms (R (cornerOf a)) (L (cornerOf a) (cornerOf b))) (R' (cornerOf b))

/-- Between the smoothed choices it is one piece. -/
theorem passageTerms_none {R R' : BraidCorner → List (LocalTerm N)} {T : LocalTerm N}
    {L : BraidCorner → BraidCorner → List (LocalTerm N)} {a b : ℕ → ℕ} (ha : ∀ i, a i = 0)
    (hb : ∀ i, b i = 0) : passageTerms R R' T L a b = [T] :=
  if_pos ⟨cornerOf_eq_none ha, cornerOf_eq_none hb⟩

/-- The choice at a crossing of the corner of the choices inside. -/
theorem mask_cornerOf (a : ℕ → ℕ) (i : Fin 3) :
    (cornerOf a).mask i = if a i = 0 then 0 else 1 := by
  rw [cornerOf, mask_maskCorner]

/-- Lists that agree at two choices read back alike. -/
theorem passageTerms_congr {R R' : BraidCorner → List (LocalTerm N)} {T : LocalTerm N}
    {L L' : BraidCorner → BraidCorner → List (LocalTerm N)} {i j : Fin 3}
    (h : ∀ x y : BraidCorner, x.mask i = y.mask j → L x y = L' x y) {a b : ℕ → ℕ}
    (hab : a i = b j) : passageTerms R R' T L a b = passageTerms R R' T L' a b := by
  have e : (cornerOf a).mask i = (cornerOf b).mask j := by
    rw [mask_cornerOf, mask_cornerOf, hab]
  rw [passageTerms, passageTerms, h _ _ e]

/-- Maps that agree where the edge at a crossing stays have lists that agree there. -/
theorem exists_cutTerms {l' : Bool} {i j : Fin 3}
    {Φ : Bool → ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
      ∀ y, PlacedSpace P N l' o y}
    (hterms : ∀ s x y, HasTerms fun P o => cornerComponent (Φ s P o) x y)
    (hcut : ∀ s x y, x.mask i = y.mask j →
      ∀ P o, cornerComponent (Φ s P o) x y = cornerComponent (Φ false P o) x y) :
    ∃ L : Bool → BraidCorner → BraidCorner → List (LocalTerm N),
      (∀ s x y P o, IsPieceSum disc (L s x y) (cornerComponent (Φ s P o) x y)) ∧
        ∀ s x y, x.mask i = y.mask j → L s x y = L (!s) x y := by
  classical
  have hL := fun s x y => (hterms s x y).2.2
  choose L hL using hL
  refine ⟨fun s x y => if x.mask i = y.mask j then L false x y else L s x y,
    fun s x y P o => ?_, fun s x y h => ?_⟩
  · show IsPieceSum disc (if x.mask i = y.mask j then L false x y else L s x y) _
    by_cases h : x.mask i = y.mask j
    · rw [if_pos h, hcut s x y h P o]
      exact hL false x y P o
    · rw [if_neg h]
      exact hL s x y P o
  · show (if x.mask i = y.mask j then L false x y else L s x y) =
      if x.mask i = y.mask j then L false x y else L (!s) x y
    rw [if_pos h, if_pos h]

/-- **The maps of a passage** of the crossing `i` to the crossing `j` between the cubes switched
by `v` and `v'`, one pair for each sign of that crossing. -/
structure IsPassagePair (l : Bool) (i j : Fin 3) (v v' : Bool → Fin 3 → Bool)
    (Φ : Bool → ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
      ∀ y, PlacedSpace P N (!l) o y)
    (Ψ : Bool → ∀ (P : Placed) o, (∀ y, PlacedSpace P N (!l) o y) →ₗ[SymPoly N ℤ]
      ∀ x, PlacedSpace P N l o x)
    (L : Bool → BraidCorner → BraidCorner → List (LocalTerm N)) : Prop where
  /-- The maps are equivalences of the switched families. -/
  equiv : ∀ s P, IsEquivalencePair
    (switchedFamily P N l (fun o => (placedCube P N l o).toTwoWayCube) (v s))
    (switchedFamily P N (!l) (fun o => (placedCube P N (!l) o).toTwoWayCube) (v' s))
    (Φ s P) (Ψ s P)
  /-- The crossing is switched by the sign, before. -/
  before : ∀ s, v s i = s ∧ v (!s) = Function.update (v s) i (!s)
  /-- The crossing is switched by the sign, after. -/
  after : ∀ s, v' s j = s ∧ v' (!s) = Function.update (v' s) j (!s)
  /-- The lists of the components. -/
  terms : ∀ s x y P o, IsPieceSum disc (L s x y) (cornerComponent (Φ s P o) x y)
  /-- One list where the edge at the crossing stays. -/
  cut : ∀ s x y, x.mask i = y.mask j → L s x y = L (!s) x y
  /-- The identification at the smoothed corners. -/
  bottom : ∀ s P o,
    ∃ e, cornerComponent (Φ s P o) .none .none = (stateCast N ℤ e).toLinearMap
  /-- The degree at the crossing is not lowered. -/
  monotone : ∀ s x y, (s = false ∧ x.mask i < y.mask j ∨ s = true ∧ y.mask j < x.mask i) →
    ∀ P o, cornerComponent (Φ s P o) x y = 0
  /-- Nor by the maps back. -/
  monotone_back : ∀ s y x, (s = false ∧ y.mask j < x.mask i ∨ s = true ∧ x.mask i < y.mask j) →
    ∀ P o, cornerComponent (Ψ s P o) y x = 0
  /-- There and back is one on the smooth face. -/
  there_back : ∀ s x z, x.mask i = 0 → z.mask i = 0 →
    ∀ P o, cornerComponent (Ψ s P o ∘ₗ Φ s P o) x z = cornerComponent LinearMap.id x z

/-- **A matching from each side to the other**, that is the identification at the bottom. -/
theorem exists_placedMatching (N : ℕ) (l : Bool) :
    ∃ m : ∀ (P : Placed) o, SplitMatch (placedCube P N l o) (placedCube P N (!l) o),
      IsPlacedMatch m ∧
        ∀ P o, ∃ e, (m P o).none.toLinearMap = (stateCast N ℤ e).toLinearMap := by
  have hsymm : ∀ {D : DrawnDiagram} {r r' : D.State} (e : r = r'),
      (stateCast N ℤ e).symm = stateCast N ℤ e.symm := by
    intro D r r' e
    subst e
    rfl
  cases l
  · exact ⟨fun P o => (placedMatch P N o).symm, (isPlacedMatch_placedMatch N).symm, fun P o =>
      ⟨(congrArg (localState P.uncoloured P.split o) PairTurns.choice_eq.2.2).symm,
        congrArg LinearEquiv.toLinearMap
          (hsymm (congrArg (localState P.uncoloured P.split o) PairTurns.choice_eq.2.2))⟩⟩
  · exact ⟨fun P o => placedMatch P N o, isPlacedMatch_placedMatch N, fun P o => ⟨_, rfl⟩⟩

/-- **The pair of a passage**, the moving crossing first before. -/
theorem exists_isPassagePair_first (N : ℕ) (l u : Bool) :
    ∃ Φ Ψ L, IsPassagePair (N := N) l 0 2 (fun s => ![s, u, u]) (fun s => ![u, u, s]) Φ Ψ L := by
  obtain ⟨m, hm, hnone⟩ := exists_placedMatching N l
  obtain ⟨L, hL, hcut⟩ := exists_cutTerms (i := 0) (j := 2)
    (Φ := fun s P o => (m P o).firstToLastMap u s) (fun s x y => (hm.firstToLastMap s u x y).2.1)
    fun s x y h P o => by
      rw [(m P o).firstToLastMap_component u s h, (m P o).firstToLastMap_component u false h]
  refine ⟨_, fun s P o => (m P o).symm.lastToFirstMap u s, L,
    fun s P => hm.isEquivalencePair_first s u P, fun s => ⟨rfl, ?_⟩, fun s => ⟨rfl, ?_⟩, hL, hcut,
    fun s P o => ?_, fun s x y h P o => (m P o).firstToLastMap_component_eq_zero u s h,
    fun s y x h P o => (m P o).symm.lastToFirstMap_component_eq_zero u s h,
    fun s x z hx hz P o => (m P o).there_back_first u s hx hz⟩
  · funext k
    fin_cases k <;> simp
  · funext k
    fin_cases k <;> simp
  · obtain ⟨e, he⟩ := hnone P o
    refine ⟨e, ?_⟩
    rw [(m P o).firstToLastMap_component u s (x := .none) (y := .none) rfl,
      SplitMatch.firstToLast, cornerComponent_crossMap]
    exact he

/-- **The pair of a passage**, the moving crossing last before. -/
theorem exists_isPassagePair_last (N : ℕ) (l u : Bool) :
    ∃ Φ Ψ L, IsPassagePair (N := N) l 2 0 (fun s => ![u, u, s]) (fun s => ![s, u, u]) Φ Ψ L := by
  obtain ⟨m, hm, hnone⟩ := exists_placedMatching N l
  obtain ⟨L, hL, hcut⟩ := exists_cutTerms (i := 2) (j := 0)
    (Φ := fun s P o => (m P o).lastToFirstMap u s) (fun s x y => (hm.lastToFirstMap s u x y).2.1)
    fun s x y h P o => by
      rw [(m P o).lastToFirstMap_component u s h, (m P o).lastToFirstMap_component u false h]
  refine ⟨_, fun s P o => (m P o).symm.firstToLastMap u s, L,
    fun s P => hm.isEquivalencePair_last s u P, fun s => ⟨rfl, ?_⟩, fun s => ⟨rfl, ?_⟩, hL, hcut,
    fun s P o => ?_, fun s x y h P o => (m P o).lastToFirstMap_component_eq_zero u s h,
    fun s y x h P o => (m P o).symm.firstToLastMap_component_eq_zero u s h,
    fun s x z hx hz P o => (m P o).there_back_last u s hx hz⟩
  · funext k
    fin_cases k <;> simp
  · funext k
    fin_cases k <;> simp
  · obtain ⟨e, he⟩ := hnone P o
    refine ⟨e, ?_⟩
    rw [(m P o).lastToFirstMap_component u s (x := .none) (y := .none) rfl,
      SplitMatch.lastToFirst, cornerComponent_crossMap]
    exact he

end KhovanovStudies.LasagnaBraid

end
