/-
The model of foams kills every relation of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Gauge
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Rotation
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Specialise
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Triple

/-!
# The model of foams

For two opposite non-zero variables the operators of the elementary foams kill every relation of
foams on the paths of its source, so a combination of foams that does not act by zero is not zero
as a foam.

* `FoamCat.Sl2.Colouring.pathOp_relation`: the relations act by zero.
* `FoamCat.Sl2.Colouring.pathOp_eq_zero_of_mem_ideal_relations`: so do their consequences.
* `FoamCat.Sl2.Colouring.smul_one_notMem_relations`: identities of ladders with a path have no
  torsion.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} (hx : x false ≠ x true)
  (hs' : x false + x true = 0) {B : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}
  {s : List (Colouring m)}

/-- Elementary foams side by side act in either order alike. -/
theorem pathOp_interchange {lo hi lo' hi' : List (Rung m)} (p : Piece m lo hi)
    (q : Piece m lo' hi') (mid : List (Rung m))
    (hs : IsPath fits rungMove B (p.dom ++ mid ++ q.dom) s) :
    pathOp ℤ (genOp x)
      (foamCell B [] p (mid ++ q.dom) * foamCell B (p.cod ++ mid) q [] -
        foamCell B (p.dom ++ mid) q [] * foamCell B [] p (mid ++ q.cod))
      (Finsupp.single s 1) = 0 := by
  rcases B with _ | ℓ
  · obtain ⟨-, R, -, hR⟩ := hs
    cases hR
  by_cases hq : q.IsFoam ℓ
  swap
  · simp [foamCell, hq]
  have e : wordAct Rung.act (mid ++ q.cod) (some ℓ) = wordAct Rung.act (mid ++ q.dom) (some ℓ) := by
    rw [wordAct_append, wordAct_append, hq.2.1]
  rcases hμ : wordAct Rung.act (mid ++ q.dom) (some ℓ) with _ | μ
  · simp [foamCell, e, hμ]
  by_cases hp : p.IsFoam μ
  swap
  · simp [foamCell, e, hμ, hp]
  refine pathOp_exch fits_step genOp_mem (a := some ℓ) (x := p.dom ++ mid ++ q.dom)
    (y := p.cod ++ mid ++ q.cod)
    ⟨[], ⟨(μ, ⟨_, _, p⟩), hp⟩, mid, ⟨(ℓ, ⟨_, _, q⟩), hq⟩, [], ?_, ?_, ?_⟩ hs
  · simp [isDiag_cons_iff, isDiag_nil_iff, Gen.reg, Gen.dom, Gen.cod, hμ, hp.2.1, hq.2.1]
  · simp [isDiag_cons_iff, isDiag_nil_iff, Gen.reg, Gen.dom, Gen.cod, e, hμ, hp.2.1, hq.2.1]
  · simp [foamCell, Gen.dom, Gen.cod, e, hμ, hp, hq]

include hx in
/-- The model kills the relations of isotopy. -/
theorem pathOp_isotopy (h : IsotopyRelation B u v ρ) (hs : IsPath fits rungMove B u s) :
    pathOp ℤ (genOp x) ρ (Finsupp.single s 1) = 0 := by
  cases h with
  | interchange p q mid => exact pathOp_interchange p q mid hs
  | zigzag_left a => exact pathOp_zigzag_left hx hs
  | zigzag_right a => exact pathOp_zigzag_right hx hs
  | param_past r => exact pathOp_param_past hs
  | rungDot_create a => exact pathOp_rungDot_create hs
  | dot_past r j h h' => exact pathOp_dot_past h h' hs
  | dot_source a ℓ hB h => exact pathOp_dot_source hB h hs
  | dot_target a ℓ hB h => exact pathOp_dot_target hB h hs
  | exchange_rotate a b h => exact pathOp_exchange_rotate hx h hs
  | mergeSplit_rotate a => exact pathOp_mergeSplit_rotate hx hs
  | exchange_inverse a b h h' => exact pathOp_exchange_inverse hx h h' hs
  | pass_triple a b c hab hbc hac h =>
    simpa [passingCorrection_eq_zero h] using pathOp_triple hx hab hbc hac hs
  | detour a ℓ hB h₀ h₁ =>
    have h : (ℓ a.target : ℕ) = ℓ a.source + 1 := by rw [h₀, h₁]; rfl
    simpa [digonSign_of_succ h, h₀] using pathOp_bubble (x := x) hB h hs
  | detour_inverse a ℓ hB h₀ h₁ =>
    have h : (ℓ a.target : ℕ) = ℓ a.source + 1 := by rw [h₀, h₁]; rfl
    simpa [digonSign_of_succ h, h₀] using pathOp_tube (x := x) hB h hs
  | dot_exchange_left a b h => exact pathOp_dot_exchange_left h hs
  | dot_exchange_right a b h => exact pathOp_dot_exchange_right h hs

include hx hs' in
/-- The model kills the local relations. -/
theorem pathOp_local (h : LocalRelation B u v ρ) (hs : IsPath fits rungMove B u s) :
    pathOp ℤ (genOp x) ρ (Finsupp.single s 1) = 0 := by
  obtain ⟨σ, hc, -, h, rfl⟩ := h
  rw [FurtherTheory.PresentedBaseChange.toRing_int]
  exact (evaluation_eq_zero_iff hx hc hs).1 (evaluation_specialise hx hs' (h s hs))

include hx hs' in
/-- The model kills the relations of foams. -/
theorem pathOp_relation (h : ρ ∈ relations B u v) (hs : IsPath fits rungMove B u s) :
    pathOp ℤ (genOp x) ρ (Finsupp.single s 1) = 0 := by
  rcases h with h | h | ⟨rfl, rfl, rfl, rfl⟩
  · exact pathOp_isotopy hx h hs
  · exact pathOp_local hx hs' h hs
  · obtain ⟨-, R, -, hR⟩ := hs
    cases hR

variable [FoamRelations m]

include hx hs' in
/-- The consequences of the relations of foams act by zero on paths. -/
theorem pathOp_eq_zero_of_mem_ideal_relations (hρ : ρ ∈ foamIdeal B u v)
    {c : List (Colouring m) →₀ K}
    (hc : c ∈ Finsupp.supported K K {s | IsPath fits rungMove B u s}) :
    pathOp ℤ (genOp x) ρ c = 0 :=
  pathOp_eq_zero_of_mem_ideal fits_step genOp_mem
    (fun _ _ _ _ h _ _ hs =>
      pathOp_relation hx hs' (FoamRelations.subset_relations _ _ _ h) hs) hρ hc

include hx hs' in
/-- A combination of foams that acts by a non-zero operator on a path is not zero as a foam. -/
theorem notMem_ideal_of_pathOp_ne_zero (hs : IsPath fits rungMove B u s)
    (hρ : pathOp ℤ (genOp x) ρ (Finsupp.single s 1) ≠ 0) :
    ρ ∉ foamIdeal B u v :=
  fun h => hρ (pathOp_eq_zero_of_mem_ideal_relations hx hs' h
    (Finsupp.single_mem_supported K 1 hs))

/-- The identity of a ladder with a path has no torsion among foams. -/
theorem smul_one_notMem_relations (hs : IsPath fits rungMove B u s) {n : ℤ} (hn : n ≠ 0) :
    n • (1 : Cell m) ∉ foamIdeal B u u := by
  refine smul_one_notMem_ideal_of_isPath fits_step
    (loc := genOp (fun p => if p then (1 : ℚ) else -1)) genOp_mem
    (fun _ _ _ _ h _ _ hs => pathOp_relation (by norm_num) (by norm_num)
      (FoamRelations.subset_relations _ _ _ h) hs) hs ?_
  simpa using hn

end FoamCat.Sl2.Colouring
