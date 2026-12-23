/-
A map of a second move is the identity between the resolutions without thick edges.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.SecondMatrix
import Canon.Lemmas.FoamCategories.Reidemeister.ThinPairs

/-!
# Maps of a second move without thick edges

Between the resolutions without thick edges in the disc a map of a second move, followed by the
identity foam back, is an integer, and the value at one pigment makes it one.

* `FoamCat.HasSecondMatrix.component_eq_of_isThinPair`: **the map is the identity there.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FloerLinks FloerLinks.RootValue

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N m : ℕ} {E E' : DrawnDiagram}

/-- Traces of the constant isotopy there and back are inverse to each other. -/
theorem foamMap_comp_of_isTraceFoam_refl {Γ Γ' : PlaneWeb} {W : FoamBetween Γ Γ'}
    {V : FoamBetween Γ' Γ} (hW : IsTraceFoam .refl W) (hV : IsTraceFoam .refl V) :
    StateSpace.foamMap N ℤ V ∘ₗ StateSpace.foamMap N ℤ W = LinearMap.id := by
  obtain ⟨I, hI, hI'⟩ := exists_traceFoam_refl Γ
  have e : webSupport Γ' = webSupport Γ := by
    rw [← TraceMatching.image_webSupport hW]
    exact Set.image_id _
  have prod : ∀ {Δ Δ' : PlaneWeb} {X : FoamBetween Δ Δ'}, IsTraceFoam .refl X →
      foamSupport X = webSupport Δ ×ˢ Set.Icc (0 : ℝ) 1 := fun hX => by
    rw [hX.2]
    ext ⟨x, z⟩
    exact ⟨fun ⟨hz, y, hy, h⟩ => ⟨h ▸ hy, hz⟩, fun ⟨hx, hz⟩ => ⟨hz, x, hx, rfl⟩⟩
  have hs : IsTraceFoam .refl (W.stack V) := ⟨isUndecorated_stack hW.1 hV.1, by
    rw [foamSupport_stack_eq_prod (prod hW) (e ▸ prod hV), ← prod hI, hI.2]⟩
  rw [← foamMap_stack, Trace.foamMap_eq_of_isTraceFoam _ hs hI, hI']

open StandardBigon

variable {f f' : GradedChainMap N E E' 0} {g g' : GradedChainMap N E' E 0}

/-- The numbers of crossings before and after. -/
theorem HasSecondMatrix.numCrossings_eq (h : HasSecondMatrix m f g) :
    E.numCrossings = m ∧ E'.numCrossings = m + 2 := by
  obtain ⟨pos, hs'⟩ := h.sameInside_bigon
  have e : (0 : ℕ) + m = E.numCrossings + 0 := h.sameInside_strands.2.1
  exact ⟨by omega, numCrossings_bigon hs'⟩

/-- A map of the same move is made of pieces, and the strands are arcs. -/
theorem HasSecondMatrix.exists_isLocalMapWith (h : HasSecondMatrix m f g)
    (h' : IsReidemeisterMap disc f') : (∃ tf, IsLocalMapWith disc m tf f') ∧
      ∀ r, RootValue.IsRankedInside disc (E.resolution r) := by
  obtain ⟨e, e'⟩ := h.numCrossings_eq
  obtain ⟨n, a, k, k', -, tf, -, hA, hk, hs, hs', hf, -⟩ := h'.exists_pieces
  have e₁ := hs.1
  have e₂ := hs'.1
  obtain rfl : k = 0 := by rcases hk with q | q | q | q | q <;> omega
  obtain rfl : m = n := by omega
  exact ⟨⟨tf, hf⟩, RootValue.isRankedInside_of_crossingless hA.1 hA.2.2.1 hA.2.2.2.2.2.1 hs⟩

/-- The same for a map back. -/
theorem HasSecondMatrix.exists_isLocalMapWith_back (h : HasSecondMatrix m f g)
    (h' : IsReidemeisterMap disc g') : ∃ tg, IsLocalMapWith disc m tg g' := by
  obtain ⟨e, e'⟩ := h.numCrossings_eq
  obtain ⟨n, a, k, k', -, tf, -, hA, hk, hs, hs', hf, -⟩ := h'.exists_pieces
  have e₁ := hs.1
  have e₂ := hs'.1
  obtain rfl : k' = 0 := by rcases hk with q | q | q | q | q <;> omega
  obtain rfl : m = n := by omega
  exact ⟨tf, hf⟩

/-- The two identity foams of the matrices are inverse to each other. -/
theorem HasSecondMatrix.comp_eq_id (h : HasSecondMatrix m f g) {r : E.State} {s : E'.State}
    (hs : IsThinPair m r s) : g.component s r ∘ₗ f.component r s = .id ∧
      f.component r s ∘ₗ g.component s r = .id := by
  have inner : ∀ i, innerState E' m s i = 0 := fun i => by
    unfold innerState
    split_ifs with q
    exacts [hs.2.2 _ (Nat.le_add_right _ _), rfl]
  obtain ⟨⟨W, hW, e⟩, V, hV, e'⟩ := h.identity r s hs.1 (inner 0) (inner 1)
  rw [e, e']
  exact ⟨foamMap_comp_of_isTraceFoam_refl hW hV, foamMap_comp_of_isTraceFoam_refl hV hW⟩

/-- **Without thick edges a map of the move is the identity**, there and back. -/
theorem HasSecondMatrix.component_eq_of_isThinPair (hN : 2 ≤ N) (h : HasSecondMatrix m f g)
    {r : E.State} {s : E'.State} (hs : IsThinPair m r s) :
    (IsReidemeisterMap disc f' → f'.component r s = f.component r s) ∧
      (IsReidemeisterMap disc g' → g'.component s r = g.component s r) := by
  have hA := h.agreeOutside
  have hu := hA.2.2.2.1
  have hu' := hA.2.2.2.2.1
  have hE := h.numCrossings_eq.1
  obtain ⟨hf, hg⟩ := h.isReidemeisterMap
  obtain ⟨⟨tf, hfl⟩, hr⟩ := h.exists_isLocalMapWith hf
  obtain ⟨tg, hgl⟩ := h.exists_isLocalMapWith_back hg
  constructor
  · intro h'
    obtain ⟨⟨tf', hfl'⟩, -⟩ := h.exists_isLocalMapWith h'
    obtain ⟨z, hz⟩ := exists_int_of_isThinPair hA hfl' hgl hN fun r _ => hr r
    have key : ∀ {r s}, IsThinPair m r s → f'.component r s = z • f.component r s :=
      fun {r s} hs => by
        rw [← LinearMap.comp_id (f.component r s), ← LinearMap.comp_smul, ← hz r s hs,
          ← LinearMap.comp_assoc, (h.comp_eq_id hs).2, LinearMap.id_comp]
    obtain ⟨hne, e⟩ := monochrome_entry hN hu hu' hf h' ⟨0, by omega⟩
    rw [key isThinPair_orientedState, Sweep.mapEntries_zsmul, Matrix.smul_apply,
      zsmul_eq_mul] at e
    obtain rfl : z = 1 := by exact_mod_cast mul_right_cancel₀ hne (e.trans (one_mul _).symm)
    rw [key hs, one_smul]
  · intro h'
    obtain ⟨tg', hgl'⟩ := h.exists_isLocalMapWith_back h'
    obtain ⟨z, hz⟩ := exists_int_of_isThinPair hA hfl hgl' hN fun r _ => hr r
    have key : ∀ {r s}, IsThinPair m r s → g'.component s r = z • g.component s r :=
      fun {r s} hs => by
        rw [← LinearMap.id_comp (g.component s r), ← LinearMap.smul_comp, ← hz r s hs,
          LinearMap.comp_assoc, (h.comp_eq_id hs).2, LinearMap.comp_id]
    obtain ⟨hne, e⟩ := monochrome_entry hN hu' hu hg h' ⟨0, by omega⟩
    rw [key isThinPair_orientedState, Sweep.mapEntries_zsmul, Matrix.smul_apply,
      zsmul_eq_mul] at e
    obtain rfl : z = 1 := by exact_mod_cast mul_right_cancel₀ hne (e.trans (one_mul _).symm)
    rw [key hs, one_smul]

end FoamCat
