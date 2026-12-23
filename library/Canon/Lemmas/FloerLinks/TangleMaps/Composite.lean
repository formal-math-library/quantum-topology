/-
Tangle maps in one disc compose.
-/
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.FloerLinks.Sweep.Components
import Canon.Lemmas.FloerLinks.TangleMaps.Basic
import Canon.Lemmas.FloerLinks.TangleMaps.InnerDots
import Canon.Lemmas.FloerLinks.TangleMaps.Middle

/-!
# Composites of tangle maps

A component of a composite of two maps made of pieces is the sum, over the choices inside the
middle diagram, of composites of pieces, hence made of stacks of pieces.  The tangle of the middle
fits into every outside if it touches the rim only where it leaves the disc; so the stacks make
chain maps whatever lies outside.

## Main definitions

* `FloerLinks.TangleMaps.compositeTerms`: the stacked pieces.

## Main results

* `FloerLinks.TangleMaps.isLocalMapWith_compose`: the composite is made of them.
* `FloerLinks.TangleMaps.IsTangleMap.compose`: **tangle maps in one disc compose**.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {d d' : ℤ}
  {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}

/-- The stacks of two families of pieces through the choices at `k` crossings inside. -/
def compositeTerms (U : Set (ℝ × ℝ)) (k : ℕ) (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N))
    (s s'' : ℕ → ℕ) : List (LocalTerm N) :=
  (List.ofFn fun j : Fin (Fintype.card (Fin k → Fin 2)) =>
    stackTerms ((tf s (choiceWord ((Fintype.equivFin _).symm j))).map (innerTerm U))
      ((tg (choiceWord ((Fintype.equivFin _).symm j)) s'').map (innerTerm U))).flatten

/-- A component of a map made of pieces is the sum of those pieces with their dots moved in. -/
theorem isPieceSum_component (hU : StrictConvex ℝ U) {f : GradedChainMap N D D' d}
    (hf : IsLocalMapWith U m tf f) {r : D.State} {r' : D'.State} (h : SameOuter D D' m r r') :
    IsPieceSum U ((tf (innerState D m r) (innerState D' m r')).map (innerTerm U))
      (f.component r r') := by
  obtain ⟨W, hW, hsum⟩ := (hf r r').2 h
  clear hf
  generalize tf (innerState D m r) (innerState D' m r') = L at W hW hsum ⊢
  have hlen : (L.map (innerTerm U)).length = L.length := List.length_map _
  refine ⟨fun T hT => ?_, fun j => W (Fin.cast hlen j), fun j => ?_, ?_⟩
  · obtain ⟨T₀, -, rfl⟩ := List.mem_map.1 hT
    exact hasInnerDots_innerTerm U T₀
  · rw [show (L.map (innerTerm U)).get j = innerTerm U (L.get (Fin.cast hlen j)) from
      List.getElem_map _]
    exact isRealizedBy_innerTerm hU (hW _)
  · rw [hsum]
    refine (Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_).symm
    rw [show (L.map (innerTerm U)).get j = innerTerm U (L.get (Fin.cast hlen j)) from
      List.getElem_map _, innerTerm_coeff]
    rfl

/-- **A composite of maps made of pieces is made of the stacked pieces.** -/
theorem isLocalMapWith_compose {k : ℕ} (hA : AgreeOutside D D' U m)
    (hrim : SharesRim D D' U) (hk : m + k = D'.numCrossings) {f : GradedChainMap N D D' d}
    {g : GradedChainMap N D' D'' d'} (hf : IsLocalMapWith U m tf f)
    (hg : IsLocalMapWith U m tg g) :
    IsLocalMapWith U m (compositeTerms U k tf tg) (FoamKom.compose f g) := by
  obtain ⟨hU, -, -, hDu, hD'u, hD, hD', -, -⟩ := id hA
  intro r r''
  have hcomp : (FoamKom.compose f g).component r r'' =
      ∑ r' : D'.State, (g.component r' r'').comp (f.component r r') :=
    congrFun₂ (Sweep.component_of_comp f g (FoamKom.compose f g) fun _ => rfl) r r''
  constructor
  · intro hno
    rw [hcomp]
    refine Finset.sum_eq_zero fun r' _ => ?_
    by_cases h₁ : SameOuter D D' m r r'
    · rw [(hg r' r'').1 fun h₂ => hno (sameOuter_trans hD'.1 h₁ h₂), LinearMap.zero_comp]
    · rw [(hf r r').1 h₁, LinearMap.comp_zero]
  · intro hrr
    have hmid := fun u : Fin k → Fin 2 => sameOuter_middleState (D' := D') hDu hD'u hD.1 r u
    have hmid' : ∀ u : Fin k → Fin 2,
        SameOuter D' D'' m (middleState hDu hD'u hD.1 r u) r'' := fun u =>
      sameOuter_trans hD.1 (sameOuter_symm (hmid u)) hrr
    set χ : Fin (Fintype.card (Fin k → Fin 2)) →
        (StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D''.resolution r'')) :=
      fun j => (g.component (middleState hDu hD'u hD.1 r ((Fintype.equivFin _).symm j)) r'').comp
        (f.component r (middleState hDu hD'u hD.1 r ((Fintype.equivFin _).symm j)))
    have key : IsPieceSum U (compositeTerms U k tf tg (innerState D m r) (innerState D'' m r''))
        (∑ j, χ j) := by
      refine IsPieceSum.sum fun j => ?_
      have h₁ := isPieceSum_component hU hf (hmid ((Fintype.equivFin _).symm j))
      have h₂ := isPieceSum_component hU hg (hmid' ((Fintype.equivFin _).symm j))
      rw [innerState_middleState hDu hD'u hD.1 hk] at h₁ h₂
      exact IsPieceSum.comp_of_subset h₁ h₂
        (resolution_sdiff_interior_subset hA hrim r _ (hmid _))
        (resolution_sdiff_subset hA r _ (hmid _))
    obtain ⟨-, W, hW, hsum⟩ := key
    refine ⟨W, hW, ?_⟩
    rw [hcomp, sum_sameOuter hDu hD'u hD.1 hk r _ fun r' hr' => by
      rw [(hf r r').1 hr', LinearMap.comp_zero], ← hsum]
    exact (Fintype.sum_equiv (Fintype.equivFin _).symm _ _ fun _ => rfl).symm

/-- **Tangle maps in one disc compose**, if the middle diagram touches the rim only where it
leaves the disc. -/
theorem IsTangleMap.compose {f : GradedChainMap N D D' d} {g : GradedChainMap N D' D'' d'}
    (hf : IsTangleMap U m f) (hg : IsTangleMap U m g) (hrim : TouchesRimAtEnds D' U) :
    IsTangleMap U m (FoamKom.compose f g) := by
  obtain ⟨hA, tf, hlf, htf⟩ := hf
  obtain ⟨hA', tg, hlg, htg⟩ := hg
  obtain ⟨k, hk⟩ : ∃ k, m + k = D'.numCrossings :=
    ⟨D'.numCrossings - m, Nat.add_sub_cancel' hA.2.2.2.2.2.2.1.1⟩
  refine ⟨hA.trans hA', compositeTerms U k tf tg,
    isLocalMapWith_compose hA (sharesRim_of_touchesRimAtEnds hA hrim) hk hlf hlg,
    fun E E'' m' hE hs hs'' => ?_⟩
  obtain ⟨E', hE', hs'⟩ := exists_insertion hA hs hrim hE.2.2.2.1 hE.2.2.2.2.2.1
  obtain ⟨F, hF⟩ := htf E E' m' hE' hs hs'
  obtain ⟨G, hG⟩ := htg E' E'' m' (hE'.symm.trans hE) hs' hs''
  refine ⟨FoamKom.compose F G, isLocalMapWith_compose hE' ?_ ?_ hF hG⟩
  · intro f hf x hx hi
    obtain ⟨f', hf', ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs') hf
    have hx' : x ∈ ({D'.tail f', D'.head f'} : Set (ℝ × ℝ)) := by
      rcases hx with rfl | rfl
      exacts [.inl ht, .inr hh]
    obtain ⟨-, e, -, he⟩ := exists_end_of_rim hA hs hrim hf' (segment_pair_subset hx') hi
    exact ⟨e, he⟩
  · have := hs'.2.1
    omega

end FloerLinks.TangleMaps

end
