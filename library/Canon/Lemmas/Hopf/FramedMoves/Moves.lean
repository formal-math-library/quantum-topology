/-
The framed Turaev moves keep the value read from a diagram.
-/
import Canon.Lemmas.Hopf.FramedMoves.TensorMoves
import Canon.Lemmas.Hopf.RibbonCurl
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Published3.Tangle.UnorientedFramedTangle

/-!
# The framed Turaev moves

For a ribbon Hopf algebra with universal R-matrix `R`, ribbon element `v` and balancing element `g`,
the two-tensor `R` is put at the crossings `crossPos` of a diagram, and the flip of `R⁻¹` at the
crossings `crossNeg`.  The value that is read from the diagram is then the same on both sides of a
framed Turaev move, on the strands that take part and inside a diagram.

## Main results

* `Supplements.FramedMoves.readWord_eq_of_isFramedMove`: a move on the strands that take part.
* `Supplements.FramedMoves.readWord_eq_of_isFramedStep`: a move inside a diagram.
-/

open HopfAlgebra Hopf TensorProduct Diagram Diagram.Sliced Published3 UnorientedSlicedTangle

namespace Supplements.FramedMoves

open Arcs

variable {k A M : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup M] [Module k M]
  {g : A} {s : Arcs A} {φ : Arcs A → M} {R : A ⊗[k] A} {v : A}

variable (k) in
/-- The piece `e` with the two-tensor that the universal invariant puts on it. -/
noncomputable def decorate (R : A ⊗[k] A) (e : Elementary) : Elementary × (A ⊗[k] A) :=
  (e, match e with
    | .crossPos => R
    | .crossNeg => TensorProduct.comm k A A (Ring.inverse R)
    | _ => 0)

/-- The pieces of a row with two-tensors are the pieces of the row. -/
theorem map_fst_decorate (t : List Elementary) : (t.map (decorate k R)).map Prod.fst = t := by
  rw [List.map_map]
  exact List.map_id t

/-- The rows of a word with two-tensors are the rows of the word. -/
theorem map_map_fst_decorate (w : List (List Elementary)) :
    (w.map (List.map (decorate k R))).map (List.map Prod.fst) = w := by
  rw [List.map_map]
  exact (List.map_congr_left fun t _ => map_fst_decorate t).trans (List.map_id w)

/-- Vertical strands carry no two-tensors. -/
theorem map_decorate_replicate_id (n : ℕ) : (List.replicate n Elementary.id).map (decorate k R) =
    List.replicate n (Elementary.id, 0) := by
  rw [List.map_replicate]
  rfl

/-- Vertical strands have one end on each side. -/
theorem simpleEnds_map_fst_replicate_id (n : ℕ) (z : A ⊗[k] A) (b : Bool) :
    simpleEnds (List.map Prod.fst (List.replicate n (Elementary.id, z))) b = n := by
  simp [simpleEnds, Elementary.ends]

/-! ### Moves of regular isotopy -/

/-- The moves of regular isotopy but the changes of heights. -/
theorem readWord_eq_of_mem_regularMoves (hg : IsPivotalElem k g) (hR : IsUniversalRMatrix k R)
    {L L' : List (List Elementary)} (hm : (L, L') ∈ regularMoves) {l r n t : ℕ}
    (hL : IsSliced L n t) (hφ : IsLinear k g (l + n + r) φ) (hs : Valid k g (l + t + r) s) :
    readWord g l (L.map (List.map (decorate k R))) φ s =
      readWord g l (L'.map (List.map (decorate k R))) φ s := by
  have h1 : Ring.inverse R * R = 1 := Ring.inverse_mul_cancel R hR.isUnit
  have h2 : R * Ring.inverse R = 1 := Ring.mul_inverse_cancel R hR.isUnit
  have h3 : ∀ X : A ⊗[k] A, TensorProduct.comm k A A (TensorProduct.comm k A A X) = X := by simp
  simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · obtain rfl : 2 = t := hL.1
    obtain rfl : n = 2 := hL.2.2
    exact tensorSum_second (z := R) (z' := TensorProduct.comm k A A (Ring.inverse R)) hg hφ hs
      (b := l) (by omega) (by rw [h3, h1])
  · obtain rfl : 2 = t := hL.1
    obtain rfl : n = 2 := hL.2.2
    exact tensorSum_second (z := TensorProduct.comm k A A (Ring.inverse R)) (z' := R) hg hφ hs
      (b := l) (by omega) (by rw [← comm_mul, h2, comm_one])
  · obtain rfl : 3 = t := hL.1
    obtain rfl : n = 3 := hL.2.2.2
    exact tensorSum_third (z := R) hg hφ hs (l := l) (by omega) hR.yangBaxter
  · refine (if_neg ?_).trans (congrArg φ (cap_cup_succ hg hs l))
    change (s.cap k g l).mate (l + 1) ≠ l + 1 + 1
    simp only [cap]
    split_ifs <;> omega
  · refine (if_neg ?_).trans (congrArg φ (cap_succ_cup hg hs l))
    change (s.cap k g (l + 1)).mate l ≠ l + 1
    have h4 : ∀ z, ins (l + 1) z ≠ l + 1 := by intro z; unfold ins; split_ifs <;> omega
    simp only [cap]
    split_ifs <;> first | omega | exact h4 _
  · obtain rfl : 1 = t := hL.1
    obtain rfl : n = 3 := hL.2.2
    have hφ' : IsLinear k g (l + 1 + r + 2) φ := by convert hφ using 1; omega
    refine tensorSum_turn (z := R) (z' := TensorProduct.comm k A A (Ring.inverse R)) hg hφ' hs
      (l := l) (by omega) ?_
    rw [h3, hR.ringInverse_eq, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      hR.map_antipode]
  · obtain rfl : 1 = t := hL.1
    obtain rfl : n = 3 := hL.2.2
    have hφ' : IsLinear k g (l + 1 + r + 2) φ := by convert hφ using 1; omega
    refine tensorSum_turn (z := TensorProduct.comm k A A (Ring.inverse R)) (z' := R) hg hφ' hs
      (l := l) (by omega) ?_
    have h4 : (antipode k).lTensor A ∘ₗ (TensorProduct.comm k A A).toLinearMap =
        (TensorProduct.comm k A A).toLinearMap ∘ₗ (antipode k).rTensor A :=
      TensorProduct.ext' fun _ _ => rfl
    rw [hR.ringInverse_eq]
    exact LinearMap.congr_fun h4 R

omit [Module k M] in
/-- A row may be read in two steps, first its left part and then its right part. -/
theorem readRow_append_left_right {l : ℕ} (t t' : List Elementary) :
    readRow g l ((t ++ t').map (decorate k R)) φ =
      readRow g l ((t ++ List.replicate (simpleEnds t' true) Elementary.id).map (decorate k R))
        (readRow g l ((List.replicate (simpleEnds t false) Elementary.id ++ t').map
          (decorate k R)) φ) := by
  simp only [List.map_append, readRow_append, map_decorate_replicate_id, readRow_replicate_id,
    map_fst_decorate, simpleEnds_map_fst_replicate_id]

omit [Module k M] in
/-- A row may be read in two steps, first its right part and then its left part. -/
theorem readRow_append_right_left (hg : IsPivotalElem k g) {l r : ℕ} (t t' : List Elementary)
    (hs : Valid k g (l + simpleEnds (t ++ t') true + r) s) :
    readRow g l ((t ++ t').map (decorate k R)) φ s =
      readRow g l ((List.replicate (simpleEnds t true) Elementary.id ++ t').map (decorate k R))
        (readRow g l ((t ++ List.replicate (simpleEnds t' false) Elementary.id).map
          (decorate k R)) φ) s := by
  simp only [List.map_append, readRow_append, map_decorate_replicate_id, readRow_replicate_id,
    map_fst_decorate, simpleEnds_map_fst_replicate_id]
  refine readRow_comm hg (r := r) _ _ (by rw [map_fst_decorate])
    (by rw [map_fst_decorate]; omega) ?_
  rw [map_fst_decorate]
  convert hs using 1
  simp [simpleEnds, add_assoc]

/-! ### Curls -/

/-- A curl with a `crossPos` multiplies by the inverse of the ribbon element. -/
theorem curlElement_crossPos (hv : IsRibbonElement k R v) :
    curlElement (balancingElement k R v) R = Ring.inverse v := by
  have hg := hv.isPivotalElem_balancingElement
  have h1 : curlElement (k := k) (balancingElement k R v) =
      LinearMap.mulRight k (balancingElement k R v) ∘ₗ drinfeldInvMap k := by
    refine TensorProduct.ext' fun x y => ?_
    change y * (balancingElement k R v * x) = _
    rw [LinearMap.comp_apply, drinfeldInvMap_tmul, LinearMap.mulRight_apply, mul_assoc,
      hg.antipode_antipode_mul]
  rw [h1]
  exact inverse_drinfeld_mul_balancing (by
    rw [drinfeldElement_eq, hv.toIsUniversalRMatrix.drinfeldInvMap_mul_drinfeldMap])

/-- A curl with a `crossNeg` multiplies by the ribbon element. -/
theorem curlElement_crossNeg (hv : IsRibbonElement k R v) :
    curlElement (balancingElement k R v) (TensorProduct.comm k A A (Ring.inverse R)) = v := by
  have hg := hv.isPivotalElem_balancingElement
  have h1 : curlElement (k := k) (balancingElement k R v) ∘ₗ
      (TensorProduct.comm k A A).toLinearMap ∘ₗ (antipode k).rTensor A =
      curlMap k (balancingElement k R v) := by
    refine TensorProduct.ext' fun x y => ?_
    change antipode k x * (balancingElement k R v * y) = _
    rw [curlMap_tmul, mul_assoc]
  have h2 : drinfeldMap k R = balancingElement k R v * v := by
    rw [balancingElement, drinfeldElement_eq, mul_assoc,
      Ring.inverse_mul_cancel v hv.isUnit_ribbon, mul_one]
  rw [hv.toIsUniversalRMatrix.ringInverse_eq]
  refine (LinearMap.congr_fun h1 R).trans ?_
  rw [curlMap_eq hg, h2, antipode_mul_antidistrib, hv.antipode_eq, mul_assoc,
    hg.antipode_mul_cancel, mul_one]

/-- A curl puts an element on its strand. -/
theorem readWord_curl (hg : IsPivotalElem k g) {l r : ℕ} (hφ : IsLinear k g (l + 1 + r) φ)
    (hs : Valid k g (l + 1 + r) s) {c : Elementary} (hc : c.isCross = true) :
    readWord g l ((curl c).map (List.map (decorate k R))) φ s =
      φ (s.attach k (Function.update 1 l (curlElement g (decorate k R c).2))) := by
  have h := fun z => tensorSum_curl hg hφ hs (l := l) (by omega) z
  cases c
  case crossPos => exact h _
  case crossNeg => exact h _
  all_goals exact absurd hc (by decide)

/-- Two curls with inverse elements may be removed. -/
theorem readWord_curl_append_curl (hg : IsPivotalElem k g) {l r : ℕ}
    (hφ : IsLinear k g (l + 1 + r) φ) (hs : Valid k g (l + 1 + r) s) {c c' : Elementary}
    (hc : c.isCross = true) (hc' : c'.isCross = true)
    (h : curlElement g (decorate k R c').2 * curlElement g (decorate k R c).2 = 1) :
    readWord g l ((curl c ++ curl c').map (List.map (decorate k R))) φ s = φ s := by
  have h1 : IsSliced (((curl c').map (List.map (decorate k R))).map (List.map Prod.fst)) 1 1 := by
    rw [map_map_fst_decorate]
    cases c'
    case crossPos => decide
    case crossNeg => decide
    all_goals exact absurd hc' (by decide)
  rw [List.map_append, readWord_append, readWord_curl hg (hφ.readWord hg _ h1) hs hc,
    readWord_curl hg hφ (hs.attach hg _) hc', attach_attach]
  have h2 : Function.update (1 : ℕ → A) l (curlElement g (decorate k R c').2) *
      Function.update (1 : ℕ → A) l (curlElement g (decorate k R c).2) = 1 := by
    funext a
    by_cases ha : a = l
    · subst ha
      simpa using h
    · simp [ha]
  rw [h2, attach_one]

/-! ### All moves -/

/-- **A framed Turaev move on the strands that take part keeps the value read.** -/
theorem readWord_eq_of_isFramedMove (hv : IsRibbonElement k R v) {L L' : List (List Elementary)}
    (hm : IsFramedMove L L') {l r n t : ℕ} (hL : IsSliced L n t)
    (hφ : IsLinear k (balancingElement k R v) (l + n + r) φ)
    (hs : Valid k (balancingElement k R v) (l + t + r) s) :
    readWord (balancingElement k R v) l (L.map (List.map (decorate k R))) φ s =
      readWord (balancingElement k R v) l (L'.map (List.map (decorate k R))) φ s := by
  have hg := hv.isPivotalElem_balancingElement
  rcases hm with ⟨rfl, rfl | rfl⟩ | hm | ⟨s₁, s₂, rfl, rfl | rfl⟩
  · obtain rfl : 1 = t := hL.1
    obtain rfl : n = 1 := hL.2.2.2.2.2.2
    refine readWord_curl_append_curl hg hφ hs rfl rfl ?_
    exact (congrArg₂ _ (curlElement_crossNeg hv) (curlElement_crossPos hv)).trans
      (Ring.mul_inverse_cancel v hv.isUnit_ribbon)
  · obtain rfl : 1 = t := hL.1
    obtain rfl : n = 1 := hL.2.2.2.2.2.2
    refine readWord_curl_append_curl hg hφ hs rfl rfl ?_
    exact (congrArg₂ _ (curlElement_crossPos hv) (curlElement_crossNeg hv)).trans
      (Ring.inverse_mul_cancel v hv.isUnit_ribbon)
  · exact readWord_eq_of_mem_regularMoves hg hv.toIsUniversalRMatrix hm hL hφ hs
  · exact congrFun (readRow_append_left_right s₁ s₂) s
  · obtain rfl := hL.1
    exact readRow_append_right_left hg s₁ s₂ hs

omit [Module k M] in
/-- Vertical strands on both sides of a diagram only move the place where its rows begin. -/
theorem readWord_map_pad (l r : ℕ) (L : List (List Elementary)) :
    readWord g 0 ((L.map (pad l r)).map (List.map (decorate k R))) φ =
      readWord g l (L.map (List.map (decorate k R))) φ := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    simp only [List.map_cons, readWord, ih, pad, List.map_append, readRow_append,
      map_decorate_replicate_id, readRow_replicate_id, simpleEnds_map_fst_replicate_id,
      Nat.zero_add]

/-- The ends of a diagram that has got vertical strands on both sides. -/
theorem exists_isSliced_of_map_pad {l r : ℕ} {L : List (List Elementary)} (hL : L ≠ []) {n t : ℕ}
    (h : IsSliced (L.map (pad l r)) n t) :
    ∃ n' t', IsSliced L n' t' ∧ n = l + n' + r ∧ t = l + t' + r := by
  have h1 : ∀ (x : List Elementary) b, simpleEnds (pad l r x) b = l + simpleEnds x b + r :=
    fun x b => by simp [pad, simpleEnds, Elementary.ends, add_assoc]
  induction L generalizing t with
  | nil => exact absurd rfl hL
  | cons x L ih =>
    rw [List.map_cons] at h
    obtain ⟨h2, h3⟩ := h
    rw [h1] at h2 h3
    rcases L with _ | ⟨y, L⟩
    · exact ⟨_, _, ⟨rfl, rfl⟩, h3, h2.symm⟩
    · obtain ⟨n', t', h4, h5, h6⟩ := ih (List.cons_ne_nil _ _) h3
      obtain rfl : simpleEnds x false = t' := by omega
      exact ⟨n', _, ⟨rfl, h4⟩, h5, h2.symm⟩

/-- The two parts of a diagram. -/
theorem exists_isSliced_of_append {u w : List (List Elementary)} {n t : ℕ}
    (h : IsSliced (u ++ w) n t) : ∃ m, IsSliced u m t ∧ IsSliced w n m := by
  induction u generalizing t with
  | nil => exact ⟨t, rfl, h⟩
  | cons x u ih =>
    obtain ⟨m, h1, h2⟩ := ih h.2
    exact ⟨m, ⟨h.1, h1⟩, h2⟩

/-- The left side of a move has rows. -/
theorem ne_nil_of_isFramedMove {L L' : List (List Elementary)} (h : IsFramedMove L L') :
    L ≠ [] := by
  rcases h with ⟨-, rfl | rfl⟩ | h | ⟨s₁, s₂, rfl, -⟩
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _
  · exact (show ∀ p ∈ regularMoves, p.1 ≠ [] by decide) _ h
  · exact List.cons_ne_nil _ _

/-- **A framed Turaev move inside a diagram keeps the value read.** -/
theorem readWord_eq_of_isFramedStep (hv : IsRibbonElement k R v) {w w' : List (List Elementary)}
    (h : IsFramedStep w w') {n t : ℕ} (hw : IsSliced w n t)
    (hφ : IsLinear k (balancingElement k R v) n φ)
    (hs : Valid k (balancingElement k R v) t s) :
    readWord (balancingElement k R v) 0 (w.map (List.map (decorate k R))) φ s =
      readWord (balancingElement k R v) 0 (w'.map (List.map (decorate k R))) φ s := by
  have hg := hv.isPivotalElem_balancingElement
  obtain ⟨u, x, L, L', l, r, hm, rfl, rfl⟩ := h
  obtain ⟨m, h1, h2⟩ := exists_isSliced_of_append hw
  obtain ⟨m', h3, h4⟩ := exists_isSliced_of_append h1
  obtain ⟨n', t', h5, rfl, rfl⟩ := exists_isSliced_of_map_pad (ne_nil_of_isFramedMove hm) h4
  have h6 := IsLinear.readWord hg (l := 0) (r := 0) (x.map (List.map (decorate k R)))
    (by rwa [map_map_fst_decorate]) (by rwa [Nat.zero_add, Nat.add_zero])
  rw [Nat.zero_add, Nat.add_zero] at h6
  simp only [List.map_append, readWord_append]
  refine readWord_congr hg (l := 0) (r := 0) _ (by rwa [map_map_fst_decorate]) (fun s' hs' => ?_)
    (by rwa [Nat.zero_add, Nat.add_zero])
  rw [Nat.zero_add, Nat.add_zero] at hs'
  rw [readWord_map_pad, readWord_map_pad]
  exact readWord_eq_of_isFramedMove hv hm h5 h6 hs'

end Supplements.FramedMoves
