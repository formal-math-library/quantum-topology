/-
Two blocks of strands crossing each other.
-/
import Canon.Lemmas.FoamCategories.Invariance.StringCalculus
import Canon.Lemmas.FoamCategories.Invariance.SwapKills
import Canon.Lemmas.KacMoody.Canonical.Span.DownLift

/-!
# Two blocks of strands crossing each other

A block of strands of a letter `la` and a block of strands of a letter `lb` cross completely by
`FoamCat.SwapData.rect` and back by `FoamCat.SwapData.rect'`.  The axioms are the braid relations,
the pitchforks and the decomposition of the round trip of two single strands, as they hold for the
sideways crossings of `E_i` and `F_i` in either order (`FoamCat.IsSwapData`).  Here the crossings
are shown to be composed from smaller rectangles, to move crossings inside the blocks from one side
to the other, and to turn a cap at a corner into a dragged strand.

## Main results

* `FoamCat.IsSwapData.rect_add`, `FoamCat.IsSwapData.rect_mul_crossB`,
  `FoamCat.IsSwapData.crossA_mul_rect'`, `FoamCat.IsSwapData.row_mul_cap`,
  `FoamCat.IsSwapData.cup_mul_col'`.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

variable (k α R) in
/-- The operators of two strands of letters `la` and `lb`: the crossing and the crossing back, the
cap and the cup, and the dots and crossings of the strands of either letter. -/
structure SwapData (a : X) where
  /-- The first letter. -/
  la : Letter I
  /-- The second letter. -/
  lb : Letter I
  /-- The crossing from `la lb` to `lb la`. -/
  σ : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The crossing back. -/
  σ' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The cap from `la lb` to the empty word. -/
  cap : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The cup from the empty word to `la lb`. -/
  cup : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The dot on a strand `la`. -/
  xA : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The dot on a strand `lb`. -/
  xB : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The crossing of two strands `la`, with the sign of the nilHecke relations. -/
  tA : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The crossing of two strands `lb`, with the sign of the nilHecke relations. -/
  tB : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The middle of the terms of the round trip: a bubble. -/
  mid : ℕ → List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)
  /-- The number of terms of the round trip over the region `v · a`, less one. -/
  deg : List (Letter I) → ℕ

variable {a : X} (S : SwapData k α R a)

namespace SwapData

/-- The word `m` strands `la`. -/
abbrev wa (m : ℕ) : List (Letter I) := List.replicate m S.la

/-- The word `m` strands `lb`. -/
abbrev wb (m : ℕ) : List (Letter I) := List.replicate m S.lb

/-- A strand `la` crosses `j` strands `lb`. -/
noncomputable def row (ur : List (Letter I)) : ℕ → List (Letter I) → Module.End k (UFam k α R a)
  | 0, v => P a ur (S.la :: v)
  | j + 1, v => row ur j (S.lb :: v) * S.σ (S.wb j ++ ur) v

/-- A strand `la` crosses back over `j` strands `lb`. -/
noncomputable def row' (ur : List (Letter I)) : ℕ → List (Letter I) → Module.End k (UFam k α R a)
  | 0, v => P a ur (S.la :: v)
  | j + 1, v => S.σ' (S.wb j ++ ur) v * row' ur j (S.lb :: v)

/-- A block of `m` strands `la` crosses a block of `j` strands `lb`, the strand nearest to the other
block first. -/
noncomputable def rect : List (Letter I) → ℕ → ℕ → List (Letter I) →
    Module.End k (UFam k α R a)
  | ur, 0, j, v => P a ur (S.wb j ++ v)
  | ur, m + 1, j, v => rect (S.la :: ur) m j v * S.row ur j (S.wa m ++ v)

/-- A block of `m` strands `la` crosses back over a block of `j` strands `lb`. -/
noncomputable def rect' : List (Letter I) → ℕ → ℕ → List (Letter I) →
    Module.End k (UFam k α R a)
  | ur, 0, j, v => P a ur (S.wb j ++ v)
  | ur, m + 1, j, v => S.row' ur j (S.wa m ++ v) * rect' (S.la :: ur) m j v

end SwapData

/-- The relations of two crossing letters. -/
structure IsSwapData (sA sB : k) : Prop where
  span_σ : IsSpanOp a S.σ [S.la, S.lb] [S.lb, S.la]
  span_σ' : IsSpanOp a S.σ' [S.lb, S.la] [S.la, S.lb]
  span_cap : IsSpanOp a S.cap [S.la, S.lb] []
  span_cup : IsSpanOp a S.cup [] [S.la, S.lb]
  span_xA : IsSpanOp a S.xA [S.la] [S.la]
  span_xB : IsSpanOp a S.xB [S.lb] [S.lb]
  span_tA : IsSpanOp a S.tA [S.la, S.la] [S.la, S.la]
  span_tB : IsSpanOp a S.tB [S.lb, S.lb] [S.lb, S.lb]
  round_trip : ∀ ur v, S.σ ur v * S.σ' ur v + P a ur (S.la :: S.lb :: v) =
    ∑ f₁ ∈ Finset.range (S.deg v), ∑ f₂ ∈ Finset.range (S.deg v - f₁),
      S.xA ur (S.lb :: v) ^ f₁ * S.cap ur v * S.mid f₂ ur v * S.cup ur v *
        S.xA ur (S.lb :: v) ^ (S.deg v - 1 - f₁ - f₂)
  cap_dot : ∀ ur v, S.xA ur (S.lb :: v) * S.cap ur v = S.xB (S.la :: ur) v * S.cap ur v
  fork_cap : ∀ ur v, S.σ ur (S.lb :: v) * S.cap (S.lb :: ur) v =
    sB • (S.tB (S.la :: ur) v * S.cap ur (S.lb :: v))
  fork_cup : ∀ ur v, S.cup ur (S.la :: v) * S.σ' (S.la :: ur) v =
    sA • (S.cup (S.la :: ur) v * S.tA ur (S.lb :: v))
  braidB : ∀ ur v, S.tB (S.la :: ur) v * (S.σ ur (S.lb :: v) * S.σ (S.lb :: ur) v) =
    S.σ ur (S.lb :: v) * S.σ (S.lb :: ur) v * S.tB ur (S.la :: v)
  braidA : ∀ ur v, S.tA (S.lb :: ur) v * (S.σ' ur (S.la :: v) * S.σ' (S.la :: ur) v) =
    S.σ' ur (S.la :: v) * S.σ' (S.la :: ur) v * S.tA ur (S.lb :: v)
  braidA' : ∀ ur v, S.tA ur (S.lb :: v) * (S.σ (S.la :: ur) v * S.σ ur (S.la :: v)) =
    S.σ (S.la :: ur) v * S.σ ur (S.la :: v) * S.tA (S.lb :: ur) v
  blockA : ∀ ur v m, IsNilHeckeAt (P a ur (S.wa m ++ v))
    (fun r => S.xA (S.wa r ++ ur) (S.wa (m - 1 - r) ++ v))
    (fun r => S.tA (S.wa r ++ ur) (S.wa (m - 2 - r) ++ v)) m
  blockB : ∀ ur v m, IsNilHeckeAt (P a ur (S.wb m ++ v))
    (fun r => S.xB (S.wb r ++ ur) (S.wb (m - 1 - r) ++ v))
    (fun r => S.tB (S.wb r ++ ur) (S.wb (m - 2 - r) ++ v)) m

/-- A span only sees the word where it ends. -/
theorem span_mul_P {T : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c : List (Letter I)} (hT : IsSpanOp (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a T d c) (ur v : List (Letter I)) : T ur v * P a ur (c ++ v) = T ur v :=
  LinearMap.ext fun f => hT.sees ur v f

/-- A span is concentrated at the word where it starts. -/
theorem P_mul_span {T : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c : List (Letter I)} (hT : IsSpanOp (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a T d c) (ur v : List (Letter I)) : P a ur (d ++ v) * T ur v = T ur v :=
  LinearMap.ext fun f => hT.proj ur v f

namespace IsSwapData

variable {S} {sA sB : k} (hS : IsSwapData S sA sB)

include hS

/-- A row is a span of diagrams. -/
theorem span_row : ∀ j, IsSpanOp a (fun ur v => S.row ur j v) (S.la :: S.wb j)
    (S.wb j ++ [S.la])
  | 0 => by
    simpa [SwapData.row] using isSpanOp_P (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := R) a [S.la]
  | j + 1 => by
    have h₁ := (span_row j).whisk [] [S.lb]
    have h₂ := hS.span_σ.whisk (S.wb j) []
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_replicate, List.append_assoc] at h₁ h₂
    have h₃ := h₁.comp h₂
    simpa [SwapData.row, List.replicate_succ'] using h₃

/-- A row back is a span of diagrams. -/
theorem span_row' : ∀ j, IsSpanOp a (fun ur v => S.row' ur j v) (S.wb j ++ [S.la])
    (S.la :: S.wb j)
  | 0 => by
    simpa [SwapData.row'] using isSpanOp_P (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := R) a [S.la]
  | j + 1 => by
    have h₁ := hS.span_σ'.whisk (S.wb j) []
    have h₂ := (span_row' j).whisk [] [S.lb]
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_replicate, List.append_assoc] at h₁ h₂
    have h₃ := h₁.comp h₂
    simpa [SwapData.row', List.replicate_succ'] using h₃

/-- A rectangle is a span of diagrams. -/
theorem span_rect : ∀ m j, IsSpanOp a (fun ur v => S.rect ur m j v) (S.wa m ++ S.wb j)
    (S.wb j ++ S.wa m)
  | 0, j => by
    simpa [SwapData.rect] using isSpanOp_P (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := R) a (S.wb j)
  | m + 1, j => by
    have h₁ := (span_rect m j).whisk [S.la] []
    have h₂ := (hS.span_row j).whisk [] (S.wa m)
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_cons, List.append_assoc] at h₁ h₂
    have h₃ := h₁.comp h₂
    simpa [SwapData.rect, List.replicate_succ] using h₃

/-- A rectangle back is a span of diagrams. -/
theorem span_rect' : ∀ m j, IsSpanOp a (fun ur v => S.rect' ur m j v) (S.wb j ++ S.wa m)
    (S.wa m ++ S.wb j)
  | 0, j => by
    simpa [SwapData.rect'] using isSpanOp_P (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := R) a (S.wb j)
  | m + 1, j => by
    have h₁ := (hS.span_row' j).whisk [] (S.wa m)
    have h₂ := (span_rect' m j).whisk [S.la] []
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_cons, List.append_assoc] at h₁ h₂
    have h₃ := h₁.comp h₂
    simpa [SwapData.rect', List.replicate_succ] using h₃

/-- A longer row is two rows, one after the other. -/
theorem row_add (ur : List (Letter I)) (j : ℕ) : ∀ (m : ℕ) (v : List (Letter I)),
    S.row ur (j + m) v = S.row ur j (S.wb m ++ v) * S.row (S.wb j ++ ur) m v
  | 0, v => by
    have e := span_mul_P (hS.span_row j) ur v
    simp only [SwapData.row, add_zero, List.replicate_zero, List.nil_append]
    conv_lhs => rw [← e]
    simp [P]
  | m + 1, v => by
    rw [show j + (m + 1) = j + m + 1 from rfl, SwapData.row, row_add ur j m (S.lb :: v),
      SwapData.row, mul_assoc]
    simp [replicate_cons, replicate_replicate, add_comm j m]

/-- A longer row back is two rows back, one after the other. -/
theorem row'_add (ur : List (Letter I)) (j : ℕ) : ∀ (m : ℕ) (v : List (Letter I)),
    S.row' ur (j + m) v = S.row' (S.wb j ++ ur) m v * S.row' ur j (S.wb m ++ v)
  | 0, v => by
    have e := P_mul_span (hS.span_row' j) ur v
    simp only [SwapData.row', add_zero, List.replicate_zero, List.nil_append]
    conv_lhs => rw [← e]
    simp [P]
  | m + 1, v => by
    rw [show j + (m + 1) = j + m + 1 from rfl, SwapData.row', row'_add ur j m (S.lb :: v),
      SwapData.row', mul_assoc]
    simp [replicate_cons, replicate_replicate, add_comm j m]

/-- A rectangle is two rectangles, one after the other along the second block. -/
theorem rect_add : ∀ (m : ℕ) (ur : List (Letter I)) (j l : ℕ) (v : List (Letter I)),
    S.rect ur m (j + l) v = S.rect ur m j (S.wb l ++ v) * S.rect (S.wb j ++ ur) m l v
  | 0, ur, j, l, v => by
    ext f : 1
    simp [SwapData.rect, P, replicate_replicate]
  | m + 1, ur, j, l, v => by
    have e := exch_mul a (hS.span_row j) (hS.span_rect m l) [] (ur := ur) (r := v)
      (ur₁ := S.la :: (S.wb j ++ ur)) (ur₂ := S.wb j ++ (S.la :: ur))
      (v₁ := S.wa m ++ S.wb l ++ v) (v₂ := S.wb l ++ S.wa m ++ v)
      (by simp) (by simp) (by simp) (by simp)
    simp only [SwapData.rect, hS.row_add, rect_add m (S.la :: ur) j l v, List.append_assoc] at e ⊢
    simp only [mul_assoc]
    rw [← mul_assoc (S.rect (S.wb j ++ (S.la :: ur)) m l v), ← e]
    simp only [mul_assoc]

/-- A rectangle back is two rectangles back, one after the other along the second block. -/
theorem rect'_add : ∀ (m : ℕ) (ur : List (Letter I)) (j l : ℕ) (v : List (Letter I)),
    S.rect' ur m (j + l) v = S.rect' (S.wb j ++ ur) m l v * S.rect' ur m j (S.wb l ++ v)
  | 0, ur, j, l, v => by
    ext f : 1
    simp [SwapData.rect', P, replicate_replicate]
  | m + 1, ur, j, l, v => by
    have e := exch_mul a (hS.span_row' j) (hS.span_rect' m l) [] (ur := ur) (r := v)
      (ur₁ := S.wb j ++ (S.la :: ur)) (ur₂ := S.la :: (S.wb j ++ ur))
      (v₁ := S.wb l ++ S.wa m ++ v) (v₂ := S.wa m ++ S.wb l ++ v)
      (by simp) (by simp) (by simp) (by simp)
    simp only [SwapData.rect', hS.row'_add, rect'_add m (S.la :: ur) j l v,
      List.append_assoc] at e ⊢
    simp only [mul_assoc]
    rw [← mul_assoc (S.row' ur j _) (S.rect' (S.wb j ++ (S.la :: ur)) m l v), e]
    simp only [mul_assoc]

/-- A row moves a crossing of two of the strands `lb` to its other side. -/
theorem row_mul_crossB (ur : List (Letter I)) (p r : ℕ) (v : List (Letter I)) :
    S.row ur (p + 2 + r) v * S.tB (S.wb p ++ ur) (S.wb r ++ S.la :: v) =
      S.tB (S.wb p ++ S.la :: ur) (S.wb r ++ v) * S.row ur (p + 2 + r) v := by
  have h2 : ∀ ur' v', S.row ur' 2 v' = S.σ ur' (S.lb :: v') * S.σ (S.lb :: ur') v' := by
    intro ur' v'
    have e := P_mul_span hS.span_σ ur' (S.lb :: v')
    simp only [List.cons_append, List.nil_append] at e
    simp [SwapData.row, e]
  have e1 := exch_mul a hS.span_tB (hS.span_row r) [] (ur := S.wb p ++ ur) (r := v)
    (ur₁ := S.wb 2 ++ (S.wb p ++ ur)) (ur₂ := S.wb 2 ++ (S.wb p ++ ur))
    (v₁ := S.la :: S.wb r ++ v) (v₂ := S.wb r ++ S.la :: v)
    (by simp) (by simp [List.replicate_succ]) (by simp [List.replicate_succ]) (by simp)
  have e2 := exch_mul a (hS.span_row p) hS.span_tB [] (ur := ur) (r := S.wb r ++ v)
    (ur₁ := S.la :: (S.wb p ++ ur)) (ur₂ := S.wb p ++ (S.la :: ur))
    (v₁ := S.lb :: S.lb :: (S.wb r ++ v)) (v₂ := S.lb :: S.lb :: (S.wb r ++ v))
    (by simp) (by simp) (by simp) (by simp)
  have hw : S.wb (p + 2) ++ ur = S.wb 2 ++ (S.wb p ++ ur) := by
    simp [replicate_replicate, add_comm p 2]
  rw [hS.row_add, hS.row_add ur p 2, h2, hw]
  simp only [mul_assoc, List.replicate_succ, List.replicate_zero, List.cons_append,
    List.nil_append] at e1 e2 ⊢
  rw [← e1]
  simp only [← mul_assoc]
  rw [mul_assoc (S.row ur p _) (S.σ _ _) (S.σ _ _), mul_assoc (S.row ur p _) _ (S.tB _ _),
    ← hS.braidB, ← mul_assoc (S.row ur p _), e2]
  simp only [mul_assoc]

/-- A row back moves a crossing of two of the strands `la` after it to the other side of the two
rows back. -/
theorem crossA_mul_row' (ur : List (Letter I)) : ∀ (j : ℕ) (v : List (Letter I)),
    S.tA (S.wb j ++ ur) v * (S.row' ur j (S.la :: v) * S.row' (S.la :: ur) j v) =
      S.row' ur j (S.la :: v) * S.row' (S.la :: ur) j v * S.tA ur (S.wb j ++ v)
  | 0, v => by
    have e1 := P_mul_span hS.span_tA ur v
    have e2 := span_mul_P hS.span_tA ur v
    simp only [List.cons_append, List.nil_append] at e1 e2
    ext f : 1
    have e1' := LinearMap.congr_fun e1 f
    have e2' := LinearMap.congr_fun e2 f
    simp [SwapData.row', P] at e1' e2' ⊢
    rw [e1', e2']
  | j + 1, v => by
    have hσ := exch_mul a (hS.span_row' j) hS.span_σ' [] (ur := ur) (r := v)
      (ur₁ := S.wb j ++ S.la :: ur) (ur₂ := S.la :: (S.wb j ++ ur))
      (v₁ := S.lb :: S.la :: v) (v₂ := S.la :: S.lb :: v)
      (by simp) (by simp) (by simp) (by simp)
    have ih := crossA_mul_row' ur j (S.lb :: v)
    have hb := hS.braidA (S.wb j ++ ur) v
    simp only [SwapData.row', List.replicate_succ, List.cons_append]
    simp only [mul_assoc]
    rw [← mul_assoc (S.row' ur j (S.lb :: S.la :: v)), hσ]
    simp only [← mul_assoc] at hb ⊢
    rw [hb]
    simp only [mul_assoc] at ih ⊢
    rw [ih]
    conv_rhs => rw [← mul_assoc (S.row' ur j (S.lb :: S.la :: v)), hσ, mul_assoc]
    simp [List.replicate_succ, replicate_cons]

/-- A rectangle moves a crossing of two of the strands `lb` to its other side. -/
theorem rect_mul_crossB : ∀ (m : ℕ) (ur : List (Letter I)) (p r : ℕ) (v : List (Letter I)),
    S.rect ur m (p + 2 + r) v * S.tB (S.wb p ++ ur) (S.wb r ++ (S.wa m ++ v)) =
      S.tB (S.wb p ++ (S.wa m ++ ur)) (S.wb r ++ v) * S.rect ur m (p + 2 + r) v
  | 0, ur, p, r, v => by
    have hw : ur.reverse ++ (S.wb (p + 2 + r) ++ v) =
        (S.wb p ++ ur).reverse ++ ([S.lb, S.lb] ++ (S.wb r ++ v)) := by
      simp [replicate_replicate, cons_replicate]
      omega
    ext f : 1
    have e1 := LinearMap.congr_fun (P_mul_span hS.span_tB (S.wb p ++ ur) (S.wb r ++ v)) f
    have e2 := LinearMap.congr_fun (span_mul_P hS.span_tB (S.wb p ++ ur) (S.wb r ++ v)) f
    simp only [SwapData.rect, Module.End.mul_apply, P, List.replicate_zero, List.nil_append,
      hw] at e1 e2 ⊢
    rw [e1, e2]
  | m + 1, ur, p, r, v => by
    have e := hS.row_mul_crossB ur p r (S.wa m ++ v)
    have ih := rect_mul_crossB m (S.la :: ur) p r v
    have hw : S.wa m ++ S.la :: ur = S.wa (m + 1) ++ ur := replicate_cons m S.la ur
    have hw' : S.la :: (S.wa m ++ v) = S.wa (m + 1) ++ v := cons_replicate m S.la v
    rw [hw] at ih
    rw [hw'] at e
    simp only [SwapData.rect, mul_assoc]
    rw [e, ← mul_assoc (S.rect _ m _ _), ih, mul_assoc]

/-- A rectangle back moves a crossing of two of the strands `la` to its other side. -/
theorem crossA_mul_rect' : ∀ (p r : ℕ) (ur : List (Letter I)) (j : ℕ) (v : List (Letter I)),
    S.tA (S.wa p ++ (S.wb j ++ ur)) (S.wa r ++ v) * S.rect' ur (p + 2 + r) j v =
      S.rect' ur (p + 2 + r) j v * S.tA (S.wa p ++ ur) (S.wa r ++ (S.wb j ++ v))
  | 0, r, ur, j, v => by
    have e := exch_mul a hS.span_tA (hS.span_rect' r j) [] (ur := ur) (r := v)
      (ur₁ := S.la :: S.la :: ur) (ur₂ := S.la :: S.la :: ur)
      (v₁ := S.wb j ++ S.wa r ++ v) (v₂ := S.wa r ++ S.wb j ++ v)
      (by simp) (by simp) (by simp) (by simp)
    have hr := hS.crossA_mul_row' ur j (S.wa r ++ v)
    simp only [List.append_assoc] at e
    simp only [show 0 + 2 + r = r + 1 + 1 by omega, SwapData.rect', List.replicate_zero,
      List.nil_append, List.replicate_succ, List.cons_append]
    simp only [← mul_assoc] at hr ⊢
    rw [hr]
    simp only [mul_assoc]
    rw [e]
  | p + 1, r, ur, j, v => by
    have e := exch_mul a (hS.span_row' j) hS.span_tA (S.wa p) (ur := ur) (r := S.wa r ++ v)
      (ur₁ := S.wa p ++ (S.wb j ++ (S.la :: ur))) (ur₂ := S.wa p ++ (S.la :: (S.wb j ++ ur)))
      (v₁ := S.wa (p + 2 + r) ++ v) (v₂ := S.wa (p + 2 + r) ++ v)
      (by simp [replicate_cons, replicate_replicate])
      (by simp) (by simp)
      (by simp [replicate_cons, replicate_replicate])
    have ih := crossA_mul_rect' p r (S.la :: ur) j v
    have hw : ∀ w, S.wa (p + 1) ++ w = S.wa p ++ S.la :: w :=
      fun w => (replicate_cons p S.la w).symm
    rw [show p + 1 + 2 + r = p + 2 + r + 1 by omega, SwapData.rect', hw, hw, ← mul_assoc, ← e,
      mul_assoc, ih, mul_assoc]

/-- A crossing of two of the strands `la` before two rows moves to their other side. -/
theorem crossA_mul_row (ur : List (Letter I)) : ∀ (j : ℕ) (v : List (Letter I)),
    S.tA ur (S.wb j ++ v) * (S.row (S.la :: ur) j v * S.row ur j (S.la :: v)) =
      S.row (S.la :: ur) j v * S.row ur j (S.la :: v) * S.tA (S.wb j ++ ur) v
  | 0, v => by
    have e1 := P_mul_span hS.span_tA ur v
    have e2 := span_mul_P hS.span_tA ur v
    simp only [List.cons_append, List.nil_append] at e1 e2
    ext f : 1
    have e1' := LinearMap.congr_fun e1 f
    have e2' := LinearMap.congr_fun e2 f
    simp [SwapData.row, P] at e1' e2' ⊢
    rw [e1', e2']
  | j + 1, v => by
    have hσ := exch_mul a (hS.span_row j) hS.span_σ [] (ur := ur) (r := v)
      (ur₁ := S.la :: (S.wb j ++ ur)) (ur₂ := S.wb j ++ S.la :: ur)
      (v₁ := S.la :: S.lb :: v) (v₂ := S.lb :: S.la :: v)
      (by simp) (by simp) (by simp) (by simp)
    have ih := crossA_mul_row ur j (S.lb :: v)
    have hb := hS.braidA' (S.wb j ++ ur) v
    rw [replicate_cons] at ih
    simp only [SwapData.row, mul_assoc]
    rw [← mul_assoc (S.σ _ v) (S.row ur j _), ← hσ]
    simp only [← mul_assoc] at hb ih ⊢
    rw [ih]
    simp only [mul_assoc] at hb ⊢
    rw [hb, ← mul_assoc (S.row ur j _), hσ]
    simp [List.replicate_succ, mul_assoc]

/-- A rectangle moves a crossing of two of the strands `la` to its other side. -/
theorem crossA_mul_rect : ∀ (p r : ℕ) (ur : List (Letter I)) (j : ℕ) (v : List (Letter I)),
    S.tA (S.wa p ++ ur) (S.wa r ++ (S.wb j ++ v)) * S.rect ur (p + 2 + r) j v =
      S.rect ur (p + 2 + r) j v * S.tA (S.wa p ++ (S.wb j ++ ur)) (S.wa r ++ v)
  | 0, r, ur, j, v => by
    have e := exch_mul a hS.span_tA (hS.span_rect r j) [] (ur := ur) (r := v)
      (ur₁ := S.la :: S.la :: ur) (ur₂ := S.la :: S.la :: ur)
      (v₁ := S.wa r ++ S.wb j ++ v) (v₂ := S.wb j ++ S.wa r ++ v)
      (by simp) (by simp) (by simp) (by simp)
    have hr := hS.crossA_mul_row ur j (S.wa r ++ v)
    simp only [List.append_assoc] at e
    simp only [show 0 + 2 + r = r + 1 + 1 by omega, SwapData.rect, List.replicate_zero,
      List.nil_append, List.replicate_succ, List.cons_append]
    simp only [← mul_assoc]
    rw [e]
    simp only [mul_assoc]
    rw [hr]
    simp only [mul_assoc]
  | p + 1, r, ur, j, v => by
    have e := exch_mul a (hS.span_row j) hS.span_tA (S.wa p) (ur := ur) (r := S.wa r ++ v)
      (ur₁ := S.wa p ++ (S.la :: (S.wb j ++ ur))) (ur₂ := S.wa p ++ (S.wb j ++ (S.la :: ur)))
      (v₁ := S.wa (p + 2 + r) ++ v) (v₂ := S.wa (p + 2 + r) ++ v)
      (by simp [replicate_cons, replicate_replicate])
      (by simp) (by simp)
      (by simp [replicate_cons, replicate_replicate])
    have ih := crossA_mul_rect p r (S.la :: ur) j v
    have hw : ∀ w, S.wa (p + 1) ++ w = S.wa p ++ S.la :: w :=
      fun w => (replicate_cons p S.la w).symm
    rw [show p + 1 + 2 + r = p + 2 + r + 1 by omega, SwapData.rect, hw, hw, ← mul_assoc, ih,
      mul_assoc, ← e, mul_assoc]

/-- A row followed by a cap at its end: the strand that the cap takes is dragged to the front. -/
theorem row_mul_cap (ur : List (Letter I)) : ∀ (j : ℕ) (v : List (Letter I)),
    S.row ur j (S.lb :: v) * S.cap (S.wb j ++ ur) v =
      sB ^ j • (nilCyc (fun r => S.tB (S.wb r ++ (S.la :: ur)) (S.wb (j - 1 - r) ++ v)) j *
        S.cap ur (S.wb j ++ v))
  | 0, v => by
    ext f : 1
    have e := LinearMap.congr_fun (P_mul_span hS.span_cap ur v) f
    simpa [SwapData.row, nilCyc] using e
  | j + 1, v => by
    have e := exch_mul a (hS.span_row j) hS.span_tB [] (ur := ur) (r := v)
      (ur₁ := S.la :: (S.wb j ++ ur)) (ur₂ := S.wb j ++ (S.la :: ur))
      (v₁ := S.lb :: S.lb :: v) (v₂ := S.lb :: S.lb :: v)
      (by simp) (by simp) (by simp) (by simp)
    have ih := row_mul_cap ur j (S.lb :: v)
    have hc : ∀ m', m' ≤ j →
        nilCyc (fun r => S.tB (S.wb r ++ (S.la :: ur)) (S.wb (j - 1 - r) ++ S.lb :: v)) m' =
        nilCyc (fun r => S.tB (S.wb r ++ (S.la :: ur)) (S.wb (j + 1 - 1 - r) ++ v)) m' := by
      intro m' hm'
      induction m' with
      | zero => rfl
      | succ m' ihm =>
        rw [nilCyc_succ, nilCyc_succ, ihm (by omega), replicate_cons,
          show j - 1 - m' + 1 = j + 1 - 1 - m' by omega]
    rw [hc j le_rfl] at ih
    simp only [SwapData.row, mul_assoc]
    rw [show S.wb (j + 1) ++ ur = S.lb :: (S.wb j ++ ur) by simp [List.replicate_succ],
      hS.fork_cap (S.wb j ++ ur) v, mul_smul_comm, ← mul_assoc, e, mul_assoc, ih, mul_smul_comm,
      smul_smul, nilCyc_succ]
    simp [pow_succ', mul_assoc, replicate_cons]

/-- A cup followed by a column back: the strand that the cup makes is dragged through the block of
strands `la`. -/
theorem cup_mul_col' : ∀ (m : ℕ) (ur v : List (Letter I)),
    S.cup ur (S.wa m ++ v) * S.rect' (S.la :: ur) m 1 v =
      sA ^ m • (S.cup (S.wa m ++ ur) v *
        nilCyc (fun r => S.tA (S.wa r ++ ur) (S.wa (m - 1 - r) ++ S.lb :: v)) m)
  | 0, ur, v => by
    ext f : 1
    have e := LinearMap.congr_fun (span_mul_P hS.span_cup ur v) f
    simpa [SwapData.rect', nilCyc, P] using e
  | m + 1, ur, v => by
    have e := exch_mul a hS.span_tA (hS.span_rect' m 1) [] (ur := ur) (r := v)
      (ur₁ := S.la :: S.la :: ur) (ur₂ := S.la :: S.la :: ur)
      (v₁ := S.lb :: (S.wa m ++ v)) (v₂ := S.wa m ++ (S.lb :: v))
      (by simp) (by simp) (by simp) (by simp)
    have ih := cup_mul_col' m (S.la :: ur) v
    have hrow : S.row' (S.la :: ur) 1 (S.wa m ++ v) = S.σ' (S.la :: ur) (S.wa m ++ v) := by
      have e' := span_mul_P hS.span_σ' (S.la :: ur) (S.wa m ++ v)
      simp only [List.cons_append, List.nil_append] at e'
      simp [SwapData.row', e']
    have hc : ∀ m', nilCyc (fun r => S.tA (S.wa r ++ (S.la :: ur))
          (S.wa (m - 1 - r) ++ S.lb :: v)) m' *
        S.tA ur (S.wa m ++ S.lb :: v) =
        nilCyc (fun r => S.tA (S.wa r ++ ur) (S.wa (m + 1 - 1 - r) ++ S.lb :: v)) (m' + 1) := by
      intro m'
      induction m' with
      | zero => simp [nilCyc]
      | succ m' ih' =>
        rw [nilCyc_succ, mul_assoc, ih', nilCyc_succ _ (m' + 1)]
        simp [replicate_cons, show m - 1 - m' = m + 1 - 1 - (m' + 1) by omega]
    rw [SwapData.rect', hrow]
    simp only [List.replicate_succ, List.cons_append]
    rw [← mul_assoc, hS.fork_cup ur (S.wa m ++ v), smul_mul_assoc, mul_assoc, e, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, hc m]
    simp [pow_succ', replicate_cons, cons_replicate]

end IsSwapData

end FoamCat
