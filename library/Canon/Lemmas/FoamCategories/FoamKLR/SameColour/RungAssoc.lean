/-
Merging three rungs is associative.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.RungMerge

/-!
# Merging three rungs is associative

* `FoamCat.rungsMerge_assoc`: merging the two lower of three rungs first or the two upper first
  gives the same foam.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} (L : List ℕ) (A a b c f : ℕ) (R : List ℕ)

/-- Three merges above three splits, with all exchanges of heights done. -/
noncomputable def rungsExchange (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (mergeWord L (A + (a + b)) c ++ splitWord (L ++ [A + (a + b)]) c f ++
      mergeWord L (A + a) b) (splitWord (L ++ [A]) a (b + (c + f)))
      (swapUp k L (.merge A a) [] (.split b (c + f)) R) *
    whisk k (mergeWord L (A + (a + b)) c)
      (mergeWord L A a ++ splitWord (L ++ [A, a]) b (c + f) ++ splitWord (L ++ [A]) a (b + (c + f)))
      (swapUp k L (.merge (A + a) b) [] (.split c f) R) *
    whisk k (mergeWord L (A + (a + b)) c ++ mergeWord L (A + a) b)
      (splitWord (L ++ [A, a]) b (c + f) ++ splitWord (L ++ [A]) a (b + (c + f)))
      (swapUp k L (.merge A a) [b] (.split c f) R)

/-- The lower two of three rungs merged first, in normal form. -/
theorem lowerMerge_eq (hA : A + a + b + c ≤ n) (hf : a + b + c + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ A :: (a + (b + (c + f))) :: R)))
      (eRung L (A + (a + b)) f c ++ (eRung L (A + a) (c + f) b ++ eRung L A (b + (c + f)) a))
      (eRung L A f (a + (b + c)))
      (whisk k (eRung L (A + (a + b)) f c) [] (rungsMerge k L A a b (c + f) R) *
        rungsMerge k L A (a + b) c f R)
      (rungsExchange L A a b c f R k *
        whisk k (mergeWord L (A + (a + b)) c)
          (splitWord (L ++ [A, a, b]) c f ++ splitRight (L ++ [A]) a b (c + f))
          (mergeCoassoc k L A a b (c :: f :: R)) *
        whisk k [] (mergeWord (L ++ [A]) a b ++ (splitWord (L ++ [A, a, b]) c f ++
          splitRight (L ++ [A]) a b (c + f))) (mergeCoassoc k L A (a + b) c (f :: R)) *
        whisk k (mergeWord L A (a + (b + c)) ++ mergeLeft (L ++ [A]) a b c) []
          (splitPentagonShort (L ++ [A]) a b c f R k) *
        whisk k (mergeWord L A (a + (b + c))) (splitWord (L ++ [A]) (a + (b + c)) f)
          (mergeLeftCounit (L ++ [A]) a b c (f :: R) k)) := by
  let o : Option (List ℕ) := some (eraseZeros (L ++ A :: (a + (b + (c + f))) :: R))
  let M₃ := mergeWord L (A + (a + b)) c
  let S₃ := splitWord (L ++ [A + (a + b)]) c f
  let Mt := mergeWord L A (a + b)
  let St := splitWord (L ++ [A]) (a + b) (c + f)
  let S₃' := splitWord (L ++ [A, a + b]) c f
  let Mab := mergeWord (L ++ [A]) a b
  let Sab := splitWord (L ++ [A]) a b
  let S₃'' := splitWord (L ++ [A, a, b]) c f
  let SR := splitRight (L ++ [A]) a b (c + f)
  let Mall := mergeWord L A (a + (b + c))
  let Mc := mergeWord (L ++ [A]) (a + b) c
  have hIab : (Vertex.merge A (a + b)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hcf : (Vertex.split c f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hab : (Vertex.merge a b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hA₁ : (Vertex.merge A a).input.sum ≤ n := by simp [Vertex.input]; omega
  have hA₂ : (Vertex.merge (A + a) b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hb : (Vertex.split b (c + f)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hSR : wordAct (webAct n) SR o = some (eraseZeros (L ++ A :: a :: b :: (c + f) :: R)) := by
    simpa [SR, o, Nat.add_assoc] using wordAct_splitRight (n := n) (L ++ [A]) a b (c + f) R
  have hS₁ : wordAct (webAct n) (splitWord (L ++ [A]) a (b + (c + f))) o =
      some (eraseZeros (L ++ A :: a :: (b + (c + f)) :: R)) := by
    simpa [o] using wordAct_splitWord (n := n) (L ++ [A]) a (b + (c + f)) R
  have hSt : wordAct (webAct n) St o = some (eraseZeros (L ++ A :: (a + b) :: (c + f) :: R)) := by
    simpa [St, o, Nat.add_assoc] using wordAct_splitWord (n := n) (L ++ [A]) (a + b) (c + f) R
  have hX : wordAct (webAct n) (Mab ++ SR) o =
      some (eraseZeros (L ++ A :: (a + b) :: (c + f) :: R)) := by
    rw [wordAct_append, hSR]
    simpa [Mab] using wordAct_mergeWord (n := n) (L ++ [A]) a b ((c + f) :: R) (by omega)
  have hSt' : wordAct (webAct n) (S₃' ++ St) o =
      some (eraseZeros (L ++ A :: (a + b) :: c :: f :: R)) := by
    rw [wordAct_append, hSt]
    simpa [S₃'] using wordAct_splitWord (n := n) (L ++ [A, a + b]) c f R
  have hS₃ : wordAct (webAct n) (S₃'' ++ SR) o =
      some (eraseZeros (L ++ A :: a :: b :: c :: f :: R)) := by
    rw [wordAct_append, hSR]
    simpa [S₃''] using wordAct_splitWord (n := n) (L ++ [A, a, b]) c f R
  have mI' := swapUp_mem (k := k) (n := n) L (.merge A (a + b)) [] (.split c f) R hIab hcf
  have mIa := swapUp_mem (k := k) (n := n) L (.merge A a) [] (.split b (c + f)) R hA₁ hb
  have mJ := swapDown_mem (k := k) (n := n) (L ++ [A]) (.merge a b) [] (.split c f) R hab hcf
  have mJ₁ := swapUp_mem (k := k) (n := n) (L ++ [A]) (.merge a b) [] (.split c f) R hab hcf
  have iJ := swapUp_mul_swapDown (k := k) (L ++ [A]) (.merge a b) [] (.split c f) R hab hcf
  have mJ₂ := swapUp_mem (k := k) (n := n) (L ++ [A]) (.split a b) [] (.split c f) R
    (by simp [Vertex.input]; omega) hcf
  have hpass := mergeCoassoc_passes_right (k := k) (n := n) L [] A a b R (w := .split c f)
    (by omega) hcf
  have mcx := mergeLeftSwapUp_mem (k := k) (n := n) L [] A a b R (w := .split c f) (by omega) hcf
  have mα' := mergeCoassoc_mem (k := k) (n := n) L A a b (c :: f :: R) (by omega)
  have mα := mergeCoassoc_mem (k := k) (n := n) L A a b ((c + f) :: R) (by omega)
  have mγ := mergeCoassoc_mem (k := k) (n := n) L A (a + b) c (f :: R) (by omega)
  have mν := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A]) a b (c + f) R
  have mδ := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A]) (a + b) c f R
  have mk₁ := pieceCell_cap_mem (k := k) (n := n) (L ++ [A]) a b ((c + f) :: R) (by omega)
  have mk₁' := pieceCell_cap_mem (k := k) (n := n) (L ++ [A]) a b (c :: f :: R) (by omega)
  have mk₂ := pieceCell_cap_mem (k := k) (n := n) (L ++ [A]) (a + b) c (f :: R) (by omega)
  have hK := split_passes_digonSeam (k := k) (n := n) (R := R) (L ++ [A]) a b c f hf
  have im : ∀ p q, (Vertex.merge p q).input = [p, q] := fun _ _ => rfl
  have om : ∀ p q, (Vertex.merge p q).output = [p + q] := fun _ _ => rfl
  have is : ∀ p q, (Vertex.split p q).input = [p + q] := fun _ _ => rfl
  have os : ∀ p q, (Vertex.split p q).output = [p, q] := fun _ _ => rfl
  simp only [im, om, is, os, mergeLeftSwapUp, mergeRightSwapUp, FoamPasses, Vertex.word_merge,
    Vertex.word_split, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    Nat.add_assoc]
    at mI' mIa mJ mJ₁ iJ mJ₂ hpass mcx mα' mα mγ mν mδ mk₁ mk₁' mk₂ hK ⊢
  let α := mergeCoassoc k L A a b ((c + f) :: R)
  let α' := mergeCoassoc k L A a b (c :: f :: R)
  let γ := mergeCoassoc k L A (a + b) c (f :: R)
  let ν := pieceCell k (L ++ [A]) (.coassoc a b (c + f)) R
  let δ := pieceCell k (L ++ [A]) (.coassoc (a + b) c f) R
  let Ip := swapUp k L (.merge A (a + b)) [] (.split c f) R
  let J := swapDown k (L ++ [A]) (.merge a b) [] (.split c f) R
  let J₁ := swapUp k (L ++ [A]) (.merge a b) [] (.split c f) R
  let J₂ := swapUp k (L ++ [A]) (.split a b) [] (.split c f) R
  let κ := pieceCell k (L ++ [A]) (.cap a b) ((c + f) :: R)
  let κ' := pieceCell k (L ++ [A]) (.cap a b) (c :: f :: R)
  let cx := whisk k [] (mergeWord L A a) (swapUp k L (.merge (A + a) b) [] (.split c f) R) *
    whisk k (mergeWord L (A + a) b) [] (swapUp k L (.merge A a) [b] (.split c f) R)
  -- the inner part of the first merge and the exchange of the second
  have mβ : whisk k Mab [] ν * whisk k [] St κ ∈ foamCells k n o (Mab ++ SR) St :=
    mul_mem_cells (y := Mab ++ Sab ++ St) (whisk_mem _ _ mν (by simp [o]) (by simp [Mab, SR])
        (by simp [Mab, Sab, St, splitLeft]))
      (whisk_mem _ _ mk₁ (hSt.trans (by simp)) (by simp [Mab, Sab]) (by simp))
  have x₁ : FoamEq k n o (S₃ ++ Mt ++ (Mab ++ SR)) (Mt ++ S₃' ++ St)
      (whisk k [] (Mab ++ SR) Ip * whisk k (Mt ++ S₃') [] (whisk k Mab [] ν * whisk k [] St κ))
      (whisk k (S₃ ++ Mt) [] (whisk k Mab [] ν * whisk k [] St κ) * whisk k [] St Ip) :=
    FoamEq.exchange mβ hX (by simpa [S₃, Mt, S₃', Ip] using mI')
  -- the seam crossing of merges passes the split
  have e₂ : FoamEq k n (some (eraseZeros (L ++ A :: a :: b :: (c + f) :: R)))
      (S₃ ++ mergeLeft L A a b) (Mt ++ S₃' ++ Mab)
      (whisk k S₃ [] α * whisk k [] Mab Ip)
      (cx * whisk k [] (splitWord (L ++ [A, a, b]) c f) α' * whisk k Mt [] J) := by
    have r₁ := FoamEq.mul_right hpass (whisk_mem (k := k) (o := some (eraseZeros
        (L ++ A :: a :: b :: (c + f) :: R))) (X := mergeRight L A a b ++ S₃'')
      (Y := Mt ++ S₃' ++ Mab) Mt [] mJ (by simp) (by simp [Mt, mergeRight, S₃''])
      (by simp [Mt, S₃', Mab]))
    have r₂ := FoamEq.mul_left (mul_mem_cells (y := S₃ ++ mergeRight L A a b)
      (whisk_mem (k := k) (X := S₃ ++ mergeLeft L A a b) S₃ [] mα (by simp) (by simp [S₃])
        (by simp [S₃]))
      (whisk_mem (k := k) (Y := Mt ++ S₃' ++ Mab) [] Mab mI'
        ((wordAct_mergeWord' (L ++ [A]) a b ((c + f) :: R) (by simp) (by omega)).trans (by simp))
        (by simp [S₃, Mab, mergeRight]) (by simp [Mt, S₃', Mab])))
      (iJ.whisk (o := some (eraseZeros (L ++ A :: a :: b :: (c + f) :: R))) Mt [] (by simp)
        (X := Mt ++ S₃' ++ Mab) (Y := Mt ++ S₃' ++ Mab) (by simp [Mt, S₃', Mab])
        (by simp [Mt, S₃', Mab]))
    simp only [α, α', Ip, J, cx, S₃, Mt, S₃', Mab, map_mul, map_one, List.append_assoc,
      mul_assoc, mul_one] at r₁ r₂ ⊢
    exact r₂.symm.trans r₁
  -- the inner part of the second merge
  have mK : whisk k (Mab ++ S₃'') [] ν * whisk k Mab St J₂ * whisk k [] (S₃' ++ St) κ' ∈
      foamCells k n o (Mab ++ (S₃'' ++ SR)) (S₃' ++ St) := by
    refine mul_mem_cells (y := Mab ++ Sab ++ (S₃' ++ St)) (mul_mem_cells
      (y := Mab ++ S₃'' ++ (Sab ++ St))
      (whisk_mem _ _ mν (by simp [o]) (by simp [Mab, SR, S₃''])
        (by simp [Mab, Sab, St, S₃'', splitLeft]))
      (whisk_mem _ _ mJ₂ (hSt.trans (by simp)) (by simp [Mab, Sab, S₃''])
        (by simp [Mab, Sab, S₃'])))
      (whisk_mem _ _ mk₁' (hSt'.trans (by simp)) (by simp [Mab, Sab]) (by simp))
  have x₄ : FoamEq k n o (M₃ ++ Mt ++ (Mab ++ (S₃'' ++ SR))) (Mall ++ Mc ++ (S₃' ++ St))
      (whisk k [] (Mab ++ (S₃'' ++ SR)) γ *
        whisk k (Mall ++ Mc) [] (whisk k (Mab ++ S₃'') [] ν * whisk k Mab St J₂ *
          whisk k [] (S₃' ++ St) κ'))
      (whisk k (M₃ ++ Mt) [] (whisk k (Mab ++ S₃'') [] ν * whisk k Mab St J₂ *
          whisk k [] (S₃' ++ St) κ') * whisk k [] (S₃' ++ St) γ) :=
    FoamEq.exchange (o' := some (eraseZeros (L ++ A :: (a + b) :: c :: f :: R))) mK (by
      rw [wordAct_append, hS₃]
      simpa [Mab] using wordAct_mergeWord (n := n) (L ++ [A]) a b (c :: f :: R) (by omega))
      (by simpa [γ, M₃, Mt, Mall, Mc, mergeLeft, mergeRight, Nat.add_assoc] using mγ)
  have x₅ : FoamEq k n o ((Mab ++ Sab) ++ (S₃' ++ St))
      ([] ++ splitLeft (L ++ [A]) (a + b) c f)
      (whisk k [] (S₃' ++ St) κ' * whisk k [] [] δ)
      (whisk k (Mab ++ Sab) [] δ * whisk k [] (splitLeft (L ++ [A]) (a + b) c f) κ') :=
    FoamEq.exchange (by simpa [o, δ, S₃', St, splitRight] using mδ) hSt'
      (by simpa [Mab, Sab, κ'] using mk₁')
  have e₃ := hK.whisk (o := o) (M₃ ++ Mt) [] (by simp [o])
    (X := M₃ ++ Mt ++ (Mab ++ (S₃'' ++ SR))) (Y := M₃ ++ Mt ++ (S₃' ++ St))
    (by simp [Mab, S₃'', SR]) (by simp [S₃', St])
  let S₁ := splitWord (L ++ [A]) a (b + (c + f))
  let M₂ := mergeWord L (A + a) b
  let Sf := splitWord (L ++ [A]) (a + (b + c)) f
  let κ₂ := pieceCell k (L ++ [A]) (.cap (a + b) c) (f :: R)
  let Ia := swapUp k L (.merge A a) [] (.split b (c + f)) R
  have mt₁ : whisk k (M₃ ++ S₃ ++ M₂) S₁ Ia ∈ foamCells k n o
      (M₃ ++ S₃ ++ (M₂ ++ splitWord (L ++ [A + a]) b (c + f) ++ mergeWord L A a ++ S₁))
      (M₃ ++ (S₃ ++ mergeLeft L A a b) ++ SR) :=
    whisk_mem _ _ mIa (hS₁.trans (by simp)) (by simp) (by simp [M₂, SR, S₁, mergeLeft, splitRight])
  have mt₂ : whisk k (M₃ ++ S₃) SR α ∈ foamCells k n o
      (M₃ ++ (S₃ ++ mergeLeft L A a b) ++ SR) (M₃ ++ (S₃ ++ Mt ++ (Mab ++ SR))) :=
    whisk_mem _ _ mα (hSR.trans (by simp)) (by simp) (by simp [Mt, Mab, mergeRight])
  have mt₆ : whisk k [] (S₃' ++ St) γ ∈ foamCells k n o (M₃ ++ Mt ++ (S₃' ++ St))
      (Mall ++ Mc ++ (S₃' ++ St)) :=
    whisk_mem _ _ mγ (hSt'.trans (by simp)) (by simp [M₃, Mt, mergeLeft])
      (by simp [Mall, Mc, mergeRight, Nat.add_assoc])
  have mt₇ : whisk k (Mall ++ Mc) [] δ ∈ foamCells k n o (Mall ++ Mc ++ (S₃' ++ St))
      (Mall ++ Mc ++ splitLeft (L ++ [A]) (a + b) c f) :=
    whisk_mem _ _ mδ (by simp [o]) (by simp [S₃', St, splitRight]) (by simp)
  have mt₈ : whisk k Mall Sf κ₂ ∈ foamCells k n o
      (Mall ++ Mc ++ splitLeft (L ++ [A]) (a + b) c f) (Mall ++ Sf) :=
    whisk_mem _ _ mk₂
      ((wordAct_splitWord' (L ++ [A]) (a + (b + c)) f R (by simp [o, Nat.add_assoc])).trans
        (by simp))
      (by simp [Mc, Sf, splitLeft, Nat.add_assoc]) (by simp)
  have mcx' : whisk k M₃ SR cx ∈ foamCells k n o (M₃ ++ (S₃ ++ mergeLeft L A a b) ++ SR)
      (M₃ ++ mergeLeft L A a b ++ (S₃'' ++ SR)) :=
    whisk_mem _ _ mcx (hSR.trans (by simp)) (by simp [S₃]) (by simp [S₃''])
  have mα'' : whisk k M₃ (S₃'' ++ SR) α' ∈ foamCells k n o
      (M₃ ++ mergeLeft L A a b ++ (S₃'' ++ SR)) (M₃ ++ Mt ++ (Mab ++ (S₃'' ++ SR))) :=
    whisk_mem _ _ mα' (hS₃.trans (by simp)) (by simp) (by simp [Mt, Mab, mergeRight])
  have m₆₇₈ := mul_mem_cells mt₆ (mul_mem_cells mt₇ mt₈)
  have q₁ := FoamEq.mul_left (mul_mem_cells mt₁ mt₂) ((x₁.symm.whisk (o := o) M₃ [] (by simp [o])
    (X := M₃ ++ (S₃ ++ Mt ++ (Mab ++ SR))) (Y := M₃ ++ Mt ++ (S₃' ++ St)) (by simp)
    (by simp)).mul_right m₆₇₈)
  have q₂ := FoamEq.mul_left mt₁ ((e₂.whisk (o := o) M₃ SR hSR
    (X := M₃ ++ (S₃ ++ mergeLeft L A a b) ++ SR) (Y := M₃ ++ (Mt ++ S₃' ++ Mab) ++ SR) (by simp)
    (by simp)).mul_right (mul_mem_cells
      (whisk_mem (k := k) (o := o) (X := M₃ ++ (Mt ++ S₃' ++ Mab) ++ SR)
        (Y := M₃ ++ Mt ++ (S₃' ++ St)) (M₃ ++ Mt ++ S₃') [] mβ (by simp [o]) (by simp) (by simp))
      m₆₇₈))
  have q₃ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mt₁ mcx') mα'') (e₃.mul_right m₆₇₈)
  have q₄ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells mt₁ mcx') mα'')
    (x₄.symm.mul_right (mul_mem_cells mt₇ mt₈))
  have mx : whisk k [] (Mab ++ (S₃'' ++ SR)) γ * whisk k (Mall ++ Mc) []
      (whisk k (Mab ++ S₃'') [] ν * whisk k Mab St J₂) ∈ foamCells k n o
      (M₃ ++ Mt ++ (Mab ++ (S₃'' ++ SR))) (Mall ++ Mc ++ (Mab ++ Sab ++ (S₃' ++ St))) := by
    refine mul_mem_cells (y := Mall ++ Mc ++ (Mab ++ (S₃'' ++ SR)))
      (whisk_mem _ _ mγ ?_ (by simp [M₃, Mt, mergeLeft])
        (by simp [Mall, Mc, mergeRight, Nat.add_assoc]))
      (whisk_mem _ _ (mul_mem_cells (y := Mab ++ S₃'' ++ (Sab ++ St))
        (whisk_mem (k := k) (o := o) (X := Mab ++ (S₃'' ++ SR)) (Mab ++ S₃'') [] mν (by simp [o])
          (by simp [SR]) (by simp [Sab, St, splitLeft]))
        (whisk_mem (Y := Mab ++ Sab ++ (S₃' ++ St)) _ _ mJ₂ (hSt.trans (by simp))
          (by simp [Sab, S₃'']) (by simp [Sab, S₃']))) (by simp [o]) (by simp) (by simp))
    rw [wordAct_append, hS₃]
    simpa [Mab] using wordAct_mergeWord (n := n) (L ++ [A]) a b (c :: f :: R) (by omega)
  have q₅ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells (mul_mem_cells mt₁ mcx') mα'') mx)
    ((x₅.whisk (o := o) (Mall ++ Mc) [] (by simp [o])
      (X := Mall ++ Mc ++ (Mab ++ Sab ++ (S₃' ++ St)))
      (Y := Mall ++ Mc ++ splitLeft (L ++ [A]) (a + b) c f) (by simp) (by simp)).mul_right mt₈)
  simp only [rungsMerge, rungsExchange, eRung, mergeLeftCounit, splitPentagonShort, mergeLeft,
    mergeRight, splitLeft, splitRight, map_mul, whisk_whisk, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, mul_assoc, Nat.add_assoc, α, α', γ, ν, δ, Ip, J, J₂, κ,
    κ', κ₂, cx, M₃, S₃, Mt, St, S₃', Mab, Sab, S₃'', SR, Mall, Mc, S₁, M₂, Sf, Ia, o]
    at q₁ q₂ q₃ q₄ q₅ ⊢
  exact q₁.trans (q₂.trans (q₃.trans (q₄.trans q₅)))

/-- The upper two of three rungs merged first, in normal form. -/
theorem upperMerge_eq (hA : A + a + b + c ≤ n) (hf : a + b + c + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ A :: (a + (b + (c + f))) :: R)))
      (eRung L (A + (a + b)) f c ++ (eRung L (A + a) (c + f) b ++ eRung L A (b + (c + f)) a))
      (eRung L A f (a + (b + c)))
      (whisk k [] (eRung L A (b + (c + f)) a) (rungsMerge k L (A + a) b c f R) *
        rungsMerge k L A a (b + c) f R)
      (rungsExchange L A a b c f R k *
        whisk k [] (splitWord (L ++ [A, a, b]) c f ++ splitRight (L ++ [A]) a b (c + f))
          (mergePentagonShort L A a b c (f :: R) k) *
        whisk k (mergeWord L A (a + (b + c)) ++ mergeWord (L ++ [A]) a (b + c) ++
            mergeWord (L ++ [A, a]) b c) []
          (whisk k [] (splitWord (L ++ [A]) a (b + (c + f)))
              (pieceCell k (L ++ [A, a]) (.coassoc b c f) R) *
            whisk k (splitWord (L ++ [A, a]) b c) []
              (pieceCell k (L ++ [A]) (.coassoc a (b + c) f) R)) *
        whisk k (mergeWord L A (a + (b + c))) (splitWord (L ++ [A]) (a + (b + c)) f)
          (mergeRightCounit (L ++ [A]) a b c (f :: R) k)) := by
  let o : Option (List ℕ) := some (eraseZeros (L ++ A :: (a + (b + (c + f))) :: R))
  let M₃ := mergeWord L (A + (a + b)) c
  let M₂ := mergeWord L (A + a) b
  let M₁ := mergeWord L A a
  let S₁ := splitWord (L ++ [A]) a (b + (c + f))
  let S₂ := splitWord (L ++ [A + a]) b (c + f)
  let S₃'' := splitWord (L ++ [A + a, b]) c f
  let S₂' := splitWord (L ++ [A, a]) b (c + f)
  let S₃' := splitWord (L ++ [A, a, b]) c f
  let Mo := mergeWord L (A + a) (b + c)
  let Mbo := mergeWord (L ++ [A + a]) b c
  let Mbi := mergeWord (L ++ [A, a]) b c
  let Sbi := splitWord (L ++ [A, a]) b c
  let Ti := splitWord (L ++ [A, a]) (b + c) f
  let Mall := mergeWord L A (a + (b + c))
  let Ma := mergeWord (L ++ [A]) a (b + c)
  let Sf := splitWord (L ++ [A]) (a + (b + c)) f
  have hw : (Vertex.merge A a).input.sum ≤ n := by simp [Vertex.input]; omega
  have hw₂ : (Vertex.merge (A + a) b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hcf : (Vertex.split c f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hb : (Vertex.split b (c + f)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hbc : (Vertex.merge b c).input.sum ≤ n := by simp [Vertex.input]; omega
  have hS₁ : wordAct (webAct n) S₁ o =
      some (eraseZeros (L ++ A :: a :: (b + (c + f)) :: R)) := by
    simpa [o, S₁] using wordAct_splitWord (n := n) (L ++ [A]) a (b + (c + f)) R
  have hM₁ : wordAct (webAct n) (M₁ ++ S₁) o =
      some (eraseZeros (L ++ (A + a) :: (b + (c + f)) :: R)) := by
    rw [wordAct_append, hS₁]
    simpa [M₁] using wordAct_mergeWord (n := n) L A a ((b + (c + f)) :: R) (by omega)
  have hS₂M : wordAct (webAct n) (S₂ ++ M₁ ++ S₁) o =
      some (eraseZeros (L ++ (A + a) :: b :: (c + f) :: R)) := by
    rw [List.append_assoc, wordAct_append, hM₁]
    simpa [S₂] using wordAct_splitWord (n := n) (L ++ [A + a]) b (c + f) R
  have hS₃M : wordAct (webAct n) (S₃'' ++ S₂ ++ M₁ ++ S₁) o =
      some (eraseZeros (L ++ (A + a) :: b :: c :: f :: R)) := by
    rw [List.append_assoc, List.append_assoc, wordAct_append, ← List.append_assoc, hS₂M]
    simpa [S₃''] using wordAct_splitWord (n := n) (L ++ [A + a, b]) c f R
  have hS₂' : wordAct (webAct n) (S₂' ++ S₁) o =
      some (eraseZeros (L ++ A :: a :: b :: (c + f) :: R)) := by
    rw [wordAct_append, hS₁]
    simpa [S₂'] using wordAct_splitWord (n := n) (L ++ [A, a]) b (c + f) R
  have hS₃' : wordAct (webAct n) (S₃' ++ S₂' ++ S₁) o =
      some (eraseZeros (L ++ A :: a :: b :: c :: f :: R)) := by
    rw [List.append_assoc, wordAct_append, hS₂']
    simpa [S₃'] using wordAct_splitWord (n := n) (L ++ [A, a, b]) c f R
  have hM₁' : wordAct (webAct n) (M₁ ++ (S₃' ++ S₂' ++ S₁)) o =
      some (eraseZeros (L ++ (A + a) :: b :: c :: f :: R)) := by
    rw [wordAct_append, hS₃']
    simpa [M₁] using wordAct_mergeWord (n := n) L A a (b :: c :: f :: R) (by omega)
  have hTi : wordAct (webAct n) (Ti ++ S₁) o =
      some (eraseZeros (L ++ A :: a :: (b + c) :: f :: R)) := by
    rw [wordAct_append, hS₁]
    simpa [Ti, Nat.add_assoc] using wordAct_splitWord (n := n) (L ++ [A, a]) (b + c) f R
  have mIb := swapUp_mem (k := k) (n := n) L (.merge (A + a) b) [] (.split c f) R hw₂ hcf
  have uA := swapUp_mem (k := k) (n := n) L (.merge A a) [] (.split b (c + f)) R hw hb
  have uC := swapUp_mem (k := k) (n := n) L (.merge A a) [b] (.split c f) R hw hcf
  have uM := swapUp_mem (k := k) (n := n) L (.merge A a) [] (.merge b c) (f :: R) hw hbc
  have mα := mergeCoassoc_mem (k := k) (n := n) L (A + a) b c (f :: R) (by omega)
  have mε := mergeCoassoc_mem (k := k) (n := n) L A a (b + c) (f :: R) (by omega)
  have mν := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, a]) b c f R
  have mζ := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A]) a (b + c) f R
  have mk₁ := pieceCell_cap_mem (k := k) (n := n) (L ++ [A, a]) b c (f :: R) (by omega)
  have mk₂ := pieceCell_cap_mem (k := k) (n := n) (L ++ [A]) a (b + c) (f :: R) (by omega)
  have hG := merge_passes_digonSeam (k := k) (n := n) (L := L) (R := R) A a b c f (by omega)
    (by omega)
  have im : ∀ p q, (Vertex.merge p q).input = [p, q] := fun _ _ => rfl
  have om : ∀ p q, (Vertex.merge p q).output = [p + q] := fun _ _ => rfl
  have is : ∀ p q, (Vertex.split p q).input = [p + q] := fun _ _ => rfl
  simp only [im, om, is, Vertex.word_merge, Vertex.word_split, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, Nat.add_assoc]
    at mIb uA uC uM mα mε mν mζ mk₁ mk₂ hG hS₂M hS₃M hS₃' hM₁' ⊢
  let Ia := swapUp k L (.merge A a) [] (.split b (c + f)) R
  let Ib := swapUp k L (.merge (A + a) b) [] (.split c f) R
  let Ic := swapUp k L (.merge A a) [b] (.split c f) R
  let U₅ := swapUp k L (.merge A a) [] (.merge b c) (f :: R)
  let α := mergeCoassoc k L (A + a) b c (f :: R)
  let ε := mergeCoassoc k L A a (b + c) (f :: R)
  let ν := pieceCell k (L ++ [A, a]) (.coassoc b c f) R
  let κ := pieceCell k (L ++ [A, a]) (.cap b c) (f :: R)
  let ζ := pieceCell k (L ++ [A]) (.coassoc a (b + c) f) R
  let κ₂ := pieceCell k (L ++ [A]) (.cap a (b + c)) (f :: R)
  have mIb' : whisk k M₃ (S₂ ++ M₁ ++ S₁) Ib ∈ foamCells k n o
      (M₃ ++ splitWord (L ++ [A + (a + b)]) c f ++ M₂ ++ (S₂ ++ M₁ ++ S₁))
      (M₃ ++ M₂ ++ (S₃'' ++ S₂ ++ M₁ ++ S₁)) :=
    whisk_mem _ _ mIb (by simpa using hS₂M) (by simp [M₂]) (by simp [M₂, S₃''])
  let pa := whisk k S₃'' [] Ia * whisk k [] S₂' Ic
  have mpa : pa ∈ foamCells k n (some (eraseZeros (L ++ A :: a :: (b + (c + f)) :: R)))
      (S₃'' ++ (S₂ ++ M₁)) (M₁ ++ (S₃' ++ S₂')) := by
    refine mul_mem_cells (y := S₃'' ++ M₁ ++ S₂')
      (whisk_mem _ _ uA (by simp) (by simp [S₂, M₁]) (by simp [S₂', M₁]))
      (whisk_mem _ _ uC ((wordAct_splitWord' (L ++ [A, a]) b (c + f) R (by simp)).trans (by simp))
        (by simp [S₃'', M₁]) (by simp [S₃', M₁]))
  have x₁ : FoamEq k n o (M₃ ++ M₂ ++ (S₃'' ++ S₂ ++ M₁ ++ S₁))
      (Mo ++ Mbo ++ (M₁ ++ S₃' ++ S₂' ++ S₁))
      (whisk k [] (S₃'' ++ S₂ ++ M₁ ++ S₁) α * whisk k (Mo ++ Mbo) [] (whisk k [] S₁ pa))
      (whisk k (M₃ ++ M₂) [] (whisk k [] S₁ pa) * whisk k [] (M₁ ++ S₃' ++ S₂' ++ S₁) α) :=
    FoamEq.exchange (whisk_mem _ _ mpa hS₁ (by simp) (by simp)) (by simpa using hS₃M)
      (by simpa [α, M₃, M₂, Mo, Mbo, mergeLeft, mergeRight, Nat.add_assoc] using mα)
  have hU₅ : U₅ ∈ foamCells k n (some (eraseZeros (L ++ A :: a :: b :: c :: f :: R)))
      (Mbo ++ M₁) (M₁ ++ Mbi) := by
    simpa [U₅, Mbo, Mbi, M₁] using uM
  have mKup : whisk k Mbi [] (whisk k [] S₁ ν) * whisk k [] (Ti ++ S₁) κ ∈ foamCells k n o
      (Mbi ++ (S₃' ++ S₂' ++ S₁)) (Ti ++ S₁) := by
    refine mul_mem_cells (y := Mbi ++ Sbi ++ (Ti ++ S₁)) (whisk_mem _ _
      (whisk_mem (X := S₃' ++ S₂' ++ S₁) (Y := Sbi ++ Ti ++ S₁) (o := o) [] S₁ mν
        (hS₁.trans (by simp)) (by simp [S₃', S₂', splitRight])
        (by simp [Sbi, Ti, splitLeft])) (by simp) (by simp) (by simp))
      (whisk_mem _ _ mk₁ (hTi.trans (by simp)) (by simp [Mbi, Sbi]) (by simp))
  have hMbi : wordAct (webAct n) (Mbi ++ (S₃' ++ S₂' ++ S₁)) o =
      some (eraseZeros (L ++ A :: a :: (b + c) :: f :: R)) := by
    rw [wordAct_append, List.append_assoc, hS₃']
    simpa [Mbi] using wordAct_mergeWord (n := n) (L ++ [A, a]) b c (f :: R) (by omega)
  have x₂ : FoamEq k n o (Mo ++ M₁ ++ (Mbi ++ (S₃' ++ S₂' ++ S₁))) (Mall ++ Ma ++ (Ti ++ S₁))
      (whisk k [] (Mbi ++ (S₃' ++ S₂' ++ S₁)) ε *
        whisk k (Mall ++ Ma) [] (whisk k Mbi [] (whisk k [] S₁ ν) * whisk k [] (Ti ++ S₁) κ))
      (whisk k (Mo ++ M₁) [] (whisk k Mbi [] (whisk k [] S₁ ν) * whisk k [] (Ti ++ S₁) κ) *
        whisk k [] (Ti ++ S₁) ε) :=
    FoamEq.exchange mKup hMbi
      (by simpa [ε, Mo, M₁, Mall, Ma, mergeLeft, mergeRight] using mε)
  have x₃ : FoamEq k n o (Mbi ++ Sbi ++ (Ti ++ S₁)) ([] ++ splitLeft (L ++ [A]) a (b + c) f)
      (whisk k [] (Ti ++ S₁) κ * whisk k [] [] ζ)
      (whisk k (Mbi ++ Sbi) [] ζ * whisk k [] (splitLeft (L ++ [A]) a (b + c) f) κ) :=
    FoamEq.exchange (by simpa [o, ζ, Ti, S₁, splitRight, Nat.add_assoc] using mζ) hTi
      (by simpa [Mbi, Sbi, κ] using mk₁)
  have g := hG.whisk (o := o) Mo S₁ hS₁
    (X := Mo ++ Mbo ++ (S₃'' ++ S₂ ++ M₁ ++ S₁)) (Y := Mo ++ M₁ ++ (Ti ++ S₁))
    (by simp [Mbo, S₃'', S₂, M₁, splitRight]) (by simp [M₁, Ti])
  have mt₂ : whisk k [] (S₃'' ++ S₂ ++ M₁ ++ S₁) α ∈ foamCells k n o
      (M₃ ++ M₂ ++ (S₃'' ++ S₂ ++ M₁ ++ S₁)) (Mo ++ Mbo ++ (S₃'' ++ S₂ ++ M₁ ++ S₁)) :=
    whisk_mem _ _ mα (by simpa using hS₃M) (by simp [M₃, M₂, mergeLeft, Nat.add_assoc])
      (by simp [Mo, Mbo, mergeRight])
  have mt₆ : whisk k [] (Ti ++ S₁) ε ∈ foamCells k n o (Mo ++ M₁ ++ (Ti ++ S₁))
      (Mall ++ Ma ++ (Ti ++ S₁)) :=
    whisk_mem _ _ mε (hTi.trans (by simp)) (by simp [Mo, M₁, mergeLeft])
      (by simp [Mall, Ma, mergeRight])
  have mt₇ : whisk k (Mall ++ Ma) [] ζ ∈ foamCells k n o (Mall ++ Ma ++ (Ti ++ S₁))
      (Mall ++ Ma ++ splitLeft (L ++ [A]) a (b + c) f) :=
    whisk_mem _ _ mζ (by simp [o]) (by simp [Ti, S₁, splitRight, Nat.add_assoc]) (by simp)
  have mt₈ : whisk k Mall Sf κ₂ ∈ foamCells k n o
      (Mall ++ Ma ++ splitLeft (L ++ [A]) a (b + c) f) (Mall ++ Sf) :=
    whisk_mem _ _ mk₂
      ((wordAct_splitWord' (L ++ [A]) (a + (b + c)) f R (by simp [o, Nat.add_assoc])).trans
        (by simp))
      (by simp [Ma, Sf, splitLeft]) (by simp)
  have mU : whisk k Mo (S₃' ++ S₂' ++ S₁) U₅ ∈ foamCells k n o
      (Mo ++ Mbo ++ (M₁ ++ S₃' ++ S₂' ++ S₁)) (Mo ++ M₁ ++ (Mbi ++ (S₃' ++ S₂' ++ S₁))) :=
    whisk_mem _ _ hU₅ (by simpa using hS₃') (by simp) (by simp)
  have mK' : whisk k (Mo ++ M₁) [] (whisk k Mbi [] (whisk k [] S₁ ν) * whisk k [] (Ti ++ S₁) κ) ∈
      foamCells k n o (Mo ++ M₁ ++ (Mbi ++ (S₃' ++ S₂' ++ S₁))) (Mo ++ M₁ ++ (Ti ++ S₁)) :=
    whisk_mem _ _ mKup (by simp) (by simp) (by simp)
  have m₆₇₈ := mul_mem_cells mt₆ (mul_mem_cells mt₇ mt₈)
  have mpa' : whisk k (M₃ ++ M₂) [] (whisk k [] S₁ pa) ∈ foamCells k n o
      (M₃ ++ M₂ ++ (S₃'' ++ S₂ ++ M₁ ++ S₁)) (M₃ ++ M₂ ++ (M₁ ++ S₃' ++ S₂' ++ S₁)) :=
    whisk_mem _ _ (whisk_mem (X := S₃'' ++ (S₂ ++ M₁) ++ S₁) (Y := M₁ ++ (S₃' ++ S₂') ++ S₁)
      [] S₁ mpa hS₁ (by simp) (by simp)) (by simp) (by simp) (by simp)
  have mα₂ : whisk k [] (M₁ ++ S₃' ++ S₂' ++ S₁) α ∈ foamCells k n o
      (M₃ ++ M₂ ++ (M₁ ++ S₃' ++ S₂' ++ S₁)) (Mo ++ Mbo ++ (M₁ ++ S₃' ++ S₂' ++ S₁)) :=
    whisk_mem _ _ mα (by simpa using hM₁') (by simp [M₃, M₂, mergeLeft, Nat.add_assoc])
      (by simp [Mo, Mbo, mergeRight])
  have q₁ := FoamEq.mul_left (mul_mem_cells mIb' mt₂) (g.mul_right m₆₇₈)
  have q₂ := FoamEq.mul_left mIb' (x₁.mul_right (mul_mem_cells mU (mul_mem_cells mK' m₆₇₈)))
  have q₃ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells (mul_mem_cells mIb' mpa') mα₂) mU)
    (x₂.symm.mul_right (mul_mem_cells mt₇ mt₈))
  have mε' : whisk k [] (Mbi ++ (S₃' ++ S₂' ++ S₁)) ε * whisk k (Mall ++ Ma) []
      (whisk k Mbi [] (whisk k [] S₁ ν)) ∈ foamCells k n o
      (Mo ++ M₁ ++ (Mbi ++ (S₃' ++ S₂' ++ S₁))) (Mall ++ Ma ++ (Mbi ++ Sbi ++ (Ti ++ S₁))) :=
    mul_mem_cells (y := Mall ++ Ma ++ (Mbi ++ (S₃' ++ S₂' ++ S₁)))
      (whisk_mem _ _ mε (hMbi.trans (by simp)) (by simp [Mo, M₁, mergeLeft])
        (by simp [Mall, Ma, mergeRight]))
      (whisk_mem _ _ (whisk_mem (o := o) (X := Mbi ++ (S₃' ++ S₂' ++ S₁))
        (Y := Mbi ++ (Sbi ++ Ti ++ S₁))
        Mbi [] (whisk_mem (o := o) (X := S₃' ++ S₂' ++ S₁) (Y := Sbi ++ Ti ++ S₁) [] S₁ mν
          (hS₁.trans (by simp)) (by simp [S₃', S₂', splitRight])
          (by simp [Sbi, Ti, splitLeft])) (by simp) (by simp) (by simp)) (by simp) (by simp)
        (by simp))
  have q₄ := FoamEq.mul_left
    (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells mIb' mpa') mα₂) mU) mε')
    ((x₃.whisk (o := o) (Mall ++ Ma) [] (by simp [o])
      (X := Mall ++ Ma ++ (Mbi ++ Sbi ++ (Ti ++ S₁)))
      (Y := Mall ++ Ma ++ splitLeft (L ++ [A]) a (b + c) f) (by simp) (by simp)).mul_right mt₈)
  have x₀ : FoamEq k n o
      (M₃ ++ splitWord (L ++ [A + (a + b)]) c f ++ M₂ ++ (S₂ ++ M₁ ++ S₁))
      (M₃ ++ M₂ ++ S₃'' ++ M₁ ++ S₂' ++ S₁)
      (whisk k M₃ (S₂ ++ M₁ ++ S₁) Ib * whisk k (M₃ ++ M₂ ++ S₃'') S₁ Ia)
      (whisk k (M₃ ++ splitWord (L ++ [A + (a + b)]) c f ++ M₂) S₁ Ia *
        whisk k M₃ (M₁ ++ S₂' ++ S₁) Ib) := by
    have e : FoamEq k n (some (eraseZeros (L ++ A :: a :: (b + (c + f)) :: R)))
        (splitWord (L ++ [A + (a + b)]) c f ++ M₂ ++ (S₂ ++ M₁)) (M₂ ++ S₃'' ++ (M₁ ++ S₂'))
        (whisk k [] (S₂ ++ M₁) Ib * whisk k (M₂ ++ S₃'') [] Ia)
        (whisk k (splitWord (L ++ [A + (a + b)]) c f ++ M₂) [] Ia * whisk k [] (M₁ ++ S₂') Ib) :=
      FoamEq.exchange (by simpa [Ia, S₂, M₁, S₂'] using uA) (by
        rw [wordAct_append, wordAct_mergeWord' L A a ((b + (c + f)) :: R) (by simp) (by omega),
          wordAct_splitWord' (L ++ [A + a]) b (c + f) R (by simp)])
        (by simpa [Ib, M₂, S₃''] using mIb)
    simpa [map_mul, whisk_whisk] using e.whisk (o := o) M₃ S₁ hS₁ rfl rfl
  have hSL : wordAct (webAct n) (splitLeft (L ++ [A]) a (b + c) f) o =
      some (eraseZeros (L ++ A :: a :: (b + c) :: f :: R)) := by
    simpa [o, Nat.add_assoc] using wordAct_splitLeft (n := n) (L ++ [A]) a (b + c) f R
  have mζ' : whisk k (Mall ++ Ma ++ (Mbi ++ Sbi)) [] ζ ∈ foamCells k n o
      (Mall ++ Ma ++ (Mbi ++ Sbi ++ (Ti ++ S₁)))
      (Mall ++ Ma ++ (Mbi ++ Sbi ++ splitLeft (L ++ [A]) a (b + c) f)) :=
    whisk_mem _ _ mζ (by simp [o]) (by simp [Ti, S₁, splitRight, Nat.add_assoc]) (by simp)
  have mκ' : whisk k (Mall ++ Ma) (splitLeft (L ++ [A]) a (b + c) f) κ ∈ foamCells k n o
      (Mall ++ Ma ++ (Mbi ++ Sbi ++ splitLeft (L ++ [A]) a (b + c) f))
      (Mall ++ Ma ++ splitLeft (L ++ [A]) a (b + c) f) :=
    whisk_mem _ _ mk₁ (hSL.trans (by simp)) (by simp [Mbi, Sbi]) (by simp)
  have mtail := mul_mem_cells (mul_mem_cells mα₂ mU)
    (mul_mem_cells mε' (mul_mem_cells mζ' (mul_mem_cells mκ' mt₈)))
  have mIc : whisk k (M₃ ++ M₂) (S₂' ++ S₁) Ic ∈ foamCells k n o
      (M₃ ++ M₂ ++ S₃'' ++ M₁ ++ S₂' ++ S₁) (M₃ ++ M₂ ++ (M₁ ++ S₃' ++ S₂' ++ S₁)) :=
    whisk_mem _ _ uC (hS₂'.trans (by simp)) (by simp [S₃'', M₁]) (by simp [S₃', M₁])
  have q₅ := x₀.mul_right (mul_mem_cells mIc mtail)
  simp only [rungsMerge, rungsExchange, eRung, mergeRightCounit, mergePentagonShort,
    mergeRight, splitLeft, splitRight, map_mul, whisk_whisk, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, mul_assoc, Nat.add_assoc, pa, α, ε, ν, ζ, κ, κ₂, U₅, Ia, Ib,
    Ic, M₃, M₂, M₁, S₁, S₂, S₃'', S₂', S₃', Mo, Mbo, Mbi, Sbi, Ti, Mall, Ma, Sf, o]
    at q₁ q₂ q₃ q₄ q₅ ⊢
  exact q₁.trans (q₂.trans (q₃.trans (q₄.trans q₅)))

/-- Merging three rungs into one does not depend on the bracketing. -/
theorem rungsMerge_assoc (hA : A + a + b + c ≤ n) (hf : a + b + c + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ A :: (a + (b + (c + f))) :: R)))
      (eRung L (A + (a + b)) f c ++ (eRung L (A + a) (c + f) b ++ eRung L A (b + (c + f)) a))
      (eRung L A f (a + (b + c)))
      (whisk k (eRung L (A + (a + b)) f c) [] (rungsMerge k L A a b (c + f) R) *
        rungsMerge k L A (a + b) c f R)
      (whisk k [] (eRung L A (b + (c + f)) a) (rungsMerge k L (A + a) b c f R) *
        rungsMerge k L A a (b + c) f R) := by
  refine (lowerMerge_eq L A a b c f R hA hf).trans
    (.trans ?_ (upperMerge_eq L A a b c f R hA hf).symm)
  let o : Option (List ℕ) := some (eraseZeros (L ++ A :: (a + (b + (c + f))) :: R))
  let M₃ := mergeWord L (A + (a + b)) c
  let S₃ := splitWord (L ++ [A + (a + b)]) c f
  let M₂ := mergeWord L (A + a) b
  let M₁ := mergeWord L A a
  let S₁ := splitWord (L ++ [A]) a (b + (c + f))
  let S₂' := splitWord (L ++ [A, a]) b (c + f)
  let S₃' := splitWord (L ++ [A, a, b]) c f
  let Mab := mergeWord (L ++ [A]) a b
  let Mt := mergeWord L A (a + b)
  let Mall := mergeWord L A (a + (b + c))
  let ML := mergeLeft (L ++ [A]) a b c
  let MR := mergeRight (L ++ [A]) a b c
  let Sf := splitWord (L ++ [A]) (a + (b + c)) f
  let SRabc := splitRight (L ++ [A]) a b c
  have hw : (Vertex.merge A a).input.sum ≤ n := by simp [Vertex.input]; omega
  have hw₂ : (Vertex.merge (A + a) b).input.sum ≤ n := by simp [Vertex.input]; omega
  have hcf : (Vertex.split c f).input.sum ≤ n := by simp [Vertex.input]; omega
  have hb : (Vertex.split b (c + f)).input.sum ≤ n := by simp [Vertex.input]; omega
  have hS₁ : wordAct (webAct n) S₁ o =
      some (eraseZeros (L ++ A :: a :: (b + (c + f)) :: R)) := by
    simpa [o, S₁] using wordAct_splitWord (n := n) (L ++ [A]) a (b + (c + f)) R
  have hS₂' : wordAct (webAct n) (S₂' ++ S₁) o =
      some (eraseZeros (L ++ A :: a :: b :: (c + f) :: R)) := by
    rw [wordAct_append, hS₁]
    simpa [S₂'] using wordAct_splitWord (n := n) (L ++ [A, a]) b (c + f) R
  have hMS : wordAct (webAct n) (M₁ ++ (S₂' ++ S₁)) o =
      some (eraseZeros (L ++ (A + a) :: b :: (c + f) :: R)) := by
    rw [wordAct_append, hS₂']
    simpa [M₁] using wordAct_mergeWord (n := n) L A a (b :: (c + f) :: R) (by omega)
  have hN : wordAct (webAct n) (S₃' ++ (S₂' ++ S₁)) o =
      some (eraseZeros (L ++ A :: a :: b :: c :: f :: R)) := by
    rw [wordAct_append, hS₂']
    simpa [S₃'] using wordAct_splitWord (n := n) (L ++ [A, a, b]) c f R
  have hMN : wordAct (webAct n) (Mab ++ (S₃' ++ (S₂' ++ S₁))) o =
      some (eraseZeros (L ++ A :: (a + b) :: c :: f :: R)) := by
    rw [wordAct_append, hN]
    simpa [Mab] using wordAct_mergeWord (n := n) (L ++ [A]) a b (c :: f :: R) (by omega)
  have hSf : wordAct (webAct n) Sf o =
      some (eraseZeros (L ++ A :: (a + (b + c)) :: f :: R)) := by
    simpa [o, Sf, Nat.add_assoc] using
      wordAct_splitWord (n := n) (L ++ [A]) (a + (b + c)) f R
  have mIa := swapUp_mem (k := k) (n := n) L (.merge A a) [] (.split b (c + f)) R hw hb
  have mIb := swapUp_mem (k := k) (n := n) L (.merge (A + a) b) [] (.split c f) R hw₂ hcf
  have mIc := swapUp_mem (k := k) (n := n) L (.merge A a) [b] (.split c f) R hw hcf
  have mα := mergeCoassoc_mem (k := k) (n := n) L A a b (c :: f :: R) (by omega)
  have mγ := mergeCoassoc_mem (k := k) (n := n) L A (a + b) c (f :: R) (by omega)
  have mm := mergeCoassoc_mem (k := k) (n := n) (L ++ [A]) a b c (f :: R) (by omega)
  have hP := mergeCoassoc_pentagon (k := k) (n := n) L A a b c (f :: R) hA
  have hS := coassoc_pentagon (k := k) (n := n) (L ++ [A]) a b c f R hf
  have hC := mergeCoassoc_pairing (k := k) (n := n) (L ++ [A]) a b c (f :: R) (by omega)
  have mCR := (isWebAdjoint_mergeRight (k := k) (n := n) (L ++ [A]) a b c (f :: R)
    (by omega)).counit_mem
  have mCL := (isWebAdjoint_mergeLeft (k := k) (n := n) (L ++ [A]) a b c (f :: R)
    (by omega)).counit_mem
  have mν₁ := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A, a]) b c f R
  have mν₂ := pieceCell_coassoc_mem (k := k) (n := n) (L ++ [A]) a (b + c) f R
  have im : ∀ p q, (Vertex.merge p q).input = [p, q] := fun _ _ => rfl
  have is : ∀ p q, (Vertex.split p q).input = [p + q] := fun _ _ => rfl
  have om : ∀ p q, (Vertex.merge p q).output = [p + q] := fun _ _ => rfl
  simp only [im, is, om, Vertex.word_merge, Vertex.word_split, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, Nat.add_assoc]
    at mIa mIb mIc mα mγ mm hP hS hC mCR mCL mν₁ mν₂ ⊢
  let σR := whisk k [] S₁ (pieceCell k (L ++ [A, a]) (.coassoc b c f) R) *
    whisk k (splitWord (L ++ [A, a]) b c) []
      (pieceCell k (L ++ [A]) (.coassoc a (b + c) f) R)
  have mσR : σR ∈ foamCells k n o (S₃' ++ (S₂' ++ S₁)) (SRabc ++ Sf) :=
    mul_mem_cells (y := splitLeft (L ++ [A, a]) b c f ++ S₁)
      (whisk_mem _ _ mν₁ (hS₁.trans (by simp)) (by simp [S₃', S₂', splitRight]) (by simp))
      (whisk_mem _ _ mν₂ (by simp [o])
        (by simp [S₁, splitLeft, splitRight, Nat.add_assoc])
        (by simp [SRabc, Sf, splitLeft, splitRight]))
  have mΦ : rungsExchange L A a b c f R k ∈ foamCells k n o
      (M₃ ++ S₃ ++ (M₂ ++ splitWord (L ++ [A + a]) b (c + f) ++ (M₁ ++ S₁)))
      (M₃ ++ M₂ ++ M₁ ++ (S₃' ++ (S₂' ++ S₁))) := by
    refine mul_mem_cells (y := M₃ ++ (M₂ ++ splitWord (L ++ [A + a, b]) c f) ++
        (M₁ ++ S₂' ++ S₁)) (mul_mem_cells (y := M₃ ++ S₃ ++ M₂ ++ (M₁ ++ S₂') ++ S₁)
      (whisk_mem _ _ mIa (hS₁.trans (by simp)) (by simp [M₃, S₃, M₂, M₁, S₁])
        (by simp [M₃, S₃, M₂, M₁, S₁, S₂']))
      (whisk_mem _ _ mIb
        ((congrArg (fun w => wordAct (webAct n) w o) (List.append_assoc _ _ _)).trans
        (hMS.trans (by simp)))
        (by simp [M₃, S₃, M₂, M₁, S₁, S₂'])
        (by simp [M₃, M₂, M₁, S₁, S₂'])))
      (whisk_mem _ _ mIc (hS₂'.trans (by simp))
        (by simp [M₃, M₂, M₁, S₁, S₂']) (by simp [M₃, M₂, M₁, S₁, S₂', S₃']))
  have mA : whisk k M₃ (S₃' ++ (S₂' ++ S₁)) (mergeCoassoc k L A a b (c :: f :: R)) ∈
      foamCells k n o (M₃ ++ M₂ ++ M₁ ++ (S₃' ++ (S₂' ++ S₁)))
        (M₃ ++ Mt ++ (Mab ++ (S₃' ++ (S₂' ++ S₁)))) :=
    whisk_mem _ _ mα (hN.trans (by simp)) (by simp [M₂, M₁, mergeLeft])
      (by simp [Mt, Mab, mergeRight])
  have mB : whisk k [] (Mab ++ (S₃' ++ (S₂' ++ S₁))) (mergeCoassoc k L A (a + b) c (f :: R)) ∈
      foamCells k n o (M₃ ++ Mt ++ (Mab ++ (S₃' ++ (S₂' ++ S₁))))
        (Mall ++ ML ++ (S₃' ++ (S₂' ++ S₁))) :=
    whisk_mem _ _ mγ (hMN.trans (by simp)) (by simp [M₃, Mt, mergeLeft])
      (by simp [Mall, ML, Mab, mergeRight, mergeLeft, Nat.add_assoc])
  have hx : FoamEq k n o (ML ++ (S₃' ++ (S₂' ++ S₁))) (MR ++ (SRabc ++ Sf))
      (whisk k [] (S₃' ++ (S₂' ++ S₁)) (mergeCoassoc k (L ++ [A]) a b c (f :: R)) *
        whisk k MR [] σR)
      (whisk k ML [] σR *
        whisk k [] (SRabc ++ Sf) (mergeCoassoc k (L ++ [A]) a b c (f :: R))) :=
    FoamEq.exchange mσR hN (by simpa [ML, MR] using mm)
  have mF := mul_mem_cells (mul_mem_cells mΦ mA) mB
  have mT : whisk k (Mall ++ MR) [] σR * whisk k Mall Sf
      (mergeRightCounit (L ++ [A]) a b c (f :: R) k) ∈ foamCells k n o
      (Mall ++ MR ++ (S₃' ++ (S₂' ++ S₁))) (Mall ++ Sf) :=
    mul_mem_cells (y := Mall ++ MR ++ (SRabc ++ Sf))
      (whisk_mem _ _ mσR (by simp) (by simp) (by simp))
      (whisk_mem _ _ mCR (hSf.trans (by simp)) (by simp [MR, SRabc]) (by simp))
  have mσR' : whisk k (Mall ++ ML) [] σR ∈ foamCells k n o
      (Mall ++ ML ++ (S₃' ++ (S₂' ++ S₁))) (Mall ++ ML ++ (SRabc ++ Sf)) :=
    whisk_mem _ _ mσR (by simp) (by simp) (by simp)
  -- the pentagon of merges
  have q₁ := FoamEq.mul_left mΦ ((hP.whisk (o := o) [] (S₃' ++ (S₂' ++ S₁)) hN
    (X := M₃ ++ M₂ ++ M₁ ++ (S₃' ++ (S₂' ++ S₁))) (Y := Mall ++ MR ++ (S₃' ++ (S₂' ++ S₁)))
    (by simp [M₃, M₂, M₁, mergeLeft, Nat.add_assoc]) (by simp [Mall, MR, mergeRight])).mul_right
      mT)
  -- the inner seam crossing passes the splits
  have q₂ := FoamEq.mul_left mF ((hx.whisk (o := o) Mall [] (by simp)
    (X := Mall ++ ML ++ (S₃' ++ (S₂' ++ S₁))) (Y := Mall ++ MR ++ (SRabc ++ Sf)) (by simp)
    (by simp)).mul_right (whisk_mem (k := k) (X := Mall ++ MR ++ (SRabc ++ Sf))
      (Y := Mall ++ Sf) Mall Sf mCR (hSf.trans (by simp)) (by simp [MR, SRabc]) (by simp)))
  -- caps turn it into the seam crossing of splits
  have q₃ := FoamEq.mul_left (mul_mem_cells mF mσR') (FoamEq.whisk (o := o) Mall Sf hC
    (hSf.trans (by simp)) (X := Mall ++ ML ++ (SRabc ++ Sf)) (Y := Mall ++ Sf)
    (by simp [ML, SRabc]) (by simp))
  -- the pentagon of splits
  have q₄ := FoamEq.mul_left mF ((hS.whisk (o := o) (Mall ++ ML) [] (by simp [o])
    (X := Mall ++ ML ++ (S₃' ++ (S₂' ++ S₁)))
    (Y := Mall ++ ML ++ (splitLeft (L ++ [A]) a b c ++ Sf))
    (by simp [S₃', S₂', S₁, splitRight])
    (by simp [Sf, splitLeft, Nat.add_assoc])).mul_right (whisk_mem (k := k)
      (X := Mall ++ ML ++ (splitLeft (L ++ [A]) a b c ++ Sf)) (Y := Mall ++ Sf) Mall Sf mCL
      (hSf.trans (by simp)) (by simp [ML]) (by simp)))
  simp only [rungsExchange, eRung, mergePentagonShort, mergePentagonLong, splitPentagonShort,
    splitPentagonLong, mergeLeft, mergeRight, splitRight, map_mul,
    whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc,
    Nat.add_assoc, σR, M₃, S₃, M₂, M₁, S₁, S₂', S₃', Mab, Mall, ML, MR, Sf, SRabc, o]
    at q₁ q₂ q₃ q₄ ⊢
  exact q₄.trans ((q₁.trans (q₂.trans q₃)).symm)

end FoamCat
