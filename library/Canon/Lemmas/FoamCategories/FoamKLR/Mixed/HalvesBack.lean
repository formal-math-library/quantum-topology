/-
A vertex and a square pass back above the crossings to their right.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.HalfNatural

/-!
# The half crossings and the squares with the slides reversed

* `FoamCat.vertex_past_halves_back`: a vertex passes back above a half crossing.
* `FoamCat.square_slideBack_core`: the square and the slides back of the braid relation.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {b c d : ℕ} {R : List ℕ}

/-- A vertex to the left passes back above the half crossings. -/
theorem vertex_past_halves_back {v : Vertex} (hv : v.WeakFits n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R)))
      (splitWord (L ++ v.output) 1 (b + 1) ++ eRung (L ++ v.output) (b + 1) c 1 ++ v.word L)
      (v.word L ++ (eRung (L ++ v.input ++ [1]) b c 1 ++ splitWord (L ++ v.input) 1 b))
      (whisk k [] (v.word L) (halfUp k (L ++ v.output) b c R) *
        (placed k (eRung (L ++ v.output ++ [1]) b c 1) L (.interchangeInv v [] (.split 1 b))
            ((c + 1) :: R) [] *
          whisk k [] (splitWord (L ++ v.input) 1 b) (vertexPastRungBack k L v [1] b c R)))
      (whisk k (splitWord (L ++ v.output) 1 (b + 1)) []
          (vertexPastRungBack k L v [] (b + 1) c R) *
          placed k [] L (.interchangeInv v [] (.split 1 (b + 1))) (c :: R)
            (eRung (L ++ v.input) (b + 1) c 1) *
        whisk k (v.word L) [] (halfUp k (L ++ v.input) b c R)) ∧
    FoamEq k n (some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R)))
      (eRung (L ++ v.output ++ [1]) b c 1 ++ splitWord (L ++ v.output) 1 b ++ v.word L)
      (v.word L ++ (splitWord (L ++ v.input) 1 (b + 1) ++ eRung (L ++ v.input) (b + 1) c 1))
      (whisk k [] (v.word L) (halfDown k (L ++ v.output) b c R) *
        (whisk k (splitWord (L ++ v.output) 1 (b + 1)) []
            (vertexPastRungBack k L v [] (b + 1) c R) *
          placed k [] L (.interchangeInv v [] (.split 1 (b + 1))) (c :: R)
            (eRung (L ++ v.input) (b + 1) c 1)))
      (placed k (eRung (L ++ v.output ++ [1]) b c 1) L (.interchangeInv v [] (.split 1 b))
            ((c + 1) :: R) [] *
          whisk k [] (splitWord (L ++ v.input) 1 b) (vertexPastRungBack k L v [1] b c R) *
        whisk k (v.word L) [] (halfDown k (L ++ v.input) b c R)) := by
  obtain ⟨v₁, v₂⟩ := vertex_past_halves (k := k) (L := L) (c := c) (R := R) hv hb
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ v.input ++ [b + 1, c + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho] at v₁ v₂ ⊢
  have sr : wordAct (webAct n) (eRung (L ++ v.input) (b + 1) c 1) o =
      some (eraseZeros (L ++ v.input ++ [b + 1 + 1, c] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ v.input) (b + 1) c R hb
  have ss : wordAct (webAct n) (splitWord (L ++ v.input) 1 b) o =
      some (eraseZeros (L ++ v.input ++ [1, b, c + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ v.input) 1 b ([c + 1] ++ R) (by simp [Nat.add_comm 1 b])]
    simp
  have sv : wordAct (webAct n) (v.word L) o =
      some (eraseZeros (L ++ v.output ++ [b + 1, c + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using hv.act L ([b + 1, c + 1] ++ R)
  obtain ⟨⟨g, g'⟩, i, i'⟩ := vertexPastRung_mem (k := k) (L := L) (M := []) (c := b + 1) (d := c)
    (R := R) hv hb
  obtain ⟨⟨h, h'⟩, j, j'⟩ := vertexPastRung_mem (k := k) (L := L) (M := [1]) (c := b) (d := c)
    (R := R) hv (show b + 1 ≤ n by omega)
  obtain ⟨p, p'⟩ := pieceCell_interchange_mem (k := k) L v [] (.split 1 (b + 1)) (c :: R) hv
    (show (Vertex.split 1 (b + 1)).WeakFits n from trivial)
  obtain ⟨q, q'⟩ := pieceCell_interchange_mem (k := k) L v [] (.split 1 b) ((c + 1) :: R) hv
    (show (Vertex.split 1 b).WeakFits n from trivial)
  obtain ⟨l, l'⟩ := pieceCell_interchange_mul (k := k) L v [] (.split 1 (b + 1)) (c :: R) hv
    (show (Vertex.split 1 (b + 1)).WeakFits n from trivial)
  obtain ⟨r, r'⟩ := pieceCell_interchange_mul (k := k) L v [] (.split 1 b) ((c + 1) :: R) hv
    (show (Vertex.split 1 b).WeakFits n from trivial)
  have og : wordAct (webAct n) [] o =
      some (eraseZeros (L ++ v.input ++ [] ++ [b + 1, c + 1] ++ R)) := by simp [ho]
  have oh : wordAct (webAct n) (splitWord (L ++ v.input) 1 b) o =
      some (eraseZeros (L ++ v.input ++ [1] ++ [b, c + 1] ++ R)) := ss.trans (by simp)
  have op : wordAct (webAct n) (eRung (L ++ v.input) (b + 1) c 1) o = some (eraseZeros
      (L ++ v.input ++ [] ++ (Vertex.split 1 (b + 1)).input ++ (c :: R))) :=
    sr.trans (by simp [Vertex.input, Nat.add_comm 1 (b + 1)])
  have oq : wordAct (webAct n) [] o = some (eraseZeros
      (L ++ v.input ++ [] ++ (Vertex.split 1 b).input ++ ((c + 1) :: R))) := by
    simp [ho, Vertex.input, Nat.add_comm 1 b]
  have mg := whisk_mem (splitWord (L ++ v.output) 1 (b + 1)) [] g' og rfl rfl
  have mg₀ := whisk_mem (splitWord (L ++ v.output) 1 (b + 1)) [] g og rfl rfl
  have mh := whisk_mem [] (splitWord (L ++ v.input) 1 b) h' oh rfl rfl
  have mh₀ := whisk_mem [] (splitWord (L ++ v.input) 1 b) h oh rfl rfl
  have mp := whisk_mem [] (eRung (L ++ v.input) (b + 1) c 1) p' op rfl rfl
  have mp₀ := whisk_mem [] (eRung (L ++ v.input) (b + 1) c 1) p op rfl rfl
  have mq := whisk_mem (eRung (L ++ v.output ++ [1]) b c 1) [] q' oq rfl rfl
  have mq₀ := whisk_mem (eRung (L ++ v.output ++ [1]) b c 1) [] q oq rfl rfl
  have ig := i.whisk (splitWord (L ++ v.output) 1 (b + 1)) [] og rfl rfl
  have ig' := i'.whisk (splitWord (L ++ v.output) 1 (b + 1)) [] og rfl rfl
  have ih := j.whisk [] (splitWord (L ++ v.input) 1 b) oh rfl rfl
  have ih' := j'.whisk [] (splitWord (L ++ v.input) 1 b) oh rfl rfl
  have ip := l.whisk [] (eRung (L ++ v.input) (b + 1) c 1) op rfl rfl
  have ip' := l'.whisk [] (eRung (L ++ v.input) (b + 1) c 1) op rfl rfl
  have iq := r.whisk (eRung (L ++ v.output ++ [1]) b c 1) [] oq rfl rfl
  have iq' := r'.whisk (eRung (L ++ v.output ++ [1]) b c 1) [] oq rfl rfl
  have m₁ := whisk_mem (o := o) (v.word L) []
    (halves_mem (k := k) (L := L ++ v.input) (c := c) (R := R) hb).1 (by simp [ho]) rfl rfl
  have m₁' := whisk_mem (o := o) (v.word L) []
    (halves_mem (k := k) (L := L ++ v.input) (c := c) (R := R) hb).2 (by simp [ho]) rfl rfl
  have m₂ := whisk_mem [] (v.word L)
    (halves_mem (k := k) (L := L ++ v.output) (c := c) (R := R) hb).1 sv rfl rfl
  have m₂' := whisk_mem [] (v.word L)
    (halves_mem (k := k) (L := L ++ v.output) (c := c) (R := R) hb).2 sv rfl rfl
  have w₁ : (Vertex.split 1 (b + 1)).word (L ++ v.input) = splitWord (L ++ v.input) 1 (b + 1) ∧
      (Vertex.split 1 (b + 1)).word (L ++ v.output) = splitWord (L ++ v.output) 1 (b + 1) ∧
      (Vertex.split 1 b).word (L ++ v.input) = splitWord (L ++ v.input) 1 b ∧
      (Vertex.split 1 b).word (L ++ v.output) = splitWord (L ++ v.output) 1 b :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [placed, w₁, map_mul, map_one, List.nil_append, List.append_nil, List.append_assoc,
    eraseZeros_nil]
    at v₁ v₂ mg mg₀ mh mh₀ mp mp₀ mq mq₀ ig ig' ih ih' ip ip' iq iq' m₁ m₁' m₂ m₂' ⊢
  exact ⟨FoamEq.turn_square (mul_mem_cells mg mp) m₂ m₁ (mul_mem_cells mq mh)
      (FoamEq.mul_nested mg mg₀ ig' ip') (FoamEq.mul_nested mh₀ mh ih iq) v₁,
    FoamEq.turn_square (mul_mem_cells mq mh) m₂' m₁' (mul_mem_cells mg mp)
      (FoamEq.mul_nested mq mq₀ iq' ih') (FoamEq.mul_nested mp₀ mp ip ig) v₂⟩

/-- The square on the first two uprights and the slides back past the rung `i + 2`. -/
theorem square_slideBack_core (hb : b + 2 ≤ n) (hc : c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)))
      (eRung (L ++ [1, b + 1]) c d 1 ++ (eRung (L ++ [1]) b c 1 ++ splitWord L 1 b))
      (squareI L 1 1 b ++ (eRung (L ++ [b + 1, 1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c))
      (whisk k (eRung (L ++ [1, b + 1]) c d 1) [] (halfDown k L b c ((d + 1) :: R)) *
        whisk k [] (eRung L (b + 1) c 1) (vertexPastRungBack k L (.split 1 (b + 1)) [] c d R) *
        whisk k (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c)
          (vertexPastRungBack k L (.merge (b + 1) 1) [] c d R))
      (whisk k [] (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b)
          (vertexPastRungBack k (L ++ [1]) (.merge b 1) [] c d R) *
        whisk k (mergeWord (L ++ [1]) b 1) []
          (placed k (eRung (L ++ [1, b, 1]) c d 1) L (.interchangeInv (.split 1 b) [] (.split 1 c))
              ((d + 1) :: R) [] *
            whisk k [] (splitWord (L ++ [b + 1]) 1 c)
              (vertexPastRungBack k L (.split 1 b) [1] c d R)) *
        whisk k [] (eRung (L ++ [b + 1, 1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c)
          (squareToI k L 1 1 b ((c + 1) :: d :: R))) := by
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hm : (Vertex.merge b 1).WeakFits n := show b + 1 ≤ n by omega
  have hs' : (Vertex.split 1 (b + 1)).WeakFits n := trivial
  have hm' : (Vertex.merge (b + 1) 1).WeakFits n := hb
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have sc : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R) (by simp [Nat.add_comm 1 c])]
    simp
  have sm : wordAct (webAct n) (mergeWord L (b + 1) 1 ++ splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1 + 1, c, d + 1] ++ R)) := by
    rw [wordAct_append, sc, wordAct_mergeWord' L (b + 1) 1 ([c, d + 1] ++ R) (by simp) hb]
    simp
  have sd : wordAct (webAct n) (splitWord L 1 b ++ splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [1] ++ [b, 1] ++ [c, d + 1] ++ R)) := by
    rw [wordAct_append, sc, wordAct_splitWord' L 1 b ([1, c, d + 1] ++ R)
      (by simp [Nat.add_comm 1 b])]
    simp
  obtain ⟨⟨a₁, a₁'⟩, i₁, -⟩ := vertexPastRung_mem (k := k) (L := L) (M := []) (c := c) (d := d)
    (R := R) hs' hc
  obtain ⟨⟨a₂, a₂'⟩, i₂, -⟩ := vertexPastRung_mem (k := k) (L := L) (M := []) (c := c) (d := d)
    (R := R) hm' hc
  obtain ⟨⟨a₃, a₃'⟩, -, j₃⟩ := vertexPastRung_mem (k := k) (L := L) (M := [1]) (c := c) (d := d)
    (R := R) hs hc
  obtain ⟨⟨a₄, a₄'⟩, -, j₄⟩ := vertexPastRung_mem (k := k) (L := L ++ [1]) (M := []) (c := c)
    (d := d) (R := R) hm hc
  have om : wordAct (webAct n) (mergeWord L (b + 1) 1 ++ splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ (Vertex.split 1 (b + 1)).input ++ [] ++ [c, d + 1] ++ R)) :=
    sm.trans (by simp [Vertex.input, Nat.add_comm 1 (b + 1)])
  have oc : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ (Vertex.merge (b + 1) 1).input ++ [] ++ [c, d + 1] ++ R)) :=
    sc.trans (by simp [Vertex.input])
  have o₃ : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [1] ++ [c, d + 1] ++ R)) :=
    sc.trans (by simp [Vertex.input, Nat.add_comm 1 b])
  have o₄ : wordAct (webAct n) (splitWord L 1 b ++ splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [1] ++ (Vertex.merge b 1).input ++ [] ++ [c, d + 1] ++ R)) :=
    sd.trans (by simp [Vertex.input])
  have n₁ := whisk_mem [] (mergeWord L (b + 1) 1 ++ splitWord (L ++ [b + 1]) 1 c) a₁' om rfl rfl
  have p₁ := i₁.whisk [] (mergeWord L (b + 1) 1 ++ splitWord (L ++ [b + 1]) 1 c) om rfl rfl
  have n₁' := whisk_mem [] (mergeWord L (b + 1) 1 ++ splitWord (L ++ [b + 1]) 1 c) a₁ om rfl rfl
  have n₂ := whisk_mem (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c) a₂' oc rfl rfl
  have p₂ := i₂.whisk (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c) oc rfl rfl
  have n₂' := whisk_mem (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c) a₂ oc rfl rfl
  have n₃ := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord (L ++ [b + 1]) 1 c) a₃' o₃ rfl rfl
  have p₃ := j₃.whisk (mergeWord (L ++ [1]) b 1) (splitWord (L ++ [b + 1]) 1 c) o₃ rfl rfl
  have n₃' := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord (L ++ [b + 1]) 1 c) a₃ o₃ rfl rfl
  have n₄ := whisk_mem [] (splitWord L 1 b ++ splitWord (L ++ [b + 1]) 1 c) a₄' o₄ rfl rfl
  have p₄ := j₄.whisk [] (splitWord L 1 b ++ splitWord (L ++ [b + 1]) 1 c) o₄ rfl rfl
  have n₄' := whisk_mem [] (splitWord L 1 b ++ splitWord (L ++ [b + 1]) 1 c) a₄ o₄ rfl rfl
  have key := ((squares_past_rung (k := k) (L := L) (d := d) (R := R) hb hc).2).whisk []
    (splitWord (L ++ [b + 1]) 1 c) sc rfl rfl
  have hQ := squareToI_mem (k := k) (n := n) L 1 1 b ((c + 1) :: d :: R) (by omega)
  have hQ' := squareToI_mem (k := k) (n := n) L 1 1 b (c :: (d + 1) :: R) (by omega)
  rw [Nat.add_comm 1 b] at hQ hQ'
  have mQ := whisk_mem [] (eRung (L ++ [b + 1, 1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c) hQ
    (show wordAct (webAct n) _ o = _ by
      rw [wordAct_append, sc]
      simpa [List.append_assoc] using eRung_act (n := n) (L ++ [b + 1, 1]) c d R hc) rfl rfl
  have mQ' := whisk_mem (eRung (L ++ [1, b + 1]) c d 1) (splitWord (L ++ [b + 1]) 1 c) hQ'
    (sc.trans (by simp)) rfl rfl
  have gX := (pieceCell_interchange_mem (k := k) L (.split 1 b) [] (.split 1 c) ((d + 1) :: R) hs
    (show (Vertex.split 1 c).WeakFits n from trivial)).2
  have hX : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [] ++ (Vertex.split 1 c).input ++
      (d + 1) :: R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c]
  rw [hX] at gX
  have o₅ : wordAct (webAct n) (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) o =
      some (eraseZeros (L ++ [1] ++ (Vertex.merge b 1).input ++ [] ++ [c, d + 1] ++ R)) := by
    rw [ho, wordAct_append, wordAct_splitWord' L 1 b ([c + 1, d + 1] ++ R)
      (by simp [Nat.add_comm 1 b]), wordAct_splitWord' (L ++ [1, b]) 1 c ((d + 1) :: R)
      (by simp [Nat.add_comm 1 c])]
    simp [Vertex.input]
  have mX := whisk_mem (o := o) (eRung (L ++ [1, b + 1]) c d 1 ++ mergeWord (L ++ [1]) b 1) [] gX
    rfl rfl rfl
  simp only [Vertex.word, Vertex.input, Vertex.output, List.nil_append, List.append_nil,
    List.append_assoc, List.cons_append, Nat.add_comm 1 b] at gX a₄' o₅
  have ex := FoamEq.exchange gX o₅ a₄'
  simp only [halfDown, placed, squareI, squareN, eRung, Vertex.word, Vertex.input, Vertex.output,
    map_mul, map_one, whisk_whisk, List.nil_append, List.append_nil, List.append_assoc,
    List.cons_append, Nat.add_comm 1 b, show 1 + (b + 1) = b + 1 + 1 by omega]
    at key ex n₁ p₁ n₁' n₂ p₂ n₂' n₃ p₃ n₃' n₄ p₄ n₄' mQ mQ' mX ⊢
  have turn := FoamEq.turn_square (mul_mem_cells n₄ n₃) mQ' mQ (mul_mem_cells n₁ n₂)
    (FoamEq.mul_nested n₄ n₄' p₄ p₃) (FoamEq.mul_nested n₂' n₂ p₂ p₁) key
  have e₁ := FoamEq.mul_left mX turn
  have e₂ := (ex.symm.mul_right n₃).mul_right mQ
  simp only [mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

end FoamCat
