/-
Exchanges of distant vertices are translatable.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.BasicCells
import Canon.Lemmas.FoamCategories.BulletClosed.ExchangeMates
import Canon.Lemmas.FoamCategories.BulletClosed.PiecesCupUnzip
import Canon.Lemmas.FoamCategories.BulletClosed.ThinSwaps

/-!
# Exchanges of distant vertices

An exchange of two distant vertices is translatable: for two thin merges the strands pass each
other, a thick merge goes through thinner vertices and a split through the merge.

* `FoamCat.SwapCells`: the exchanges of two vertices are translatable wherever they fit.
* `FoamCat.swapCells`: they are for all vertices.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable (k : Type u) [CommRing k] (n m : ℕ)

/-- The exchanges of the vertices `u` and `v`, `v` to the right, are translatable wherever they
fit. -/
def SwapCells (u v : Vertex) : Prop :=
  ∀ A C B : List ℕ, FitLabels n m (A ++ u.input ++ C ++ v.input ++ B) → 0 ∉ u.labels →
    0 ∉ v.labels → u.input.sum ≤ n → v.input.sum ≤ n →
    TranslatableCell k n m (A ++ u.input ++ C ++ v.input ++ B) (A ++ u.output ++ C ++ v.output ++ B)
        (u.word A ++ v.word (A ++ u.input ++ C)) (v.word (A ++ u.output ++ C) ++ u.word A)
        (swapDown k A u C v B) ∧
      TranslatableCell k n m (A ++ u.input ++ C ++ v.input ++ B)
        (A ++ u.output ++ C ++ v.output ++ B)
        (v.word (A ++ u.output ++ C) ++ u.word A) (u.word A ++ v.word (A ++ u.input ++ C))
        (swapUp k A u C v B)

variable {k n m} {u v : Vertex} {a b c d : ℕ}

/-- The edges at a merge and at a split. -/
theorem Vertex.edges_eq (a b : ℕ) : (Vertex.merge a b).input = [a, b] ∧
    (Vertex.merge a b).output = [a + b] ∧ (Vertex.split a b).input = [a + b] ∧
      (Vertex.split a b).output = [a, b] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The sequences around two distant vertices. -/
theorem FitLabels.twoVertices {A C B : List ℕ}
    (h : FitLabels n m (A ++ u.input ++ C ++ v.input ++ B)) (hu₀ : 0 ∉ u.labels)
    (hv₀ : 0 ∉ v.labels) (hu : u.input.sum ≤ n) (hv : v.input.sum ≤ n) :
    (FitLabels n m (A ++ u.output ++ C ++ v.input ++ B) ∧
      FitLabels n m (A ++ u.input ++ C ++ v.output ++ B) ∧
      FitLabels n m (A ++ u.output ++ C ++ v.output ++ B)) ∧
    wordAct (webAct n) (u.word A) (some (A ++ u.input ++ C ++ v.input ++ B)) =
        some (A ++ u.output ++ C ++ v.input ++ B) ∧
      wordAct (webAct n) (u.word A) (some (A ++ u.input ++ C ++ v.output ++ B)) =
        some (A ++ u.output ++ C ++ v.output ++ B) ∧
      wordAct (webAct n) (v.word (A ++ u.input ++ C))
          (some (A ++ u.input ++ C ++ v.input ++ B)) =
        some (A ++ u.input ++ C ++ v.output ++ B) ∧
      wordAct (webAct n) (v.word (A ++ u.output ++ C))
          (some (A ++ u.output ++ C ++ v.input ++ B)) =
        some (A ++ u.output ++ C ++ v.output ++ B) := by
  obtain ⟨f₁, w₁⟩ := FitLabels.vertex (A := A) (B := C ++ v.input ++ B) (v := u)
    (by simpa using h) hu₀ hu
  obtain ⟨f₂, w₂⟩ := h.vertex hv₀ hv
  have f₁' : FitLabels n m (A ++ u.output ++ C ++ v.input ++ B) := by simpa using f₁
  obtain ⟨f₃, w₃⟩ := f₁'.vertex hv₀ hv
  obtain ⟨-, w₄⟩ := FitLabels.vertex (A := A) (B := C ++ v.output ++ B) (v := u)
    (by simpa using f₂) hu₀ hu
  exact ⟨⟨f₁', f₂, f₃⟩, by simpa using w₁, by simpa using w₄, w₂, w₃⟩

/-- Two thin merges. -/
theorem swapCells_thin (a c : ℕ) : SwapCells k n m (.merge a 1) (.merge c 1) := by
  intro A C B h hu₀ hv₀ hu hv
  obtain ⟨-, w₁, w₂, w₃, w₄⟩ := h.twoVertices hu₀ hv₀ hu hv
  simp only [Vertex.edges_eq, Vertex.word_merge, List.sum_cons, List.sum_nil,
    Nat.add_zero] at h hu hv w₁ w₂ w₃ w₄ ⊢
  obtain ⟨td, tu⟩ := translatable_swap_thin (k := k) h hu hv
  have md := swapDown_mem (k := k) (n := n) A (.merge a 1) C (.merge c 1) B
    (by simpa [Vertex.edges_eq] using hu) (by simpa [Vertex.edges_eq] using hv)
  have mu := swapUp_mem (k := k) (n := n) A (.merge a 1) C (.merge c 1) B
    (by simpa [Vertex.edges_eq] using hu) (by simpa [Vertex.edges_eq] using hv)
  simp only [Vertex.edges_eq, Vertex.word_merge, h.eraseZeros_eq] at md mu
  exact ⟨⟨h, wordAct_append_of_eq w₃ w₂, wordAct_append_of_eq w₁ w₄, md, td⟩,
    ⟨h, wordAct_append_of_eq w₁ w₄, wordAct_append_of_eq w₃ w₂, mu, tu⟩⟩

/-- A thick merge on the right. -/
theorem swapCells_merge_succ_right (hb : 0 < b) (h₁ : SwapCells k n m u (.merge (a + b) 1))
    (h₂ : SwapCells k n m u (.merge a b)) (h₃ : SwapCells k n m u (.split b 1)) :
    SwapCells k n m u (.merge a (b + 1)) := by
  intro A C B h hu₀ hv₀ hu hv
  have ha : 0 < a := (Nat.pos_of_ne_zero fun e => hv₀ (by simp [Vertex.labels, e]))
  obtain ⟨⟨f₁, -, -⟩, w₁, w₂, -, -⟩ := h.twoVertices hu₀ hv₀ hu hv
  simp only [Vertex.edges_eq, List.sum_cons, List.sum_nil, Nat.add_zero]
    at h hv f₁ w₁ w₂ ⊢
  rw [← add_assoc] at hv w₂ ⊢
  obtain ⟨inI, outI⟩ := translatableCell_thinMerge (k := k) (A := A ++ u.input ++ C) h hb hv
  obtain ⟨inO, outO⟩ := translatableCell_thinMerge (k := k) (A := A ++ u.output ++ C) f₁ hb hv
  -- the sequences after the split and after the first merge
  have g₁ : FitLabels n m (A ++ u.input ++ C ++ [a] ++ [b, 1] ++ B) :=
    FitLabels.of_split (by simpa using h) hb one_pos
  have g₂ : FitLabels n m (A ++ u.input ++ C ++ [a, b] ++ 1 :: B) := by simpa using g₁
  have g₃ := g₂.merge (show a + b ≤ n by omega)
  obtain ⟨d₁, u₁⟩ := h₁ A C B (by simpa [Vertex.edges_eq] using g₃) hu₀
    (by simp [Vertex.labels]; omega) hu (by simp [Vertex.edges_eq]; omega)
  obtain ⟨d₂, u₂⟩ := h₂ A C (1 :: B) (by simpa [Vertex.edges_eq] using g₂) hu₀
    (by simp [Vertex.labels]; omega) hu (by simp [Vertex.edges_eq]; omega)
  obtain ⟨d₃, u₃⟩ := h₃ A (C ++ [a]) B (by simpa [Vertex.edges_eq] using h) hu₀
    (by simp [Vertex.labels]; omega) hu (by simp [Vertex.edges_eq]; omega)
  obtain ⟨-, -, -, v₂, v₂'⟩ := (show FitLabels n m
    (A ++ u.input ++ C ++ (Vertex.merge a b).input ++ 1 :: B) by simpa [Vertex.edges_eq] using g₂)
    |>.twoVertices hu₀ (by simp [Vertex.labels]; omega) hu (by simp [Vertex.edges_eq]; omega)
  obtain ⟨⟨q₁, -, -⟩, -, -, v₁, v₁'⟩ := (show FitLabels n m
    (A ++ u.input ++ (C ++ [a]) ++ (Vertex.split b 1).input ++ B)
      by simpa [Vertex.edges_eq] using h)
    |>.twoVertices hu₀ (by simp [Vertex.labels]; omega) hu (by simp [Vertex.edges_eq]; omega)
  obtain ⟨-, -, -, -, v₃'⟩ := (show FitLabels n m
    (A ++ u.input ++ C ++ (Vertex.merge (a + b) 1).input ++ B)
      by simpa [Vertex.edges_eq] using g₃)
    |>.twoVertices hu₀ (by simp [Vertex.labels]; omega) hu (by simp [Vertex.edges_eq]; omega)
  simp only [Vertex.edges_eq, Vertex.word_merge, Vertex.word_split,
    List.append_assoc, List.cons_append, List.nil_append]
    at d₁ u₁ d₂ u₂ d₃ u₃ v₁ v₁' v₂ v₂' v₃' h w₁ w₂ inI outI inO outO ⊢
  have e₁d := d₁.whisk (p := []) h
    (q := mergeWord (A ++ (u.input ++ C)) a b ++ splitWord (A ++ (u.input ++ (C ++ [a]))) b 1)
    (by rw [wordAct_append, v₁, v₂]) rfl
  have e₁u := u₁.whisk (p := []) h
    (q := mergeWord (A ++ (u.input ++ C)) a b ++ splitWord (A ++ (u.input ++ (C ++ [a]))) b 1)
    (by rw [wordAct_append, v₁, v₂]) rfl
  have e₂d := d₂.whisk (p := mergeWord (A ++ (u.output ++ C)) (a + b) 1) h
    (q := splitWord (A ++ (u.input ++ (C ++ [a]))) b 1) v₁ v₃'
  have e₂u := u₂.whisk (p := mergeWord (A ++ (u.output ++ C)) (a + b) 1) h
    (q := splitWord (A ++ (u.input ++ (C ++ [a]))) b 1) v₁ v₃'
  have hp₃ : wordAct (webAct n) (mergeLeft (A ++ (u.output ++ C)) a b 1)
      (some (A ++ (u.output ++ (C ++ (a :: b :: 1 :: B))))) =
      some (A ++ (u.output ++ (C ++ ((a + b + 1) :: B)))) := by
    rw [mergeLeft, wordAct_append, v₂', v₃']
  have e₃d := d₃.whisk (p := mergeLeft (A ++ (u.output ++ C)) a b 1) (q := []) h rfl hp₃
  have e₃u := u₃.whisk (p := mergeLeft (A ++ (u.output ++ C)) a b 1) (q := []) h rfl hp₃
  have i₀ := inI.whisk (p := u.word A) (q := []) h rfl w₂
  have o₀ := outI.whisk (p := u.word A) (q := []) h rfl w₂
  have i₁ := inO.whisk (p := []) (q := u.word A) h w₁ rfl
  have o₁ := outO.whisk (p := []) (q := u.word A) h w₁ rfl
  obtain ⟨sd, su⟩ := swap_merge_succ_right (k := k) (n := n) A u C a b B hu hv
  simp only [List.append_assoc, List.cons_append, List.nil_append] at sd su
  rw [h.eraseZeros_eq] at sd su
  simp only [mergeLeft, thinMergeWeb, thinRightDown, thinRightUp, List.append_assoc,
    List.nil_append, List.append_nil]
    at e₁d e₁u e₂d e₂u e₃d e₃u i₀ o₀ i₁ o₁ sd su ⊢
  exact ⟨((i₀.mul ((e₁d.mul e₂d).mul e₃d)).mul o₁).congr sd,
    ((i₁.mul ((e₃u.mul e₂u).mul e₁u)).mul o₀).congr su⟩

/-- A thick merge on the left. -/
theorem swapCells_merge_succ_left (hb : 0 < b) (h₁ : SwapCells k n m (.merge (a + b) 1) v)
    (h₂ : SwapCells k n m (.merge a b) v) (h₃ : SwapCells k n m (.split b 1) v) :
    SwapCells k n m (.merge a (b + 1)) v := by
  intro A C B h hu₀ hv₀ hu hv
  have ha : 0 < a := (Nat.pos_of_ne_zero fun e => hu₀ (by simp [Vertex.labels, e]))
  obtain ⟨⟨-, f₁, -⟩, -, -, w₁, w₂⟩ := h.twoVertices hu₀ hv₀ hu hv
  simp only [Vertex.edges_eq, List.sum_cons, List.sum_nil, Nat.add_zero]
    at h hu f₁ w₁ w₂ ⊢
  rw [← add_assoc] at hu w₂ ⊢
  obtain ⟨inI, outI⟩ := translatableCell_thinMerge (k := k) (A := A) (B := C ++ v.input ++ B)
    (by simpa using h) hb hu
  obtain ⟨inO, outO⟩ := translatableCell_thinMerge (k := k) (A := A) (B := C ++ v.output ++ B)
    (by simpa using f₁) hb hu
  -- the sequences after the split and after the first merge
  have g₁ : FitLabels n m (A ++ [a] ++ [b, 1] ++ (C ++ v.input ++ B)) :=
    FitLabels.of_split (by simpa using h) hb one_pos
  have g₂ : FitLabels n m (A ++ [a, b] ++ (1 :: (C ++ v.input ++ B))) := by simpa using g₁
  have g₃ := g₂.merge (show a + b ≤ n by omega)
  obtain ⟨d₁, u₁⟩ := h₁ A C B (by simpa [Vertex.edges_eq] using g₃)
    (by simp [Vertex.labels]; omega) hv₀ (by simp [Vertex.edges_eq]; omega) hv
  obtain ⟨d₂, u₂⟩ := h₂ A (1 :: C) B (by simpa [Vertex.edges_eq] using g₂)
    (by simp [Vertex.labels]; omega) hv₀ (by simp [Vertex.edges_eq]; omega) hv
  obtain ⟨d₃, u₃⟩ := h₃ (A ++ [a]) C B (by simpa [Vertex.edges_eq] using h)
    (by simp [Vertex.labels]; omega) hv₀ (by simp [Vertex.edges_eq]; omega) hv
  obtain ⟨-, v₁, -, -, -⟩ := (show FitLabels n m
    (A ++ [a] ++ (Vertex.split b 1).input ++ C ++ v.input ++ B) by simpa [Vertex.edges_eq] using h)
    |>.twoVertices (by simp [Vertex.labels]; omega) hv₀ (by simp [Vertex.edges_eq]; omega) hv
  obtain ⟨-, v₂, v₂', -, -⟩ := (show FitLabels n m
    (A ++ (Vertex.merge a b).input ++ (1 :: C) ++ v.input ++ B)
      by simpa [Vertex.edges_eq] using g₂)
    |>.twoVertices (by simp [Vertex.labels]; omega) hv₀ (by simp [Vertex.edges_eq]; omega) hv
  obtain ⟨-, -, v₃', -, -⟩ := (show FitLabels n m
    (A ++ (Vertex.merge (a + b) 1).input ++ C ++ v.input ++ B)
      by simpa [Vertex.edges_eq] using g₃)
    |>.twoVertices (by simp [Vertex.labels]; omega) hv₀ (by simp [Vertex.edges_eq]; omega) hv
  simp only [Vertex.edges_eq, Vertex.word_merge, Vertex.word_split,
    List.append_assoc, List.cons_append, List.nil_append]
    at d₁ u₁ d₂ u₂ d₃ u₃ v₁ v₂ v₂' v₃' h w₁ w₂ inI outI inO outO ⊢
  have e₁d := d₁.whisk (p := []) h
    (q := mergeWord A a b ++ splitWord (A ++ [a]) b 1) (by rw [wordAct_append, v₁, v₂]) rfl
  have e₁u := u₁.whisk (p := []) h
    (q := mergeWord A a b ++ splitWord (A ++ [a]) b 1) (by rw [wordAct_append, v₁, v₂]) rfl
  have e₂d := d₂.whisk (p := mergeWord A (a + b) 1) h (q := splitWord (A ++ [a]) b 1) v₁ v₃'
  have e₂u := u₂.whisk (p := mergeWord A (a + b) 1) h (q := splitWord (A ++ [a]) b 1) v₁ v₃'
  have hp₃ : wordAct (webAct n) (mergeLeft A a b 1)
      (some (A ++ (a :: b :: 1 :: (C ++ (v.output ++ B))))) =
      some (A ++ ((a + b + 1) :: (C ++ (v.output ++ B)))) := by
    rw [mergeLeft, wordAct_append, v₂', v₃']
  have e₃d := d₃.whisk (p := mergeLeft A a b 1) (q := []) h rfl hp₃
  have e₃u := u₃.whisk (p := mergeLeft A a b 1) (q := []) h rfl hp₃
  have i₀ := inI.whisk (p := v.word (A ++ (a + b + 1) :: C)) (q := []) h rfl (by simpa using w₂)
  have o₀ := outI.whisk (p := v.word (A ++ (a + b + 1) :: C)) (q := []) h rfl
    (by simpa using w₂)
  have i₁ := inO.whisk (p := []) (q := v.word (A ++ a :: (b + 1) :: C)) h
    (by simpa using w₁) rfl
  have o₁ := outO.whisk (p := []) (q := v.word (A ++ a :: (b + 1) :: C)) h
    (by simpa using w₁) rfl
  obtain ⟨sd, su⟩ := swap_merge_succ_left (k := k) (n := n) A a b C v B hv hu
  simp only [List.append_assoc, List.cons_append, List.nil_append] at sd su
  rw [h.eraseZeros_eq] at sd su
  simp only [mergeLeft, thinMergeWeb, thinLeftDown, thinLeftUp, List.append_assoc,
    List.nil_append, List.append_nil]
    at e₁d e₁u e₂d e₂u e₃d e₃u i₀ o₀ i₁ o₁ sd su ⊢
  exact ⟨((i₁.mul ((e₃d.mul e₂d).mul e₁d)).mul o₀).congr sd,
    ((i₀.mul ((e₁u.mul e₂u).mul e₃u)).mul o₁).congr su⟩

/-- A cup and an unzip as translatable cells. -/
theorem translatableCell_cup_unzip {A B : List ℕ} (h : FitLabels n m (A ++ [c, d] ++ B))
    (hcd : c + d ≤ n) :
    TranslatableCell k n m (A ++ [c + d] ++ B) (A ++ [c + d] ++ B) []
        (mergeWord A c d ++ splitWord A c d) (pieceCell k A (.cup c d) B) ∧
      TranslatableCell k n m (A ++ [c, d] ++ B) (A ++ [c, d] ++ B)
        (splitWord A c d ++ mergeWord A c d) [] (pieceCell k A (.unzip c d) B) := by
  obtain ⟨w₁, w₂⟩ := wordAct_vertex h hcd
  refine ⟨⟨h.merge hcd, rfl, wordAct_append_of_eq w₂ w₁, ?_, translatable_cup h hcd⟩,
    ⟨h, wordAct_append_of_eq w₁ w₂, rfl, ?_, translatable_unzip h hcd⟩⟩
  · simpa only [(h.merge hcd).eraseZeros_eq] using pieceCell_cup_mem (k := k) A c d B hcd
  · simpa only [h.eraseZeros_eq] using pieceCell_unzip_mem (k := k) A c d B hcd

/-- A split on the right, by mates. -/
theorem swapCells_split_right (h₁ : SwapCells k n m u (.merge c d)) :
    SwapCells k n m u (.split c d) := by
  intro A C B h hu₀ hv₀ hu hv
  simp only [Vertex.labels, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv₀
  obtain ⟨⟨f₁, f₂, f₃⟩, w₁, w₂, w₃, w₄⟩ :=
    h.twoVertices hu₀ (by simpa [Vertex.labels] using hv₀) hu hv
  simp only [Vertex.edges_eq, List.sum_cons, List.sum_nil, Nat.add_zero,
    Vertex.word_split] at h hv f₁ f₂ f₃ w₁ w₂ w₃ w₄ ⊢
  obtain ⟨dm, um⟩ := h₁ A C B (by simpa [Vertex.edges_eq] using f₂) hu₀
    (by simpa [Vertex.labels] using hv₀) hu (by simpa [Vertex.edges_eq] using hv)
  obtain ⟨cupI, -⟩ := translatableCell_cup_unzip (k := k) f₂ hv
  obtain ⟨-, unzipO⟩ := translatableCell_cup_unzip (k := k) f₃ hv
  have zipO := translatableCell_zip (k := k) f₃ hv
  have capI := translatableCell_cap (k := k) f₂ hv
  simp only [Vertex.edges_eq, Vertex.word_merge,
    List.append_assoc, List.cons_append, List.nil_append]
    at h dm um cupI unzipO zipO capI w₁ w₂ w₃ w₄ ⊢
  have z := zipO.whisk (p := []) (q := u.word A ++ splitWord (A ++ (u.input ++ C)) c d) h
    (by rw [wordAct_append, w₃, w₂]) rfl
  have g := unzipO.whisk (p := []) (q := u.word A ++ splitWord (A ++ (u.input ++ C)) c d) h
    (by rw [wordAct_append, w₃, w₂]) rfl
  have md := dm.whisk (p := splitWord (A ++ (u.output ++ C)) c d) h
    (q := splitWord (A ++ (u.input ++ C)) c d) w₃ w₄
  have mu := um.whisk (p := splitWord (A ++ (u.output ++ C)) c d) h
    (q := splitWord (A ++ (u.input ++ C)) c d) w₃ w₄
  have hp : wordAct (webAct n) (splitWord (A ++ (u.output ++ C)) c d ++ u.word A)
      (some (A ++ (u.input ++ (C ++ ((c + d) :: B))))) =
      some (A ++ (u.output ++ (C ++ (c :: d :: B)))) := by rw [wordAct_append, w₁, w₄]
  have cp := capI.whisk (p := splitWord (A ++ (u.output ++ C)) c d ++ u.word A) (q := []) h rfl hp
  have up := cupI.whisk (p := splitWord (A ++ (u.output ++ C)) c d ++ u.word A) (q := []) h rfl hp
  have sd := swapDown_split_right (k := k) (n := n) A u C c d B hu hv
  have su := swapUp_split_right (k := k) (n := n) A u C c d B hu hv
  simp only [List.append_assoc, List.cons_append, List.nil_append] at sd su
  rw [h.eraseZeros_eq] at sd su
  simp only [List.append_assoc, List.nil_append, List.append_nil]
    at z g md mu cp up sd su ⊢
  exact ⟨((z.mul mu).mul cp).congr sd, ((up.mul md).mul g).congr su⟩

/-- A split on the left, by mates. -/
theorem swapCells_split_left (h₁ : SwapCells k n m (.merge c d) v) :
    SwapCells k n m (.split c d) v := by
  intro A C B h hu₀ hv₀ hu hv
  simp only [Vertex.labels, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu₀
  obtain ⟨⟨f₁, f₂, f₃⟩, w₁, w₂, w₃, w₄⟩ :=
    h.twoVertices (by simpa [Vertex.labels] using hu₀) hv₀ hu hv
  simp only [Vertex.edges_eq, List.sum_cons, List.sum_nil, Nat.add_zero,
    Vertex.word_split] at h hu f₁ f₂ f₃ w₁ w₂ w₃ w₄ ⊢
  obtain ⟨dm, um⟩ := h₁ A C B (by simpa [Vertex.edges_eq] using f₁)
    (by simpa [Vertex.labels] using hu₀) hv₀ (by simpa [Vertex.edges_eq] using hu) hv
  have g₁ : FitLabels n m (A ++ [c, d] ++ (C ++ v.input ++ B)) := by simpa using f₁
  have g₃ : FitLabels n m (A ++ [c, d] ++ (C ++ v.output ++ B)) := by simpa using f₃
  obtain ⟨cupI, -⟩ := translatableCell_cup_unzip (k := k) g₁ hu
  obtain ⟨-, unzipO⟩ := translatableCell_cup_unzip (k := k) g₃ hu
  have zipO := translatableCell_zip (k := k) g₃ hu
  have capI := translatableCell_cap (k := k) g₁ hu
  simp only [Vertex.edges_eq, Vertex.word_merge,
    List.append_assoc, List.cons_append, List.nil_append]
    at h dm um cupI unzipO zipO capI w₁ w₂ w₃ w₄ ⊢
  set V := v.word (A ++ c :: d :: C) with hV
  set V' := v.word (A ++ (c + d) :: C) with hV'
  have z := zipO.whisk (p := []) (q := V ++ splitWord A c d) h
    (by rw [wordAct_append, w₁, w₄]) rfl
  have g := unzipO.whisk (p := []) (q := V ++ splitWord A c d) h
    (by rw [wordAct_append, w₁, w₄]) rfl
  have md := dm.whisk (p := splitWord A c d) h (q := splitWord A c d) w₁ w₂
  have mu := um.whisk (p := splitWord A c d) h (q := splitWord A c d) w₁ w₂
  have hp : wordAct (webAct n) (splitWord A c d ++ V')
      (some (A ++ ((c + d) :: (C ++ (v.input ++ B))))) =
      some (A ++ (c :: d :: (C ++ (v.output ++ B)))) := by rw [wordAct_append, w₃, w₂]
  have cp := capI.whisk (p := splitWord A c d ++ V') (q := []) h rfl hp
  have up := cupI.whisk (p := splitWord A c d ++ V') (q := []) h rfl hp
  have sd := swapDown_split_left (k := k) (n := n) A C c d B v hv hu
  have su := swapUp_split_left (k := k) (n := n) A C c d B v hv hu
  simp only [List.append_assoc, List.cons_append, List.nil_append] at sd su
  rw [h.eraseZeros_eq] at sd su
  simp only [List.append_assoc, List.nil_append, List.append_nil, ← hV, ← hV']
    at z g md mu cp up sd su ⊢
  exact ⟨((up.mul mu).mul g).congr sd, ((z.mul md).mul cp).congr su⟩

/-- A thin merge with any merge. -/
theorem swapCells_thin_merge : ∀ (a c d : ℕ), SwapCells k n m (.merge a 1) (.merge c d)
  | _, _, 0 => fun _ _ _ _ _ h => absurd (by simp [Vertex.labels]) h
  | a, c, 1 => swapCells_thin a c
  | a, c, d + 2 => swapCells_merge_succ_right (Nat.succ_pos d) (swapCells_thin a _)
      (swapCells_thin_merge a c (d + 1)) (swapCells_split_right (swapCells_thin a (d + 1)))

/-- A thin merge with any vertex. -/
theorem swapCells_thin_left (a : ℕ) : ∀ v : Vertex, SwapCells k n m (.merge a 1) v
  | .merge c d => swapCells_thin_merge a c d
  | .split c d => swapCells_split_right (swapCells_thin_merge a c d)

/-- A merge with any vertex. -/
theorem swapCells_merge_left : ∀ (a b : ℕ) (v : Vertex), SwapCells k n m (.merge a b) v
  | _, 0, _ => fun _ _ _ _ h => absurd (by simp [Vertex.labels]) h
  | a, 1, v => swapCells_thin_left a v
  | a, b + 2, v => swapCells_merge_succ_left (Nat.succ_pos b) (swapCells_thin_left _ v)
      (swapCells_merge_left a (b + 1) v) (swapCells_split_left (swapCells_thin_left (b + 1) v))

/-- **The exchanges of any two distant vertices are translatable.** -/
theorem swapCells : ∀ u v : Vertex, SwapCells k n m u v
  | .merge a b, v => swapCells_merge_left a b v
  | .split a b, v => swapCells_split_left (swapCells_merge_left a b v)

end FoamCat
