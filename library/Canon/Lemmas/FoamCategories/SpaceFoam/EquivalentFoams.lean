/-
Equivalent pictures of seams are equal foams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.ThreeSeams

/-!
# Equivalent pictures of seams are equal foams

* `FoamCat.SpaceFoam.Move.foamEq`: the two sides of a move are equal foams.
* `FoamCat.SpaceFoam.Equivalent.isLayer_iff`: the moves keep the labels at most `n`.
* `FoamCat.SpaceFoam.Equivalent.foamEq`: pictures that are equivalent by moves are equal foams.
-/

universe u

open CategoryTheory PresentedBicategory
open scoped symmDiff

namespace FoamCat.SpaceFoam

variable {N n m c d e : ℕ} {O S : Finset ℕ} {x y u v : List ℕ} {A B D E : List Layer}

/-! ### The moves keep the labels at most `n` -/

section Layers

theorem layers_exchange (u q v : List ℕ) (g h : Node) :
    (IsLayer N n O (u, g, q ++ h.dom ++ v) ∧ IsLayer N n O (u ++ g.cod ++ q, h, v)) ↔
      IsLayer N n O (u ++ g.dom ++ q, h, v) ∧ IsLayer N n O (u, g, q ++ h.cod ++ v) := by
  simp only [IsLayer, isLevel_append, openAt_append, openAt_dom]
  tauto

theorem layers_zigzagLeft (u v : List ℕ) (c : ℕ) :
    (IsLayer N n O (u, .cup c, c :: v) ∧ IsLayer N n O (u ++ [c], .cap c, v)) ↔
      IsLevel N n O (u ++ c :: v) := by
  have h : IsLevel N n O v → IsThin N n (openAt O v) := IsLevel.isThin
  simp only [IsLayer, isLevel_append, Node.dom, Node.cod, openAt_cons, openAt_nil,
    toggle_toggle, IsLevel, Node.Fits, List.append_nil]
  tauto

theorem layers_zigzagRight (u v : List ℕ) (c : ℕ) :
    (IsLayer N n O (u ++ [c], .cup c, v) ∧ IsLayer N n O (u, .cap c, c :: v)) ↔
      IsLevel N n O (u ++ c :: v) := by
  have h : IsLevel N n O v → IsThin N n (openAt O v) := IsLevel.isThin
  simp only [IsLayer, isLevel_append, Node.dom, Node.cod, openAt_cons, openAt_nil,
    toggle_toggle, IsLevel, Node.Fits, List.append_nil]
  tauto

theorem layers_turnCup (u v : List ℕ) (hcd : c ≠ d) :
    (IsLayer N n O (u, .cup c, d :: v) ∧ IsLayer N n O (u ++ [c], .cross c d, v)) ↔
      IsLayer N n O (u ++ [d], .cup c, v) ∧ IsLayer N n O (u, .cross d c, c :: v) := by
  have h : IsLevel N n O v → IsThin N n (openAt O v) := IsLevel.isThin
  simp only [IsLayer, isLevel_append, Node.dom, Node.cod, openAt_cons, openAt_nil,
    toggle_toggle, toggle_comm _ c d, IsLevel, Node.Fits, List.append_nil, ne_eq, hcd, hcd.symm]
  tauto

theorem layers_turnCap (u v : List ℕ) (hcd : c ≠ d) :
    (IsLayer N n O (u, .cross c d, c :: v) ∧ IsLayer N n O (u ++ [d], .cap c, v)) ↔
      IsLayer N n O (u ++ [c], .cross d c, v) ∧ IsLayer N n O (u, .cap c, d :: v) := by
  have h : IsLevel N n O v → IsThin N n (openAt O v) := IsLevel.isThin
  simp only [IsLayer, isLevel_append, Node.dom, Node.cod, openAt_cons, openAt_nil,
    toggle_toggle, toggle_comm _ c d, IsLevel, Node.Fits, List.append_nil, ne_eq, hcd, hcd.symm]
  tauto

theorem layers_bigon (u v : List ℕ) (hm : m ∈ openAt O v) (hs : Separates m [c, d]) :
    (IsLayer N n O (u, .cross c d, v) ∧ IsLayer N n O (u, .cross d c, v)) ↔
      IsLevel N n O (u ++ [c, d] ++ v) := by
  simp only [Separates, List.mem_cons, List.not_mem_nil, or_false, not_or, exists_eq_or_imp,
    exists_eq_left] at hs
  have hcd : c ≠ d := by omega
  refine ⟨fun h => h.1.1, fun h => ?_⟩
  have h' := h
  simp only [isLevel_append] at h'
  obtain ⟨⟨h₁, hc, h₂, hd, h₃, h₄⟩, h₅⟩ := h'
  have hmc : m ∈ openAt O v ∆ {c} := (mem_toggle_iff hs.1.1).2 hm
  have h₆ : IsThin N n (openAt O v ∆ {c}) := by
    simp only [openAt_cons, openAt_nil] at h₂
    by_cases hcm : c < m
    · exact h₂.mix h₄ hmc (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])
    · exact h₄.mix h₂ hmc (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])
  have h₇ : IsLevel N n O (u ++ [d, c] ++ v) := by
    simp only [isLevel_append, IsLevel]
    refine ⟨⟨?_, hd, ?_, hc, h₆, h₄⟩, h₅⟩
    · simpa only [openAt_cons, openAt_nil, toggle_comm _ c d] using h₁
    · simpa only [openAt_cons, openAt_nil, toggle_comm _ c d] using h₂
  exact ⟨⟨h, h₇, hc, hd, hcd⟩, h₇, h, hd, hc, hcd.symm⟩

/-- On both sides of an open cut the labels are at most `n` where three seams are closed. -/
theorem isThin_triple_left (hm : m ∈ S) (hs : Separates m [c, d, e]) (h : IsThin N n S)
    (h₁ : IsThin N n (S ∆ {e} \ {c, d})) (h₂ : IsThin N n (S \ {c, e}))
    (h₃ : IsThin N n (S ∆ {c} \ {d, e})) : IsThin N n (S \ {c, d, e}) := by
  simp only [Separates, List.mem_cons, List.not_mem_nil, or_false, not_or, exists_eq_or_imp,
    exists_eq_left] at hs
  by_cases he : e ∈ S
  · exact h₁.mono (by grind [Finset.mem_symmDiff])
  by_cases hc : c ∈ S
  · exact h₃.mono (by grind [Finset.mem_symmDiff])
  by_cases hd : d ∈ S
  swap
  · exact h₂.mono (by grind [Finset.mem_symmDiff])
  have hmT : m ∈ S \ {c, d, e} := by simp [hm, hs]
  by_cases hem : (d < m ↔ e < m)
  · by_cases hdm : d < m
    · exact h₃.mix h hmT (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])
    · exact h.mix h₃ hmT (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])
  · by_cases hdm : d < m
    · exact h₁.mix h hmT (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])
    · exact h.mix h₁ hmT (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])

/-- On both sides of an open cut the labels are at most `n` where three seams are closed. -/
theorem isThin_triple_right (hm : m ∈ S) (hs : Separates m [c, d, e]) (h : IsThin N n S)
    (h₁ : IsThin N n (S \ {d, e})) (h₂ : IsThin N n (S ∆ {d} \ {c, e}))
    (h₃ : IsThin N n (S \ {c, d})) : IsThin N n (S \ {c, d, e}) := by
  simp only [Separates, List.mem_cons, List.not_mem_nil, or_false, not_or, exists_eq_or_imp,
    exists_eq_left] at hs
  by_cases he : e ∈ S
  swap
  · exact h₃.mono (by grind [Finset.mem_symmDiff])
  by_cases hc : c ∈ S
  swap
  · exact h₁.mono (by grind [Finset.mem_symmDiff])
  by_cases hd : d ∈ S
  · exact h₂.mono (by grind [Finset.mem_symmDiff])
  have hmT : m ∈ S \ {c, d, e} := by simp [hm, hs]
  by_cases hem : (c < m ↔ e < m)
  · by_cases hdm : c < m
    · exact h₂.mix h hmT (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])
    · exact h.mix h₂ hmT (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])
  · by_cases hdm : c < m
    · exact h₃.mix h₁ hmT (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])
    · exact h₁.mix h₃ hmT (by grind [Finset.mem_symmDiff]) (by grind [Finset.mem_symmDiff])

/-- The layers on one side of the passage of a seam over a crossing. -/
theorem layers_triple_left (hm : m ∈ S) (hs : Separates m [c, d, e]) :
    (IsLayer N n S ([], .cross c d, [e]) ∧ IsLayer N n S ([d], .cross c e, []) ∧
        IsLayer N n S ([], .cross d e, [c])) ↔
      [c, d, e].Nodup ∧ (∀ x ∈ [c, d, e], 0 < x ∧ x < N) ∧ IsThin N n (S \ {c, d, e}) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨-, h₁, h₁'⟩ := isLayer_beside (u := []) (u' := []) (v' := []).1 h₁
    obtain ⟨-, h₂, -⟩ := isLayer_beside (u := [d]) (u' := []) (v := []) (v' := []).1 h₂
    obtain ⟨-, h₃, -⟩ := isLayer_beside (u := []) (u' := []) (v' := []).1 h₃
    obtain ⟨hc, hd, hcd, h₁⟩ := isLayer_cross.1 h₁
    obtain ⟨-, he, hce, h₂⟩ := isLayer_cross.1 h₂
    obtain ⟨-, -, hde, h₃⟩ := isLayer_cross.1 h₃
    exact ⟨by simp [hcd, hce, hde], by simp [hc, hd, he],
      isThin_triple_left hm hs h₁'.2.2 h₁ h₂ h₃⟩
  · rintro ⟨hd, hN, hT⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hd
    have layer : ∀ {u v : List ℕ} {x y : ℕ}, x ≠ y → u ++ [x, y] ++ v ⊆ [c, d, e] →
        IsLayer N n S (u, .cross x y, v) := fun hxy h => isLayer_of_isThin hxy h hN hT (by simp)
    exact ⟨layer hd.1.1 (by simp), layer hd.1.2 (by simp), layer hd.2 (by simp)⟩

/-- The layers on the other side of the passage of a seam over a crossing. -/
theorem layers_triple_right (hm : m ∈ S) (hs : Separates m [c, d, e]) :
    (IsLayer N n S ([c], .cross d e, []) ∧ IsLayer N n S ([], .cross c e, [d]) ∧
        IsLayer N n S ([e], .cross c d, [])) ↔
      [c, d, e].Nodup ∧ (∀ x ∈ [c, d, e], 0 < x ∧ x < N) ∧ IsThin N n (S \ {c, d, e}) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have h₁' := h₁.1.2.2.isThin
    obtain ⟨-, h₁, -⟩ := isLayer_beside (u := [c]) (u' := []) (v := []) (v' := []).1 h₁
    obtain ⟨-, h₂, h₂'⟩ := isLayer_beside (u := []) (u' := []) (v' := []).1 h₂
    obtain ⟨-, h₃, -⟩ := isLayer_beside (u := [e]) (u' := []) (v := []) (v' := []).1 h₃
    obtain ⟨hd, he, hde, h₁⟩ := isLayer_cross.1 h₁
    obtain ⟨hc, -, hce, h₂⟩ := isLayer_cross.1 h₂
    obtain ⟨-, -, hcd, h₃⟩ := isLayer_cross.1 h₃
    exact ⟨by simp [hcd, hce, hde], by simp [hc, hd, he],
      isThin_triple_right hm hs h₂'.2.2 h₁ h₂ h₃⟩
  · rintro ⟨hd, hN, hT⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hd
    have layer : ∀ {u v : List ℕ} {x y : ℕ}, x ≠ y → u ++ [x, y] ++ v ⊆ [c, d, e] →
        IsLayer N n S (u, .cross x y, v) := fun hxy h => isLayer_of_isThin hxy h hN hT (by simp)
    exact ⟨layer hd.2 (by simp), layer hd.1.2 (by simp), layer hd.1.1 (by simp)⟩

/-- The passage of a dot keeps it on its facet. -/
theorem fits_dot_toggle {b a j : ℕ} (h : c < b ∨ b + a < c) :
    (Node.dot b a j).Fits N (S ∆ {c}) ↔ (Node.dot b a j).Fits N S := by
  have h₁ : b ∈ S ∆ {c} ↔ b ∈ S := mem_toggle_iff (by omega)
  have h₂ : b + a ∈ S ∆ {c} ↔ b + a ∈ S := mem_toggle_iff (by omega)
  have h₃ : (∀ x, b < x → x < b + a → x ∉ S ∆ {c}) ↔ ∀ x, b < x → x < b + a → x ∉ S :=
    forall₃_congr fun x _ _ => not_congr (mem_toggle_iff (by omega))
  simp only [Node.Fits, h₁, h₂, h₃]

end Layers

/-- The two sides of a move are parts of foams together. -/
theorem Move.isLayer_iff (h : Move O A B) (hA : IsPath x A y) (hB : IsPath x B y)
    (hx : IsLevel N n O x) : (∀ l ∈ A, IsLayer N n O l) ↔ ∀ l ∈ B, IsLayer N n O l := by
  cases h with
  | exchange u q v g h => simpa using layers_exchange u q v g h
  | zigzagLeft u v c =>
    obtain ⟨rfl, -⟩ := hA
    simpa using (layers_zigzagLeft u v c).2 (by simpa [Node.dom] using hx)
  | zigzagRight u v c =>
    obtain ⟨rfl, -⟩ := hA
    simpa using (layers_zigzagRight u v c).2 (by simpa [Node.dom] using hx)
  | turnCup u v h => simpa using layers_turnCup u v h
  | turnCap u v h => simpa using layers_turnCap u v h
  | bigon u v hm h =>
    obtain ⟨rfl, -⟩ := hA
    simpa using (layers_bigon u v hm h).2 (by simpa [Node.dom] using hx)
  | @triple u v c d e m hd hm h =>
    have t := (layers_triple_left (N := N) (n := n) hm h).trans (layers_triple_right hm h).symm
    have b := fun (u' v' : List ℕ) (g : Node) =>
      isLayer_beside (N := N) (n := n) (O := O) (u := u) (u' := u') (v := v) (v' := v') (g := g)
    have b₁ := b [] [e] (.cross c d)
    have b₂ := b [d] [] (.cross c e)
    have b₃ := b [] [c] (.cross d e)
    have b₄ := b [c] [] (.cross d e)
    have b₅ := b [] [d] (.cross c e)
    have b₆ := b [e] [] (.cross c d)
    simp only [List.append_nil, List.nil_append, List.cons_append, Node.dom, openAt_cons,
      openAt_nil, toggle_comm] at b₁ b₂ b₃ b₄ b₅ b₆
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, b₁, b₂, b₃,
      b₄, b₅, b₆]
    exact ⟨fun ⟨⟨hu, h₁, hv⟩, ⟨_, h₂, _⟩, _, h₃, _⟩ =>
        have ⟨i₁, i₂, i₃⟩ := t.1 ⟨h₁, h₂, h₃⟩
        ⟨⟨hu, i₁, hv⟩, ⟨hu, i₂, hv⟩, hu, i₃, hv⟩,
      fun ⟨⟨hu, h₁, hv⟩, ⟨_, h₂, _⟩, _, h₃, _⟩ =>
        have ⟨i₁, i₂, i₃⟩ := t.2 ⟨h₁, h₂, h₃⟩
        ⟨⟨hu, i₁, hv⟩, ⟨hu, i₂, hv⟩, hu, i₃, hv⟩⟩
  | slideDot u v j h =>
    simp [IsLayer, fits_dot_toggle h, Node.dom, Node.cod]

/-! ### The foams of equivalent pictures -/

variable {k : Type u} [CommRing k]

/-- A move beside strands is an equality of foams if it is one without them. -/
theorem foamEq_of_beside {x₀ y₀ : List ℕ} (hx : x = u ++ x₀ ++ v) (h : IsPath x (beside u A v) y)
    (hA : IsPath x₀ A y₀) (hB : IsPath x₀ B y₀) (hl : IsLevel N n O x)
    (e : FoamEq k n (region 0 N (openAt O v)) (web N (openAt O v) x₀) (web N (openAt O v) y₀)
      (pictureCell k N (openAt O v) A) (pictureCell k N (openAt O v) B)) :
    FoamEq k n (region 0 N O) (web N O x) (web N O y) (pictureCell k N O (beside u A v))
      (pictureCell k N O (beside u B v)) := by
  subst hx
  obtain rfl := (hA.beside u v).right_unique h
  exact foamEq_beside hA hB u (isLevel_append.1 hl).2 e

/-- The crossing of a layer without the strands beside it. -/
theorem IsLayer.core {g : Node} (h : IsLayer N n O (u, g, v)) :
    IsLayer N n (openAt O v) ([], g, []) := by
  have := isLayer_beside (N := N) (n := n) (O := O) (u := u) (u' := []) (v := v) (v' := []) (g := g)
  simp only [List.append_nil, List.nil_append] at this
  exact (this.1 h).2.1

/-- **The two sides of a move are equal foams.** -/
theorem Move.foamEq (h : Move O A B) (hA : IsPath x A y) (hB : IsPath x B y)
    (hx : IsLevel N n O x) (hl : ∀ l ∈ A, IsLayer N n O l) :
    FoamEq k n (region 0 N O) (web N O x) (web N O y) (pictureCell k N O A)
      (pictureCell k N O B) := by
  have hl' := (h.isLayer_iff hA hB hx).1 hl
  cases h with
  | exchange u q v g h =>
    have l₁ := isLayer_beside (u := u) (u' := []) (v' := q ++ h.dom) (v := v) (g := g) (O := O)
      (N := N) (n := n)
    have l₂ := isLayer_beside (u := u) (u' := g.cod ++ q) (v' := []) (v := v) (g := h) (O := O)
      (N := N) (n := n)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.append_nil, List.nil_append, List.append_assoc] at hl l₁ l₂
    simpa using foamEq_of_beside (k := k) (u := u) (v := v)
      (A := [([], g, q ++ h.dom), (g.cod ++ q, h, [])])
      (B := [(g.dom ++ q, h, []), ([], g, q ++ h.cod)]) (x₀ := g.dom ++ q ++ h.dom)
      (y₀ := g.cod ++ q ++ h.cod) (by simpa using hA.1) (by simpa using hA) (by simp) (by simp) hx
      (foamEq_exchange q g h (l₁.1 hl.1).2.1 (l₂.1 hl.2).2.1)
  | zigzagLeft u v c =>
    obtain rfl : x = u ++ [c] ++ v := by simpa [Node.dom] using hA.1
    have e := foamEq_zigzagLeft (k := k) (isLevel_append.1 (isLevel_append.1 hx).1).2
    simpa using foamEq_of_beside (k := k) (u := u) (v := v)
      (A := [([], .cup c, [c]), ([c], .cap c, [])]) (B := []) (x₀ := [c]) (y₀ := [c]) rfl
      (by simpa using hA) (by simp [Node.dom, Node.cod]) rfl hx (by simpa [pictureCell] using e)
  | zigzagRight u v c =>
    obtain rfl : x = u ++ [c] ++ v := by simpa [Node.dom] using hA.1
    have e := foamEq_zigzagRight (k := k) (isLevel_append.1 (isLevel_append.1 hx).1).2
    simpa using foamEq_of_beside (k := k) (u := u) (v := v)
      (A := [([c], .cup c, []), ([], .cap c, [c])]) (B := []) (x₀ := [c]) (y₀ := [c]) rfl
      (by simpa using hA) (by simp [Node.dom, Node.cod]) rfl hx (by simpa [pictureCell] using e)
  | @turnCup u v c d h =>
    have e := foamEq_turnCup (k := k) (hl (u ++ [c], .cross c d, v) (by simp)).core
    simpa using foamEq_of_beside (k := k) (u := u) (v := v)
      (A := [([], .cup c, [d]), ([c], .cross c d, [])])
      (B := [([d], .cup c, []), ([], .cross d c, [c])]) (x₀ := [d]) (y₀ := [c, d, c])
      (by simpa [Node.dom] using hA.1) (by simpa using hA) (by simp [Node.dom, Node.cod])
      (by simp [Node.dom, Node.cod]) hx e
  | @turnCap u v c d h =>
    have e := foamEq_turnCap (k := k) (hl' (u ++ [c], .cross d c, v) (by simp)).core
    simpa using foamEq_of_beside (k := k) (u := u) (v := v)
      (A := [([], .cross c d, [c]), ([d], .cap c, [])])
      (B := [([c], .cross d c, []), ([], .cap c, [d])]) (x₀ := [c, d, c]) (y₀ := [d])
      (by simpa [Node.dom] using hA.1) (by simpa using hA) (by simp [Node.dom, Node.cod])
      (by simp [Node.dom, Node.cod]) hx e
  | @bigon u v c d m hm h =>
    have hs : c < m ∧ m < d ∨ d < m ∧ m < c := by
      simp only [Separates, List.mem_cons, List.not_mem_nil, or_false, not_or, exists_eq_or_imp,
        exists_eq_left] at h
      omega
    have e := foamEq_bigon (k := k) (hl (u, .cross c d, v) (by simp)).core hm hs
    simpa using foamEq_of_beside (k := k) (u := u) (v := v)
      (A := [([], .cross c d, []), ([], .cross d c, [])]) (B := []) (x₀ := [c, d]) (y₀ := [c, d])
      (by simpa [Node.dom] using hA.1) (by simpa using hA) (by simp [Node.dom, Node.cod]) rfl hx
      (by simpa [pictureCell] using e)
  | @triple u v c d e m hd hm h =>
    have b := fun (u' v' : List ℕ) (g : Node) =>
      isLayer_beside (N := N) (n := n) (O := O) (u := u) (u' := u') (v := v) (v' := v') (g := g)
    have b₁ := b [] [e] (.cross c d)
    have b₂ := b [d] [] (.cross c e)
    have b₃ := b [] [c] (.cross d e)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.append_nil, List.nil_append, List.cons_append] at hl b₁ b₂ b₃
    obtain ⟨-, hN, hT⟩ := (layers_triple_left hm h).1
      ⟨(b₁.1 hl.1).2.1, (b₂.1 hl.2.1).2.1, (b₃.1 hl.2.2).2.1⟩
    simpa using foamEq_of_beside (k := k) (u := u) (v := v)
      (A := [([], .cross c d, [e]), ([d], .cross c e, []), ([], .cross d e, [c])])
      (B := [([c], .cross d e, []), ([], .cross c e, [d]), ([e], .cross c d, [])])
      (x₀ := [c, d, e]) (y₀ := [e, d, c]) (by simpa [Node.dom] using hA.1) (by simpa using hA)
      (by simp [Node.dom, Node.cod]) (by simp [Node.dom, Node.cod]) hx
      (foamEq_triple hm h hd hN hT)
  | @slideDot u v b a c j h =>
    obtain rfl : x = u ++ [c] ++ v := by simpa [Node.dom] using hA.1
    have hd := (hl (u ++ [c], .dot b a j, v) (by simp)).2.2
    have e := foamEq_slideDot (k := k) j (isLevel_append.1 (isLevel_append.1 hx).1).2 hd h
    simpa using foamEq_of_beside (k := k) (u := u) (v := v) (A := [([c], .dot b a j, [])])
      (B := [([], .dot b a j, [c])]) (x₀ := [c]) (y₀ := [c]) rfl (by simpa using hA)
      (by simp [Node.dom, Node.cod]) (by simp [Node.dom, Node.cod]) hx e

/-- A picture that starts at a level of a foam ends at one. -/
theorem IsPath.isLevel (h : IsPath x D y) (hx : IsLevel N n O x) (hD : ∀ l ∈ D, IsLayer N n O l) :
    IsLevel N n O y := by
  induction D generalizing x with
  | nil => exact h ▸ hx
  | cons l D ih => exact ih h.2 (hD l (by simp)).2.1 fun l' hl' => hD l' (by simp [hl'])

/-- A move inside a picture, between the words where it begins and ends. -/
theorem Step.exists_move (h : Step O x y D E) : ∃ P A B S x₁ y₁, Move O A B ∧ D = P ++ A ++ S ∧
    E = P ++ B ++ S ∧ IsPath x P x₁ ∧ IsPath x₁ A y₁ ∧ IsPath x₁ B y₁ ∧ IsPath y₁ S y := by
  obtain ⟨hD, hE, P, A, B, S, hm, rfl, rfl⟩ := h
  obtain ⟨y₁, hPA, hS⟩ := isPath_append.1 hD
  obtain ⟨x₁, hP, hA⟩ := isPath_append.1 hPA
  obtain ⟨y₂, hPB, hS'⟩ := isPath_append.1 hE
  obtain ⟨x₂, hP', hB⟩ := isPath_append.1 hPB
  obtain rfl := hP.right_unique hP'
  obtain rfl := hS.left_unique hS'
  exact ⟨P, A, B, S, x₁, y₁, hm, rfl, rfl, hP, hA, hB, hS⟩

/-- A move keeps the labels at most `n`. -/
theorem Step.isLayer_iff (h : Step O x y D E) (hx : IsLevel N n O x) :
    (∀ l ∈ D, IsLayer N n O l) ↔ ∀ l ∈ E, IsLayer N n O l := by
  obtain ⟨P, A, B, S, x₁, y₁, hm, rfl, rfl, hP, hA, hB, -⟩ := h.exists_move
  simp only [List.mem_append, or_imp, forall_and]
  refine and_congr_left' (and_congr_right fun h' => ?_)
  exact hm.isLayer_iff hA hB (hP.isLevel hx h')

/-- A move does not change the foam. -/
theorem Step.foamEq (h : Step O x y D E) (hx : IsLevel N n O x) (hD : ∀ l ∈ D, IsLayer N n O l) :
    FoamEq k n (region 0 N O) (web N O x) (web N O y) (pictureCell k N O D)
      (pictureCell k N O E) := by
  obtain ⟨P, A, B, S, x₁, y₁, hm, rfl, rfl, hP, hA, hB, hS⟩ := h.exists_move
  simp only [List.mem_append, or_imp, forall_and] at hD
  have e := hm.foamEq (k := k) hA hB (hP.isLevel hx hD.1.1) hD.1.2
  simp only [pictureCell_append]
  exact (FoamEq.mul_left (pictureCell_mem hP hD.1.1) e).mul_right (pictureCell_mem hS hD.2)

/-- Equivalent pictures have labels at most `n` together. -/
theorem Equivalent.isLayer_iff (h : Equivalent O x y D E) (hx : IsLevel N n O x) :
    (∀ l ∈ D, IsLayer N n O l) ↔ ∀ l ∈ E, IsLayer N n O l := by
  induction h with
  | rel D E h => exact h.isLayer_iff hx
  | refl D => rfl
  | symm D E _ ih => exact ih.symm
  | trans D E F _ _ ih ih' => exact ih.trans ih'

/-- **Equivalent pictures of seams are equal foams.** -/
theorem Equivalent.foamEq (h : Equivalent O x y D E) (hx : IsLevel N n O x)
    (hD : ∀ l ∈ D, IsLayer N n O l) :
    FoamEq k n (region 0 N O) (web N O x) (web N O y) (pictureCell k N O D)
      (pictureCell k N O E) := by
  induction h with
  | rel D E h => exact h.foamEq hx hD
  | refl D => rfl
  | symm D E h ih => exact (ih ((Equivalent.isLayer_iff h hx).2 hD)).symm
  | trans D E F h _ ih ih' => exact (ih hD).trans (ih' ((Equivalent.isLayer_iff h hx).1 hD))

end FoamCat.SpaceFoam
