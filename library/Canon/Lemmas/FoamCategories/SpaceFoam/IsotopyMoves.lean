/-
The relations of isotopy as moves of pictures of seams.
-/
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.FoamCategories.SpaceFoam.Slides

/-!
# The relations of isotopy as moves of pictures of seams

## Main results

* `FoamCat.SpaceFoam.isMove_of_isotopyRel`: both sides of a relation of `FoamCat.isotopyRel` are
  foams of equivalent pictures.
-/

universe u

open PresentedBicategory

namespace FoamCat.SpaceFoam

variable {n : ℕ} {k : Type u} [CommRing k] {O : Finset ℕ} {x y l : List ℕ}

/-- The combination `ρ` of foams between the webs `X` and `Y` on the labels `l` is zero or the
difference of the foams of two equivalent pictures. -/
def IsMove (n : ℕ) (l : List ℕ) (X Y : List WebStep) (ρ : FoamCell k) : Prop :=
  ρ = 0 ∨ ∃ D E, IsPath (cutWord n l X) D (cutWord n l Y) ∧
    (∀ t ∈ D, IsLayer l.sum n (openCuts 0 l) t) ∧
    Equivalent (openCuts 0 l) (cutWord n l X) (cutWord n l Y) D E ∧
    ρ = pictureCell k l.sum (openCuts 0 l) D - pictureCell k l.sum (openCuts 0 l) E

variable {X Y : List WebStep}

/-- The difference of two diagrams whose pictures are equivalent. -/
theorem isMove_of_diagrams [Nontrivial k] {ρ : FoamCell k}
    {d e : List (PresentedBicategory.Layer WebStep FoamGen)} (hl : IsLegal n l)
    (hX : wordAct (webAct n) X (some l) ≠ none)
    (hρ : ρ = (d.map (FreeAlgebra.ι k)).prod - (e.map (FreeAlgebra.ι k)).prod)
    (hc : ρ ∈ foamCells k n (some l) X Y)
    (h : IsPath (cutWord n l X) (pictureOf n l d) (cutWord n l Y) →
      IsPath (cutWord n l X) (pictureOf n l e) (cutWord n l Y) →
      (∀ t ∈ pictureOf n l d, ∀ k, t.2.1 ≠ .cross k k) →
      Equivalent (openCuts 0 l) (cutWord n l X) (cutWord n l Y) (pictureOf n l d)
        (pictureOf n l e)) :
    IsMove n l X Y ρ := by
  by_cases hde : d = e
  · exact .inl (by rw [hρ, hde, sub_self])
  · rw [hρ] at hc
    have key := fun w hw => monomialCoeff_eq_zero_of_mem_cells (w := w) hw hc
    have hd : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) X Y d := by
      classical
      by_contra hd
      simpa [monomialCoeff_prod, Ne.symm hde] using key d hd
    have he : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) X Y e := by
      classical
      by_contra he
      simpa [monomialCoeff_prod, hde] using key e he
    obtain ⟨d₁, d₂, d₃⟩ := pictureCell_pictureOf (k := k) hl hX hd
    obtain ⟨e₁, e₂, -⟩ := pictureCell_pictureOf (k := k) hl hX he
    exact .inr ⟨_, _, d₂, d₃, h d₂ e₂ fun t ht k hk => by
      have := (d₃ t ht).2.2
      rw [hk] at this
      exact this.2.2 rfl, by rw [hρ, d₁, e₁]⟩

/-- A crossing turned upside down. -/
theorem equivalent_upsideDown_of_isPath {u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅ : List ℕ} {k l : ℕ}
    (h : k ≠ l) (hx : x.length = 2) (h₁ : u₁.length = 0) (h₂ : u₂.length = 1) (h₃ : u₃.length = 2)
    (h₄ : u₄.length = 3) (h₅ : u₅.length = 2)
    (hP : IsPath x [(u₁, .cup l, v₁), (u₂, .cup k, v₂), (u₃, .cross k l, v₃), (u₄, .cap k, v₄),
      (u₅, .cap l, v₅)] y) :
    Equivalent O x y [(u₁, .cup l, v₁), (u₂, .cup k, v₂), (u₃, .cross k l, v₃), (u₄, .cap k, v₄),
      (u₅, .cap l, v₅)] [([], .cross k l, [])] := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hx
  obtain rfl := List.length_eq_zero_iff.1 h₁
  obtain ⟨c₁, rfl⟩ := List.length_eq_one_iff.1 h₂
  obtain ⟨c₂, c₃, rfl⟩ := List.length_eq_two.1 h₃
  obtain ⟨c₄, c₅, c₆, rfl⟩ := List.length_eq_three.1 h₄
  obtain ⟨c₇, c₈, rfl⟩ := List.length_eq_two.1 h₅
  simp only [isPath_cons, isPath_nil, Node.dom, Node.cod, List.nil_append, List.cons_append,
    List.append_nil] at hP
  obtain ⟨rfl, e₂, e₃, e₄, e₅, rfl⟩ := hP
  simp only [List.cons.injEq] at e₂
  obtain ⟨rfl, rfl⟩ := e₂
  simp only [List.cons.injEq, true_and] at e₃
  obtain ⟨rfl, rfl, rfl⟩ := e₃
  simp only [List.cons.injEq, true_and] at e₄
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e₄
  simp only [List.cons.injEq, true_and] at e₅
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e₅
  exact equivalent_upsideDown h

/-- A crossing turned upside down. -/
theorem equivalent_upsideDown'_of_isPath {u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅ : List ℕ} {k l : ℕ}
    (h : k ≠ l) (hx : x.length = 2) (h₁ : u₁.length = 2) (h₂ : u₂.length = 3) (h₃ : u₃.length = 2)
    (h₄ : u₄.length = 1) (h₅ : u₅.length = 0)
    (hP : IsPath x [(u₁, .cup k, v₁), (u₂, .cup l, v₂), (u₃, .cross k l, v₃), (u₄, .cap l, v₄),
      (u₅, .cap k, v₅)] y) :
    Equivalent O x y [(u₁, .cup k, v₁), (u₂, .cup l, v₂), (u₃, .cross k l, v₃), (u₄, .cap l, v₄),
      (u₅, .cap k, v₅)] [([], .cross k l, [])] := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hx
  obtain ⟨c₇, c₈, rfl⟩ := List.length_eq_two.1 h₁
  obtain ⟨c₄, c₅, c₆, rfl⟩ := List.length_eq_three.1 h₂
  obtain ⟨c₂, c₃, rfl⟩ := List.length_eq_two.1 h₃
  obtain ⟨c₁, rfl⟩ := List.length_eq_one_iff.1 h₄
  obtain rfl := List.length_eq_zero_iff.1 h₅
  simp only [isPath_cons, isPath_nil, Node.dom, Node.cod, List.nil_append, List.cons_append,
    List.append_nil] at hP
  obtain ⟨e₁, e₂, e₃, e₄, e₅, rfl⟩ := hP
  simp only [List.cons.injEq] at e₁
  obtain ⟨rfl, rfl, rfl⟩ := e₁
  simp only [List.cons.injEq] at e₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e₂
  simp only [List.cons.injEq, true_and] at e₃
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e₃
  simp only [List.cons.injEq, true_and] at e₄
  obtain ⟨rfl, rfl, rfl⟩ := e₄
  simp only [List.cons.injEq, true_and] at e₅
  obtain ⟨rfl, rfl⟩ := e₅
  exact equivalent_upsideDown' h

/-- The layers of a piece placed in a web. -/
def layersOf (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ) (v : List WebStep) :
    List (PresentedBicategory.Layer WebStep FoamGen) :=
  if 0 ∈ π.labels then [] else [(u, ⟨eraseZeros L, π, eraseZeros R⟩, v)]

/-- A placed piece is a product of generating foams. -/
theorem placed_eq (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ) (v : List WebStep) :
    placed k u L π R v = ((layersOf u L π R v).map (FreeAlgebra.ι k)).prod := by
  unfold placed pieceCell layersOf
  split_ifs <;> simp

/-- Two pieces which cancel. -/
theorem isMove_zigzag [Nontrivial k] {L L' R R' : List ℕ} {π π' : FoamPiece}
    {u v u' v' : List WebStep} (hl : IsLegal n l) (hX : wordAct (webAct n) X (some l) ≠ none)
    (hc : placed k u L π R v * placed k u' L' π' R' v' - 1 ∈ foamCells k n (some l) X Y)
    (h₀ : 0 ∈ π.labels ↔ 0 ∈ π'.labels)
    (h : 0 ∉ π.labels → ∃ c, nodeOf ⟨eraseZeros L, π, eraseZeros R⟩ = .cup c ∧
      nodeOf ⟨eraseZeros L', π', eraseZeros R'⟩ = .cap c ∧
        (u'.length = u.length + 1 ∨ u.length = u'.length + 1)) :
    IsMove n l X Y (placed k u L π R v * placed k u' L' π' R' v' - 1) := by
  refine isMove_of_diagrams (d := layersOf u L π R v ++ layersOf u' L' π' R' v') (e := []) hl hX
    (by simp [placed_eq]) hc fun hP _ _ => ?_
  by_cases h0 : 0 ∈ π.labels
  · simpa [layersOf, h0, h₀.1 h0, pictureOf] using .refl _
  · obtain ⟨c, h₁, h₂, h₃⟩ := h h0
    simp only [layersOf, h0, mt h₀.2 h0, pictureOf, if_false, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, h₁, h₂] at hP ⊢
    exact equivalent_zigzag hP (by simpa [length_cutWord] using h₃)

/-- The two mates of a seam crossing. -/
theorem isMove_mates [Nontrivial k] {L R : List ℕ} {a b c : ℕ} {ρ : FoamCell k} (hl : IsLegal n l)
    (hX : wordAct (webAct n) X (some l) ≠ none) (hc : ρ ∈ foamCells k n (some l) X Y)
    (h : X = mergeRight L a b c ∧ ρ = mergeAssoc k L a b c R - mergeAssocAlt k L a b c R ∨
      X = mergeLeft L a b c ∧ ρ = mergeCoassoc k L a b c R - mergeCoassocAlt k L a b c R) :
    IsMove n l X Y ρ := by
  have hs (a : ℕ) : (eraseZeros (L ++ [a])).sum = (eraseZeros L).sum + a := by
    by_cases ha : a = 0 <;> simp [eraseZeros, ha]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  on_goal 1 =>
    refine isMove_of_diagrams (d := layersOf [] L (.cup (a + b) c) R (mergeRight L a b c) ++
        (layersOf (mergeWord L (a + b) c) L (.cup a b) (c :: R)
          (splitWord L (a + b) c ++ mergeRight L a b c) ++
        (layersOf (mergeLeft L a b c) L (.assoc a b c) R (mergeRight L a b c) ++
        (layersOf (mergeLeft L a b c ++ splitWord (L ++ [a]) b c) L (.unzip a (b + c)) R
          (mergeWord (L ++ [a]) b c) ++
        layersOf (mergeLeft L a b c) (L ++ [a]) (.unzip b c) R []))))
      (e := layersOf (mergeRight L a b c) L (.zip a b) (c :: R) [] ++
        (layersOf (mergeRight L a b c ++ splitWord L a b) L (.zip (a + b) c) R (mergeWord L a b) ++
        (layersOf (mergeRight L a b c) L (.assoc a b c) R (mergeLeft L a b c) ++
        (layersOf (mergeWord L a (b + c)) (L ++ [a]) (.cap b c) R
          (splitWord L a (b + c) ++ mergeLeft L a b c) ++
        layersOf [] L (.cap a (b + c)) R (mergeLeft L a b c)))))
      hl hX (by simp [h, mergeAssoc, mergeAssocAlt, placed_eq, mul_assoc]) hc fun hP hQ _ => ?_
  on_goal 2 =>
    refine isMove_of_diagrams (d := layersOf [] L (.cup a (b + c)) R (mergeLeft L a b c) ++
        (layersOf (mergeWord L a (b + c)) (L ++ [a]) (.cup b c) R
          (splitWord L a (b + c) ++ mergeLeft L a b c) ++
        (layersOf (mergeRight L a b c) L (.coassoc a b c) R (mergeLeft L a b c) ++
        (layersOf (mergeRight L a b c ++ splitWord L a b) L (.unzip (a + b) c) R
          (mergeWord L a b) ++
        layersOf (mergeRight L a b c) L (.unzip a b) (c :: R) []))))
      (e := layersOf (mergeLeft L a b c) (L ++ [a]) (.zip b c) R [] ++
        (layersOf (mergeLeft L a b c ++ splitWord (L ++ [a]) b c) L (.zip a (b + c)) R
          (mergeWord (L ++ [a]) b c) ++
        (layersOf (mergeLeft L a b c) L (.coassoc a b c) R (mergeRight L a b c) ++
        (layersOf (mergeWord L (a + b) c) L (.cap a b) (c :: R)
          (splitWord L (a + b) c ++ mergeRight L a b c) ++
        layersOf [] L (.cap (a + b) c) R (mergeRight L a b c)))))
      hl hX (by simp [h, mergeCoassoc, mergeCoassocAlt, placed_eq, mul_assoc]) hc fun hP hQ _ => ?_
  all_goals
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
      simp only [layersOf, FoamPiece.labels, List.mem_cons, List.not_mem_nil, or_false,
        eq_comm (a := 0), Nat.add_eq_zero_iff, ha, hb, hc, and_self, or_self,
        or_true, if_true, if_false, List.cons_append, List.nil_append, pictureOf_cons, nodeOf,
        hs, ← Nat.add_assoc, Nat.add_zero, Nat.zero_add] at hP hQ ⊢
    on_goal 8 =>
      refine (equivalent_upsideDown_of_isPath (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hP).trans
        (equivalent_upsideDown'_of_isPath (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hQ).symm
    on_goal 7 => refine (equivalent_zigzag hP (.inl ?_)).trans (equivalent_zigzag hQ (.inr ?_)).symm
    on_goal 6 => refine (equivalent_zigzag hP (.inl ?_)).trans (equivalent_zigzag hQ (.inr ?_)).symm
    on_goal 4 => refine (equivalent_zigzag hP (.inl ?_)).trans (equivalent_zigzag hQ (.inr ?_)).symm
    any_goals exact .refl _
    all_goals simp [length_cutWord, mergeLeft, mergeRight, mergeWord, splitWord, *]

/-- An exchange of heights and its inverse cancel. -/
theorem isMove_interchange [Nontrivial k] {L M R : List ℕ} {u v : Vertex} {g g' : FoamGen}
    (hg : nodeOf g = .cross (vertexCut L.sum u) (vertexCut (L.sum + u.input.sum + M.sum) v) ∧
        nodeOf g' = .cross (vertexCut (L.sum + u.input.sum + M.sum) v) (vertexCut L.sum u) ∨
      nodeOf g' = .cross (vertexCut L.sum u) (vertexCut (L.sum + u.input.sum + M.sum) v) ∧
        nodeOf g = .cross (vertexCut (L.sum + u.input.sum + M.sum) v) (vertexCut L.sum u))
    (hu : u.Fits n) (hv : v.Fits n) (hl : IsLegal n l)
    (hle : l = L ++ (u.input ++ M ++ v.input) ++ R) (hX : wordAct (webAct n) X (some l) ≠ none)
    (hc : FreeAlgebra.ι k ([], g, []) * FreeAlgebra.ι k ([], g', []) - 1 ∈
      foamCells k n (some l) X Y) :
    IsMove n l X Y (FreeAlgebra.ι k (([], g, []) : PresentedBicategory.Layer WebStep FoamGen) *
      FreeAlgebra.ι k ([], g', []) - 1) := by
  refine isMove_of_diagrams (d := [([], g, []), ([], g', [])]) (e := []) hl hX (by simp) hc
    fun hP hQ _ => ?_
  have hm : L.sum + u.input.sum ∈ openCuts 0 l := by
    subst hle
    simpa using mem_openCuts (A := L ++ u.input) (B := M ++ v.input ++ R)
      (by simp [Vertex.input_ne_nil]) (by simp [Vertex.input_ne_nil]) 0
  have h₁ : vertexCut L.sum u < L.sum + u.input.sum := by
    cases u <;> simp [Vertex.Fits, Vertex.input, vertexCut] at hu ⊢ <;> omega
  have h₂ : L.sum + u.input.sum < vertexCut (L.sum + u.input.sum + M.sum) v := by
    cases v <;> simp [Vertex.Fits, vertexCut] at hv ⊢ <;> omega
  rw [pictureOf_cons, pictureOf_cons] at hP ⊢
  rcases hg with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  all_goals
    simp only [e₁, e₂] at hP ⊢
    exact .of_move (.bigon [] [] hm ⟨by simp; omega, by simp; omega, by simp; omega⟩) hP hQ

/-- **The relations of isotopy are moves.** -/
theorem isMove_of_isotopyRel [Nontrivial k] {ρ : FoamCell k} (hl : IsLegal n l)
    (hX : wordAct (webAct n) X (some l) ≠ none) (h : ρ ∈ isotopyRel k n (some l) X Y)
    (hc : ρ ∈ foamCells k n (some l) X Y) : IsMove n l X Y ρ := by
  by_cases hXY : wordAct (webAct n) X (some l) = wordAct (webAct n) Y (some l)
  swap
  · exact .inl (eq_zero_of_mem_cells_of_wordAct_ne hc hXY)
  obtain ⟨t, hX'⟩ := Option.ne_none_iff_exists'.1 hX
  have hY' := hXY.symm.trans hX'
  rcases h with ⟨L, a, b, R, ho, rfl, rfl, h⟩ | ⟨L, a, b, R, ho, rfl, rfl, h⟩ |
    ⟨L, u, M, v, R, ho, h⟩ | ⟨L, w, M, π, R, ho, rfl, rfl, rfl⟩ |
    ⟨L, π, M, w, R, ho, rfl, rfl, rfl⟩ | ⟨L, a, b, c, R, ho, h⟩
  · rcases h with rfl | rfl
    all_goals
      refine isMove_zigzag hl hX hc Iff.rfl fun h => ⟨_, rfl, rfl, ?_⟩
      simp only [FoamPiece.labels, List.mem_cons, List.not_mem_nil, or_false] at h
      simp [mergeWord, eq_comm (b := 0), h]
  · rcases h with rfl | rfl
    all_goals
      refine isMove_zigzag hl hX hc Iff.rfl fun h => ⟨_, rfl, rfl, ?_⟩
      simp only [FoamPiece.labels, List.mem_cons, List.not_mem_nil, or_false] at h
      simp [splitWord, eq_comm (b := 0), h]
  · obtain rfl := Option.some.inj ho
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨p, hp, -⟩ := (FoamPiece.interchange u M v).exists_local (A := L) (B := R) hX'
      obtain ⟨hv, hu⟩ := Vertex.fits_of_acts (v := v) (A := u.input ++ M) (B := []) (l := u.step 0)
        (by simpa [FoamPiece.bottom, FoamPiece.source] using hp)
      exact isMove_interchange (.inl ⟨rfl, rfl⟩)
        (u.fits_of_act (A := []) (B := M ++ v.output) (by simpa using hu)).1 hv hl rfl hX hc
    · obtain ⟨p, hp, -⟩ := (FoamPiece.interchangeInv u M v).exists_local (A := L) (B := R) hX'
      obtain ⟨hu, hv⟩ := Vertex.fits_of_acts (v := u) (A := []) (B := M ++ v.input)
        (l := v.step (u.output ++ M).length)
        (by simpa [FoamPiece.bottom, FoamPiece.source] using hp)
      exact isMove_interchange (.inr ⟨rfl, rfl⟩) hu
        (v.fits_of_act (A := u.output ++ M) (B := []) (by simpa using hv)).1 hl rfl hX hc
  · obtain ⟨d, hd, hdl, hdp⟩ := exists_slideLeftVertex (k := k) (n := n) L w M R π.top π.source
    obtain ⟨e, he, hel, hep⟩ := exists_slideLeftVertex (k := k) (n := n) L w M R π.bottom π.source
    obtain rfl := Option.some.inj ho
    refine isMove_of_diagrams (d := ([w.step L.length], ⟨L ++ w.input ++ M, π, R⟩, []) :: d)
      (e := e ++ [([], ⟨L ++ w.output ++ M, π, R⟩, [w.step L.length])]) hl hX
      (by simp [hd, he]) hc fun hP hQ hg => ?_
    rw [pictureOf_cons] at hP hg ⊢
    rw [pictureOf_append] at hQ ⊢
    have hO := mem_openCuts (A := L ++ w.input ++ M) (B := π.source ++ R)
      (by simp [Vertex.input_ne_nil]) (by simp [FoamPiece.source_ne_nil]) 0
    exact equivalent_slideLeft hX' hY' (hg _ List.mem_cons_self) (by simpa using hO)
      rfl hP hQ (length_cutWord _) (hdp _) (hep _) ((length_pictureOf d).trans hdl)
      ((length_pictureOf e).trans hel)
  · obtain rfl := Option.some.inj ho
    obtain ⟨r, hr, -⟩ := exists_of_wordAct_cons hX'
    obtain ⟨p, hp, -⟩ := π.exists_local (A := L) (B := M ++ w.input ++ R) (by simpa using hr)
    obtain ⟨r, hr, ht⟩ := exists_of_wordAct_append hY'
    obtain ⟨-, rfl⟩ := w.fits_of_act (A := L ++ π.source ++ M) (B := R)
      (by simpa [Nat.add_assoc] using hr)
    obtain ⟨q, hq, -⟩ := π.exists_local_top (A := L) (B := M ++ w.output ++ R) (by simpa using ht)
    obtain ⟨d, hd, hdl, hdp⟩ := exists_slideRightVertex (k := k) (n := n) L M w R hq
    obtain ⟨e, he, hel, hep⟩ := exists_slideRightVertex (k := k) (n := n) L M w R hp
    refine isMove_of_diagrams (d := ([_], ⟨L, π, M ++ w.input ++ R⟩, []) :: d)
      (e := e ++ [([], ⟨L, π, M ++ w.output ++ R⟩, [_])]) hl hX
      (by simp [hd, he]; rfl) hc fun hP hQ hg => ?_
    rw [pictureOf_cons] at hP hg ⊢
    rw [pictureOf_append] at hQ ⊢
    have hO := mem_openCuts (A := L ++ π.source) (B := M ++ w.input ++ R)
      (by simp [FoamPiece.source_ne_nil]) (by simp [Vertex.input_ne_nil]) 0
    exact equivalent_slideRight hX' hY' (hg _ List.mem_cons_self) (by simpa using hO)
      rfl hP hQ (length_cutWord _) (hdp _) (hep _) ((length_pictureOf d).trans hdl)
      ((length_pictureOf e).trans hel)
  · exact isMove_mates (L := L) (R := R) hl hX hc
      (h.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩)

end FoamCat.SpaceFoam
