/-
The flat pentagon of G2 webs is not reduced.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.FewVertices
import Canon.Lemmas.FurtherTheory.G2Spider.Subcategory
import Canon.Lemmas.Skein.Spider.G2.Assembly
import Canon.Lemmas.Skein.Spider.G2.Hexagon

/-!
# The flat pentagon is not reduced

The pentagon with one double leg is flat.  With its double leg written by single strands it is a
hexagon up to webs with fewer vertices, and the hexagon is non-elliptic.

* `FurtherTheory.G2Spider.flatPentagon_notMem`: it is no combination of webs with fewer vertices.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory Skein.G2Layers

variable {K : Type u} [CommRing K]

/-- The layers of an atom with the vertex of a fork on the right of the strand. -/
def cornerAtom : ℕ × Atom → List G2Layers.Layer
  | (i, .fork) => [(i + 1, .vertex ()), (i, .cap ())]
  | (i, a) => a.layers i

/-- The layers of atoms with the vertices of forks on the right. -/
def cornerExpand (l : List (ℕ × Atom)) : List G2Layers.Layer :=
  l.flatMap cornerAtom

/-- Forks may be drawn on either side. -/
theorem cornerExpand_iso : ∀ {n m : ℕ} {l : List (ℕ × Atom)}, exec n (expand l) = some m →
    Iso n (cornerExpand l) (expand l)
  | _, _, [], _ => .refl _ _
  | n, m, (i, a) :: l, h => by
    have h' : exec n (a.layers i ++ expand l) = some m := h
    rw [exec_append] at h'
    obtain ⟨t, ht, hl⟩ := Option.bind_eq_some_iff.1 h'
    refine Iso.trans (Iso.append_right (b := a.layers i) ?_ _)
      ((cornerExpand_iso hl).append_left ht)
    cases a with
    | fork =>
      have hi : i + 1 ≤ n := by
        obtain ⟨r, hr, hc⟩ := Option.bind_eq_some_iff.1 ht
        obtain ⟨r', hr', -⟩ := Option.bind_eq_some_iff.1 hc
        have h₁ := (act_eq_some.1 hr).2
        have h₂ := (act_eq_some.1 hr').1
        simp [Piece.dom, Piece.cod] at h₁ h₂
        omega
      have e := (fork_iso.beside (i := i) hi).symm
      rwa [shift_fork] at e
    | cup => exact .refl _ _
    | cap => exact .refl _ _

/-- A face of single strands with `n` corners in a row. -/
def row (n : ℕ) : List (ℕ × Atom) :=
  (0, .cup) :: (List.range n).map (fun i => (i, .fork)) ++ [(n, .cap)]

/-- Two lists of atoms that are rewritten into one are isotopic. -/
theorem iso_of_meet {n : ℕ} {l l' m : List (ℕ × Atom)} (rs rs' : List (ℕ × Rewrite))
    (h : rewrite n l rs = some m) (h' : rewrite n l' rs' = some m) :
    Iso n (expand l) (expand l') :=
  (iso_of_rewrite rs h).trans (iso_of_rewrite rs' h').symm

/-- The pictures of the pentagon and of the hexagon with all corners in a row. -/
theorem polygon_iso_row (m : Fin 2) :
    Iso 0 (slicesOf (polygonLayers (m.1 + 3))) (expand (row (m.1 + 5))) := by
  have h₀ : Iso 0 [(0, .vertex ()), (3, .vertex ())]
      (expand [(0, .cup), (0, .fork), (3, .cup), (3, .fork)]) :=
    (cup_fork_vert.symm.append_right _).trans
      ((cup_fork_vert.symm.shift 3 0).append_left (n := 0) (m := 3) rfl)
  fin_cases m
  · refine (h₀.append_right _).trans ((Iso.append_left (m := 6) rfl (cornerExpand_iso
      (l := [(2, .cap), (1, .fork), (2, .fork), (3, .fork), (4, .cap)]) (m := 5) rfl)).trans ?_)
    exact iso_of_meet (l := [(0, .cup), (0, .fork), (3, .cup), (3, .fork), (2, .cap), (1, .fork),
      (2, .fork), (3, .fork), (4, .cap)]) (l' := row 5)
      [(2, .slide), (3, .swap), (2, .slide), (2, .swap)] [(5, .slide), (4, .swap), (3, .swap)]
      rfl rfl
  · refine (h₀.append_right _).trans ((Iso.append_left (m := 6) rfl (cornerExpand_iso
      (l := [(2, .cap), (1, .fork), (2, .fork), (3, .fork), (4, .fork), (5, .cap)])
        (m := 6) rfl)).trans ?_)
    exact iso_of_meet (l := [(0, .cup), (0, .fork), (3, .cup), (3, .fork), (2, .cap), (1, .fork),
      (2, .fork), (3, .fork), (4, .fork), (5, .cap)]) (l' := row 6)
      [(2, .slide), (3, .swap), (2, .slide), (2, .swap)]
      [(6, .slide), (5, .swap), (4, .swap), (3, .swap)] rfl rfl

/-- The legs of the flat pentagon. -/
abbrev flatLegs : List Strand :=
  [Strand.single, Strand.single, Strand.double, Strand.single, Strand.single]

/-- The flat pentagon below its double corner. -/
abbrev flatBelow : List (ℕ × Atom) :=
  [(0, .cup), (0, .fork), (1, .fork), (3, .cup), (5, .cup)]

/-- The flat pentagon above its double corner. -/
abbrev flatAbove : List (ℕ × Atom) :=
  [(2, .cap), (4, .fork), (5, .fork), (6, .cap)]

/-- The flat pentagon by single strands. -/
theorem retract_flat (v : Kˣ) (a b k : K) :
    retract v a b k (layerProd K (faceLayers flatLegs)) =
      sliceDiagram 0 (cornerExpand flatBelow) * idem a b k 4 2 *
        sliceDiagram 8 (cornerExpand flatAbove) := by
  rw [retract_layerProd]
  simp only [faceLayers, cornerLayers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  show whisk K [] [] (layer K [] (.cup ()) []) *
    (whisk K (strands 1) (strands 1) (layer K [] (.vertex ()) []) *
      (whisk K [] (strands 3) (layer K [] (.cap ()) []) *
        (whisk K (strands 2) (strands 1) (layer K [] (.vertex ()) []) *
          (whisk K (strands 1) (strands 3) (layer K [] (.cap ()) []) *
            (whisk K (strands 3) (strands 1) (sliceDiagram 0 besideAbove * idem a b k 1 1) *
              (whisk K (strands 2) (strands 4) (layer K [] (.cap ()) []) *
                (whisk K (strands 5) (strands 1) (layer K [] (.vertex ()) []) *
                  (whisk K (strands 4) (strands 3) (layer K [] (.cap ()) []) *
                    (whisk K (strands 6) (strands 1) (layer K [] (.vertex ()) []) *
                      (whisk K (strands 5) (strands 3) (layer K [] (.cap ()) []) *
                        whisk K (strands 6) [] (layer K [] (.cap ()) []))))))))))) = _
  rw [map_mul, whisk_idem, whisk_sliceDiagram (n := 0) (m := 4) rfl]
  simp [sliceDiagram, layersOf, layerProd, layer, PlanarWebSignature.shift, mul_assoc,
    List.replicate, Piece.dom, Piece.cod, whisk_ι, cornerExpand, cornerAtom, Atom.layers]

/-- At a parameter that is no root of unity the hexagon is no combination of webs with fewer than
six vertices. -/
theorem hexagon_notMem {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    layerProd F (polygonLayers 4) ∉
      fewVertices F 6 6 ⊔ relSpan (singleRelations q) [] (strands 6) := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  have := finite_nonElliptic 6
  obtain ⟨-, hli⟩ := bijective_and_linearIndependent_of_card_le q 6 (card_nonElliptic_le 6)
  set T : Set (singleSignature.Web [] (strands 6)) :=
    {x | IsNonElliptic (Quot.mk _ x) ∧ numVertices x.1 < 6}
  intro h
  have hT : fewVertices F 6 6 ≤ Submodule.span F ((fun x => layerProd F x.1) '' T) ⊔
      relSpan (singleRelations q) [] (strands 6) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : {y : singleSignature.Web [] (strands 6) | IsNonElliptic (Quot.mk _ y) ∧
        numVertices y.1 ≤ numVertices x.1} ⊆ T := fun y hy => ⟨hy.1, hy.2.trans_lt hx⟩
    exact SetLike.le_def.1 (sup_le_sup_right (α := Submodule F (singleSignature.Diagram F))
      (Submodule.span_mono (Set.image_mono hle)) _) (mem_span_nonElliptic q x)
  obtain ⟨α, hα, β, hβ, e⟩ := Submodule.mem_sup.1 (sup_le hT le_sup_right h)
  let s : Set {c : singleSignature.WebClass [] (strands 6) // IsNonElliptic c} :=
    {c | ∃ x ∈ T, Quot.mk _ x = c.1}
  have hN : Submodule.span F ((fun x => layerProd F x.1) '' T) ≤
      ((Submodule.span F (nonEllipticWeb q 6 '' s)).comap (Submodule.mkQ _)).map
        (webSpan F [] (strands 6)).subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨_, prod_mem_cells x.2⟩, Submodule.subset_span ⟨⟨_, hx.1⟩, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨⟨α, hα'⟩, hm, rfl⟩ := hN hα
  let c : {c : singleSignature.WebClass [] (strands 6) // IsNonElliptic c} :=
    ⟨_, Hexagon.hexagon_isNonElliptic⟩
  refine hli.notMem_span_image (s := s) (x := c) ?_ ?_
  · rintro ⟨x, hx, hc⟩
    exact hx.2.ne (Isotopic.numVertices_eq (Quot.eqvGen_exact hc))
  · have e' : nonEllipticWeb q 6 c = Hom₂.mk _ α hα' := Hom₂.mk_eq_mk_iff.2 (by
      rw [← e]
      simpa using hβ)
    rw [e']
    exact hm

/-- The vertices of layers of slices. -/
theorem numVertices_layersOf {n m : ℕ} {l : List G2Layers.Layer} (h : exec n l = some m) :
    numVertices (layersOf (strands n) l) = vertices l := by
  rw [← vertices_slicesOf, slicesOf_layersOf (runs_of_exec h)]

/-- Slices on a combination of webs add their vertices. -/
theorem mul_slices_mem {n m j : ℕ} {g : singleSignature.Diagram K} (hg : g ∈ fewVertices K n j)
    {l : List G2Layers.Layer} (hl : exec n l = some m) :
    g * sliceDiagram n l ∈ fewVertices K m (j + vertices l) := by
  have h : fewVertices K n j ≤ (fewVertices K m (j + vertices l)).comap
      (LinearMap.mulRight K (sliceDiagram n l)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have e : layerProd K x.1 * sliceDiagram n l = layerProd K (x.1 ++ layersOf (strands n) l) := by
      simp [layerProd]
    show layerProd K x.1 * sliceDiagram n l ∈ fewVertices K m (j + vertices l)
    rw [e]
    refine layerProd_mem_fewVertices (x.2.append (isWeb_layersOf (runs_of_exec hl))) ?_
    rw [numVertices_append, numVertices_layersOf hl]
    exact Nat.add_lt_add_right hx _
  exact h hg

/-- The idempotent by slices. -/
theorem idem_slices (a b k : K) (i j : ℕ) : idem a b k i j =
    k • (sliceDiagram (i + 2 + j) [] - sliceDiagram (i + 2 + j) (hPiece i) -
      a • sliceDiagram (i + 2 + j) [(i, .cap ()), (i, .cup ())] -
        b • sliceDiagram (i + 2 + j) (join i ++ fork i)) := by
  rw [idem, map_smul, expansion_slices, map_sub, map_sub, map_sub, map_smul, map_smul,
    whisk_sliceDiagram rfl, whisk_sliceDiagram rfl, whisk_sliceDiagram rfl, whisk_sliceDiagram rfl,
    shift_append, shift_hPiece, shift_join, shift_fork]
  rfl

/-- The join of two strands by single strands is the idempotent. -/
theorem retract_merge (v : Kˣ) (a b k : K) : DiagEq (singleRelations v) (strands 2) (strands 2)
    (retract v a b k mergeWeb) (idem a b k 0 0) := by
  have e : retract v a b k mergeWeb = sliceDiagram 2 nestedAbove * idem a b k 0 4 *
      sliceDiagram 6 [(3, .cap ()), (2, .cap ())] := by
    rw [retract_layerProd]
    simp only [mergeLayers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show whisk K [] (strands 2) (sliceDiagram 0 nestedAbove * idem a b k 0 2) *
      (whisk K (strands 3) (strands 1) (layer K [] (.cap ()) []) *
        whisk K (strands 2) [] (layer K [] (.cap ()) [])) = _
    rw [map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_idem,
      whisk_sliceDiagram (n := 0) (m := 4) rfl]
    simp [sliceDiagram, layersOf, layerProd, layer, PlanarWebSignature.shift, mul_assoc,
      List.replicate, Piece.dom, Piece.cod, whisk_ι]
  exact e ▸ bend_idem' a b k

/-- Isotopic slices agree modulo the relations. -/
theorem sub_mem_of_iso (v : Kˣ) {n m : ℕ} {x y : List G2Layers.Layer} (i : Iso n x y)
    (hx : exec n x = some m) : (sliceDiagram n x : singleSignature.Diagram K) - sliceDiagram n y ∈
      relSpan (singleRelations v) (strands n) (strands m) :=
  Hom₂.mk_eq_mk_iff.1 (sliceHom_eq_of_iso v i hx (i.exec_eq ▸ hx))

/-- The flat pentagon with slices in the place of its double corner. -/
def flatWith (l : List G2Layers.Layer) : List G2Layers.Layer :=
  cornerExpand flatBelow ++ l ++ cornerExpand flatAbove

/-- The flat pentagon with atoms in the place of its double corner. -/
theorem flatWith_iso {l : List (ℕ × Atom)} (hl : exec 8 (expand l) = some 8) :
    Iso 0 (flatWith (expand l)) (expand (flatBelow ++ l ++ flatAbove)) := by
  rw [expand_append, expand_append]
  exact (((cornerExpand_iso (m := 8) rfl).append_right _).append_right _).trans
    ((cornerExpand_iso (m := 6) rfl).append_left (exec_append_some (m := 8) rfl hl))

/-- With a rung for its double corner the flat pentagon is the hexagon. -/
theorem flatWith_rung (v : Kˣ) : layerProd K (polygonLayers 4) -
      sliceDiagram 0 (flatWith (hPiece 4)) ∈ relSpan (singleRelations v) [] (strands 6) := by
  have h : Iso 0 (slicesOf (polygonLayers 4)) (flatWith (hPiece 4)) :=
    (polygon_iso_row 1).trans ((flatWith_iso (l := [(4, .fork), (5, .fork), (6, .cap)])
      rfl).trans (iso_of_rewrite (l' := row 6) [(4, .swap), (5, .swap), (6, .slide), (5, .swap),
        (4, .swap), (3, .slide)] rfl)).symm
  have e : layersOf (strands 0) (slicesOf (polygonLayers 4)) = polygonLayers 4 := by decide
  have h' := sub_mem_of_iso (K := K) v h (m := 6) rfl
  rwa [sliceDiagram, e] at h'

/-- With a tree for its double corner the flat pentagon is a pentagon with a further vertex. -/
theorem flatWith_tree (v : Kˣ) : (sliceDiagram 0 (flatWith (join 4 ++ fork 4)) :
    singleSignature.Diagram K) ∈
      fewVertices K 6 6 ⊔ relSpan (singleRelations v) [] (strands 6) := by
  have h : Iso 0 (flatWith (join 4 ++ fork 4)) (slicesOf (polygonLayers 3) ++ fork 2) :=
    (flatWith_iso (l := [(4, .fork), (5, .cap), (4, .fork)]) rfl).trans
      ((iso_of_meet (l' := row 5 ++ [(2, .fork)]) [(4, .swap), (5, .slide), (5, .swap), (4, .swap),
        (3, .slide)] [(6, .swap), (5, .swap), (4, .swap)] rfl rfl).trans
        ((polygon_iso_row 0).symm.append_right _))
  have e : (sliceDiagram 0 (slicesOf (polygonLayers 3)) : singleSignature.Diagram K) =
      layerProd K (polygonLayers 3) := congrArg (layerProd K) (by decide)
  have h' := sub_mem_of_iso (K := K) v h (m := 6) rfl
  rw [sliceDiagram_append (n := 0) (m := 5) rfl, e] at h'
  obtain ⟨-, ⟨⟩, -⟩ | ⟨b, hb, hr⟩ := exists_fewer v (Elliptic.polygon 2)
  have hb' : b ∈ fewVertices K 5 5 := hb
  have hw : layerProd K (polygonLayers 3) - b ∈ webSpan K [] (strands 5) :=
    sub_mem (prod_mem_cells (polygonLayers_isWeb 2)) (fewer_le hb)
  have h₁ := Submodule.mem_sup_left (T := relSpan (singleRelations v) [] (strands 6))
    (mul_slices_mem hb' (l := fork 2) (m := 6) rfl)
  have hr' : layerProd K (polygonLayers 3) - b ∈ relSpan (singleRelations v) [] (strands 5) :=
    mem_ideal_of_mem (.inr hr) hw
  have h₂ := Submodule.mem_sup_right (S := fewVertices K 6 6) (mul_mem_ideal_of_mem_cells hr'
    (sliceDiagram_mem (K := K) (n := 5) (l := fork 2) (m := 6) rfl))
  simpa [sub_mul] using add_mem (Submodule.mem_sup_right h') (add_mem h₁ h₂)

/-- The double corner of the flat pentagon expanded. -/
theorem flat_idem (a b k : K) : sliceDiagram 0 (cornerExpand flatBelow) * idem a b k 4 2 *
      sliceDiagram 8 (cornerExpand flatAbove) =
    k • (sliceDiagram 0 (flatWith []) - sliceDiagram 0 (flatWith (hPiece 4)) -
      a • sliceDiagram 0 (flatWith [(4, .cap ()), (4, .cup ())]) -
        b • sliceDiagram 0 (flatWith (join 4 ++ fork 4))) := by
  have h {l : List G2Layers.Layer} (hl : exec 8 l = some 8) :
      (sliceDiagram 0 (flatWith l) : singleSignature.Diagram K) =
        sliceDiagram 0 (cornerExpand flatBelow) * sliceDiagram 8 l *
          sliceDiagram 8 (cornerExpand flatAbove) := by
    rw [flatWith, sliceDiagram_append (exec_append_some (m := 8) rfl hl),
      sliceDiagram_append (m := 8) rfl]
  rw [idem_slices, h rfl, h rfl, h rfl, h rfl]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

/-- A combination of webs of single strands with six ends, the two in the middle joined into a
double one. -/
def joinMiddle (g : singleSignature.Diagram K) : signature.Diagram K :=
  embedSingle g * whisk K singlePair singlePair mergeWeb

/-- The legs are those of the flat pentagon. -/
theorem joinMiddle_mem {g : singleSignature.Diagram K} (hg : g ∈ webSpan K [] (strands 6)) :
    joinMiddle g ∈ webSpan K [] flatLegs := by
  have h : embedSingle g ∈ webSpan K (singleWord []) (singleWord (strands 6)) := embedSingle_mem hg
  have h' : whisk K singlePair singlePair mergeWeb ∈ webSpan K
      (singlePair ++ singlePair ++ singlePair) (singlePair ++ oneDouble ++ singlePair) :=
    whisk_mem_cells (a := ()) singlePair singlePair mergeWeb_mem
  exact mul_mem_cells h h'

/-- At a parameter that is no root of unity the flat pentagon is no combination of webs of single
strands with fewer than four vertices whose two middle ends are joined. -/
theorem flatPentagon_notMem {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    {g : singleSignature.Diagram F} (hg : g ∈ fewVertices F 6 4) :
    layerProd F (faceLayers flatLegs) - joinMiddle g ∉ relSpan (faceRelations q) [] flatLegs := by
  intro hrel
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  obtain ⟨a, b, k, h⟩ := exists_inverses q hq
  have t₀ := h.retract_relSpan hrel
  rw [show proj a b k [] = 1 from rfl, one_mul, map_sub, joinMiddle, map_mul, retract_embedSingle,
    retract_whisk, retract_flat, flat_idem] at t₀
  set G := fewVertices F 6 6 ⊔ relSpan (singleRelations q) [] (strands 6)
  have few {l : List G2Layers.Layer} (hl : exec 0 l = some 6) (hv : vertices l < 6) :
      sliceDiagram 0 l ∈ G :=
    Submodule.mem_sup_left (layerProd_mem_fewVertices (isWeb_layersOf (runs_of_exec hl))
      ((numVertices_layersOf hl).trans_lt hv))
  have hmul {l : List G2Layers.Layer} (hl : exec 6 l = some 6) (hv : vertices l ≤ 2) :
      g * sliceDiagram 6 l ∈ G :=
    Submodule.mem_sup_left (Submodule.span_mono (Set.image_mono fun x hx => hx.trans_le
      (Nat.add_le_add_left hv 4)) (mul_slices_mem hg hl))
  have hg' : g ∈ webSpan F [] (strands 6) := fewer_le hg
  have h₁ : g * whisk F (strands 2) (strands 2) (retract q a b k mergeWeb) ∈ G := by
    have e := ((retract_merge q a b k).whisk (strands 2) (strands 2)).sub_mem
    rw [whisk_idem] at e
    have e' : g * (whisk F (strands 2) (strands 2) (retract q a b k mergeWeb) -
        idem a b k 2 2) ∈ G := Submodule.mem_sup_right (mul_mem_ideal_of_mem_cells' hg' e)
    have e'' : g * idem a b k 2 2 ∈ G := by
      rw [idem_slices]
      simp only [mul_smul_comm, mul_sub]
      exact Submodule.smul_mem _ _ (sub_mem (sub_mem (sub_mem (hmul rfl (by decide))
        (hmul rfl (by decide))) (Submodule.smul_mem _ _ (hmul rfl (by decide))))
          (Submodule.smul_mem _ _ (hmul rfl (by decide))))
    rw [mul_sub] at e'
    exact (Submodule.sub_mem_iff_left _ e'').1 e'
  have h₂ := (Submodule.smul_mem_iff _ (left_ne_zero_of_mul_eq_one h.norm)).1
    ((Submodule.sub_mem_iff_left G h₁).1 (Submodule.mem_sup_right t₀))
  have h₃ := (Submodule.sub_mem_iff_left G (Submodule.smul_mem _ a
    (few (l := flatWith [(4, .cap ()), (4, .cup ())]) rfl (by decide)))).1
      ((Submodule.sub_mem_iff_left G (Submodule.smul_mem _ b (flatWith_tree q))).1 h₂)
  have h₄ := (Submodule.sub_mem_iff_right G (few (l := flatWith []) rfl (by decide))).1 h₃
  exact hexagon_notMem q hq
    ((Submodule.sub_mem_iff_left G h₄).1 (Submodule.mem_sup_right (flatWith_rung q)))

end FurtherTheory.G2Spider
