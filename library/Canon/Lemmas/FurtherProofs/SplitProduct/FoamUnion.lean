/-
Foams made of two foams without common points.
-/
import Canon.LinkPoly.FoamEvaluation.PolynomialValue
import Canon.Lemmas.LinkPoly.FoamEvaluation.EvaluationIso
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegree

/-!
# Foams made of two foams without common points

A foam is the union of two others when its triangles are those of the two, moved by injective maps
of the vertices, and no point comes from both.  Its colourings are the pairs of colourings, its
surfaces and circles are those of the two, so its evaluation is the product when the decorations
multiply.

* `FurtherProofs.SplitProduct.Union`: the union.
* `FurtherProofs.SplitProduct.Union.colouringEquiv`: the colourings are pairs.
* `FurtherProofs.SplitProduct.Union.evaluation_eq`: the evaluation is multiplicative.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The foam `W` is made of the triangles of `F` and `G`, moved by injective maps of the vertices,
with their cyclic orders and thicknesses, and no point comes from both. -/
structure Union (W : Foam γ) (F : Foam α) (G : Foam β) where
  /-- The triangles of the first foam. -/
  left : Fin F.numTriangles → Fin W.numTriangles
  /-- The triangles of the second foam. -/
  right : Fin G.numTriangles → Fin W.numTriangles
  /-- The map of the vertices of the first foam. -/
  pointL : α → γ
  /-- The map of the vertices of the second foam. -/
  pointR : β → γ
  /-- The first foam sits in the union. -/
  transL : IsTransport F.vertex F.prev W.vertex W.prev left pointL
  /-- The second foam sits in the union. -/
  transR : IsTransport G.vertex G.prev W.vertex W.prev right pointR
  /-- The thicknesses of the first foam are kept. -/
  thicknessL : ∀ t, W.thickness (W.facet (left t)) = F.thickness (F.facet t)
  /-- The thicknesses of the second foam are kept. -/
  thicknessR : ∀ t, W.thickness (W.facet (right t)) = G.thickness (G.facet t)
  /-- There are no other triangles. -/
  cover : ∀ t, t ∈ Set.range left ∨ t ∈ Set.range right
  /-- No point comes from both foams. -/
  apart : ∀ v ∈ points F.vertex, ∀ w ∈ points G.vertex, pointL v ≠ pointR w

/-- A vertex of a triangle is a point. -/
theorem vertex_mem_points {δ : Type} [DecidableEq δ] {T : ℕ} (vertex : Fin T → Fin 3 → δ)
    (t : Fin T) (k : Fin 3) : vertex t k ∈ points vertex :=
  Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩

/-- A triangle adjacent to one from a part with full stars comes from that part. -/
theorem exists_regularAdj_of_full {δ ε : Type} [DecidableEq δ] [DecidableEq ε] {T T' : ℕ}
    {vertex : Fin T → Fin 3 → δ} {next : Fin T × Fin 3 → Fin T × Fin 3}
    {vertex' : Fin T' → Fin 3 → ε} {next' : Fin T' × Fin 3 → Fin T' × Fin 3}
    {ι : Fin T → Fin T'} {φ : δ → ε} (h : IsTransport vertex next vertex' next' ι φ)
    (hfull : ∀ v ∈ points vertex, IsFull vertex' ι φ v) {t : Fin T} {t' : Fin T'}
    (hadj : RegularAdj vertex' (ι t) t') : ∃ u, ι u = t' ∧ RegularAdj vertex t u := by
  obtain ⟨hne, k, k', he, hr⟩ := hadj
  have hf := hfull _ (vertex_mem_points _ t k)
  obtain ⟨s', hs', hst⟩ := h.exists_side_map (s := (t, k)) (Sym2.mem_mk_left _ _) hf
    (x := (t', k')) he.symm
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hst
  refine ⟨s'.1, h1, fun e => hne (by rw [e, h1]), k, s'.2, hs'.symm, ?_⟩
  unfold Triangulation.IsRegular at hr ⊢
  rw [← h.card_sidesAlong_map (s := (t, k)) (Sym2.mem_mk_left _ _) hf, hr]

namespace Union

variable {W : Foam γ} {F : Foam α} {G : Foam β} (U : Union W F G)

/-- The union the other way round. -/
def symm : Union W G F where
  left := U.right
  right := U.left
  pointL := U.pointR
  pointR := U.pointL
  transL := U.transR
  transR := U.transL
  thicknessL := U.thicknessR
  thicknessR := U.thicknessL
  cover t := (U.cover t).symm
  apart v hv w hw h := U.apart w hw v hv h.symm

theorem left_ne_right (a : Fin F.numTriangles) (b : Fin G.numTriangles) :
    U.left a ≠ U.right b := fun e =>
  U.apart _ (vertex_mem_points _ a 0) _ (vertex_mem_points _ b 0)
    (by rw [← U.transL.vertex_eq, ← U.transR.vertex_eq, e])

/-- The triangles of the union are those of the two foams. -/
noncomputable def tri : Fin F.numTriangles ⊕ Fin G.numTriangles ≃ Fin W.numTriangles :=
  Equiv.ofBijective (Sum.elim U.left U.right)
    ⟨Function.Injective.sumElim U.transL.inj_index U.transR.inj_index U.left_ne_right, fun t =>
      (U.cover t).elim (fun ⟨a, ha⟩ => ⟨.inl a, ha⟩) fun ⟨b, hb⟩ => ⟨.inr b, hb⟩⟩

@[simp]
theorem tri_inl (a : Fin F.numTriangles) : U.tri (.inl a) = U.left a := rfl

@[simp]
theorem tri_inr (b : Fin G.numTriangles) : U.tri (.inr b) = U.right b := rfl

/-- The star of a point of the first foam consists of its triangles only. -/
theorem isFull_left {v : α} (hv : v ∈ points F.vertex) :
    IsFull W.vertex U.left U.pointL v := by
  rintro t ⟨k, hk⟩
  refine (U.cover t).resolve_right ?_
  rintro ⟨b, rfl⟩
  rw [U.transR.vertex_eq] at hk
  exact U.apart v hv _ (vertex_mem_points _ b k) hk.symm

theorem card_sidesAlong (s : Fin F.numTriangles × Fin 3) :
    (sidesAlong W.vertex (U.left s.1, s.2)).card = (sidesAlong F.vertex s).card :=
  U.transL.card_sidesAlong_map (Sym2.mem_mk_left _ _)
    (U.isFull_left (vertex_mem_points _ s.1 s.2))

theorem isBinding_left (s : Fin F.numTriangles × Fin 3) :
    IsBinding W.vertex (U.left s.1, s.2) ↔ IsBinding F.vertex s := by
  rw [IsBinding, IsBinding, U.card_sidesAlong]

theorem isBoundary_left (s : Fin F.numTriangles × Fin 3) :
    IsBoundary W.vertex (U.left s.1, s.2) ↔ IsBoundary F.vertex s := by
  rw [IsBoundary, IsBoundary, U.card_sidesAlong]

theorem isThick_left (s : Fin F.numTriangles × Fin 3) :
    IsThick W.vertex W.prev (U.left s.1, s.2) ↔ IsThick F.vertex F.prev s :=
  Foam.isThick_map (F' := W) U.transL U.isBinding_left s

/-- Triangles adjacent in the first foam are adjacent in the union. -/
theorem regularAdj_left {t t' : Fin F.numTriangles} (h : RegularAdj F.vertex t t') :
    RegularAdj W.vertex (U.left t) (U.left t') := by
  obtain ⟨hne, k, k', he, hr⟩ := h
  refine ⟨fun e => hne (U.transL.inj_index e), k, k',
    (U.transL.edge_map_eq_iff (t, k) (t', k')).2 he, ?_⟩
  unfold Triangulation.IsRegular at hr ⊢
  rw [U.card_sidesAlong (t, k), hr]

/-- A triangle adjacent to one of the first foam comes from it. -/
theorem exists_of_regularAdj {t : Fin F.numTriangles} {t' : Fin W.numTriangles}
    (h : RegularAdj W.vertex (U.left t) t') :
    ∃ u, U.left u = t' ∧ RegularAdj F.vertex t u :=
  exists_regularAdj_of_full U.transL (fun _ hv => U.isFull_left hv) h

/-- The facet of the union over a facet of the first foam. -/
def facetL : Facet F.vertex → Facet W.vertex :=
  Quot.lift (fun t => facetOf W.vertex (U.left t)) fun _ _ h => Quot.sound (U.regularAdj_left h)

@[simp]
theorem facetL_facet (t : Fin F.numTriangles) :
    U.facetL (F.facet t) = W.facet (U.left t) := rfl

theorem thickness_facetL (f : Facet F.vertex) : F.thickness f = W.thickness (U.facetL f) := by
  induction f using Quot.ind with
  | _ t => exact (U.thicknessL t).symm

/-- The map back from the facets of the union. -/
noncomputable def facetBack : Facet W.vertex → Facet F.vertex ⊕ Facet G.vertex :=
  Quot.lift (fun t => Sum.map F.facet G.facet (U.tri.symm t)) <| by
    intro t t' h
    rcases U.cover t with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨u, rfl, hu⟩ := U.exists_of_regularAdj h
      rw [← tri_inl, ← tri_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg Sum.inl (Quot.sound hu)
    · obtain ⟨u, rfl, hu⟩ := U.symm.exists_of_regularAdj h
      show Sum.map F.facet G.facet (U.tri.symm (U.right b)) =
        Sum.map F.facet G.facet (U.tri.symm (U.right u))
      rw [← tri_inr, ← tri_inr, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg Sum.inr (Quot.sound hu)

/-- The facets of the union are those of the two foams. -/
noncomputable def facetEquiv : Facet F.vertex ⊕ Facet G.vertex ≃ Facet W.vertex where
  toFun := Sum.elim U.facetL U.symm.facetL
  invFun := U.facetBack
  left_inv := by
    rintro (f | f) <;> induction f using Quot.ind with
    | _ t =>
      show Sum.map F.facet G.facet (U.tri.symm _) = _
      first
        | (rw [← tri_inl, Equiv.symm_apply_apply]; rfl)
        | (rw [show U.symm.left t = U.tri (.inr t) from rfl, Equiv.symm_apply_apply]; rfl)
  right_inv f := by
    induction f using Quot.ind with
    | _ t =>
      obtain ⟨x | x, rfl⟩ := U.tri.surjective t <;>
        show Sum.elim _ _ (Sum.map F.facet G.facet (U.tri.symm _)) = _ <;>
        rw [Equiv.symm_apply_apply] <;> rfl

variable {N : ℕ}

/-- The colouring of the first foam in a colouring of the union. -/
def colL (c : Colouring N W) : Colouring N F :=
  ⟨fun f => c.1 (U.facetL f), fun f => by rw [c.2.1, U.thickness_facetL], fun s hs => by
    have h := c.2.2 (U.left s.1, s.2) ((U.isThick_left s).2 hs)
    rw [U.transL.next_eq, U.transL.next_eq] at h
    exact h⟩

@[simp]
theorem pigments_colL (c : Colouring N W) (t : Fin F.numTriangles) :
    (U.colL c).pigments t = c.pigments (U.left t) := rfl

/-- The colouring of the second foam in a colouring of the union. -/
def colR (c : Colouring N W) : Colouring N G := U.symm.colL c

@[simp]
theorem pigments_colR (c : Colouring N W) (t : Fin G.numTriangles) :
    (U.colR c).pigments t = c.pigments (U.right t) := rfl

/-- The colourings of the union are the pairs of colourings. -/
noncomputable def colouringEquiv (N : ℕ) : Colouring N W ≃ Colouring N F × Colouring N G where
  toFun c := (U.colL c, U.colR c)
  invFun p := ⟨fun f => Sum.elim p.1.1 p.2.1 (U.facetBack f), fun f => by
      obtain ⟨x, rfl⟩ := U.facetEquiv.surjective f
      show Finset.card (Sum.elim p.1.1 p.2.1 (U.facetBack (U.facetEquiv x))) = _
      rw [show U.facetBack (U.facetEquiv x) = x from U.facetEquiv.left_inv x]
      rcases x with f | f
      · exact (p.1.2.1 f).trans (U.thickness_facetL f)
      · exact (p.2.2.1 f).trans (U.symm.thickness_facetL f), fun s hs => by
      obtain ⟨t, k⟩ := s
      obtain ⟨x | x, rfl⟩ := U.tri.surjective t
      · rw [tri_inl] at hs ⊢
        rw [U.transL.next_eq (x, k), U.transL.next_eq]
        simp only [← facetL_facet]
        have hb : ∀ f, U.facetBack (U.facetL f) = .inl f := fun f => U.facetEquiv.left_inv (.inl f)
        simp only [hb, Sum.elim_inl]
        exact p.1.2.2 (x, k) ((U.isThick_left (x, k)).1 hs)
      · rw [tri_inr] at hs ⊢
        have hb : ∀ f, U.facetBack (U.symm.facetL f) = .inr f := fun f =>
          U.facetEquiv.left_inv (.inr f)
        have hf : ∀ t, W.facet (U.right t) = U.symm.facetL (G.facet t) := fun t => rfl
        rw [U.transR.next_eq (x, k), U.transR.next_eq]
        simp only [hf, hb, Sum.elim_inr]
        exact p.2.2.2 (x, k) ((U.symm.isThick_left (x, k)).1 hs)⟩
  left_inv c := Subtype.ext <| funext fun f => by
    obtain ⟨x, rfl⟩ := U.facetEquiv.surjective f
    show Sum.elim _ _ (U.facetBack (U.facetEquiv x)) = _
    rw [show U.facetBack (U.facetEquiv x) = x from U.facetEquiv.left_inv x]
    cases x <;> rfl
  right_inv p := Prod.ext
    (Subtype.ext <| funext fun f => by
      show Sum.elim _ _ (U.facetBack (U.facetEquiv (.inl f))) = _
      rw [show U.facetBack (U.facetEquiv (.inl f)) = .inl f from U.facetEquiv.left_inv _]
      rfl)
    (Subtype.ext <| funext fun f => by
      show Sum.elim _ _ (U.facetBack (U.facetEquiv (.inr f))) = _
      rw [show U.facetBack (U.facetEquiv (.inr f)) = .inr f from U.facetEquiv.left_inv _]
      rfl)

/-- Two colourings with the same parts are equal. -/
theorem colouring_ext {c c' : Colouring N W} (hl : U.colL c = U.colL c')
    (hr : U.colR c = U.colR c') : c = c' :=
  (U.colouringEquiv N).injective (Prod.ext hl hr)

/-- The Euler characteristic of a set of triangles is the sum over its two parts. -/
theorem eulerChar_eq (A : Finset (Fin W.numTriangles)) :
    eulerChar W.vertex A =
      eulerChar F.vertex (Finset.univ.filter fun t => U.left t ∈ A) +
        eulerChar G.vertex (Finset.univ.filter fun t => U.right t ∈ A) := by
  classical
  set AL := Finset.univ.filter fun t => U.left t ∈ A with hAL
  set AR := Finset.univ.filter fun t => U.right t ∈ A with hAR
  have hA : A = AL.image U.left ∪ AR.image U.right := by
    ext t
    rcases U.cover t with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp [hAL, hAR, U.transL.inj_index.eq_iff, fun b => (U.left_ne_right a b).symm]
    · simp [hAL, hAR, U.transR.inj_index.eq_iff, fun a => U.left_ne_right a b]
  have himg : ∀ {δ : Type} [DecidableEq δ] (f : Fin W.numTriangles × Fin 3 → δ),
      (A ×ˢ Finset.univ).image f =
        (AL ×ˢ Finset.univ).image (fun s => f (U.left s.1, s.2)) ∪
          (AR ×ˢ Finset.univ).image (fun s => f (U.right s.1, s.2)) := by
    intro δ _ f
    ext x
    rw [hA]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Prod.exists]
    constructor
    · rintro ⟨t, k, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hx⟩
      · exact Or.inl ⟨a, k, ha, hx⟩
      · exact Or.inr ⟨a, k, ha, hx⟩
    · rintro (⟨a, k, ha, hx⟩ | ⟨a, k, ha, hx⟩)
      · exact ⟨_, k, Or.inl ⟨a, ha, rfl⟩, hx⟩
      · exact ⟨_, k, Or.inr ⟨a, ha, rfl⟩, hx⟩
  have h1 : ((A ×ˢ Finset.univ).image fun s => tail W.vertex s).card =
      ((AL ×ˢ Finset.univ).image fun s => tail F.vertex s).card +
        ((AR ×ˢ Finset.univ).image fun s => tail G.vertex s).card := by
    have eL : (fun s : Fin F.numTriangles × Fin 3 => tail W.vertex (U.left s.1, s.2)) =
        U.pointL ∘ tail F.vertex := funext fun s => U.transL.vertex_eq _ _
    have eR : (fun s : Fin G.numTriangles × Fin 3 => tail W.vertex (U.right s.1, s.2)) =
        U.pointR ∘ tail G.vertex := funext fun s => U.transR.vertex_eq _ _
    rw [himg, eL, eR, ← Finset.image_image, ← Finset.image_image, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ U.transL.inj_point,
      Finset.card_image_of_injective _ U.transR.inj_point]
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _ ⟨b, -, rfl⟩ e
    exact U.apart _ (vertex_mem_points _ a.1 a.2) _ (vertex_mem_points _ b.1 b.2) e.symm
  have h2 : ((A ×ˢ Finset.univ).image fun s => edge W.vertex s).card =
      ((AL ×ˢ Finset.univ).image fun s => edge F.vertex s).card +
        ((AR ×ˢ Finset.univ).image fun s => edge G.vertex s).card := by
    have eL : (fun s : Fin F.numTriangles × Fin 3 => edge W.vertex (U.left s.1, s.2)) =
        Sym2.map U.pointL ∘ edge F.vertex := funext fun s => U.transL.edge_map s
    have eR : (fun s : Fin G.numTriangles × Fin 3 => edge W.vertex (U.right s.1, s.2)) =
        Sym2.map U.pointR ∘ edge G.vertex := funext fun s => U.transR.edge_map s
    rw [himg, eL, eR, ← Finset.image_image, ← Finset.image_image, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (Sym2.map.injective U.transL.inj_point),
      Finset.card_image_of_injective _ (Sym2.map.injective U.transR.inj_point)]
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _ ⟨b, -, rfl⟩ e
    have : U.pointL (tail F.vertex a) ∈ (edge G.vertex b).map U.pointR := by
      rw [e]; exact Sym2.mem_map.2 ⟨_, Sym2.mem_mk_left _ _, rfl⟩
    obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.1 this
    rcases Sym2.mem_iff.1 hw with rfl | rfl <;>
      exact U.apart _ (vertex_mem_points _ _ _) _ (vertex_mem_points _ _ _) hwv.symm
  have h3 : A.card = AL.card + AR.card := by
    conv_lhs => rw [hA]
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ U.transL.inj_index,
      Finset.card_image_of_injective _ U.transR.inj_index]
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ b - e
    exact U.left_ne_right a b e.symm
  unfold eulerChar
  rw [h1, h2, h3]
  push_cast
  ring

theorem eulerChar_monochrome (c : Colouring N W) (i : Fin N) :
    eulerChar W.vertex (c.monochrome i) =
      eulerChar F.vertex ((U.colL c).monochrome i) +
        eulerChar G.vertex ((U.colR c).monochrome i) := by
  rw [U.eulerChar_eq]
  congr 2 <;> ext t
  · rw [Finset.mem_filter_univ]
    simp only [Colouring.monochrome]
    rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
    rfl
  · rw [Finset.mem_filter_univ]
    simp only [Colouring.monochrome]
    rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
    rfl

theorem eulerChar_bichrome (c : Colouring N W) (i j : Fin N) :
    eulerChar W.vertex (c.bichrome i j) =
      eulerChar F.vertex ((U.colL c).bichrome i j) +
        eulerChar G.vertex ((U.colR c).bichrome i j) := by
  rw [U.eulerChar_eq]
  congr 2 <;> ext t
  · rw [Finset.mem_filter_univ]
    simp only [Colouring.bichrome]
    rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
    rfl
  · rw [Finset.mem_filter_univ]
    simp only [Colouring.bichrome]
    rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
    rfl

variable (c : Colouring N W) (i j : Fin N)

theorem isCircleSide_left (s : Fin F.numTriangles × Fin 3) :
    c.IsCircleSide i j (U.left s.1, s.2) ↔ (U.colL c).IsCircleSide i j s := by
  unfold Colouring.IsCircleSide
  rw [U.isThick_left, U.transL.next_eq, U.transL.next_eq]
  simp only [pigments_colL]

theorem isPositiveSide_left (s : Fin F.numTriangles × Fin 3) :
    c.IsPositiveSide i j (U.left s.1, s.2) ↔ (U.colL c).IsPositiveSide i j s := by
  unfold Colouring.IsPositiveSide
  rw [U.transL.next_eq, U.transL.next_eq]
  simp only [pigments_colL]

/-- The circles of the first foam in the union. -/
def circleHom : (U.colL c).circleGraph i j →g c.circleGraph i j where
  toFun := U.pointL
  map_rel' := by
    intro x y h
    obtain ⟨⟨s, hs, he⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
    exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨(U.left s.1, s.2), (U.isCircleSide_left c i j s).2 hs,
      by rw [U.transL.edge_map, he, Sym2.map_mk]⟩, U.transL.inj_point.ne hne⟩

/-- What is reached from a point of the first foam along a circle is one. -/
theorem reachable_left {u : α} (hu : u ∈ points F.vertex) {y : γ}
    (h : (c.circleGraph i j).Reachable (U.pointL u) y) :
    ∃ v ∈ points F.vertex, U.pointL v = y ∧ ((U.colL c).circleGraph i j).Reachable u v := by
  suffices ∀ {x y}, (c.circleGraph i j).Walk x y → ∀ u ∈ points F.vertex, U.pointL u = x →
      ∃ v ∈ points F.vertex, U.pointL v = y ∧ ((U.colL c).circleGraph i j).Reachable u v from
    h.elim fun p => this p u hu rfl
  intro x y p
  induction p with
  | nil => exact fun u hu hx => ⟨u, hu, hx, SimpleGraph.Reachable.refl _⟩
  | @cons x z y hxz p ih =>
    intro u hu hx
    subst hx
    obtain ⟨⟨⟨t, k⟩, hs, hse⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxz
    obtain ⟨a, rfl⟩ := U.isFull_left hu t (mem_range_of_edge hse).1
    rw [U.transL.edge_map (a, k)] at hse
    have hz : z ∈ (edge F.vertex (a, k)).map U.pointL := by
      rw [hse]; exact Sym2.mem_mk_right _ _
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.1 hz
    have hvm : v ∈ points F.vertex := by
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact vertex_mem_points _ _ _
    obtain ⟨w, hw, hwy, hr⟩ := ih v hvm rfl
    refine ⟨w, hw, hwy, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr⟩
    refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨(a, k), (U.isCircleSide_left c i j (a, k)).1 hs,
      Sym2.map.injective U.transL.inj_point (by rw [hse, Sym2.map_mk])⟩, fun e => hxz.ne ?_⟩
    rw [e]

/-- The positive circles of the first foam. -/
def positiveL : Set (c.circleGraph i j).ConnectedComponent :=
  (SimpleGraph.ConnectedComponent.map (U.circleHom c i j)) ''
    {C | (∃ s, (U.colL c).IsCircleSide i j s ∧
      ((U.colL c).circleGraph i j).connectedComponentMk (tail F.vertex s) = C) ∧
      ∀ s, (U.colL c).IsCircleSide i j s →
        ((U.colL c).circleGraph i j).connectedComponentMk (tail F.vertex s) = C →
          (U.colL c).IsPositiveSide i j s}

theorem ncard_positiveL :
    (U.positiveL c i j).ncard = (U.colL c).positiveCircleCount i j := by
  refine Set.InjOn.ncard_image ?_
  rintro C ⟨⟨s, -, rfl⟩, -⟩ C' ⟨⟨s', -, rfl⟩, -⟩ e
  simp only [SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.eq] at e
  obtain ⟨v, -, hv, hr⟩ := U.reachable_left c i j (vertex_mem_points _ s.1 s.2) e
  obtain rfl := U.transL.inj_point hv
  exact SimpleGraph.ConnectedComponent.eq.2 hr

theorem finite_circleComponents :
    {C : (c.circleGraph i j).ConnectedComponent | ∃ s, c.IsCircleSide i j s ∧
      (c.circleGraph i j).connectedComponentMk (tail W.vertex s) = C}.Finite :=
  (Set.finite_range fun s => (c.circleGraph i j).connectedComponentMk (tail W.vertex s)).subset
    fun _ ⟨s, _, hs⟩ => ⟨s, hs⟩

theorem mem_positiveL {C : (c.circleGraph i j).ConnectedComponent} (hC : C ∈ U.positiveL c i j) :
    ((∃ s, c.IsCircleSide i j s ∧
        (c.circleGraph i j).connectedComponentMk (tail W.vertex s) = C) ∧
      ∀ s, c.IsCircleSide i j s →
        (c.circleGraph i j).connectedComponentMk (tail W.vertex s) = C →
          c.IsPositiveSide i j s) ∧
    ∃ v ∈ points F.vertex, (c.circleGraph i j).connectedComponentMk (U.pointL v) = C := by
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hpos⟩, rfl⟩ := hC
  rw [SimpleGraph.ConnectedComponent.map_mk]
  refine ⟨⟨⟨(U.left s.1, s.2), (U.isCircleSide_left c i j s).2 hs, ?_⟩, fun x hx hxC => ?_⟩,
    _, vertex_mem_points _ s.1 s.2, rfl⟩
  · rw [show tail W.vertex (U.left s.1, s.2) = U.pointL (tail F.vertex s) from
      U.transL.vertex_eq _ _]
    rfl
  · obtain ⟨v, hv, hvt, hr⟩ := U.reachable_left c i j (vertex_mem_points _ s.1 s.2)
      (SimpleGraph.ConnectedComponent.eq.1 hxC).symm
    obtain ⟨a, ha⟩ := U.isFull_left hv x.1 ⟨x.2, hvt.symm⟩
    obtain ⟨x, k⟩ := x
    subst ha
    rw [U.isPositiveSide_left c i j (a, k)]
    refine hpos (a, k) ((U.isCircleSide_left c i j (a, k)).1 hx) ?_
    refine SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Reachable.symm ?_)
    obtain rfl : v = tail F.vertex (a, k) :=
      U.transL.inj_point (hvt.trans (U.transL.vertex_eq _ _))
    exact hr

theorem disjoint_positiveL : Disjoint (U.positiveL c i j) (U.symm.positiveL c i j) := by
  refine Set.disjoint_left.2 fun C hC hC' => ?_
  obtain ⟨-, v, hv, hvC⟩ := U.mem_positiveL c i j hC
  obtain ⟨-, w, hw, hwC⟩ := U.symm.mem_positiveL c i j hC'
  obtain ⟨v', hv', e, -⟩ := U.reachable_left c i j hv
    (SimpleGraph.ConnectedComponent.eq.1 (hvC.trans hwC.symm))
  exact U.apart v' hv' w hw e

/-- The positive circles are those of the two foams. -/
theorem positiveCircleCount_eq : c.positiveCircleCount i j =
    (U.colL c).positiveCircleCount i j + (U.colR c).positiveCircleCount i j := by
  have hfin := finite_circleComponents (W := W) c i j
  rw [← U.ncard_positiveL c i j,
    show (U.colR c).positiveCircleCount i j = (U.symm.positiveL c i j).ncard from
      (U.symm.ncard_positiveL c i j).symm,
    ← Set.ncard_union_eq (U.disjoint_positiveL c i j)
      (hfin.subset fun _ h => (U.mem_positiveL c i j h).1.1)
      (hfin.subset fun _ h => (U.symm.mem_positiveL c i j h).1.1)]
  unfold Colouring.positiveCircleCount
  congr 1
  refine Set.Subset.antisymm ?_ (Set.union_subset (fun _ h => (U.mem_positiveL c i j h).1)
    fun _ h => (U.symm.mem_positiveL c i j h).1)
  have side : ∀ {α : Type} [DecidableEq α] {β : Type} [DecidableEq β] {F : Foam α} {G : Foam β}
      (U : Union W F G) (a : Fin F.numTriangles) (k : Fin 3),
      c.IsCircleSide i j (U.left a, k) →
      (∀ s, c.IsCircleSide i j s → (c.circleGraph i j).connectedComponentMk (tail W.vertex s) =
        (c.circleGraph i j).connectedComponentMk (tail W.vertex (U.left a, k)) →
          c.IsPositiveSide i j s) →
      (c.circleGraph i j).connectedComponentMk (tail W.vertex (U.left a, k)) ∈
        U.positiveL c i j := by
    intro α _ β _ F G U a k hs hpos
    refine ⟨_, ⟨⟨(a, k), (U.isCircleSide_left c i j (a, k)).1 hs, rfl⟩, fun s hs' he => ?_⟩, ?_⟩
    · rw [← U.isPositiveSide_left c i j s]
      refine hpos _ ((U.isCircleSide_left c i j s).2 hs') ?_
      rw [show tail W.vertex (U.left s.1, s.2) = U.pointL (tail F.vertex s) from
          U.transL.vertex_eq _ _,
        show tail W.vertex (U.left a, k) = U.pointL (tail F.vertex (a, k)) from
          U.transL.vertex_eq _ _]
      exact congrArg (SimpleGraph.ConnectedComponent.map (U.circleHom c i j)) he
    · rw [SimpleGraph.ConnectedComponent.map_mk,
        show tail W.vertex (U.left a, k) = U.pointL (tail F.vertex (a, k)) from
          U.transL.vertex_eq _ _]
      rfl
  rintro _ ⟨⟨⟨t, k⟩, hs, rfl⟩, hpos⟩
  rcases U.cover t with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl (side U a k hs hpos)
  · exact Or.inr (side U.symm b k hs hpos)

/-- A union is closed when both foams are. -/
theorem isClosed (U : Union W F G) (hF : F.IsClosed) (hG : G.IsClosed) : W.IsClosed := by
  rintro ⟨t, k⟩
  rcases U.cover t with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact fun h => hF (a, k) ((U.isBoundary_left (a, k)).1 h)
  · exact fun h => hG (b, k) ((U.symm.isBoundary_left (b, k)).1 h)

/-- For closed foams the signs multiply. -/
theorem sign_eq (hF : F.IsClosed) :
    c.sign = (U.colL c).sign + (U.colR c).sign := by
  simp only [Colouring.sign, U.positiveCircleCount_eq c, U.eulerChar_monochrome c, Nat.cast_add,
    Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin N) _ => show _ = ((i : ℕ) + 1 : ℤ) *
      (eulerChar F.vertex ((U.colL c).monochrome i) / 2) + ((i : ℕ) + 1 : ℤ) *
        (eulerChar G.vertex ((U.colR c).monochrome i) / 2) by
    rw [Int.add_ediv_of_dvd_left ((U.colL c).even_eulerChar_monochrome hF i).two_dvd, mul_add],
    Finset.sum_add_distrib]
  ring

/-- For closed foams the denominators multiply. -/
theorem denominator_eq (hF : F.IsClosed) :
    c.denominator = (U.colL c).denominator * (U.colR c).denominator := by
  simp only [Colouring.denominator, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [U.eulerChar_bichrome,
    Int.add_ediv_of_dvd_left (Colouring.even_eulerChar_bichrome hF (U.colL c) p.1 p.2).two_dvd,
    zpow_add₀]
  exact fun e => sub_ne_zero.2 (fun e => (Finset.mem_filter.1 hp).2.ne (MvPolynomial.X_injective e))
    (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) _ (e.trans (map_zero _).symm))

end Union

variable {W : DecoratedFoam γ} {F : DecoratedFoam α} {G : DecoratedFoam β}

/-- The decorations of a union are those of the two foams: the products of decorations multiply. -/
def Union.Multiplies (U : Union W.toFoam F.toFoam G.toFoam) : Prop :=
  ∀ (N : ℕ) (c : Colouring N W.toFoam),
    W.numerator c = F.numerator (U.colL c) * G.numerator (U.colR c)

/-- **The evaluation of a union of closed foams is the product.** -/
theorem Union.evaluation_eq (U : Union W.toFoam F.toFoam G.toFoam) (hU : U.Multiplies)
    (hF : F.toFoam.IsClosed) (N : ℕ) :
    W.evaluation N = F.evaluation N * G.evaluation N := by
  unfold DecoratedFoam.evaluation
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (U.colouringEquiv N).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  set c := (U.colouringEquiv N).symm p
  have hc : (U.colL c, U.colR c) = p := (U.colouringEquiv N).apply_symm_apply p
  unfold DecoratedFoam.colourValue
  rw [← hc, hU, U.sign_eq c hF, U.denominator_eq c hF, map_mul,
    zpow_add₀ (by norm_num : (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ≠ 0)]
  rw [← div_mul_div_comm]
  ring

/-- **The value of a union of closed foams is the product.** -/
theorem Union.polynomialValue_eq (U : Union W.toFoam F.toFoam G.toFoam) (hU : U.Multiplies)
    (hF : F.toFoam.IsClosed) (hG : G.toFoam.IsClosed) (N : ℕ) (k : Type) [CommRing k] :
    W.polynomialValue N k = F.polynomialValue N k * G.polynomialValue N k := by
  have h : W.integralValue N = F.integralValue N * G.integralValue N :=
    W.integralValue_eq N (U.isClosed hF hG) _ (by
      rw [U.evaluation_eq hU hF, MulMemClass.coe_mul, map_mul,
        F.algebraMap_integralValue N hF, G.algebraMap_integralValue N hG])
  refine Subtype.ext ?_
  show MvPolynomial.map _ (W.integralValue N).1 =
    MvPolynomial.map _ (F.integralValue N).1 * MvPolynomial.map _ (G.integralValue N).1
  rw [h, MulMemClass.coe_mul, map_mul]

end FurtherProofs.SplitProduct
