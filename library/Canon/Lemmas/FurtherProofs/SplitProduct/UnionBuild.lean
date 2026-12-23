/-
Foams over two half planes put side by side.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FurtherProofs.SplitProduct.Confine

/-!
# Foams side by side

A foam over the left half plane and one over the right half plane whose collars are of one height
make one foam between the unions of their webs.

* `FurtherProofs.SplitProduct.WebUnion`: a web made of one left and one right of the axis.
* `FurtherProofs.SplitProduct.sideBySide`: the foam made of two foams over the half planes.
* `FurtherProofs.SplitProduct.sideBySideUnion`: it is the union of the two.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation

/-- The web `Θ` consists of `Γ`, left of the axis `x = 0`, and `Δ`, right of it. -/
structure WebUnion (Γ Δ Θ : PlaneWeb) where
  /-- The segments are those of the two webs. -/
  edge : Fin Γ.numEdges ⊕ Fin Δ.numEdges ≃ Fin Θ.numEdges
  /-- They start where they started. -/
  tail_eq : ∀ x, Θ.tail (edge x) = Sum.elim Γ.tail Δ.tail x
  /-- They end where they ended. -/
  head_eq : ∀ x, Θ.head (edge x) = Sum.elim Γ.head Δ.head x
  /-- They are as thick as they were. -/
  thickness_eq : ∀ x, Θ.thickness (edge x) = Sum.elim Γ.thickness Δ.thickness x
  /-- The first web is left of the axis. -/
  left : ∀ e, (Γ.tail e).1 < 0 ∧ (Γ.head e).1 < 0
  /-- The second web is right of the axis. -/
  right : ∀ e, 0 < (Δ.tail e).1 ∧ 0 < (Δ.head e).1

/-- The empty web is made of two empty webs. -/
def WebUnion.empty : WebUnion PlaneWeb.empty PlaneWeb.empty PlaneWeb.empty where
  edge := Equiv.sumEmpty (Fin 0) (Fin 0)
  tail_eq x := x.elim Fin.elim0 Fin.elim0
  head_eq x := x.elim Fin.elim0 Fin.elim0
  thickness_eq x := x.elim Fin.elim0 Fin.elim0
  left e := e.elim0
  right e := e.elim0

theorem InHalf.vertex {σ : ℝ} {Γ Γ' : PlaneWeb} {F : FoamBetween Γ Γ'} (h : InHalf σ F)
    (t : Fin F.numTriangles) (k : Fin 3) : 0 < σ * (F.vertex t k).1.1 :=
  h _ (vertex_mem_points _ t k)

theorem convexHull_subset_half {σ : ℝ} {Γ Γ' : PlaneWeb} {F : FoamBetween Γ Γ'}
    (h : InHalf σ F) (t : Fin F.numTriangles) :
    convexHull ℝ (Set.range (F.vertex t)) ⊆ {v | 0 < σ * v.1.1} :=
  convexHull_min (Set.range_subset_iff.2 (h.vertex t))
    (convex_halfSpace_gt
      (σ • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ)).isLinear 0)

variable {Γ₀ Γ₁ Δ₀ Δ₁ Θ₀ Θ₁ : PlaneWeb}

section Data

variable (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Δ₀ Δ₁)

/-- The triangles of two foams, those of the first coming first. -/
noncomputable def pairVertex : Fin (F.numTriangles + G.numTriangles) → Fin 3 → Space :=
  Fin.append F.vertex G.vertex

/-- The cyclic orders of two foams. -/
noncomputable def pairNext (s : Fin (F.numTriangles + G.numTriangles) × Fin 3) :
    Fin (F.numTriangles + G.numTriangles) × Fin 3 :=
  Fin.addCases
    (fun t => (Fin.castAdd G.numTriangles (F.prev (t, s.2)).1, (F.prev (t, s.2)).2))
    (fun t => (Fin.natAdd F.numTriangles (G.prev (t, s.2)).1, (G.prev (t, s.2)).2)) s.1

/-- The thicknesses of the triangles of two foams. -/
noncomputable def pairLabel : Fin (F.numTriangles + G.numTriangles) → ℕ :=
  Fin.append (fun t => F.thickness (F.toFoam.facet t)) fun t => G.thickness (G.toFoam.facet t)

theorem transL : IsTransport F.vertex F.prev (pairVertex F G) (pairNext F G)
    (Fin.castAdd G.numTriangles) id :=
  ⟨Fin.castAdd_injective _ _, Function.injective_id, fun t k => by simp [pairVertex],
    fun s => by simp [pairNext]⟩

theorem transR : IsTransport G.vertex G.prev (pairVertex F G) (pairNext F G)
    (Fin.natAdd F.numTriangles) id :=
  ⟨Fin.natAdd_injective _ _, Function.injective_id, fun t k => by simp [pairVertex],
    fun s => by simp [pairNext]⟩

variable {F G}

theorem points_apart (hF : InHalf (-1) F) (hG : InHalf 1 G) {v w : Space}
    (hv : v ∈ points F.vertex) (hw : w ∈ points G.vertex) : v ≠ w := fun e => by
  have h1 := hF v hv
  have h2 := hG w hw
  rw [e] at h1
  linarith

theorem fullL (hF : InHalf (-1) F) (hG : InHalf 1 G) :
    ∀ v ∈ points F.vertex, IsFull (pairVertex F G) (Fin.castAdd G.numTriangles) id v := by
  intro v hv t ⟨k, hk⟩
  induction t using Fin.addCases with
  | left t => exact ⟨t, rfl⟩
  | right t =>
    rw [pairVertex, Fin.append_right] at hk
    exact absurd hk.symm (points_apart hF hG hv (vertex_mem_points _ t k))

theorem fullR (hF : InHalf (-1) F) (hG : InHalf 1 G) :
    ∀ v ∈ points G.vertex, IsFull (pairVertex F G) (Fin.natAdd F.numTriangles) id v := by
  intro v hv t ⟨k, hk⟩
  induction t using Fin.addCases with
  | right t => exact ⟨t, rfl⟩
  | left t =>
    rw [pairVertex, Fin.append_left] at hk
    exact absurd hk (points_apart hF hG (vertex_mem_points _ t k) hv)

theorem pairLabel_eq_of_regularAdj (hF : InHalf (-1) F) (hG : InHalf 1 G)
    (t t' : Fin (F.numTriangles + G.numTriangles)) (h : RegularAdj (pairVertex F G) t t') :
    pairLabel F G t = pairLabel F G t' := by
  induction t using Fin.addCases with
  | left t =>
    obtain ⟨u, rfl, hu⟩ := exists_regularAdj_of_full (transL F G) (fullL hF hG) h
    simp only [pairLabel, Fin.append_left]
    exact congrArg _ (Quot.sound hu)
  | right t =>
    obtain ⟨u, rfl, hu⟩ := exists_regularAdj_of_full (transR F G) (fullR hF hG) h
    simp only [pairLabel, Fin.append_right]
    exact congrArg _ (Quot.sound hu)

end Data

section PartLaws

variable {α : Type} [DecidableEq α] {F : Foam Space} {T' : ℕ} {vertex' : Fin T' → Fin 3 → α}
  {next' : Fin T' × Fin 3 → Fin T' × Fin 3} {ι : Fin F.numTriangles → Fin T'} {φ : Space → α}
  (h : IsTransport F.vertex F.prev vertex' next' ι φ)
  (hfull : ∀ v ∈ points F.vertex, IsFull vertex' ι φ v)

include h hfull

theorem card_sides_part (s : F.Side) :
    (sidesAlong vertex' (ι s.1, s.2)).card = (sidesAlong F.vertex s).card :=
  h.card_sidesAlong_map (Sym2.mem_mk_left _ _) (hfull _ (vertex_mem_points _ s.1 s.2))

theorem isBinding_part (s : F.Side) :
    IsBinding vertex' (ι s.1, s.2) ↔ IsBinding F.vertex s := by
  rw [IsBinding, IsBinding, card_sides_part h hfull]

theorem isThick_part (s : F.Side) :
    IsThick vertex' next' (ι s.1, s.2) ↔ IsThick F.vertex F.prev s := by
  unfold IsThick
  rw [isBinding_part h hfull, h.next_eq, h.next_eq]
  simp only [tail, h.vertex_eq, h.inj_point.ne_iff]

theorem regular_opposite_part (s : F.Side) (s' : Fin T' × Fin 3) (hne : (ι s.1, s.2) ≠ s')
    (he : edge vertex' s' = edge vertex' (ι s.1, s.2))
    (hr : Triangulation.IsRegular vertex' (ι s.1, s.2)) :
    tail vertex' s' = head vertex' (ι s.1, s.2) := by
  obtain ⟨x, hx, rfl⟩ := h.exists_side_map (Sym2.mem_mk_left _ _)
    (hfull _ (vertex_mem_points _ s.1 s.2)) he
  simp only [tail, head, h.vertex_eq]
  refine congrArg φ (F.regular_opposite s x (fun e => hne (by rw [e])) hx ?_)
  unfold Triangulation.IsRegular at hr ⊢
  rwa [card_sides_part h hfull] at hr

theorem prev_of_binding_part (s : F.Side) (hs : IsBinding vertex' (ι s.1, s.2)) :
    edge vertex' (next' (ι s.1, s.2)) = edge vertex' (ι s.1, s.2) ∧
      next' (ι s.1, s.2) ≠ (ι s.1, s.2) ∧
        next' (next' (next' (ι s.1, s.2))) = (ι s.1, s.2) := by
  obtain ⟨h1, h2, h3⟩ := F.prev_of_binding s ((isBinding_part h hfull s).1 hs)
  rw [h.next_eq, h.next_eq, h.next_eq, h3]
  refine ⟨(h.edge_map_eq_iff _ s).2 h1, fun e => h2 ?_, rfl⟩
  exact Prod.ext (h.inj_index (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

theorem exists_thick_part (s : F.Side) (hs : IsBinding vertex' (ι s.1, s.2)) :
    IsThick vertex' next' (ι s.1, s.2) ∨ IsThick vertex' next' (next' (ι s.1, s.2)) ∨
      IsThick vertex' next' (next' (next' (ι s.1, s.2))) := by
  rw [h.next_eq, h.next_eq, isThick_part h hfull, isThick_part h hfull, isThick_part h hfull]
  exact F.exists_thick s ((isBinding_part h hfull s).1 hs)

end PartLaws

variable (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Δ₀ Δ₁) (hF : InHalf (-1) F) (hG : InHalf 1 G)

/-- The foam of the triangles of two foams over the half planes. -/
@[reducible]
noncomputable def pairFoam : Foam Space where
  numTriangles := F.numTriangles + G.numTriangles
  vertex := pairVertex F G
  prev := pairNext F G
  vertex_injective t := by
    induction t using Fin.addCases with
    | left t => rw [pairVertex, Fin.append_left]; exact F.vertex_injective t
    | right t => rw [pairVertex, Fin.append_right]; exact G.vertex_injective t
  triangle_injective t t' e := by
    simp only at e
    induction t using Fin.addCases <;> induction t' using Fin.addCases <;>
      simp only [pairVertex, Fin.append_left, Fin.append_right] at e
    · exact congrArg _ (F.triangle_injective e)
    · rename_i a b
      have h : F.vertex a 0 ∈ Finset.univ.image (G.vertex b) := e ▸ by simp
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact absurd hk.symm
        (points_apart hF hG (vertex_mem_points _ a 0) (vertex_mem_points _ b k))
    · rename_i a b
      have h : F.vertex b 0 ∈ Finset.univ.image (G.vertex a) := e.symm ▸ by simp
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact absurd hk.symm
        (points_apart hF hG (vertex_mem_points _ b 0) (vertex_mem_points _ a k))
    · exact congrArg _ (G.triangle_injective e)
  sides_le := fun (t, k) => by
    induction t using Fin.addCases with
    | left t => rw [card_sides_part (transL F G) (fullL hF hG) (t, k)]; exact F.sides_le _
    | right t => rw [card_sides_part (transR F G) (fullR hF hG) (t, k)]; exact G.sides_le _
  regular_opposite := fun (t, k) s' hne he hr => by
    induction t using Fin.addCases with
    | left t => exact regular_opposite_part (transL F G) (fullL hF hG) (t, k) s' hne he hr
    | right t => exact regular_opposite_part (transR F G) (fullR hF hG) (t, k) s' hne he hr
  prev_of_not_binding := fun (t, k) hs => by
    induction t using Fin.addCases with
    | left t =>
      rw [(transL F G).next_eq (t, k),
        F.prev_of_not_binding _ (mt (isBinding_part (transL F G) (fullL hF hG) (t, k)).2 hs)]
    | right t =>
      rw [(transR F G).next_eq (t, k),
        G.prev_of_not_binding _ (mt (isBinding_part (transR F G) (fullR hF hG) (t, k)).2 hs)]
  prev_of_binding := fun (t, k) hs => by
    induction t using Fin.addCases with
    | left t => exact prev_of_binding_part (transL F G) (fullL hF hG) (t, k) hs
    | right t => exact prev_of_binding_part (transR F G) (fullR hF hG) (t, k) hs
  exists_thick := fun (t, k) hs => by
    induction t using Fin.addCases with
    | left t => exact exists_thick_part (transL F G) (fullL hF hG) (t, k) hs
    | right t => exact exists_thick_part (transR F G) (fullR hF hG) (t, k) hs
  thickness := Quot.lift (pairLabel F G) (pairLabel_eq_of_regularAdj hF hG)
  thickness_pos f := by
    induction f using Quot.inductionOn with
    | h t =>
      change Fin (F.numTriangles + G.numTriangles) at t
      show 0 < pairLabel F G t
      induction t using Fin.addCases with
      | left t => rw [pairLabel, Fin.append_left]; exact F.thickness_pos _
      | right t => rw [pairLabel, Fin.append_right]; exact G.thickness_pos _
  flow := fun (t, k) hs => by
    induction t using Fin.addCases with
    | left t =>
      have h := F.flow (t, k) ((isThick_part (transL F G) (fullL hF hG) (t, k)).1 hs)
      rw [(transL F G).next_eq (t, k), (transL F G).next_eq]
      show pairLabel F G _ = pairLabel F G _ + pairLabel F G _
      simp only [pairLabel, Fin.append_left]
      exact h
    | right t =>
      have h := G.flow (t, k) ((isThick_part (transR F G) (fullR hF hG) (t, k)).1 hs)
      rw [(transR F G).next_eq (t, k), (transR F G).next_eq]
      show pairLabel F G _ = pairLabel F G _ + pairLabel F G _
      simp only [pairLabel, Fin.append_right]
      exact h
  link v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    induction t using Fin.addCases with
    | left t =>
      have hp := vertex_mem_points F.vertex t k
      rw [(transL F G).vertex_eq t k]
      exact (transL F G).link_map (fullL hF hG _ hp) (F.link _ hp)
    | right t =>
      have hp := vertex_mem_points G.vertex t k
      rw [(transR F G).vertex_eq t k]
      exact (transR F G).link_map (fullR hF hG _ hp) (G.link _ hp)
  compatible v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    induction t using Fin.addCases with
    | left t =>
      have hp := vertex_mem_points F.vertex t k
      rw [(transL F G).vertex_eq t k]
      exact (transL F G).compatible_map (fullL hF hG _ hp) (F.compatible _ hp)
    | right t =>
      have hp := vertex_mem_points G.vertex t k
      rw [(transR F G).vertex_eq t k]
      exact (transR F G).compatible_map (fullR hF hG _ hp) (G.compatible _ hp)

/-- Two foams over the half planes make their union. -/
noncomputable def pairUnion : Union (pairFoam F G hF hG) F.toFoam G.toFoam where
  left := Fin.castAdd G.numTriangles
  right := Fin.natAdd F.numTriangles
  pointL := id
  pointR := id
  transL := transL F G
  transR := transR F G
  thicknessL t := show pairLabel F G _ = _ by rw [pairLabel, Fin.append_left]
  thicknessR t := show pairLabel F G _ = _ by rw [pairLabel, Fin.append_right]
  cover t := by
    change Fin (F.numTriangles + G.numTriangles) at t
    induction t using Fin.addCases with
    | left t => exact Or.inl ⟨t, rfl⟩
    | right t => exact Or.inr ⟨t, rfl⟩
  apart _ hv _ hw := points_apart hF hG hv hw

theorem rename_castDecoration {n l l' : ℕ} (h : l = l') (S : Finset (Fin n)) (hl : S.card = l)
    (hl' : S.card = l') (p : MvPolynomial.symmetricSubalgebra (Fin l) ℤ) :
    MvPolynomial.rename (S.orderEmbOfFin hl') (castDecoration h p).1 =
      MvPolynomial.rename (S.orderEmbOfFin hl) p.1 := by
  subst h
  rfl

/-- The decorations of two foams on the facets of their union. -/
noncomputable def joinDecoration {W : Foam Space} {P Q : DecoratedFoam Space}
    (U : Union W P.toFoam Q.toFoam) (f : Facet W.vertex) :
    MvPolynomial.symmetricSubalgebra (Fin (W.thickness f)) ℤ :=
  (∏ᶠ (g : Facet P.vertex) (h : U.facetL g = f),
      castDecoration ((U.thickness_facetL g).trans (congrArg _ h)) (P.decoration g)) *
    ∏ᶠ (g : Facet Q.vertex) (h : U.symm.facetL g = f),
      castDecoration ((U.symm.thickness_facetL g).trans (congrArg _ h)) (Q.decoration g)

theorem joinDecoration_facetL {W : Foam Space} {P Q : DecoratedFoam Space}
    (U : Union W P.toFoam Q.toFoam) (g : Facet P.vertex) :
    joinDecoration U (U.facetL g) = castDecoration (U.thickness_facetL g) (P.decoration g) := by
  classical
  unfold joinDecoration
  refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (mul_one _)
  rotate_left
  · exact finprod_eq_one_of_forall_eq_one fun g' => (finprod_eq_dif _).trans
      (dif_neg fun h => Sum.inr_ne_inl (U.facetEquiv.injective (a₁ := .inr g') (a₂ := .inl g) h))
  refine (finprod_eq_single _ g fun g' hne => (finprod_eq_dif _).trans (dif_neg fun h =>
    hne (Sum.inl_injective (U.facetEquiv.injective (a₁ := .inl g') (a₂ := .inl g) h)))).trans ?_
  exact (finprod_eq_dif _).trans (dif_pos rfl)

theorem joinDecoration_facetR {W : Foam Space} {P Q : DecoratedFoam Space}
    (U : Union W P.toFoam Q.toFoam) (g : Facet Q.vertex) :
    joinDecoration U (U.symm.facetL g) =
      castDecoration (U.symm.thickness_facetL g) (Q.decoration g) := by
  classical
  unfold joinDecoration
  refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (one_mul _)
  · exact finprod_eq_one_of_forall_eq_one fun g' => (finprod_eq_dif _).trans
      (dif_neg fun h => Sum.inl_ne_inr (U.facetEquiv.injective (a₁ := .inl g') (a₂ := .inr g) h))
  refine (finprod_eq_single _ g fun g' hne => (finprod_eq_dif _).trans (dif_neg fun h =>
    hne (Sum.inr_injective (U.facetEquiv.injective (a₁ := .inr g') (a₂ := .inr g) h)))).trans ?_
  exact (finprod_eq_dif _).trans (dif_pos rfl)

/-- A union decorated by the decorations of the two foams multiplies them. -/
theorem multiplies_of_joinDecoration {W P Q : DecoratedFoam Space}
    (U : Union W.toFoam P.toFoam Q.toFoam) (hd : W.decoration = joinDecoration U) :
    U.Multiplies := by
  classical
  intro N c
  let _ := Fintype.ofFinite (Facet W.vertex)
  let _ := Fintype.ofFinite (Facet P.vertex)
  let _ := Fintype.ofFinite (Facet Q.vertex)
  unfold DecoratedFoam.numerator
  refine ((Fintype.prod_equiv U.facetEquiv (M := MvPolynomial (Fin N) ℤ) _ _
    fun _ => rfl).symm.trans (Fintype.prod_sum_type _)).trans ?_
  congr 1 <;> refine Finset.prod_congr rfl fun g _ => ?_
  · show MvPolynomial.rename ((c.1 (U.facetL g)).orderEmbOfFin _)
      (W.decoration (U.facetL g)).1 = _
    rw [hd, joinDecoration_facetL]
    exact rename_castDecoration _ _ _ _ _
  · show MvPolynomial.rename ((c.1 (U.symm.facetL g)).orderEmbOfFin _)
      (W.decoration (U.symm.facetL g)).1 = _
    rw [hd, joinDecoration_facetR]
    exact rename_castDecoration _ _ _ _ _

/-- The decorated foam of two foams over the half planes: each facet keeps its decoration. -/
@[reducible]
noncomputable def pairDecorated : DecoratedFoam Space where
  toFoam := pairFoam F G hF hG
  decoration := joinDecoration (P := F.toDecoratedFoam) (Q := G.toDecoratedFoam)
    (pairUnion F G hF hG)

theorem multiplies_pairUnion :
    Union.Multiplies (W := pairDecorated F G hF hG) (F := F.toDecoratedFoam)
      (G := G.toDecoratedFoam) (pairUnion F G hF hG) :=
  multiplies_of_joinDecoration _ rfl

theorem pairFoam_isEmbedded : (pairFoam F G hF hG).IsEmbedded id := by
  refine ⟨Function.injective_id.injOn, fun t => ?_, fun t t' => ?_, ?_⟩
  · induction t using Fin.addCases with
    | left t => simp only [pairVertex, Fin.append_left]; exact F.embedded.2.1 t
    | right t => simp only [pairVertex, Fin.append_right]; exact G.embedded.2.1 t
  · have hLR : ∀ a b, Disjoint (convexHull ℝ (Set.range (F.vertex a)))
        (convexHull ℝ (Set.range (G.vertex b))) := fun a b =>
      Set.disjoint_left.2 fun v hv hv' => by
        have h1 : 0 < (-1 : ℝ) * v.1.1 := convexHull_subset_half hF a hv
        have h2 : 0 < (1 : ℝ) * v.1.1 := convexHull_subset_half hG b hv'
        linarith
    simp only [Set.image_id, Function.id_comp]
    induction t using Fin.addCases <;> induction t' using Fin.addCases <;>
      simp only [pairVertex, Fin.append_left, Fin.append_right]
    · rename_i a b
      simpa only [Set.image_id, Function.id_comp] using F.embedded.2.2.1 a b
    · rename_i a b
      simp [Set.disjoint_iff_inter_eq_empty.1 (hLR a b)]
    · rename_i a b
      simp [Set.disjoint_iff_inter_eq_empty.1 (hLR b a).symm]
    · rename_i a b
      simpa only [Set.image_id, Function.id_comp] using G.embedded.2.2.1 a b
  · rintro ⟨t, k⟩ hs
    induction t using Fin.addCases with
    | left t =>
      have hT := transL F G
      have h := F.embedded.2.2.2 (t, k) ((isThick_part hT (fullL hF hG) (t, k)).1 hs)
      simp only [tail, head, hT.next_eq (t, k), hT.next_eq, hT.vertex_eq, id_eq] at h ⊢
      exact h
    | right t =>
      have hT := transR F G
      have h := G.embedded.2.2.2 (t, k) ((isThick_part hT (fullR hF hG) (t, k)).1 hs)
      simp only [tail, head, hT.next_eq (t, k), hT.next_eq, hT.vertex_eq, id_eq] at h ⊢
      exact h

/-- Two foams over the half planes with collars of one height, as one foam between the unions of
their webs. -/
noncomputable def sideBySide (V₀ : WebUnion Γ₀ Δ₀ Θ₀) (V₁ : WebUnion Γ₁ Δ₁ Θ₁)
    (hl : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasLowerCollar Γ₀ ε ∧ G.toFoam.HasLowerCollar Δ₀ ε)
    (hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasUpperCollar Γ₁ ε ∧ G.toFoam.HasUpperCollar Δ₁ ε) : FoamBetween Θ₀ Θ₁ where
  toDecoratedFoam := pairDecorated F G hF hG
  embedded := pairFoam_isEmbedded F G hF hG
  mem_slab v hv := by
    rcases (pairUnion F G hF hG).mem_points hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact F.mem_slab w hw
    · exact G.mem_slab w hw
  lower_collar := by
    obtain ⟨ε, hε, ⟨f, hf, hfo⟩, g, hg, hgo⟩ := hl
    refine ⟨ε, hε, fun x => Sum.elim (fun e => Fin.castAdd _ (f (e, x.2)))
      (fun e => Fin.natAdd _ (g (e, x.2))) (V₀.edge.symm x.1), fun e j => ?_, fun t k hk => ?_⟩
    · obtain ⟨y | y, rfl⟩ := V₀.edge.surjective e <;>
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, V₀.tail_eq, V₀.head_eq,
          V₀.thickness_eq]
      · obtain ⟨ht, r, hr⟩ := hf y j
        exact ⟨((pairUnion F G hF hG).thicknessL _).trans ht, r, fun i =>
          ((transL F G).vertex_eq _ _).trans (hr i)⟩
      · obtain ⟨ht, r, hr⟩ := hg y j
        exact ⟨((pairUnion F G hF hG).thicknessR _).trans ht, r, fun i =>
          ((transR F G).vertex_eq _ _).trans (hr i)⟩
    · change Fin (F.numTriangles + G.numTriangles) at t
      induction t using Fin.addCases with
      | left t =>
        obtain ⟨⟨y, j⟩, rfl⟩ := hfo t k (by simpa [pairVertex] using hk)
        exact ⟨(V₀.edge (.inl y), j), by simp⟩
      | right t =>
        obtain ⟨⟨y, j⟩, rfl⟩ := hgo t k (by simpa [pairVertex] using hk)
        exact ⟨(V₀.edge (.inr y), j), by simp⟩
  upper_collar := by
    obtain ⟨ε, hε, ⟨f, hf, hfo⟩, g, hg, hgo⟩ := hu
    refine ⟨ε, hε, fun x => Sum.elim (fun e => Fin.castAdd _ (f (e, x.2)))
      (fun e => Fin.natAdd _ (g (e, x.2))) (V₁.edge.symm x.1), fun e j => ?_, fun t k hk => ?_⟩
    · obtain ⟨y | y, rfl⟩ := V₁.edge.surjective e <;>
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, V₁.tail_eq, V₁.head_eq,
          V₁.thickness_eq]
      · obtain ⟨ht, r, hr⟩ := hf y j
        exact ⟨((pairUnion F G hF hG).thicknessL _).trans ht, r, fun i =>
          ((transL F G).vertex_eq _ _).trans (hr i)⟩
      · obtain ⟨ht, r, hr⟩ := hg y j
        exact ⟨((pairUnion F G hF hG).thicknessR _).trans ht, r, fun i =>
          ((transR F G).vertex_eq _ _).trans (hr i)⟩
    · change Fin (F.numTriangles + G.numTriangles) at t
      induction t using Fin.addCases with
      | left t =>
        obtain ⟨⟨y, j⟩, rfl⟩ := hfo t k (by simpa [pairVertex] using hk)
        exact ⟨(V₁.edge (.inl y), j), by simp⟩
      | right t =>
        obtain ⟨⟨y, j⟩, rfl⟩ := hgo t k (by simpa [pairVertex] using hk)
        exact ⟨(V₁.edge (.inr y), j), by simp⟩
  boundary_mem_planes := fun (t, k) hs => by
    change Fin (F.numTriangles + G.numTriangles) at t
    induction t using Fin.addCases with
    | left t =>
      have hT := transL F G
      simp only [tail, head, hT.vertex_eq, id_eq]
      exact F.boundary_mem_planes (t, k) (by
        unfold IsBoundary at hs ⊢
        rwa [card_sides_part hT (fullL hF hG) (t, k)] at hs)
    | right t =>
      have hT := transR F G
      simp only [tail, head, hT.vertex_eq, id_eq]
      exact G.boundary_mem_planes (t, k) (by
        unfold IsBoundary at hs ⊢
        rwa [card_sides_part hT (fullR hF hG) (t, k)] at hs)

variable {F G hF hG} (V₀ : WebUnion Γ₀ Δ₀ Θ₀) (V₁ : WebUnion Γ₁ Δ₁ Θ₁)
  (hl : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, F.toFoam.HasLowerCollar Γ₀ ε ∧ G.toFoam.HasLowerCollar Δ₀ ε)
  (hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, F.toFoam.HasUpperCollar Γ₁ ε ∧ G.toFoam.HasUpperCollar Δ₁ ε)

/-- The foam made of two foams over the half planes is their union. -/
noncomputable def sideBySideUnion :
    Union (sideBySide F G hF hG V₀ V₁ hl hu).toFoam F.toFoam G.toFoam :=
  pairUnion F G hF hG

theorem isPlaced_sideBySideUnion :
    (sideBySideUnion (hF := hF) (hG := hG) V₀ V₁ hl hu).IsPlaced :=
  ⟨rfl, rfl⟩

theorem multiplies_sideBySideUnion :
    Union.Multiplies (W := (sideBySide F G hF hG V₀ V₁ hl hu).toDecoratedFoam)
      (F := F.toDecoratedFoam) (G := G.toDecoratedFoam) (sideBySideUnion V₀ V₁ hl hu) :=
  multiplies_pairUnion F G hF hG

/-- The points of the union lie over the two half planes. -/
theorem foamSupport_sideBySide :
    FoamCat.foamSupport (sideBySide F G hF hG V₀ V₁ hl hu) =
      FoamCat.foamSupport F ∪ FoamCat.foamSupport G := by
  ext v
  simp only [FoamCat.foamSupport, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨t, ht⟩
    change Fin (F.numTriangles + G.numTriangles) at t
    induction t using Fin.addCases with
    | left t => exact Or.inl ⟨t, by simpa [sideBySide, pairVertex] using ht⟩
    | right t => exact Or.inr ⟨t, by simpa [sideBySide, pairVertex] using ht⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨Fin.castAdd G.numTriangles t, by simpa [sideBySide, pairVertex] using ht⟩
    · exact ⟨Fin.natAdd F.numTriangles t, by simpa [sideBySide, pairVertex] using ht⟩

end FurtherProofs.SplitProduct
