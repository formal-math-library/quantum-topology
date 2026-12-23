/-
The unions of two foams into webs of two half planes.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FurtherProofs.SplitProduct.JoinMap

/-!
# Foam unions are unions

A foam that has the triangles of two foams into webs left and right of the axis is their union: at
a common inner point more than three triangles would meet along an edge, and in space the cyclic
orders are those of the left-hand rule.  So its class is the join of the two classes.

* `FurtherProofs.SplitProduct.multiplies_of_decoration`: a union with the decorations of its
  parts multiplies them.
* `FurtherProofs.SplitProduct.exists_union_of_isFoamUnion`: foam unions are placed unions.
* `FurtherProofs.SplitProduct.foamClass_isFoamUnion`: their classes are the joins.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation FoamCat

set_option maxSynthPendingDepth 3

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- A union whose facets have the decorations of the parts multiplies the numerators. -/
theorem multiplies_of_decoration {W : DecoratedFoam γ} {P : DecoratedFoam α} {Q : DecoratedFoam β}
    (U : Union W.toFoam P.toFoam Q.toFoam)
    (hl : ∀ g, W.decoration (U.facetL g) = castDecoration (U.thickness_facetL g) (P.decoration g))
    (hr : ∀ g, W.decoration (U.symm.facetL g) =
      castDecoration (U.symm.thickness_facetL g) (Q.decoration g)) :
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
    rw [hl]
    exact rename_castDecoration _ _ _ _ _
  · show MvPolynomial.rename ((c.1 (U.symm.facetL g)).orderEmbOfFin _)
      (W.decoration (U.symm.facetL g)).1 = _
    rw [hr]
    exact rename_castDecoration _ _ _ _ _

/-- Three vectors are not met in both cyclic orders about one direction. -/
theorem not_rightHandOrder_and_left {d u v w : Space} :
    ¬ (RightHandOrder d u v w ∧ LeftHandOrder d u v w) := by
  have e : ∀ a b : Space, det3 d b a = -det3 d a b := fun a b => by
    simp only [det3]; ring
  rintro ⟨h, h'⟩
  simp only [LeftHandOrder, RightHandOrder, e v w, e u v, e w u] at h'
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> linarith

variable {Γ Δ Θ : PlaneWeb} {F : FoamBetween PlaneWeb.empty Γ}
  {W : FoamBetween PlaneWeb.empty Θ}

/-- Along an edge with a point strictly between the planes there are at least two sides. -/
theorem two_le_card_sidesAlong (s : F.toFoam.Side) {v : Space} (hv : v ∈ edge F.vertex s)
    (h0 : 0 < v.2) (h1 : v.2 < 1) : 2 ≤ (sidesAlong F.vertex s).card := by
  by_contra hc
  have hpos : 0 < (sidesAlong F.vertex s).card :=
    Finset.card_pos.2 ⟨s, by simp [sidesAlong]⟩
  have hb : IsBoundary F.vertex s := le_antisymm (by omega) hpos
  rcases F.boundary_mem_planes s hb with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases Sym2.mem_iff.1 hv with e | e <;> rw [e] at h0 h1 <;> linarith

/-- In a foam in space the cyclic order of a part is that of the whole. -/
theorem map_prev {ι : Fin F.numTriangles → Fin W.numTriangles} (hι : Function.Injective ι)
    (hv : ∀ t, W.vertex (ι t) = F.vertex t)
    (hfull : ∀ v ∈ points F.vertex, Triangulation.IsFull W.vertex ι id v) (s : F.toFoam.Side) :
    W.prev (ι s.1, s.2) = (ι (F.prev s).1, (F.prev s).2) := by
  set Φ : F.toFoam.Side → W.toFoam.Side := fun x => (ι x.1, x.2)
  have hΦ : Function.Injective Φ := fun x y e =>
    Prod.ext (hι (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e :).2
  have hedge : ∀ x, edge W.vertex (Φ x) = edge F.vertex x := fun x => by
    simp only [edge, tail, head, Φ, hv]
  have hsides : ∀ x, sidesAlong W.vertex (Φ x) = (sidesAlong F.vertex x).image Φ := by
    intro x
    ext y
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hy => ?_, fun ⟨z, hz, e⟩ => by rw [← e, hedge, hz, hedge]⟩
    have hm : tail F.vertex x ∈ Set.range (W.vertex y.1) := by
      have hm : tail F.vertex x ∈ edge W.vertex y := by
        rw [hy, hedge]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hm with e | e
      · exact ⟨y.2, e.symm⟩
      · exact ⟨y.2 + 1, e.symm⟩
    obtain ⟨t, ht⟩ := hfull _ (vertex_mem_points _ x.1 x.2) y.1 hm
    have e : Φ (t, y.2) = y := Prod.ext ht rfl
    exact ⟨(t, y.2), by rw [← hedge, e, hy, hedge], e⟩
  have hbind : ∀ x, IsBinding W.vertex (Φ x) ↔ IsBinding F.vertex x := fun x => by
    rw [IsBinding, IsBinding, hsides, Finset.card_image_of_injective _ hΦ]
  change W.prev (Φ s) = Φ (F.prev s)
  by_cases hb : IsBinding F.vertex s
  swap
  · rw [W.prev_of_not_binding _ (mt (hbind s).1 hb), F.prev_of_not_binding _ hb]
  have key : ∀ x, IsThick F.vertex F.prev x → W.prev (Φ x) = Φ (F.prev x) ∧
      W.prev (Φ (F.prev x)) = Φ (F.prev (F.prev x)) ∧
      W.prev (Φ (F.prev (F.prev x))) = Φ x := by
    intro x hx
    obtain ⟨hxe, hx1, hx3⟩ := F.prev_of_binding x hx.1
    have hb1 : IsBinding F.vertex (F.prev x) := by
      simp only [IsBinding, sidesAlong, hxe]; exact hx.1
    obtain ⟨hpe, hp1, -⟩ := F.prev_of_binding _ hb1
    have hx2 : F.prev (F.prev x) ≠ x := fun e => hx1 ((congrArg F.prev e).symm.trans hx3)
    have hall : ∀ y ∈ sidesAlong F.vertex x,
        y = x ∨ y = F.prev x ∨ y = F.prev (F.prev x) := by
      have : ({x, F.prev x, F.prev (F.prev x)} : Finset _) = sidesAlong F.vertex x := by
        refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq ?_)
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hy with rfl | rfl | rfl
          exacts [rfl, hxe, hpe.trans hxe]
        · rw [Finset.card_insert_of_notMem (by simp [hx1.symm, hx2.symm]),
            Finset.card_insert_of_notMem (by simp [hp1.symm]), Finset.card_singleton, hx.1]
      intro y hy
      simpa [← this] using hy
    obtain ⟨hwe, hw1, hw3⟩ := W.prev_of_binding _ ((hbind x).2 hx.1)
    have hmem : ∀ y, edge W.vertex y = edge W.vertex (Φ x) →
        y = Φ x ∨ y = Φ (F.prev x) ∨ y = Φ (F.prev (F.prev x)) := by
      intro y hy
      have hy' : y ∈ sidesAlong W.vertex (Φ x) := by simp [sidesAlong, hy]
      rw [hsides] at hy'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy'
      rcases hall z hz with rfl | rfl | rfl <;> simp
    have hbw : IsBinding W.vertex (W.prev (Φ x)) := by
      simp only [IsBinding, sidesAlong, hwe]; exact (hbind x).2 hx.1
    obtain ⟨hwe', hw1', -⟩ := W.prev_of_binding _ hbw
    have hw2 : W.prev (W.prev (Φ x)) ≠ Φ x := fun e => hw1 ((congrArg W.prev e).symm.trans hw3)
    rcases (hmem _ hwe).resolve_left hw1 with e1 | e1
    · have e2 : W.prev (W.prev (Φ x)) = Φ (F.prev (F.prev x)) :=
        ((hmem _ (hwe'.trans hwe)).resolve_left hw2).resolve_left fun e => hw1' (e.trans e1.symm)
      exact ⟨e1, e1 ▸ e2, e2 ▸ hw3⟩
    · exfalso
      have e2 : W.prev (W.prev (Φ x)) = Φ (F.prev x) :=
        ((hmem _ (hwe'.trans hwe)).resolve_left hw2).resolve_right fun e => hw1' (e.trans e1.symm)
      have htail : ∀ y, tail W.vertex (Φ y) = tail F.vertex y := fun y => by simp [tail, Φ, hv]
      have hW : IsThick W.vertex W.prev (Φ x) :=
        ⟨(hbind x).2 hx.1, by rw [e1, htail, htail]; exact hx.2.2,
          by rw [e2, htail, htail]; exact hx.2.1⟩
      have hWo := W.embedded.2.2.2 _ hW
      rw [e2, e1] at hWo
      have hFo := F.embedded.2.2.2 x hx
      simp only [tail, head, Φ, hv, id_eq] at hWo hFo
      exact not_rightHandOrder_and_left ⟨hWo, hFo⟩
  rcases F.exists_thick s hb with h | h | h
  · exact (key s h).1
  · have := (key _ h).2.2
    rw [(F.prev_of_binding s hb).2.2] at this
    exact this
  · have := (key _ h).2.1
    rw [(F.prev_of_binding s hb).2.2] at this
    exact this

/-- The two parts of a foam union have no point in common. -/
theorem apart_of_isFoamUnion (V : WebUnion Γ Δ Θ) {G : FoamBetween PlaneWeb.empty Δ}
    {f : Fin F.numTriangles ⊕ Fin G.numTriangles ≃ Fin W.numTriangles}
    (hl : ∀ s, W.vertex (f (.inl s)) = F.vertex s) (hr : ∀ s, W.vertex (f (.inr s)) = G.vertex s)
    {v : Space} (hvF : v ∈ points F.vertex) (hvG : v ∈ points G.vertex) : False := by
  classical
  obtain ⟨⟨a, ka⟩, -, ha⟩ := Finset.mem_image.1 hvF
  obtain ⟨⟨b, kb⟩, -, hb⟩ := Finset.mem_image.1 hvG
  have h0 : 0 < v.2 := by
    rcases (F.mem_slab v hvF).1.eq_or_lt with e | e
    · obtain ⟨-, -, fan, -, honly⟩ := F.lower_collar
      obtain ⟨⟨x, -⟩, -⟩ := honly a ka (by rw [ha]; exact e.symm)
      exact x.elim0
    · exact e
  have h1 : v.2 < 1 := by
    refine lt_of_le_of_ne (F.mem_slab v hvF).2 fun e => ?_
    exact V.apartWebs v.1
      (by simpa [ha] using F.nonempty_segmentsAt (t := a) (k := ka) (by rw [ha]; exact e))
      (by simpa [hb] using G.nonempty_segmentsAt (t := b) (k := kb) (by rw [hb]; exact e))
  have hvW : v ∈ points W.vertex := by
    rw [← ha, ← hl]; exact vertex_mem_points _ _ ka
  have conn : (linkGraph W.vertex v).Connected :=
    (W.link v hvW).elim (fun h => h.1) fun h => h.1.connected
  -- a neighbour that is one in both parts
  obtain ⟨w, ⟨s, hs⟩, x, hx⟩ : ∃ w, (∃ s : F.toFoam.Side, edge F.vertex s = s(v, w)) ∧
      ∃ s : G.toFoam.Side, edge G.vertex s = s(v, w) := by
    let P : neighbours W.vertex v → Prop := fun w => ∃ s : F.toFoam.Side, edge F.vertex s = s(v, w.1)
    let Q : neighbours W.vertex v → Prop := fun w => ∃ s : G.toFoam.Side, edge G.vertex s = s(v, w.1)
    have eF : ∀ x : F.toFoam.Side, edge W.vertex (f (.inl x.1), x.2) = edge F.vertex x := fun x => by
      simp only [edge, tail, head, hl]
    have eG : ∀ x : G.toFoam.Side, edge W.vertex (f (.inr x.1), x.2) = edge G.vertex x := fun x => by
      simp only [edge, tail, head, hr]
    have cases_ : ∀ w, P w ∨ Q w := by
      rintro ⟨w, ⟨t, i⟩, ht⟩
      obtain ⟨y | y, rfl⟩ := f.surjective t
      · exact Or.inl ⟨(y, i), (eF (y, i)).symm.trans ht⟩
      · exact Or.inr ⟨(y, i), (eG (y, i)).symm.trans ht⟩
    have hP : edge F.vertex (a, ka) = s(v, F.vertex a (ka + 1)) := by
      rw [← ha]; rfl
    have hQ : edge G.vertex (b, kb) = s(v, G.vertex b (kb + 1)) := by
      rw [← hb]; rfl
    let p : neighbours W.vertex v := ⟨_, (f (.inl a), ka), (eF (a, ka)).trans hP⟩
    let q : neighbours W.vertex v := ⟨_, (f (.inr b), kb), (eG (b, kb)).trans hQ⟩
    by_contra hno
    push Not at hno
    have step : ∀ z z', (linkGraph W.vertex v).Adj z z' → P z → P z' := by
      rintro z z' ⟨-, t, hvt, hz, hz'⟩ hPz
      obtain ⟨y | y, rfl⟩ := f.surjective t
      · rw [hl] at hvt hz'
        refine (cases_ z').elim id fun hQ' => ?_
        have hne : v ≠ z'.1 := fun e => by
          obtain ⟨⟨u, i⟩, hu⟩ := z'.2
          rcases Sym2.eq_iff.1 hu with ⟨c, d⟩ | ⟨c, d⟩
          · exact absurd (W.vertex_injective u (c.trans (e.trans d.symm))) (by omega)
          · exact absurd (W.vertex_injective u (c.trans (e.symm.trans d.symm))) (by omega)
        obtain ⟨i, hi⟩ := exists_side hvt hz' hne
        exact ⟨(y, i), hi⟩
      · rw [hr] at hvt hz
        have hne : v ≠ z.1 := fun e => by
          obtain ⟨⟨u, i⟩, hu⟩ := hPz
          rcases Sym2.eq_iff.1 hu with ⟨c, d⟩ | ⟨c, d⟩
          · exact absurd (F.vertex_injective u (c.trans (e.trans d.symm))) (by omega)
          · exact absurd (F.vertex_injective u (c.trans (e.symm.trans d.symm))) (by omega)
        obtain ⟨i, hi⟩ := exists_side hvt hz hne
        obtain ⟨u, hu⟩ := hPz
        exact absurd hi (hno z.1 ⟨u, hu⟩ (y, i))
    have hq : P q := by
      obtain ⟨walk⟩ := conn.preconnected p q
      have : ∀ {z z'}, (linkGraph W.vertex v).Walk z z' → P z → P z' := by
        intro z z' w
        induction w with
        | nil => exact id
        | cons h _ ih => exact fun hz => ih (step _ _ h hz)
      exact this walk ⟨(a, ka), hP⟩
    obtain ⟨u, hu⟩ := hq
    exact hno q.1 ⟨u, hu⟩ (b, kb) hQ
  have hv1 : v ∈ edge F.vertex s := hs ▸ Sym2.mem_mk_left _ _
  have hv2 : v ∈ edge G.vertex x := hx ▸ Sym2.mem_mk_left _ _
  have c1 := two_le_card_sidesAlong s hv1 h0 h1
  have c2 := two_le_card_sidesAlong (F := G) x hv2 h0 h1
  have hinj : Function.Injective (fun y : (Fin F.numTriangles × Fin 3) ⊕
      (Fin G.numTriangles × Fin 3) => y.elim (fun y => ((f (.inl y.1)), y.2))
        fun y => ((f (.inr y.1)), y.2)) := by
    rintro (⟨y, i⟩ | ⟨y, i⟩) (⟨z, j⟩ | ⟨z, j⟩) e <;>
      obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e <;> simpa using f.injective e1
  have := W.sides_le (f (.inl s.1), s.2)
  have hle := Finset.card_le_card (s := ((sidesAlong F.vertex s).disjSum
      (sidesAlong G.vertex x)).image fun y => y.elim (fun y => ((f (.inl y.1)), y.2))
        fun y => ((f (.inr y.1)), y.2)) (t := sidesAlong W.vertex (f (.inl s.1), s.2)) ?_
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_disjSum] at hle
    omega
  intro y hy
  obtain ⟨z | z, hz, rfl⟩ := Finset.mem_image.1 hy
  · simp only [Finset.inl_mem_disjSum, sidesAlong, Finset.mem_filter] at hz ⊢
    simp only [edge, tail, head, Sum.elim_inl, hl, Finset.mem_univ, true_and]
    exact hz.2
  · simp only [Finset.inr_mem_disjSum, sidesAlong, Finset.mem_filter] at hz ⊢
    simp only [edge, tail, head, Sum.elim_inr, hl, hr, Finset.mem_univ, true_and]
    exact hz.2.trans (hx.trans hs.symm)

variable {G : FoamBetween PlaneWeb.empty Δ}

/-- **A foam union is a placed union that multiplies.** -/
theorem exists_union_of_isFoamUnion (V : WebUnion Γ Δ Θ) (h : IsFoamUnion F G W) :
    ∃ U : Union W.toFoam F.toFoam G.toFoam, U.IsPlaced ∧ U.Multiplies := by
  obtain ⟨f, hl, hr⟩ := h
  have hap : ∀ {v}, v ∈ points F.vertex → v ∈ points G.vertex → False :=
    apart_of_isFoamUnion V (fun s => (hl s).1) fun s => (hr s).1
  have hfl : ∀ v ∈ points F.vertex, Triangulation.IsFull W.vertex (fun s => f (.inl s)) id v := by
    rintro v hv t ⟨k, hk⟩
    obtain ⟨y | y, rfl⟩ := f.surjective t
    · exact ⟨y, rfl⟩
    · rw [(hr y).1] at hk
      exact (hap hv ((show G.vertex y k = v from hk) ▸ vertex_mem_points _ y k)).elim
  have hfr : ∀ v ∈ points G.vertex, Triangulation.IsFull W.vertex (fun s => f (.inr s)) id v := by
    rintro v hv t ⟨k, hk⟩
    obtain ⟨y | y, rfl⟩ := f.surjective t
    · rw [(hl y).1] at hk
      exact (hap ((show F.vertex y k = v from hk) ▸ vertex_mem_points _ y k) hv).elim
    · exact ⟨y, rfl⟩
  let U : Union W.toFoam F.toFoam G.toFoam :=
    { left := fun s => f (.inl s)
      right := fun s => f (.inr s)
      pointL := id
      pointR := id
      transL := ⟨f.injective.comp Sum.inl_injective, Function.injective_id,
        fun t k => congrFun (hl t).1 k,
        map_prev (f.injective.comp Sum.inl_injective) (fun t => (hl t).1) hfl⟩
      transR := ⟨f.injective.comp Sum.inr_injective, Function.injective_id,
        fun t k => congrFun (hr t).1 k,
        map_prev (f.injective.comp Sum.inr_injective) (fun t => (hr t).1) hfr⟩
      thicknessL := fun t => (hl t).2.choose.symm
      thicknessR := fun t => (hr t).2.choose.symm
      cover := fun t => by
        obtain ⟨y | y, rfl⟩ := f.surjective t
        · exact Or.inl ⟨y, rfl⟩
        · exact Or.inr ⟨y, rfl⟩
      apart := fun v hv w hw e => hap hv ((show v = w from e) ▸ hw) }
  refine ⟨U, ⟨rfl, rfl⟩, multiplies_of_decoration U (fun g => ?_) fun g => ?_⟩
  · induction g using Quot.ind with
    | _ t => exact (hl t).2.choose_spec
  · induction g using Quot.ind with
    | _ t => exact (hr t).2.choose_spec

/-- **The class of a foam union is the join of the classes.** -/
theorem foamClass_isFoamUnion {N : ℕ} (V : WebUnion Γ Δ Θ) (hΓ : HasIntegralSplitting N Γ)
    (hΔ : HasIntegralSplitting N Δ) (h : IsFoamUnion F G W) :
    StateSpace.foamClass N ℤ W =
      joinMap V hΓ hΔ (StateSpace.foamClass N ℤ F) (StateSpace.foamClass N ℤ G) := by
  obtain ⟨U, hU, hUm⟩ := exists_union_of_isFoamUnion V h
  exact foamClass_eq_joinMap V hΓ hΔ hU hUm

/-- Two foams over the half planes side by side make a foam union. -/
theorem isFoamUnion_intoUnion (V : WebUnion Γ Δ Θ) (hF : InHalf (-1) F) (hG : InHalf 1 G)
    (hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasUpperCollar Γ ε ∧ G.toFoam.HasUpperCollar Δ ε) :
    IsFoamUnion F G (intoUnion V F G hF hG hu) := by
  refine ⟨(intoUnionParts V hF hG hu).tri, fun s => ⟨?_, ?_, ?_⟩, fun s => ⟨?_, ?_, ?_⟩⟩
  · exact funext fun k => (intoUnionParts V hF hG hu).transL.vertex_eq s k
  · exact ((intoUnionParts V hF hG hu).thicknessL s).symm
  · exact joinDecoration_facetL _ (F.toFoam.facet s)
  · exact funext fun k => (intoUnionParts V hF hG hu).transR.vertex_eq s k
  · exact ((intoUnionParts V hF hG hu).thicknessR s).symm
  · exact joinDecoration_facetR _ (G.toFoam.facet s)

end FurtherProofs.SplitProduct
