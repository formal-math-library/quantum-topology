/-
Colourings and surfaces of foams with the same points.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.Lemmas.FloerLinks.TraceFacets
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace

/-!
# Colourings of foams with the same points

Two foams in space with the same points, the same turns and the same thicknesses have the same
bindings with the same thick side and the same cyclic order.  So they have the same colourings,
and the surfaces of corresponding colourings have the same points, hence the same Euler
characteristics.

## Main definitions

* `FloerLinks.Trace.SameFoam`: decorated foams in space that are one up to triangulation.
* `FloerLinks.Trace.SameFoam.colouringEquiv`: the bijection of their colourings.

## Main results

* `FloerLinks.Trace.eulerChar_eq_of_union_eq`: the Euler characteristic depends on the points.
* `FloerLinks.Trace.SameFoam.exists_thick_match`: the bindings agree, side by side.
-/

open GlFoam GlFoam.Triangulation Set Filter Topology

namespace FloerLinks.Trace

variable {T T' : ℕ} {V : Fin T → Fin 3 → Space} {V' : Fin T' → Fin 3 → Space}

/-- A closed set with all but finitely many inner points of a triangle contains the triangle. -/
theorem hull_subset_of_inner_subset (h : IsSpatial V) (t : Fin T) {C : Set Space} (hC : IsClosed C)
    (P : Finset Space) (hsub : ∀ y ∈ inner V t, y ∉ P → y ∈ C) :
    convexHull ℝ (range (V t)) ⊆ C := by
  intro y hy
  obtain ⟨z, hz, hzP⟩ := (inner_infinite h t).exists_notMem_finset (insert y P)
  rw [Finset.mem_insert, not_or] at hzP
  obtain ⟨w, hw₀, hw, rfl⟩ := (mem_hull_iff t y).1 hy
  obtain ⟨u, hu₀, hu, rfl⟩ := hz
  set y := comb V t w
  set z := comb V t u
  have hin : ∀ r ∈ Ioo (0 : ℝ) 1, y + r • (z - y) ∈ inner V t := fun r hr =>
    ⟨(1 - r) • w + r • u, fun k => by
      have := hw₀ k
      have := hu₀ k
      have := hr.1
      have := hr.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith,
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hu],
      by simp [y, z, comb, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul,
          ← Finset.sum_sub_distrib]
         rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun k _ => by module⟩
  have hfin : {r : ℝ | y + r • (z - y) ∈ P}.Finite :=
    P.finite_toSet.preimage ((add_right_injective y).comp
      (smul_left_injective ℝ (sub_ne_zero.2 hzP.1))).injOn
  refine hC.mem_of_tendsto (tendsto_ray y (z - y)) ?_
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), y + r • (z - y) ∉ P := by
    have h0 : {r : ℝ | y + r • (z - y) ∈ P}ᶜ ∪ {0} ∈ 𝓝 (0 : ℝ) := by
      have := (hfin.subset (sdiff_subset (t := {(0 : ℝ)}))).isClosed.isOpen_compl
      refine Filter.mem_of_superset (this.mem_nhds (by simp)) ?_
      intro r hr
      by_cases h0 : r = 0
      · exact Or.inr h0
      · exact Or.inl fun hm => hr ⟨hm, h0⟩
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with r hr hpos
    exact hr.resolve_right (ne_of_gt hpos)
  filter_upwards [hev, Ioo_mem_nhdsGT zero_lt_one] with r hr hr1
  exact hsub _ (hin r hr1) hr

/-- The points inside an edge are no vertices. -/
theorem param_not_mem_points (h : IsSpatial V) (s : Fin T × Fin 3) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : tail V s + θ • (head V s - tail V s) ∉ points V := by
  intro hmem
  obtain ⟨⟨t, j⟩, -, hj⟩ := Finset.mem_image.1 hmem
  obtain ⟨⟨t', k⟩, hk, rfl⟩ := h.exists_side_of_mem hθ (t := t)
    (by rw [← hj]; exact subset_convexHull ℝ _ (mem_range_self j))
  obtain ⟨η, hη, e⟩ := exists_param_of_mem_sidesAlong hk hθ
  rw [← e, ← sub_eq_zero] at hj
  have hk1 : k + 1 ≠ k := by fin_cases k <;> decide
  have := h.weights_unique t' (w := Pi.single j 1)
    (w' := Pi.single k (1 - η) + Pi.single (k + 1) η) (by simp)
    (by simp [Finset.sum_add_distrib]) (by
      rw [← sub_eq_zero, ← hj]
      simp [comb, Pi.single_apply, add_smul, Finset.sum_add_distrib, Triangulation.tail,
        Triangulation.head]
      module)
  have h1 := congrFun this k
  have h2 := congrFun this (k + 1)
  simp [hk1, hk1.symm, Pi.single_apply] at h1 h2
  rcases eq_or_ne k j with rfl | hne
  · simp [hk1] at h2
    linarith [hη.1]
  · simp [hne] at h1
    linarith [hη.2]

/-- Two edges with a common inner point are one. -/
theorem edge_eq_of_param_eq (h : IsSpatial V) {s s' : Fin T × Fin 3} {θ θ' : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hθ' : θ' ∈ Ioo (0 : ℝ) 1)
    (e : tail V s + θ • (head V s - tail V s) = tail V s' + θ' • (head V s' - tail V s')) :
    edge V s = edge V s' := by
  obtain ⟨⟨t, k⟩, hk, e₁⟩ := h.exists_side_of_mem hθ (t := s'.1) (e ▸
    IsSpatial.mem_hull_of_mem_sidesAlong (mem_sidesAlong_self s') ⟨hθ'.1.le, hθ'.2.le⟩)
  obtain ⟨t', k'⟩ := s'
  obtain rfl : t = t' := e₁
  obtain ⟨η, hη, e₂⟩ := exists_param_of_mem_sidesAlong hk hθ
  rw [← (Finset.mem_filter.1 hk).2]
  have hk1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have hkk : k = k' := by
    have := h.weights_unique t (w := Pi.single k (1 - η) + Pi.single (k + 1) η)
      (w' := Pi.single k' (1 - θ') + Pi.single (k' + 1) θ') (by simp [Finset.sum_add_distrib])
      (by simp [Finset.sum_add_distrib]) (by
        have e' := e₂.trans e
        simp only [Triangulation.tail, Triangulation.head] at e'
        simp [comb, Pi.single_apply, add_smul, Finset.sum_add_distrib]
        linear_combination (norm := module) e')
    have h0 := congrFun this (k' + 2)
    have h2 : ∀ j : Fin 3, j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by decide
    simp [Pi.single_apply, (h2 k').1, (h2 k').2] at h0
    by_contra hne
    rcases (show k' + 2 = k ∨ k' + 2 = k + 1 by revert hne; fin_cases k <;> fin_cases k' <;> decide)
      with e3 | e3
    · simp [e3, (hk1 k).symm] at h0
      linarith [hη.2]
    · simp [e3, hk1 k] at h0
      linarith [hη.1]
  rw [hkk]

/-- The faces of some triangles of a spatial triangulation form a complex with their points, and
the alternating count of its faces is their Euler characteristic. -/
theorem exists_complex (h : IsSpatial V) (A : Finset (Fin T)) :
    ∃ (K : Geometry.SimplicialComplex ℝ Space) (hK : K.faces.Finite),
      K.space = ⋃ t ∈ A, convexHull ℝ (range (V t)) ∧
      ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card + 1) = eulerChar V A := by
  classical
  have hsub : ∀ {t : Fin T} {s : Finset Space}, s ⊆ Finset.univ.image (V t) →
      (s : Set Space) ⊆ range (V t) := fun hs y hy => by
    obtain ⟨k, -, e⟩ := Finset.mem_image.1 (hs hy)
    exact ⟨k, e⟩
  let F : Set (Finset Space) := {s | s.Nonempty ∧ ∃ t ∈ A, s ⊆ Finset.univ.image (V t)}
  have hindep : ∀ s ∈ F, AffineIndependent ℝ ((↑) : s → Space) := fun s ⟨_, t, _, hs⟩ =>
    (h.indep t).range.mono (hsub hs)
  have hinter : ∀ {t : Fin T} {s : Finset Space}, s ⊆ Finset.univ.image (V t) → ∀ {u : Set Space},
      convexHull ℝ (s : Set Space) ∩ convexHull ℝ (range (V t) ∩ u) ⊆
        convexHull ℝ ((s : Set Space) ∩ u) := by
    intro t s hs u x hx
    let w : Finset Space := (Finset.univ.image (V t)).filter (· ∈ u)
    have hw : (w : Set Space) = range (V t) ∩ u := by ext y; simp [w]
    have hind : AffineIndependent ℝ
        ((↑) : (Finset.univ.image (V t) : Finset Space) → Space) :=
      (h.indep t).range.mono (hsub subset_rfl)
    rw [← hw] at hx
    have hsw := (hind.convexHull_inter (R := ℝ) hs (Finset.filter_subset _ _)).symm.le hx
    refine convexHull_mono ?_ hsw
    intro y hy
    simp at hy
    exact ⟨hy.1, hy.2.2⟩
  let K : Geometry.SimplicialComplex ℝ Space :=
    { faces := F
      isRelLowerSet_faces := fun s hs => ⟨hs.1, fun u hu hne =>
        ⟨hne, hs.2.imp fun t ht => ⟨ht.1, hu.trans ht.2⟩⟩⟩
      indep := hindep _
      inter_subset_convexHull := by
        rintro s u ⟨-, t, -, hs⟩ ⟨-, t', -, hu⟩ x ⟨hxs, hxu⟩
        have h1 := hinter hs ⟨hxs, h.inter t t'
          ⟨convexHull_mono (hsub hs) hxs, convexHull_mono (hsub hu) hxu⟩⟩
        have h2 := hinter hu (u := (s : Set Space)) ⟨hxu, convexHull_mono (by
          rw [inter_comm]) h1⟩
        rwa [inter_comm] }
  have hK : K.faces.Finite := by
    refine ((Finset.univ.biUnion fun t => (Finset.univ.image (V t)).powerset).finite_toSet).subset
      ?_
    rintro s ⟨-, t, -, hs⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_powerset.2 hs⟩)
  refine ⟨K, hK, ?_, ?_⟩
  · ext x
    simp only [Geometry.SimplicialComplex.space, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, ⟨-, t, ht, hs⟩, hx⟩
      exact ⟨t, ht, convexHull_mono (fun y hy => by
        obtain ⟨k, -, e⟩ := Finset.mem_image.1 (hs hy)
        exact ⟨k, e⟩) hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨_, ⟨⟨V t 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, t, ht, subset_rfl⟩,
        by simpa using hx⟩
  · let E₁ := ((A ×ˢ Finset.univ).image fun s => tail V s).image fun y => ({y} : Finset Space)
    let E₂ := ((A ×ˢ Finset.univ).image fun s => edge V s).image fun e => e.toFinset
    let E₃ := A.image fun t => Finset.univ.image (V t)
    have c₂ : ∀ s : Fin T × Fin 3, (edge V s).toFinset = {tail V s, head V s} ∧
        (edge V s).toFinset.card = 2 := fun s => by
      have hne : tail V s ≠ head V s := fun e => h.edge_ne_zero s (sub_eq_zero.2 e.symm)
      exact ⟨Sym2.toFinset_mk_eq, by rw [edge, Sym2.toFinset_mk_eq, Finset.card_pair hne]⟩
    have c₃ : ∀ t, (Finset.univ.image (V t)).card = 3 := fun t => by
      rw [Finset.card_image_of_injective _ (h.vertex_injective t), Finset.card_univ,
        Fintype.card_fin]
    have hfaces : hK.toFinset = E₁ ∪ E₂ ∪ E₃ := by
      ext s
      rw [Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨hne, t, ht, hs⟩
        obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin 3), I.image (V t) = s :=
          ⟨Finset.univ.filter fun k => V t k ∈ s, by
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨k, hk, e⟩ => e ▸ hk, fun hy => by
              obtain ⟨k, -, e⟩ := Finset.mem_image.1 (hs hy)
              exact ⟨k, e ▸ hy, e⟩⟩⟩
        have hcases : ∀ I : Finset (Fin 3), I = ∅ ∨ (∃ k, I = {k}) ∨ (∃ k, I = {k, k + 1}) ∨
            I = Finset.univ := by decide
        rcases hcases I with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
        · simp at hne
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          simp only [E₁, Finset.mem_image, Finset.image_singleton]
          exact ⟨_, ⟨(t, k), Finset.mem_product.2 ⟨ht, Finset.mem_univ _⟩, rfl⟩, rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [E₂, Finset.mem_image]
          exact ⟨_, ⟨(t, k), Finset.mem_product.2 ⟨ht, Finset.mem_univ _⟩, rfl⟩,
            by rw [(c₂ (t, k)).1]; simp [Finset.image_insert, Triangulation.tail,
              Triangulation.head]⟩
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
      · intro hs
        simp only [E₁, E₂, E₃, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hs
        rcases hs with (⟨_, ⟨⟨t, k⟩, ht, rfl⟩, rfl⟩ | ⟨_, ⟨⟨t, k⟩, ht, rfl⟩, rfl⟩) | ⟨t, ht, rfl⟩
        · exact ⟨Finset.singleton_nonempty _, t, ht.1, by simp [Triangulation.tail]⟩
        · rw [(c₂ (t, k)).1]
          exact ⟨⟨_, Finset.mem_insert_self _ _⟩, t, ht.1, by
            simp [Finset.insert_subset_iff, Triangulation.tail, Triangulation.head]⟩
        · exact ⟨⟨V t 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, t, ht, subset_rfl⟩
    have d₁ : ∀ s ∈ E₁, s.card = 1 := fun s hs => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hs
      rfl
    have d₂ : ∀ s ∈ E₂, s.card = 2 := by
      simp only [E₂, Finset.mem_image]
      rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
      exact (c₂ s).2
    have d₃ : ∀ s ∈ E₃, s.card = 3 := by
      simp only [E₃, Finset.mem_image]
      rintro _ ⟨t, -, rfl⟩
      exact c₃ t
    rw [hfaces, Finset.sum_union (Finset.disjoint_left.2 fun s hs h3 => by
        rcases Finset.mem_union.1 hs with h1 | h2
        · simpa [d₁ s h1] using d₃ s h3
        · simpa [d₂ s h2] using d₃ s h3),
      Finset.sum_union (Finset.disjoint_left.2 fun s h1 h2 => by simpa [d₁ s h1] using d₂ s h2),
      Finset.sum_eq_card_nsmul (fun s hs => by rw [d₁ s hs]),
      Finset.sum_eq_card_nsmul (fun s hs => by rw [d₂ s hs]),
      Finset.sum_eq_card_nsmul (fun s hs => by rw [d₃ s hs])]
    simp only [E₁, E₂, E₃]
    rw [Finset.card_image_of_injective _ (fun a b e => Finset.singleton_injective e),
      Finset.card_image_of_injective _ h.injective, Finset.card_image_of_injective _
        (fun a b e => Sym2.ext fun x => by
          rw [← Sym2.mem_toFinset, e, Sym2.mem_toFinset])]
    simp [eulerChar]
    ring

/-- The Euler characteristic of some triangles of a spatial triangulation is that of their
points. -/
theorem eulerChar_eq_of_union_eq (h : IsSpatial V) (h' : IsSpatial V') (A : Finset (Fin T))
    (A' : Finset (Fin T'))
    (hU : (⋃ t ∈ A, convexHull ℝ (range (V t))) = ⋃ t ∈ A', convexHull ℝ (range (V' t))) :
    eulerChar V A = eulerChar V' A' := by
  classical
  obtain ⟨K, hK, hs, hc⟩ := exists_complex h A
  obtain ⟨K', hK', hs', hc'⟩ := exists_complex h' A'
  obtain ⟨-, -, e⟩ := K.exists_isHomologyFinite_and_eulerCharacteristic_space hK
  obtain ⟨-, -, e'⟩ := K'.exists_isHomologyFinite_and_eulerCharacteristic_space hK'
  have hsp : K.space = K'.space := by rw [hs, hs', hU]
  rw [← hc, ← hc', ← e, ← e', hsp]

/-- Two decorated foams in space that are one up to triangulation: the same points, and common
inner points with the same turn, thickness and decoration. -/
structure SameFoam (F F' : DecoratedFoam Space) : Prop where
  /-- The first lies in space. -/
  embedded : F.toFoam.IsEmbedded id
  /-- The second lies in space. -/
  embedded' : F'.toFoam.IsEmbedded id
  /-- They have the same points. -/
  eq : polyhedron F.vertex = polyhedron F'.vertex
  /-- Common inner points have one turn. -/
  turn : ∀ {t t'}, Meets F.vertex F'.vertex t t' → SameTurn F.vertex F'.vertex t t'
  /-- Common inner points have one thickness and decoration. -/
  facet : ∀ {t t'}, Meets F.vertex F'.vertex t t' →
    ∃ e : F.thickness (F.toFoam.facet t) = F'.thickness (F'.toFoam.facet t'),
      (F'.decoration (F'.toFoam.facet t') : MvPolynomial (Fin (F'.thickness _)) ℤ) =
        MvPolynomial.rename (Fin.cast e) (F.decoration (F.toFoam.facet t)).1

namespace SameFoam

variable {F F' : DecoratedFoam Space} (h : SameFoam F F')
include h

theorem samePolyhedron : SamePolyhedron F.toFoam F'.toFoam :=
  ⟨.of_isEmbedded h.embedded, .of_isEmbedded h.embedded', h.eq⟩

theorem symm : SameFoam F' F where
  embedded := h.embedded'
  embedded' := h.embedded
  eq := h.eq.symm
  turn m w := (h.turn m.symm w).symm
  facet m := by
    obtain ⟨e, he⟩ := h.facet m.symm
    refine ⟨e.symm, ?_⟩
    rw [he, MvPolynomial.rename_rename,
      show Fin.cast e.symm ∘ Fin.cast e = id from funext fun _ => rfl, MvPolynomial.rename_id]
    rfl

/-- The facets correspond. -/
noncomputable def facetEquiv : Facet F.vertex ≃ Facet F'.vertex :=
  h.samePolyhedron.facetEquiv

theorem facetEquiv_facet {t t'} (m : Meets F.vertex F'.vertex t t') :
    h.facetEquiv (F.toFoam.facet t) = F'.toFoam.facet t' :=
  h.samePolyhedron.facetEquiv_facet m

/-- **Bindings agree side by side.**  A point inside a binding of the first foam that is no vertex
of the second lies inside a binding of it, and the thick sides, and the thin ones before them,
share inner points. -/
theorem exists_thick_match {s : Fin F.numTriangles × Fin 3}
    (hs : IsThick F.vertex F.prev s) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hv : tail F.vertex s + θ • (head F.vertex s - tail F.vertex s) ∉ points F'.vertex) :
    ∃ s', IsThick F'.vertex F'.prev s' ∧ (∃ θ' ∈ Ioo (0 : ℝ) 1,
      tail F'.vertex s' + θ' • (head F'.vertex s' - tail F'.vertex s') =
        tail F.vertex s + θ • (head F.vertex s - tail F.vertex s)) ∧
      Meets F.vertex F'.vertex s.1 s'.1 ∧
      Meets F.vertex F'.vertex (F.prev s).1 (F'.prev s').1 ∧
      Meets F.vertex F'.vertex (F.prev (F.prev s)).1 (F'.prev (F'.prev s')).1 := by
  classical
  have hl := h.samePolyhedron.left
  have hr := h.samePolyhedron.right
  obtain ⟨σ, φ, hφ, hx', hσ, ⟨γ, hγ⟩, hpage⟩ :=
    exists_binding_match hl hr F'.sides_le h.eq hθ hs.1 hv
  set x := tail F.vertex s + θ • (head F.vertex s - tail F.vertex s) with hx
  set D := head F.vertex s - tail F.vertex s with hD
  have : Nonempty (Fin F'.numTriangles × Fin 3) := ⟨σ⟩
  choose! g hg a b hb hge using hpage
  have hγ0 : γ ≠ 0 := fun e => hr.edge_ne_zero σ (by rw [hγ, e, zero_smul])
  -- partners share inner points
  have hmeet : ∀ i ∈ sidesAlong F.vertex s, Meets F.vertex F'.vertex i.1 (g i).1 := by
    intro i hi
    have e1 := IsSpatial.eventually_mem_inner_of_side hi hθ 0 (b := 1) one_pos
    have e2 := IsSpatial.eventually_mem_inner_of_side (hg i hi) hφ (a i / γ) (hb i hi)
    obtain ⟨r, h1, h2⟩ := (e1.and e2).exists
    refine ⟨_, h1, ?_⟩
    rw [hx', hγ, smul_smul, div_mul_cancel₀ _ hγ0] at h2
    rwa [zero_smul, zero_add, one_smul, ← hx, hge i hi]
  -- and run the same way
  have hdir : ∀ i ∈ sidesAlong F.vertex s, ∃ c : ℝ, 0 < c ∧
      head F'.vertex (g i) - tail F'.vertex (g i) =
        c • (head F.vertex i - tail F.vertex i) := by
    intro i hi
    obtain ⟨η, hη, hxi⟩ := exists_param_of_mem_sidesAlong hi hθ
    obtain ⟨η', hη', hxg⟩ := exists_param_of_mem_sidesAlong (hg i hi) hφ
    rw [hx'] at hxg
    rw [← hx] at hxi
    have hpm : ∀ {T : ℕ} {V : Fin T → Fin 3 → Space} {u v : Fin T × Fin 3},
        v ∈ sidesAlong V u → ∃ ε : ℝ, ε ≠ 0 ∧ head V v - tail V v = ε • (head V u - tail V u) := by
      intro T V u v hv
      rcases Sym2.eq_iff.1 (Finset.mem_filter.1 hv).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨1, one_ne_zero, by rw [e1, e2, one_smul]⟩
      · exact ⟨-1, by norm_num, by rw [e1, e2]; module⟩
    obtain ⟨ε, hε0, hε⟩ := hpm hi
    obtain ⟨ε', hε'0, hε'⟩ := hpm (hg i hi)
    rw [← hD] at hε
    refine ⟨ε' * γ / ε, ?_, by rw [hε, hε', hγ]; match_scalars <;> field_simp⟩
    have e : ∀ w, turnOf F'.vertex (g i).1 w =
        ε' * γ / ε / b i * turnOf F.vertex i.1 w := fun w => by
      rw [turnOf_side (g i) η' w, hxg, turnOf_side i η w, hxi, hε, hε', hγ, hge i hi]
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [(hb i hi).ne']
      ring
    have := (sameTurn_iff_pos hl e).1 (h.turn (hmeet i hi))
    exact (div_pos_iff_of_pos_right (hb i hi)).1 this
  have hginj : Set.InjOn g (sidesAlong F.vertex s) := by
    intro i hi j hj hij
    by_contra hne
    refine (hb j hj).ne' (hl.halfPlanes_meet hi hj hne hθ (a₁ := b i * a j - b j * a i)
      (a₂ := 0) (b₁ := b j) (b₂ := b i) (hb j hj).le (hb i hi).le ?_)
    have ei := hge i hi
    have ej := hge j hj
    rw [← hij] at ej
    rw [← hx, ← hD, ei, ej]
    module
  -- equal tails go to equal tails
  have hsense : ∀ i ∈ sidesAlong F.vertex s, ∀ j ∈ sidesAlong F.vertex s,
      tail F'.vertex (g i) = tail F'.vertex (g j) → tail F.vertex i = tail F.vertex j := by
    intro i hi j hj e
    obtain ⟨c₁, hc₁, e₁⟩ := hdir i hi
    obtain ⟨c₂, hc₂, e₂⟩ := hdir j hj
    rcases Sym2.eq_iff.1 ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm) with
      ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    exfalso
    have hh : head F'.vertex (g i) = head F'.vertex (g j) := by
      rcases Sym2.eq_iff.1 ((Finset.mem_filter.1 (hg i hi)).2.trans
        (Finset.mem_filter.1 (hg j hj)).2.symm) with ⟨-, k⟩ | ⟨k₁, k₂⟩
      · exact k
      · rw [k₂, ← e, k₁]
    have : (c₁ + c₂) • (head F.vertex i - tail F.vertex i) = 0 := by
      rw [add_smul, ← e₁]
      rw [← hh, ← e] at e₂
      rw [e₂, h1, h2]
      module
    rcases smul_eq_zero.1 this with k | k
    · linarith
    · exact hl.edge_ne_zero i k
  -- the partners of the other two sides
  have himg : (sidesAlong F.vertex s).image g = sidesAlong F'.vertex σ :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hg)
      (by rw [Finset.card_image_of_injOn hginj, hs.1, hσ])
  obtain ⟨hp₁, hp₁ne, hp₁3⟩ := F.prev_of_binding s hs.1
  have hmem₁ : F.prev s ∈ sidesAlong F.vertex s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₁⟩
  have hb₁ : IsBinding F.vertex (F.prev s) := by
    rw [IsBinding, sidesAlong_eq_of_mem hmem₁]; exact hs.1
  obtain ⟨hp₂, hp₂ne, -⟩ := F.prev_of_binding _ hb₁
  have hmem₂ : F.prev (F.prev s) ∈ sidesAlong F.vertex s :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₂.trans hp₁⟩
  have hne₂ : F.prev (F.prev s) ≠ s := fun e => hp₁ne (by rw [e] at hp₁3; exact hp₁3)
  have hall : ∀ i ∈ sidesAlong F.vertex s,
      i = s ∨ i = F.prev s ∨ i = F.prev (F.prev s) := by
    intro i hi
    have hsub : ({s, F.prev s, F.prev (F.prev s)} : Finset _) = sidesAlong F.vertex s :=
      Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hmem₁, hmem₂,
        mem_sidesAlong_self]) (by
        rw [hs.1, Finset.card_insert_of_notMem (by simp [hp₁ne.symm, hne₂.symm]),
          Finset.card_pair hp₂ne.symm])
    simpa [← hsub] using hi
  set j₀ := g s with hj₀
  have hj₀mem : j₀ ∈ sidesAlong F'.vertex σ := hg s (mem_sidesAlong_self s)
  have hbind : IsBinding F'.vertex j₀ := by
    rw [IsBinding, sidesAlong_eq_of_mem hj₀mem]; exact hσ
  obtain ⟨hq₁, hq₁ne, hq₁3⟩ := F'.prev_of_binding j₀ hbind
  have hmem₁' : F'.prev j₀ ∈ sidesAlong F'.vertex σ :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hq₁.trans (Finset.mem_filter.1 hj₀mem).2⟩
  have hb₁' : IsBinding F'.vertex (F'.prev j₀) := by
    rw [IsBinding, sidesAlong_eq_of_mem hmem₁']; exact hσ
  obtain ⟨hq₂, hq₂ne, -⟩ := F'.prev_of_binding _ hb₁'
  have hmem₂' : F'.prev (F'.prev j₀) ∈ sidesAlong F'.vertex σ :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hq₂.trans hq₁).trans (Finset.mem_filter.1 hj₀mem).2⟩
  have hne₂' : F'.prev (F'.prev j₀) ≠ j₀ := fun e => hq₁ne (by rw [e] at hq₁3; exact hq₁3)
  have hopp : ∀ y ∈ sidesAlong F'.vertex σ, y ≠ j₀ → tail F'.vertex y ≠ tail F'.vertex j₀ := by
    intro y hy hne e
    rw [← himg, Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have e' := hsense i hi s (mem_sidesAlong_self s) e
    rcases hall i hi with rfl | rfl | rfl
    · exact hne rfl
    · exact hs.2.1 e'
    · exact hs.2.2 e'
  have hthick : IsThick F'.vertex F'.prev j₀ :=
    ⟨hbind, hopp _ hmem₁' hq₁ne, hopp _ hmem₂' hne₂'⟩
  obtain ⟨φ₀, hφ₀, hx₀⟩ := exists_param_of_mem_sidesAlong hj₀mem hφ
  rw [hx'] at hx₀
  -- the cyclic order decides between them
  have hord : ∀ {G : Foam Space}, G.IsEmbedded id → ∀ {u : Fin G.numTriangles × Fin 3},
      IsThick G.vertex G.prev u → ∀ {η : ℝ},
      tail G.vertex u + η • (head G.vertex u - tail G.vertex u) = x →
      RightHandOrder (tail G.vertex u - head G.vertex u) (apexFrom G.vertex x u)
        (apexFrom G.vertex x (G.prev u)) (apexFrom G.vertex x (G.prev (G.prev u))) := by
    intro G hG u hu η hη
    have ho := hG.2.2.2 u hu
    have key : ∀ p q : Space, det3 (tail G.vertex u - head G.vertex u) (p - head G.vertex u)
        (q - head G.vertex u) = det3 (tail G.vertex u - head G.vertex u) (p - x) (q - x) := by
      intro p q
      rw [← hη]
      simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    simp only [id_eq, LeftHandOrder, RightHandOrder, key] at ho
    exact ho
  have ho := hord h.embedded hs (η := θ) hx.symm
  have ho' := hord h.embedded' hthick (η := φ₀) hx₀
  obtain ⟨c, hc, hcd⟩ := hdir s (mem_sidesAlong_self s)
  -- the order of the first foam read in the second
  have hscale : ∀ i ∈ sidesAlong F.vertex s, ∀ j ∈ sidesAlong F.vertex s,
      (0 < det3 (tail F.vertex s - head F.vertex s) (apexFrom F.vertex x i)
          (apexFrom F.vertex x j) ↔
        0 < det3 (tail F'.vertex j₀ - head F'.vertex j₀) (apexFrom F'.vertex x (g i))
          (apexFrom F'.vertex x (g j))) := by
    intro i hi j hj
    have hd' : tail F'.vertex j₀ - head F'.vertex j₀ =
        c • (tail F.vertex s - head F.vertex s) := by
      rw [← neg_sub (head F'.vertex j₀), hcd]; module
    rw [hd', hge i hi, hge j hj, hD,
      show det3 (tail F.vertex s - head F.vertex s)
          (a i • (head F.vertex s - tail F.vertex s) + b i • apexFrom F'.vertex x (g i))
          (a j • (head F.vertex s - tail F.vertex s) + b j • apexFrom F'.vertex x (g j)) =
        b i * b j / c * det3 (c • (tail F.vertex s - head F.vertex s))
          (apexFrom F'.vertex x (g i)) (apexFrom F'.vertex x (g j)) by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]
        field_simp
        ring,
      mul_pos_iff_of_pos_left (div_pos (mul_pos (hb i hi) (hb j hj)) hc)]
  have ho₁ : RightHandOrder (tail F'.vertex j₀ - head F'.vertex j₀) (apexFrom F'.vertex x j₀)
      (apexFrom F'.vertex x (g (F.prev s))) (apexFrom F'.vertex x (g (F.prev (F.prev s)))) := by
    have k₁ := hscale _ (mem_sidesAlong_self s) _ hmem₁
    have k₂ := hscale _ hmem₁ _ hmem₂
    have k₃ := hscale _ hmem₂ _ (mem_sidesAlong_self s)
    simp only [RightHandOrder, k₁, k₂, k₃] at ho
    exact ho
  have hall' : ∀ y ∈ sidesAlong F'.vertex σ,
      y = j₀ ∨ y = F'.prev j₀ ∨ y = F'.prev (F'.prev j₀) := by
    intro y hy
    have hsub : ({j₀, F'.prev j₀, F'.prev (F'.prev j₀)} : Finset _) = sidesAlong F'.vertex σ :=
      Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hj₀mem, hmem₁', hmem₂'])
        (by rw [hσ, Finset.card_insert_of_notMem (by simp [hq₁ne.symm, hne₂'.symm]),
          Finset.card_pair hq₂ne.symm])
    simpa [← hsub] using hy
  have hne : ∀ i ∈ sidesAlong F.vertex s, i ≠ s → g i ≠ j₀ := fun i hi hne e =>
    hne (hginj hi (mem_sidesAlong_self s) e)
  have h₁ : g (F.prev s) = F'.prev j₀ ∧ g (F.prev (F.prev s)) = F'.prev (F'.prev j₀) := by
    rcases hall' _ (hg _ hmem₁) with e | e | e
    · exact absurd e (hne _ hmem₁ hp₁ne)
    · refine ⟨e, ?_⟩
      rcases hall' _ (hg _ hmem₂) with e' | e' | e'
      · exact absurd e' (hne _ hmem₂ hne₂)
      · exact absurd (hginj hmem₂ hmem₁ (e'.trans e.symm)) hp₂ne
      · exact e'
    · exfalso
      rcases hall' _ (hg _ hmem₂) with e' | e' | e'
      · exact hne _ hmem₂ hne₂ e'
      · rw [e, e'] at ho₁
        exact not_rightHandOrder_swap ho' ho₁
      · exact hp₂ne (hginj hmem₂ hmem₁ (e'.trans e.symm))
  exact ⟨j₀, hthick, ⟨φ₀, hφ₀, hx₀⟩, hmeet s (mem_sidesAlong_self s), h₁.1 ▸ hmeet _ hmem₁,
    h₁.2 ▸ hmeet _ hmem₂⟩

/-- A binding has inner points that are no vertices of the other foam. -/
theorem exists_thick_partner {s : Fin F.numTriangles × Fin 3}
    (hs : IsThick F.vertex F.prev s) : ∃ s', IsThick F'.vertex F'.prev s' ∧
      h.facetEquiv (F.toFoam.facet s.1) = F'.toFoam.facet s'.1 ∧
      h.facetEquiv (F.toFoam.facet (F.prev s).1) = F'.toFoam.facet (F'.prev s').1 ∧
      h.facetEquiv (F.toFoam.facet (F.prev (F.prev s)).1) =
        F'.toFoam.facet (F'.prev (F'.prev s')).1 := by
  obtain ⟨θ, hθ, hP⟩ := exists_param_not_mem h.samePolyhedron.left s (points F'.vertex)
  obtain ⟨s', hs', -, m₁, m₂, m₃⟩ := h.exists_thick_match hs hθ hP
  exact ⟨s', hs', h.facetEquiv_facet m₁, h.facetEquiv_facet m₂, h.facetEquiv_facet m₃⟩

theorem thickness_facetEquiv (f : Facet F.vertex) :
    F'.thickness (h.facetEquiv f) = F.thickness f := by
  induction f using Quot.ind with
  | _ t =>
    obtain ⟨t', m⟩ := h.samePolyhedron.exists_meets t
    obtain ⟨e, -⟩ := h.facet m
    exact (congrArg F'.thickness (h.facetEquiv_facet m)).trans e.symm

theorem facetEquiv_symm_apply (f : Facet F'.vertex) :
    h.symm.facetEquiv f = h.facetEquiv.symm f := rfl

/-- The colouring of the second foam with the pigments of the first at common points. -/
noncomputable def mapColouring {N : ℕ} (c : Colouring N F.toFoam) : Colouring N F'.toFoam :=
  ⟨fun f => c.1 (h.facetEquiv.symm f), fun f => by
    rw [c.2.1, ← h.thickness_facetEquiv, Equiv.apply_symm_apply], fun s' hs' => by
    obtain ⟨s, hs, e₁, e₂, e₃⟩ := h.symm.exists_thick_partner hs'
    rw [h.facetEquiv_symm_apply] at e₁ e₂ e₃
    show c.1 _ ∪ c.1 _ = c.1 _
    rw [e₁, e₂, e₃]
    exact c.2.2 s hs⟩

/-- **Colourings correspond.** -/
noncomputable def colouringEquiv (N : ℕ) : Colouring N F.toFoam ≃ Colouring N F'.toFoam where
  toFun := h.mapColouring
  invFun := h.symm.mapColouring
  left_inv c := Subtype.ext (funext fun f => congrArg c.1 (h.facetEquiv.symm_apply_apply f))
  right_inv c := Subtype.ext (funext fun f => congrArg c.1 (h.facetEquiv.apply_symm_apply f))

theorem pigments_colouringEquiv {N : ℕ} (c : Colouring N F.toFoam) {t t'}
    (m : Meets F.vertex F'.vertex t t') : (h.colouringEquiv N c).pigments t' = c.pigments t := by
  show c.1 (h.facetEquiv.symm (F'.toFoam.facet t')) = c.1 (F.toFoam.facet t)
  rw [← h.facetEquiv_facet m, Equiv.symm_apply_apply]

theorem colouringEquiv_symm {N : ℕ} :
    (h.colouringEquiv N).symm = h.symm.colouringEquiv N := Equiv.ext fun _ => rfl

/-- Surfaces cut out by a condition on pigments go into those of corresponding colourings. -/
theorem union_subset {N : ℕ} (c : Colouring N F.toFoam) (p : Finset (Fin N) → Prop)
    [DecidablePred p] :
    (⋃ t ∈ Finset.univ.filter fun t => p (c.pigments t), convexHull ℝ (range (F.vertex t))) ⊆
      ⋃ t ∈ Finset.univ.filter fun t => p ((h.colouringEquiv N c).pigments t),
        convexHull ℝ (range (F'.vertex t)) := by
  refine iUnion₂_subset fun t ht => hull_subset_of_inner_subset h.samePolyhedron.left t
    (isClosed_biUnion_finset fun t _ => isClosed_hull t) (points F'.vertex) fun y hy hP => ?_
  obtain ⟨t', ht'⟩ := h.samePolyhedron.exists_mem_of_inner hy
  have m := h.samePolyhedron.left.meets_of_mem h.samePolyhedron.right h.eq hy hP ht'
  exact mem_iUnion₂.2 ⟨t', Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rw [h.pigments_colouringEquiv c m]; exact (Finset.mem_filter.1 ht).2⟩, ht'⟩

/-- The Euler characteristics of surfaces cut out by pigments agree. -/
theorem eulerChar_filter {N : ℕ} (c : Colouring N F.toFoam) (p : Finset (Fin N) → Prop)
    [DecidablePred p] :
    eulerChar F.vertex (Finset.univ.filter fun t => p (c.pigments t)) =
      eulerChar F'.vertex (Finset.univ.filter fun t => p ((h.colouringEquiv N c).pigments t)) := by
  refine eulerChar_eq_of_union_eq h.samePolyhedron.left h.samePolyhedron.right _ _
    ((h.union_subset c p).antisymm ?_)
  have := h.symm.union_subset (h.colouringEquiv N c) p
  rwa [← h.colouringEquiv_symm, Equiv.symm_apply_apply] at this

theorem eulerChar_monochrome {N : ℕ} (c : Colouring N F.toFoam) (i : Fin N) :
    eulerChar F.vertex (c.monochrome i) =
      eulerChar F'.vertex ((h.colouringEquiv N c).monochrome i) :=
  h.eulerChar_filter c fun P => i ∈ P

theorem eulerChar_bichrome {N : ℕ} (c : Colouring N F.toFoam) (i j : Fin N) :
    eulerChar F.vertex (c.bichrome i j) =
      eulerChar F'.vertex ((h.colouringEquiv N c).bichrome i j) :=
  h.eulerChar_filter c fun P => ¬ (i ∈ P ↔ j ∈ P)

end SameFoam

end FloerLinks.Trace
