/-
Weights of the strata of a complex to the power of their Euler characteristics.
-/
import Canon.Lemmas.DefectTQFT.Bord.CategoryLaws
import Canon.Lemmas.FurtherNotions.RTDefect.StratumEuler

/-!
# Euler characteristic weights

Give every label a weight in a commutative group.  The weight of a complex is the product over its
strata of the weight of the label to the power of the Euler characteristic of the stratum, with
compact supports.  It is a topological invariant and multiplicative for gluings and disjoint unions.

## Main definitions

* `FurtherNotions.RTDefect.weight`: the weight of a complex.
* `FurtherNotions.RTDefect.strataEuler`: the Euler characteristic of the strata of one label.

## Main results

* `FurtherNotions.RTDefect.weight_eq_of_iso`, `FurtherNotions.RTDefect.weight_comp`,
  `FurtherNotions.RTDefect.weight_collared`, `FurtherNotions.RTDefect.weight_prism`,
  `FurtherNotions.RTDefect.weight_union_map`.
-/

noncomputable section

open Finset Topology AlgebraicTopology

universe u v w

namespace FurtherNotions.RTDefect

open DefectTQFT StratifiedComplex

section Complexes

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {G : Type v} [CommGroup G] (wt : (Σ i, L i) → G)

/-- The factor of a simplex of dimension `m - 1` with the given label. -/
def faceWeight (x : Option (Σ i, L i)) (m : ℕ) : G :=
  x.elim 1 fun x => wt x ^ ((-1 : ℤ) ^ (m + 1))

/-- The product over all strata of the weight of the label to the power of the Euler
characteristic of the stratum, computed by simplices. -/
def weight (P : StratifiedComplex L c) : G :=
  ∏ s ∈ P.finite_faces.toFinset, faceWeight wt (P.label s) s.card

open Classical in
/-- The Euler characteristic, with compact supports, of the strata with the label `x`: the
alternating count of their simplices. -/
def strataEuler (P : StratifiedComplex L c) (x : Σ i, L i) : ℤ :=
  ∑ s ∈ P.finite_faces.toFinset with P.label s = some x, (-1 : ℤ) ^ (s.card + 1)

/-- The product of the factors of simplices with one label. -/
theorem prod_faceWeight (F : Finset (Finset ℕ)) (x : Σ i, L i) :
    ∏ s ∈ F, faceWeight wt (some x) s.card = wt x ^ ∑ s ∈ F, (-1 : ℤ) ^ (s.card + 1) :=
  (map_sum (zmultiplesHom (Additive G) (Additive.ofMul (wt x)))
    (fun s : Finset ℕ => (-1 : ℤ) ^ (s.card + 1)) F).symm

/-- The weight depends on the Euler characteristics of the strata alone. -/
theorem weight_congr {P : StratifiedComplex L c} {Q : StratifiedComplex L d}
    (h : ∀ x, strataEuler P x = strataEuler Q x) : weight wt P = weight wt Q := by
  classical
  let T := P.finite_faces.toFinset.image P.label ∪ Q.finite_faces.toFinset.image Q.label
  have key : ∀ {c : ℕ} (R : StratifiedComplex L c) (y : Option (Σ i, L i)),
      ∏ s ∈ R.finite_faces.toFinset with R.label s = y, faceWeight wt (R.label s) s.card =
        y.elim 1 fun x => wt x ^ strataEuler R x := fun R y => by
    rw [prod_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]]
    cases y with
    | none => exact prod_const_one
    | some x => exact prod_faceWeight wt _ x
  rw [weight, weight, ← prod_fiberwise_of_maps_to (t := T) (g := P.label)
    fun s hs => mem_union_left _ (mem_image_of_mem _ hs), ← prod_fiberwise_of_maps_to (t := T)
    (g := Q.label) fun s hs => mem_union_right _ (mem_image_of_mem _ hs)]
  exact prod_congr rfl fun y _ => by rw [key, key]; cases y <;> simp [h]

/-- The weight is a topological invariant of the labelled realisation. -/
theorem weight_eq_of_iso {P Q : StratifiedComplex L c} (e : Iso P Q) : weight wt P = weight wt Q :=
  weight_congr wt fun x => by
    classical
    refine sum_eq_of_homeomorph e.toHomeomorph (fun s hs => (Set.Finite.mem_toFinset _).1
      (mem_filter.1 hs).1) (fun s hs => (Set.Finite.mem_toFinset _).1 (mem_filter.1 hs).1)
      fun z => ?_
    rw [mem_filter, mem_filter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact and_congr (iff_of_true (e.toHomeomorph z).2.2.2.1 z.2.2.2.1)
      (by rw [← labelAt, ← labelAt, e.labelAt_eq])

open Classical in
/-- The Euler characteristic of the strata of one label is a weight. -/
theorem weight_single (P : StratifiedComplex L c) (x : Σ i, L i) :
    weight (fun y => if y = x then Multiplicative.ofAdd 1 else 1) P =
      Multiplicative.ofAdd (strataEuler P x) := by
  rw [strataEuler, sum_filter, ofAdd_sum, weight]
  refine prod_congr rfl fun s _ => ?_
  rcases P.label s with _ | y
  · simp [faceWeight]
  · by_cases h : y = x
    · simp [faceWeight, h, ← ofAdd_zsmul]
    · simp [faceWeight, h]

/-- A renaming that is injective on the vertices is injective on the simplices. -/
theorem injOn_image_faces {P : StratifiedComplex L c} {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) :
    Set.InjOn (image f) P.faces := fun s hs t ht hst => by
  refine coe_injective ((hf.image_eq_image_iff (coe_subset_vertices hs)
    (coe_subset_vertices ht)).1 ?_)
  rw [← coe_image, ← coe_image, hst]

/-- Renaming the vertices keeps the weight. -/
theorem weight_map (P : StratifiedComplex L c) {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) :
    weight wt (P.map f) = weight wt P := by
  classical
  symm
  refine prod_bij (fun s _ => s.image f) (fun s hs => ?_) (fun s hs t ht hst => ?_)
    (fun t ht => ?_) fun s hs => ?_
  · exact (Set.Finite.mem_toFinset _).2
      ((mem_faces_map hf).2 ⟨s, (Set.Finite.mem_toFinset _).1 hs, rfl⟩)
  · exact injOn_image_faces hf ((Set.Finite.mem_toFinset _).1 hs)
      ((Set.Finite.mem_toFinset _).1 ht) hst
  · obtain ⟨s, hs, rfl⟩ := (mem_faces_map hf).1 ((Set.Finite.mem_toFinset _).1 ht)
    exact ⟨s, (Set.Finite.mem_toFinset _).2 hs, rfl⟩
  · have hs' := subset_vertexFinset ((Set.Finite.mem_toFinset _).1 hs)
    rw [label_map_image hf hs',
      card_image_of_injOn (hf.mono fun v hv => mem_vertexFinset.1 (hs' hv))]

/-- The weight of a union along a common part. -/
theorem weight_union {A C : StratifiedComplex L c} {N : StratifiedComplex L d} {f : ℕ → ℕ}
    (h : MeetAlong A C N.faces f) (hf : Set.InjOn f N.vertices)
    (hA : ∀ t ∈ N.faces, t.image f ∈ A.faces) (hC : ∀ t ∈ N.faces, t.image f ∈ C.faces)
    (hl : ∀ t ∈ N.faces, (A.union C).label (t.image f) = N.label t) :
    weight wt (A.union C) * weight wt N = weight wt A * weight wt C := by
  classical
  have hu : (A.union C).finite_faces.toFinset =
      A.finite_faces.toFinset ∪ C.finite_faces.toFinset := by
    ext s
    simp only [Set.Finite.mem_toFinset, mem_union]
    exact Set.ext_iff.1 (faces_union A C) s
  have hlA : ∀ s ∈ A.faces, (A.union C).label s = A.label s := (Sub.union_left A C).label_eq
  have hlC : ∀ s ∈ C.faces, (A.union C).label s = C.label s :=
    (Sub.union_right h.label_eq h.orient_eq).label_eq
  have hN : weight wt N = ∏ s ∈ A.finite_faces.toFinset ∩ C.finite_faces.toFinset,
      faceWeight wt ((A.union C).label s) s.card := by
    refine prod_bij (fun t _ => t.image f) (fun t ht => ?_) (fun s hs t ht hst => ?_)
      (fun s hs => ?_) fun t ht => ?_
    · have ht' := (Set.Finite.mem_toFinset _).1 ht
      exact mem_inter.2 ⟨(Set.Finite.mem_toFinset _).2 (hA t ht'),
        (Set.Finite.mem_toFinset _).2 (hC t ht')⟩
    · exact injOn_image_faces hf ((Set.Finite.mem_toFinset _).1 hs)
        ((Set.Finite.mem_toFinset _).1 ht) hst
    · obtain ⟨h1, h2⟩ := mem_inter.1 hs
      obtain ⟨t, ht, rfl, -⟩ := h.exists_image s ((Set.Finite.mem_toFinset _).1 h1)
        ((Set.Finite.mem_toFinset _).1 h2)
      exact ⟨t, (Set.Finite.mem_toFinset _).2 ht, rfl⟩
    · have ht' := (Set.Finite.mem_toFinset _).1 ht
      rw [hl t ht', card_image_of_injOn (hf.mono (coe_subset_vertices ht'))]
  rw [weight, hu, hN, prod_union_inter, weight, weight]
  exact congrArg₂ _ (prod_congr rfl fun s hs => by rw [hlA s ((Set.Finite.mem_toFinset _).1 hs)])
    (prod_congr rfl fun s hs => by rw [hlC s ((Set.Finite.mem_toFinset _).1 hs)])

/-- The weight after the simplices `F` get other labels. -/
theorem weight_relabel {P P' : StratifiedComplex L c} {F : Finset (Finset ℕ)}
    (h : ∀ s ∉ F, P'.label s = P.label s) (hP : ∀ s ∈ F, s ∈ P.faces)
    (hP' : ∀ s ∈ F, s ∈ P'.faces) :
    weight wt P' * ∏ s ∈ F, faceWeight wt (P.label s) s.card =
      weight wt P * ∏ s ∈ F, faceWeight wt (P'.label s) s.card := by
  classical
  have hf : P'.finite_faces.toFinset = P.finite_faces.toFinset := by
    ext s
    simp only [Set.Finite.mem_toFinset]
    by_cases hs : s ∈ F
    · exact iff_of_true (hP' s hs) (hP s hs)
    · exact iff_of_eq (congrArg (fun o : Option _ => o.isSome = true) (h s hs))
  have key : ∀ Q : StratifiedComplex L c, (∀ s ∈ F, s ∈ Q.faces) → weight wt Q =
      (∏ s ∈ Q.finite_faces.toFinset \ F, faceWeight wt (Q.label s) s.card) *
        ∏ s ∈ F, faceWeight wt (Q.label s) s.card := fun Q hQ =>
    (prod_sdiff fun s hs => (Set.Finite.mem_toFinset _).2 (hQ s hs)).symm
  rw [key P hP, key P' hP', hf, prod_congr rfl fun s hs => by rw [h s (mem_sdiff.1 hs).2],
    mul_right_comm]

/-- The weight of a disjoint union. -/
theorem weight_union_map (A C : StratifiedComplex L c) :
    weight wt ((A.map (2 * ·)).union (C.map (2 * · + 1))) = weight wt A * weight wt C := by
  have h := weight_union wt (A := A.map (2 * ·)) (C := C.map (2 * · + 1))
    (N := StratifiedComplex.empty L c) (f := id)
    (MeetAlong.of_disjoint (disjoint_map_two A C)) (Set.injOn_id _)
    (fun t ht => by simp [mem_faces, StratifiedComplex.empty] at ht)
    (fun t ht => by simp [mem_faces, StratifiedComplex.empty] at ht)
    (fun t ht => by simp [mem_faces, StratifiedComplex.empty] at ht)
  have h1 : weight wt (StratifiedComplex.empty L c) = 1 := by
    simp [weight, StratifiedComplex.empty]
  rwa [h1, mul_one, weight_map wt A (injOn_two_mul _),
    weight_map wt C (injOn_two_mul_add_one _)] at h

end Complexes

section Bordisms

open Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M N K : DefectObj D} {G : Type v} [CommGroup G]
  (wt : (Σ i, D.Label i) → G)

/-- The weight of a composite, with that of the cylinder in the middle. -/
theorem weight_comp_mul {W : Prebordism M N} {V : Prebordism N K} (hW : W.HasEnds)
    (hV : V.HasEnds) :
    weight wt (W.comp V).complex * (weight wt N.complex * weight wt N.complex) =
      weight wt W.complex * weight wt (prism N.complex) * weight wt V.complex := by
  have hin : ∀ t ∈ N.complex.faces, ∀ {g : ℕ → ℕ}, (∀ v, collarMap W V (3 * v) = g v) →
      t.image g ∈ ((prism N.complex).map (collarMap W V)).faces := fun t ht g hg =>
    (mem_faces_map (injOn_collarMap hW hV)).2
      ⟨t.image (3 * ·), image_in_mem_faces (hasEnds_cylinder N) ht, by
        rw [image_image]
        exact image_congr fun v _ => hg v⟩
  have hout : ∀ t ∈ N.complex.faces, ∀ {g : ℕ → ℕ}, (∀ v, collarMap W V (3 * v + 2) = g v) →
      t.image g ∈ ((prism N.complex).map (collarMap W V)).faces := fun t ht g hg =>
    (mem_faces_map (injOn_collarMap hW hV)).2
      ⟨t.image (3 * · + 2), image_out_mem_faces (hasEnds_cylinder N) ht, by
        rw [image_image]
        exact image_congr fun v _ => hg v⟩
  have h1 := weight_union wt (meet_left hW hV)
    ((injOn_three Set.univ).comp hW.injOn_out (Set.mapsTo_univ _ _))
    (fun t ht => (mem_faces_map (injOn_three _)).2 ⟨_, image_out_mem_faces hW ht, image_image⟩)
    (fun t ht => hin t ht fun v => by rw [collarMap_low W V (by omega)]; simp)
    (fun t ht => by
      have h := image_out_mem_faces hW ht
      have e : t.image (fun v => 3 * W.outMap v) = (t.image W.outMap).image (3 * ·) :=
        image_image.symm
      rw [e, (Sub.union_left _ _).label_eq _ ((mem_faces_map (injOn_three _)).2 ⟨_, h, rfl⟩),
        label_map_image (injOn_three _) (subset_vertexFinset h), hW.label_out t ht])
  have h2 := weight_union wt (meet_right hW hV)
    ((injOn_three_add_two Set.univ).comp hV.injOn_in (Set.mapsTo_univ _ _))
    (fun t ht => (faces_union _ _).symm ▸ Or.inr (hout t ht fun v => by
      rw [collarMap_high W V (by omega), show (3 * v + 2) / 3 = v by omega]))
    (fun t ht => (mem_faces_map (injOn_three_add_two _)).2
      ⟨_, image_in_mem_faces hV ht, image_image⟩)
    (fun t ht => by
      have h := image_in_mem_faces hV ht
      have e : t.image (fun v => 3 * V.inMap v + 2) = (t.image V.inMap).image (3 * · + 2) := by
        rw [image_image]
        rfl
      rw [e, (Sub.union_right (meet_right hW hV).label_eq (meet_right hW hV).orient_eq).label_eq _
          ((mem_faces_map (injOn_three_add_two _)).2 ⟨_, h, rfl⟩),
        label_map_image (injOn_three_add_two _) (subset_vertexFinset h), hV.label_in t ht])
  rw [weight_map wt _ (injOn_three _), weight_map wt _ (injOn_collarMap hW hV)] at h1
  rw [weight_map wt _ (injOn_three_add_two _)] at h2
  rw [comp_complex, ← mul_assoc, h2, mul_right_comm, h1]

/-- A cylinder has the weight of its base. -/
theorem weight_prism (M : DefectObj D) : weight wt (prism M.complex) = weight wt M.complex := by
  classical
  refine weight_congr wt fun x => ?_
  obtain ⟨e, -, -⟩ := isoRelEnds_cylinder_comp_cylinder M
  have h := weight_comp_mul (fun y => if y = x then Multiplicative.ofAdd (1 : ℤ) else 1)
    (hasEnds_cylinder M) (hasEnds_cylinder M)
  rw [weight_eq_of_iso _ e] at h
  change weight _ (prism M.complex) * _ =
    weight _ (prism M.complex) * _ * weight _ (prism M.complex) at h
  simp only [weight_single, ← ofAdd_add] at h
  have h' := Multiplicative.ofAdd.injective h
  omega

/-- The weight of a composite. -/
theorem weight_comp {W : Prebordism M N} {V : Prebordism N K} (hW : W.HasEnds) (hV : V.HasEnds) :
    weight wt (W.comp V).complex * weight wt N.complex =
      weight wt W.complex * weight wt V.complex := by
  have h := weight_comp_mul wt hW hV
  rw [weight_prism, mul_right_comm, ← mul_assoc] at h
  exact mul_right_cancel h

/-- Collars keep the weight. -/
theorem weight_collared {W : Prebordism M N} (hW : W.HasEnds) :
    weight wt W.collared.complex = weight wt W.complex := by
  have h1 := weight_comp wt (hasEnds_cylinder M) hW
  have h2 := weight_comp wt ((hasEnds_cylinder M).comp hW) (hasEnds_cylinder N)
  rw [show (cylinder M).complex = prism M.complex from rfl, weight_prism, mul_comm] at h1
  rw [show (cylinder N).complex = prism N.complex from rfl, weight_prism] at h2
  exact (mul_right_cancel h2).trans (mul_left_cancel h1)

end Bordisms

end FurtherNotions.RTDefect

end
