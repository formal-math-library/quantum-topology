/-
Regular maps of smooth projective varieties to a one-point compactification.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.Extension
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Quotient

/-!
# Regular maps to the one-point compactification

Regular maps of smooth projective varieties to the one-point compactification of the complex points
of a variety can be composed with regular maps of smooth projective varieties, and a map on a
disjoint union is regular when it is regular on both parts.

## Main results

* `FurtherNotions.WeightFiltration.isQuotientAt_of_isRegularToOnePoint`,
  `FurtherNotions.WeightFiltration.isRegularToOnePoint_of_isQuotientAt`: a map is regular when regular
  functions pull back to quotients of polynomials.
* `FurtherNotions.WeightFiltration.isRegularToOnePoint_comp`
* `FurtherNotions.WeightFiltration.isRegularToOnePoint_sum`
-/

open CategoryTheory AlgebraicGeometry Module Module.Grassmannian Set FurtherTheory
open StatementNotions.SchemePoints

namespace FurtherNotions.WeightFiltration

section Pairs

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b : ℕ}
  {V' : Type*} [AddCommGroup V'] [Module K V'] {a' b' : ℕ}
  {S : Set (Grassmannian K V a × Grassmannian K V b)}
  {T : Set (Grassmannian K V' a' × Grassmannian K V' b')}

/-- The empty set is closed. -/
theorem isZariskiClosedPair_empty :
    IsZariskiClosedPair (∅ : Set (Grassmannian K V a × Grassmannian K V b)) :=
  ⟨{1}, fun _ _ _ _ _ => by simp⟩

/-- The identity is regular. -/
theorem isRegularPairMap_id : IsRegularPairMap S S id :=
  isRegularPairMap_iff.2 ⟨isRegularMap_fst, isRegularMap_snd⟩

/-- Constant maps are regular. -/
theorem isRegularPairMap_const {t : T} : IsRegularPairMap S T fun _ => t :=
  isRegularPairMap_iff.2 ⟨isRegularMap_const _, isRegularMap_const _⟩

end Pairs

attribute [local instance] Grassmannian.classicalTopology

variable {X : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {S S' : SmoothProjectiveVariety}
  {ε : S.points → OnePoint (analyticPoints (Over.mk π))}

/-- A regular function on an open `V` pulls back along a regular map to a quotient of polynomials on
the points with images in `V`. -/
theorem isQuotientAt_of_isRegularToOnePoint (hε : IsRegularToOnePoint π S ε) {V : X.Opens}
    (s : Γ(X, V)) {D : Type*} {κ : D → S.points} {p : D → pointsIn (X := Over.mk π) V}
    (hp : ∀ z, ε (κ z) = (p z).1) {y : S.points} {q : pointsIn (X := Over.mk π) V}
    (hy : ε y = q.1) :
    IsQuotientAt (fun z => (κ z).1) (fun z => evalHom (p z).1 (p z).2 s) y.1 := by
  obtain ⟨P, Q, hQ, h⟩ := hε.2 y q hy V s q.2
  exact ⟨P, Q, hQ, fun z => h (κ z) (p z) (hp z) (p z).2⟩

/-- A map to the one-point compactification is regular when all regular functions pull back to
quotients of polynomials. -/
theorem isRegularToOnePoint_of_isQuotientAt
    (h₀ : IsZariskiClosedPair (Subtype.val '' (ε ⁻¹' {OnePoint.infty})))
    (h : ∀ (V : X.Opens) (s : Γ(X, V))
      (y : {z : S.points × pointsIn (X := Over.mk π) V // ε z.1 = z.2.1}),
        IsQuotientAt (fun z : {z : S.points × pointsIn (X := Over.mk π) V // ε z.1 = z.2.1} =>
          z.1.1.1) (fun z => evalHom z.1.2.1 z.1.2.2 s) y.1.1.1) : IsRegularToOnePoint π S ε := by
  refine ⟨h₀, fun y q hy V s hq => ?_⟩
  obtain ⟨P, Q, hQ, h⟩ := h V s ⟨(y, ⟨q, hq⟩), hy⟩
  exact ⟨P, Q, hQ, fun z q' hz hq' => h ⟨(z, ⟨q', hq'⟩), hz⟩⟩

/-- Regular maps to the one-point compactification can be composed with regular maps. -/
theorem isRegularToOnePoint_comp (hε : IsRegularToOnePoint π S ε) {f : S'.points → S.points}
    (hf : IsRegularPairMap _ _ f) : IsRegularToOnePoint π S' (ε ∘ f) := by
  refine isRegularToOnePoint_of_isQuotientAt ?_ fun V s y => .comp hf (x := y.1.1)
    (isQuotientAt_of_isRegularToOnePoint hε s (fun z => z.2) y.2)
  convert isZariskiClosedPair_preimage hf S'.isZariskiClosed hε.1 using 1
  ext W
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, f y, hy, rfl⟩
  · rintro ⟨hW, y, hy, hyW⟩
    exact ⟨⟨W, hW⟩, by rwa [Subtype.ext hyW] at hy, rfl⟩

/-- The image of a closed set under a regular map with a regular left inverse is closed. -/
theorem isZariskiClosedPair_image {f : S'.points → S.points} {g : S.points → S'.points}
    (hf : IsRegularPairMap _ _ f) (hg : IsRegularPairMap _ _ g) (hgf : ∀ x, g (f x) = x)
    {C : Set S'.points} (hC : IsZariskiClosedPair (Subtype.val '' C)) :
    IsZariskiClosedPair (Subtype.val '' (f '' C)) := by
  convert isZariskiClosedPair_inter (isZariskiClosedPair_preimage hg S.isZariskiClosed hC)
    (isZariskiClosedPair_eqLocus S.isZariskiClosed (isRegularPairMap_comp hf hg)
      (isRegularPairMap_inclusion subset_rfl)) using 1
  ext W
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨(f x).2, x, hx, congrArg Subtype.val (hgf x).symm⟩, (f x).2, congrArg f (hgf x)⟩
  · rintro ⟨⟨hW, x, hx, hxW⟩, _, h⟩
    rw [Subtype.ext hxW] at hx
    exact ⟨_, ⟨_, hx, rfl⟩, congrArg Subtype.val h⟩

/-- A closed set of the first part is closed in a disjoint union. -/
theorem isZariskiClosedPair_image_sumInl {C : Set S.points}
    (hC : IsZariskiClosedPair (Subtype.val '' C)) :
    IsZariskiClosedPair (Subtype.val '' (sumInl S S' '' C)) := by
  obtain rfl | ⟨x, -⟩ := C.eq_empty_or_nonempty
  · simpa using isZariskiClosedPair_empty
  · exact isZariskiClosedPair_image (isRegularPairMap_sumHomeo_inl S S')
      (isRegularPairMap_sumElim (f := id) (g := fun _ => x) isRegularPairMap_id
        isRegularPairMap_const) (sumElim_inl _ _) hC

/-- A closed set of the second part is closed in a disjoint union. -/
theorem isZariskiClosedPair_image_sumInr {C : Set S'.points}
    (hC : IsZariskiClosedPair (Subtype.val '' C)) :
    IsZariskiClosedPair (Subtype.val '' (sumInr S S' '' C)) := by
  obtain rfl | ⟨x, -⟩ := C.eq_empty_or_nonempty
  · simpa using isZariskiClosedPair_empty
  · exact isZariskiClosedPair_image (isRegularPairMap_sumHomeo_inr S S')
      (isRegularPairMap_sumElim (f := fun _ => x) (g := id) isRegularPairMap_const
        isRegularPairMap_id) (sumElim_inr _ _) hC

/-- Let `S` be a regular retract of `N` such that the other points lie in a closed set.  If a map
`ε` is regular on `S`, then regular functions pull back along `ε` to quotients near the points
outside of this set. -/
theorem isQuotientAt_of_retract {N : SmoothProjectiveVariety}
    {ε : N.points → OnePoint (analyticPoints (Over.mk π))} {i : S.points → N.points}
    (hε : IsRegularToOnePoint π S fun x => ε (i x)) {r : N.points → S.points}
    (hr : IsRegularPairMap _ _ r) (hri : ∀ x, r (i x) = x) {C : Set N.points}
    (hC : IsZariskiClosedPair (Subtype.val '' C)) (hCi : ∀ z, z ∈ C ∨ z ∈ range i) {V : X.Opens}
    (s : Γ(X, V)) (y : {z : N.points × pointsIn (X := Over.mk π) V // ε z.1 = z.2.1})
    (hy : y.1.1 ∉ C) :
    IsQuotientAt (fun z : {z : N.points × pointsIn (X := Over.mk π) V // ε z.1 = z.2.1} =>
      z.1.1.1) (fun z => evalHom z.1.2.1 z.1.2.2 s) y.1.1.1 := by
  have hεr : ∀ z ∉ C, ε (i (r z)) = ε z := fun z hz => by
    obtain ⟨x, rfl⟩ := (hCi z).resolve_left hz
    rw [hri]
  have hmem : ∀ z : N.points, z.1 ∈ Subtype.val '' C ↔ z ∈ C := fun z =>
    Subtype.val_injective.mem_set_image
  refine .of_notMem hC (mt (hmem _).1 hy) ?_
  exact .comp hr (x := y.1.1) (isQuotientAt_of_isRegularToOnePoint hε s
    (fun z => (hεr _ (mt (hmem _).2 z.2)).trans z.1.2) ((hεr _ hy).trans y.2))

/-- A map of a disjoint union to the one-point compactification is regular when its two parts
are. -/
theorem isRegularToOnePoint_sum {ε : (sum S S').points → OnePoint (analyticPoints (Over.mk π))}
    (h : IsRegularToOnePoint π S fun x => ε (sumInl S S' x))
    (h' : IsRegularToOnePoint π S' fun x => ε (sumInr S S' x)) :
    IsRegularToOnePoint π (sum S S') ε := by
  refine isRegularToOnePoint_of_isQuotientAt ?_ fun V s y => ?_
  · convert isZariskiClosedPair_union (isZariskiClosedPair_image_sumInl (S' := S') h.1)
      (isZariskiClosedPair_image_sumInr (S := S) h'.1) using 1
    rw [← image_union]
    congr 1
    ext z
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_cases z
    · simp [sumInl_injective.eq_iff, sumInr_ne_sumInl]
    · have h0 : Function.Injective (sumInr S S') :=
        (sumHomeo S S').injective.comp Sum.inr_injective
      simp [h0.eq_iff, sumInr_ne_sumInl.symm]
  · obtain ⟨x, hx⟩ | ⟨x, hx⟩ := sum_cases y.1.1
    · refine isQuotientAt_of_retract h (isRegularPairMap_sumElim (f := id) (g := fun _ => x)
        isRegularPairMap_id isRegularPairMap_const) (sumElim_inl _ _) (C := range (sumInr S S'))
          ?_ (fun z => (sum_cases z).symm) s y ?_
      · rw [← image_univ]
        exact isZariskiClosedPair_image_sumInr (by simpa using S'.isZariskiClosed)
      · rintro ⟨y, hy⟩
        exact sumInr_ne_sumInl (hy.trans hx.symm)
    · refine isQuotientAt_of_retract h' (isRegularPairMap_sumElim (f := fun _ => x) (g := id)
        isRegularPairMap_const isRegularPairMap_id) (sumElim_inr _ _) (C := range (sumInl S S'))
          ?_ sum_cases s y ?_
      · rw [← image_univ]
        exact isZariskiClosedPair_image_sumInl (by simpa using S.isZariskiClosed)
      · rintro ⟨y, hy⟩
        exact sumInr_ne_sumInl (hx.trans hy.symm)

end FurtherNotions.WeightFiltration
