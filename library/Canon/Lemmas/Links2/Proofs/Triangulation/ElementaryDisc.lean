/-
Elementary discs in a tetrahedron: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.NormalSurface.Coordinates
import Canon.Lemmas.Links2.Proofs.Triangulation.Simplex

/-!
# Elementary discs

An elementary disc of the proofs is a set of barycentric coordinates, the image of a flat disc on
which the coordinates of one side add up to one half.  An official elementary disc is the
corresponding subset of the triangulated space, the image of a flat disc given by any linear form
that is negative on one side and positive on the other.  Rescaling the coordinates carries every
such flat disc to the first one, so the two notions agree.

## Main definitions

* `Published2.Links.Triangulation.discType`: the disc type of the proofs with a given tetrahedron
  and number.

## Main results

* `Published2.Links.Triangulation.isElementaryDisc_iff`: the two notions agree.
-/

open Set AbstractSimplicialComplex

namespace Published2.Links.Triangulation

section Rescale

variable {n : ℕ} {w x : Fin n → ℝ}

/-- Barycentric coordinates multiplied by weights and made to add up to one again. -/
private noncomputable def rescale (w x : Fin n → ℝ) : Fin n → ℝ :=
  fun v => w v * x v / ∑ u, w u * x u

/-- The weighted sum of barycentric coordinates is positive. -/
private theorem sum_pos (hw : ∀ v, 0 < w v) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    0 < ∑ u, w u * x u := by
  refine (Finset.sum_nonneg fun u _ => mul_nonneg (hw u).le (hx.1 u)).lt_of_ne fun h => ?_
  have h0 : ∀ u, x u = 0 := fun u => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hw u).le (hx.1 u)).1 h.symm u
      (Finset.mem_univ u)
    exact (mul_eq_zero.1 this).resolve_left (hw u).ne'
  exact zero_ne_one ((Finset.sum_eq_zero fun u _ => h0 u).symm.trans hx.2)

/-- Rescaling keeps every face. -/
private theorem rescale_mem (hw : ∀ v, 0 < w v) {t : Finset (Fin n)} (hx : x ∈ closedFace t) :
    rescale w x ∈ closedFace t := by
  have h := sum_pos hw hx.1
  refine ⟨⟨fun v => div_nonneg (mul_nonneg (hw v).le (hx.1.1 v)) h.le, ?_⟩, fun v hv => ?_⟩
  · simp only [rescale]
    rw [← Finset.sum_div, div_self h.ne']
  · simp [rescale, hx.2 v hv]

/-- Rescaling by the inverse weights undoes a rescaling. -/
private theorem rescale_rescale (hw : ∀ v, 0 < w v) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    rescale (fun v => (w v)⁻¹) (rescale w x) = x := by
  have h := (sum_pos hw hx).ne'
  have hterm : ∀ v, (w v)⁻¹ * rescale w x v = x v / ∑ u, w u * x u := fun v => by
    have := (hw v).ne'
    simp only [rescale]
    field_simp
  funext v
  show (w v)⁻¹ * rescale w x v / ∑ u, (w u)⁻¹ * rescale w x u = x v
  simp only [hterm, ← Finset.sum_div, hx.2]
  field_simp

/-- A rescaling undoes the one by the inverse weights. -/
private theorem rescale_rescale_inv (hw : ∀ v, 0 < w v) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    rescale w (rescale (fun v => (w v)⁻¹) x) = x := by
  simpa using rescale_rescale (fun v => inv_pos.2 (hw v)) hx

/-- Rescaling is continuous on the simplex. -/
private theorem continuousOn_rescale (hw : ∀ v, 0 < w v) (s : Finset (Fin n)) :
    ContinuousOn (rescale w) (closedFace s) :=
  continuousOn_pi.2 fun v => ContinuousOn.div (by fun_prop) (by fun_prop)
    fun x hx => (sum_pos hw hx.1).ne'

end Rescale

/-- The image of the section of a simplex by a linear form, negative at the vertices in `D` and
positive at the others, under a self-homeomorphism that keeps the faces is also such an image of the
section on which the coordinates of the vertices in `D` add up to one half. -/
theorem exists_homeomorph_image_half {n : ℕ} {s D : Finset (Fin n)} {E : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → Fin n → ℝ} {c : Fin n → ℝ} (hcont : ContinuousOn φ (closedFace s))
    (hinj : InjOn φ (closedFace s))
    (hface : ∀ t : Finset (Fin n), t ⊆ s → φ '' closedFace t = closedFace t)
    (hneg : ∀ v ∈ D, c v < 0) (hpos : ∀ v ∈ s \ D, 0 < c v)
    (hE : E = φ '' {x | x ∈ closedFace s ∧ ∑ v, c v * x v = 0}) :
    ∃ h : closedFace s ≃ₜ closedFace s,
      (∀ t ⊆ s, ∀ x, (h x).1 ∈ closedFace t ↔ x.1 ∈ closedFace t) ∧
      E = (fun x => (h x).1) '' {x | ∑ v ∈ D, x.1 v = 1 / 2} := by
  have hφs : MapsTo φ (closedFace s) (closedFace s) := fun x hx =>
    (hface s subset_rfl).subset (mem_image_of_mem φ hx)
  -- weights that make the linear form equal to `-1` on one side and to `1` on the other
  let w : Fin n → ℝ := fun v => if v ∈ s then |c v|⁻¹ else 1
  have hc : ∀ v ∈ s, c v ≠ 0 := fun v hv => by
    by_cases hD : v ∈ D
    · exact (hneg v hD).ne
    · exact (hpos v (Finset.mem_sdiff.2 ⟨hv, hD⟩)).ne'
  have hw : ∀ v, 0 < w v := fun v => by
    by_cases hv : v ∈ s
    · simpa [w, hv] using hc v hv
    · simp [w, hv]
  have hw' : ∀ v, 0 < (w v)⁻¹ := fun v => inv_pos.2 (hw v)
  have hform : ∀ x ∈ closedFace s, ∑ v, c v * rescale w x v = 0 ↔ ∑ v ∈ D, x v = 1 / 2 := by
    intro x hx
    have hterm : ∀ v, c v * (w v * x v) = x v - 2 * if v ∈ D then x v else 0 := fun v => by
      by_cases hv : v ∈ s
      · have h0 := hc v hv
        by_cases hD : v ∈ D
        · rw [if_pos hD]
          simp only [w, if_pos hv, abs_of_neg (hneg v hD)]
          field_simp
          ring
        · rw [if_neg hD]
          simp only [w, if_pos hv, abs_of_pos (hpos v (Finset.mem_sdiff.2 ⟨hv, hD⟩))]
          field_simp
          ring
      · simp [hx.2 v hv]
    have hsum : ∑ v, c v * (w v * x v) = 1 - 2 * ∑ v ∈ D, x v := by
      simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.univ_inter, hx.1.2]
    have h1 : ∑ v, c v * rescale w x v = (∑ v, c v * (w v * x v)) / ∑ u, w u * x u := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => (mul_div_assoc _ _ _).symm
    rw [h1, div_eq_zero_iff, or_iff_left (sum_pos hw hx.1).ne', hsum]
    constructor <;> intro h <;> linarith
  -- the homeomorphism of the simplex
  let f : closedFace s → closedFace s := fun x =>
    ⟨φ (rescale w x.1), hφs (rescale_mem hw x.2)⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have h := hcont.comp (continuousOn_rescale hw s) fun x hx => rescale_mem hw hx
    exact continuousOn_iff_continuous_domRestrict.1 h
  have hfb : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h1 := hinj (rescale_mem hw x.2) (rescale_mem hw y.2) (congrArg Subtype.val h)
      refine Subtype.ext ?_
      rw [← rescale_rescale hw x.2.1, h1, rescale_rescale hw y.2.1]
    · obtain ⟨z, hz, hzy⟩ := (hface s subset_rfl).superset y.2
      exact ⟨⟨rescale (fun v => (w v)⁻¹) z, rescale_mem hw' hz⟩,
        Subtype.ext ((congrArg φ (rescale_rescale_inv hw hz.1)).trans hzy)⟩
  have : CompactSpace (closedFace s) := isCompact_iff_compactSpace.1 (isCompact_closedFace s)
  let h : closedFace s ≃ₜ closedFace s :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  refine ⟨h, fun t ht x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_⟩
  · obtain ⟨y, hy, hyx⟩ := (hface t ht).superset hx
    have h1 := hinj (closedFace_mono ht hy) (rescale_mem hw x.2) hyx
    rw [← rescale_rescale hw x.2.1, ← h1]
    exact rescale_mem hw' hy
  · exact (hface t ht).subset (mem_image_of_mem φ (rescale_mem hw hx))
  · rw [hE]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
      refine ⟨⟨rescale (fun v => (w v)⁻¹) x, rescale_mem hw' hx⟩, ?_, ?_⟩
      · exact (hform _ (rescale_mem hw' hx)).1 (by rw [rescale_rescale_inv hw hx.1]; exact h0)
      · exact congrArg φ (rescale_rescale_inv hw hx.1)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rescale w x.1, ⟨rescale_mem hw x.2, (hform x.1 x.2).2 hx⟩, rfl⟩

variable {M : Type*} [TopologicalSpace M]

/-- The disc type of the proofs that belongs to a tetrahedron and the number of a disc type. -/
noncomputable def discType (T : Canon.Triangulation M) :
    {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7 ≃ T.NormalDiscType :=
  (equiv T).discTypeEquiv (Homeomorph.refl M)

/-- **Elementary discs.**  In every triangulation, for every tetrahedron and every type of discs in
it, a set of points of the tetrahedron, given by their barycentric coordinates, is an elementary
disc of the proofs exactly when the corresponding subset of the triangulated space is an official
elementary disc of that type. -/
theorem isElementaryDisc_iff (T : Canon.Triangulation M)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7)
    {E : Set (Fin T.numVertices → ℝ)} (hE : E ⊆ Canon.closedSimplex i.1.1) :
    T.IsElementaryDisc (discType T i) E ↔
      (equiv T).IsElementaryDisc i.1 i.2 (T.homeo '' (Subtype.val ⁻¹' E)) := by
  refine ⟨fun h => (equiv T).isElementaryDisc_of_toOther (Homeomorph.refl M) i h, ?_⟩
  rintro ⟨φ, c, hcont, hinj, hface, hneg, hpos, hEφ⟩
  refine exists_homeomorph_image_half hcont hinj hface hneg hpos ?_
  have hK : closedFace i.1.1 ⊆ ⋃ s ∈ T.complex.faces, closedFace s :=
    subset_biUnion_of_mem (u := fun s : Finset (Fin T.numVertices) => closedFace s) i.1.2.1
  have h := T.homeo.injective.image_injective hEφ
  ext x
  constructor
  · intro hx
    exact (Set.ext_iff.1 h ⟨x, hK (hE hx)⟩).1 hx
  · rintro ⟨y, hy, rfl⟩
    exact (Set.ext_iff.1 h
      ⟨φ y, hK ((hface i.1.1 subset_rfl).subset (mem_image_of_mem φ hy.1))⟩).2 ⟨y, hy, rfl⟩

/-- The official elementary discs are exactly the subsets of the triangulated space that correspond
to elementary discs of the proofs. -/
theorem isElementaryDisc_iff_exists (T : Canon.Triangulation M)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) {δ : Set M} :
    (equiv T).IsElementaryDisc i.1 i.2 δ ↔
      ∃ E, T.IsElementaryDisc (discType T i) E ∧ δ = T.homeo '' (Subtype.val ⁻¹' E) := by
  constructor
  · intro h
    obtain ⟨φ, c, hcont, hinj, hface, hneg, hpos, rfl⟩ := id h
    exact ⟨_, (isElementaryDisc_iff T i (E := φ '' {x | x ∈ closedFace i.1.1 ∧ ∑ v, c v * x v = 0})
      ((image_mono fun x hx => hx.1).trans (hface i.1.1 subset_rfl).subset)).2 h, rfl⟩
  · rintro ⟨E, hE, rfl⟩
    exact (equiv T).isElementaryDisc_of_toOther (Homeomorph.refl M) i hE

end Published2.Links.Triangulation
