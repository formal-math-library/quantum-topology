/-
The product of the surface with an interval, pinched over the boundary circle, as a manifold.
-/
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.TopManifold.AmbientChart
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# The pinched cylinder over the surface

Let `d` be the height function of a collar of `∂Σ`: it is the collar coordinate on the collar and
one off it, so it vanishes exactly on `∂Σ`.  The points `(x, t)` with `0 ≤ t ≤ d x` form a compact
3-manifold, the product `Σ × I` with the segments over `∂Σ` pinched; its boundary is the union of
the graphs of `0` and of `d`.

## Main results

* `Surface.OneBoundary.exists_depth`: the height function.
* `Surface.OneBoundary.isTopologicalManifold_pinched`: the pinched cylinder is a manifold, with
  the two graphs as boundary.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace Surface.OneBoundary

variable {g : ℕ} (S : OneBoundary g)

/-- The pinched cylinder below a function `d`. -/
def pinched (d : C(S.carrier, ℝ)) : Set (S.carrier × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ d p.1}

/-- A collar of the boundary circle and the height function which is its coordinate. -/
theorem exists_depth : ∃ (k : C(S.boundary × I, S.carrier)) (d : C(S.carrier, ℝ)),
    IsClosedEmbedding k ∧ (∀ y, k (y, 0) = y) ∧ IsOpen (k '' {p | (p.2 : ℝ) < 1}) ∧
      (∀ p, d (k p) = p.2) ∧ (∀ x, d x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, d x = 0 ↔ x ∈ S.boundary := by
  classical
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar S.isTopologicalManifold
  let D : S.carrier → ℝ := Function.extend k (fun p => (p.2 : ℝ)) (fun _ => 1)
  have hDk : ∀ p, D (k p) = p.2 := fun p => hk.injective.extend_apply _ _ p
  have hDout : ∀ x, x ∉ range k → D x = 1 := fun x hx => Function.extend_apply' _ _ _ hx
  have h1 : ContinuousOn D (range k) := by
    rw [← image_univ, hk.isInducing.continuousOn_image_iff, continuousOn_univ]
    exact (continuous_subtype_val.comp continuous_snd).congr fun p => (hDk p).symm
  have h2 : ContinuousOn D (k '' {p | (p.2 : ℝ) < 1})ᶜ := by
    refine (continuousOn_const (c := (1 : ℝ))).congr fun x hx => ?_
    by_cases hxr : x ∈ range k
    · obtain ⟨p, rfl⟩ := hxr
      rw [hDk]
      exact le_antisymm p.2.2.2 (not_lt.1 fun h => hx ⟨p, h, rfl⟩)
    · exact hDout x hxr
  have hD : Continuous D := continuousOn_univ.1
    ((h1.union_of_isClosed h2 hk.isClosed_range hop.isClosed_compl).mono fun x _ =>
      (em (x ∈ k '' {p | (p.2 : ℝ) < 1})).imp (fun h => image_subset_range _ _ h) id)
  refine ⟨k, ⟨D, hD⟩, hk, hk0, hop, hDk, fun x => ?_, fun x => ?_⟩
  · show D x ∈ _
    by_cases hxr : x ∈ range k
    · obtain ⟨p, rfl⟩ := hxr
      rw [hDk]; exact p.2.2
    · rw [hDout x hxr]; exact ⟨zero_le_one, le_rfl⟩
  · show D x = 0 ↔ _
    constructor
    · intro h
      by_cases hxr : x ∈ range k
      · obtain ⟨⟨y, r⟩, rfl⟩ := hxr
        rw [hDk] at h
        have hr : r = 0 := Subtype.ext h
        rw [hr, hk0]
        exact y.2
      · rw [hDout x hxr] at h
        exact absurd h one_ne_zero
    · intro hx
      rw [show x = k (⟨x, hx⟩, 0) from (hk0 ⟨x, hx⟩).symm, hDk]
      rfl

/-- An interior point of the surface has a chart of the product with the line in which the last
coordinate becomes the coordinate of index `0`. -/
theorem exists_productChart {x : S.carrier} (hx : x ∉ S.boundary) :
    ∃ Θ : OpenPartialHomeomorph (S.carrier × ℝ) (EuclideanSpace ℝ (Fin 3)),
      (∀ t, (x, t) ∈ Θ.source) ∧ ∀ p ∈ Θ.source, p.1 ∉ S.boundary ∧ Θ p 0 = p.2 := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph S.carrier (EuclideanSpace ℝ (Fin 2)),
      x ∈ Ψ.source := by
    by_contra h
    exact hx ((S.isTopologicalManifold.mem_boundary_iff x).2 h)
  refine ⟨((Ψ.restrOpen S.boundaryᶜ S.isClosed_boundary.isOpen_compl).prod
    (OpenPartialHomeomorph.refl ℝ)).transHomeomorph (consCoord 2), fun t => ⟨⟨hΨ, hx⟩, trivial⟩,
    fun p hp => ⟨hp.1.2, consCoord_apply_zero 2 _⟩⟩

/-- The corner map `(a, t) ↦ (2 t - a, a - |2 t - a|)`, carrying the wedge `0 ≤ t ≤ a` onto the
upper half-plane. -/
def wedgeHomeomorph : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (2 * p.2 - p.1, p.1 - |2 * p.2 - p.1|)
  invFun q := (q.2 + |q.1|, (q.1 + (q.2 + |q.1|)) / 2)
  left_inv p := by ext <;> simp
  right_inv q := by
    have e : 2 * ((q.1 + (q.2 + |q.1|)) / 2) - (q.2 + |q.1|) = q.1 := by ring
    ext <;> simp [e]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The corner map sends exactly the wedge into the upper half-plane. -/
theorem wedgeHomeomorph_snd_nonneg_iff (p : ℝ × ℝ) :
    0 ≤ (wedgeHomeomorph p).2 ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 := by
  show 0 ≤ p.1 - |2 * p.2 - p.1| ↔ _
  rw [sub_nonneg, abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- The corner map sends the two sides of the wedge to the axis. -/
theorem wedgeHomeomorph_snd_eq_zero_iff (p : ℝ × ℝ) :
    (wedgeHomeomorph p).2 = 0 ↔ (p.2 = 0 ∧ 0 ≤ p.1) ∨ (p.2 = p.1 ∧ 0 ≤ p.1) := by
  show p.1 - |2 * p.2 - p.1| = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    have h0 : 0 ≤ p.1 := h ▸ abs_nonneg _
    rcases abs_choice (2 * p.2 - p.1) with e | e <;> rw [e] at h
    · exact Or.inr ⟨by linarith, h0⟩
    · exact Or.inl ⟨by linarith, h0⟩
  · rintro (⟨h, h0⟩ | ⟨h, h0⟩)
    · rw [h, mul_zero, zero_sub, abs_neg, abs_of_nonneg h0]
    · rw [h, two_mul, add_sub_cancel_right, abs_of_nonneg h0]

variable {S} {k : C(S.boundary × I, S.carrier)} {d : C(S.carrier, ℝ)}

/-- The pinched cylinder is compact. -/
theorem isCompact_pinched : IsCompact (S.pinched d) := by
  obtain ⟨B, hB⟩ := (isCompact_range d.continuous).bddAbove
  refine (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := B))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (d.continuous.comp continuous_fst))) ?_
  rintro p ⟨h1, h2⟩
  exact ⟨trivial, h1, h2.trans (hB ⟨p.1, rfl⟩)⟩

/-- Every point of the pinched cylinder has a chart in the half-space in which it lies on the
bounding plane exactly when it is at the bottom or at the top. -/
theorem exists_chart_pinched (hk : IsClosedEmbedding k) (hk0 : ∀ y, k (y, 0) = y)
    (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) (hdk : ∀ p, d (k p) = p.2)
    (hd0 : ∀ x, d x = 0 ↔ x ∈ S.boundary) (z : S.pinched d) :
    ∃ Φ : OpenPartialHomeomorph (S.pinched d) (EuclideanHalfSpace 3), z ∈ Φ.source ∧
      ((Φ z).1 0 = 0 ↔ z.1.2 = 0 ∨ z.1.2 = d z.1.1) := by
  obtain ⟨⟨x, t⟩, hz⟩ := z
  by_cases hx : x ∈ S.boundary
  · let y : S.boundary := ⟨x, hx⟩
    obtain ⟨χ, hχ⟩ := exists_chart_boundary (n := 1) (X := S.carrier) y
    have ht : t = 0 := le_antisymm (by simpa [(hd0 x).2 hx] using hz.2) hz.1
    let O : Set (S.boundary × (ℝ × ℝ)) := {p | p.1 ∈ χ.source ∧ p.2.1 < 1}
    let W : Set (S.boundary × (ℝ × ℝ)) :=
      {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 < 1}
    let Θ : OpenPartialHomeomorph (S.boundary × (ℝ × ℝ)) (EuclideanSpace ℝ (Fin 3)) :=
      (((χ.prod wedgeHomeomorph.toOpenPartialHomeomorph).restrOpen {p | p.2.1 < 1}
        (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)).transHomeomorph
        ((Homeomorph.prodAssoc _ _ _).symm.trans
          (((consCoord 1).prodCongr (Homeomorph.refl ℝ)).trans (consCoord 2))))
    have hΘ0 : ∀ p, Θ p 0 = (wedgeHomeomorph p.2).2 := fun p => consCoord_apply_zero 2 _
    let w₀ : W := ⟨(y, (0, 0)), le_rfl, le_rfl, one_pos⟩
    obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpace_chart_of_ambient Θ W (fun p hp => by
        rw [hΘ0, wedgeHomeomorph_snd_nonneg_iff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hp.2⟩⟩) w₀
      ⟨⟨hχ, trivial⟩, show (0 : ℝ) < 1 from one_pos⟩
    let ι : W → (S.boundary × I) × ℝ := fun p =>
      ((p.1.1, ⟨p.1.2.1, p.2.1.trans p.2.2.1, p.2.2.2.le⟩), p.1.2.2)
    have hι : IsEmbedding ι := by
      refine IsEmbedding.of_comp (g := fun q => (q.1.1, ((q.1.2 : ℝ), q.2))) ?_ ?_ ?_
      · exact ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      · exact (continuous_fst.comp continuous_fst).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
      · exact IsEmbedding.subtypeVal
    let e : W → S.pinched d := fun p => ⟨(k (ι p).1, (ι p).2), p.2.1, by
      show p.1.2.2 ≤ d (k (ι p).1)
      rw [hdk]; exact p.2.2.1⟩
    have he : IsOpenEmbedding e := by
      refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val
        ((hk.isEmbedding.prodMap IsEmbedding.id).comp hι), ?_⟩
      · exact (((k.continuous.comp continuous_fst).prodMk continuous_snd).comp
          hι.continuous).subtype_mk _
      · have hr : range e = {z : S.pinched d | z.1.1 ∈ k '' {p | (p.2 : ℝ) < 1}} := by
          ext q
          constructor
          · rintro ⟨p, rfl⟩
            exact ⟨(ι p).1, p.2.2.2, rfl⟩
          · rintro ⟨⟨y', r⟩, hr, he'⟩
            have hle : q.1.2 ≤ r := by
              have h := q.2.2
              rwa [← he', hdk] at h
            exact ⟨⟨(y', ((r : ℝ), q.1.2)), q.2.1, hle, hr⟩, Subtype.ext (Prod.ext he' rfl)⟩
        rw [hr]
        exact hop.preimage (continuous_fst.comp continuous_subtype_val)
    have : Nonempty W := ⟨w₀⟩
    have hez : e w₀ = ⟨(x, t), hz⟩ := Subtype.ext (Prod.ext (hk0 y) ht.symm)
    refine ⟨(he.toOpenPartialHomeomorph e).symm.trans Φ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨⟨w₀, trivial, hez⟩, ?_⟩
      rw [mem_preimage, ← hez, he.toOpenPartialHomeomorph_left_inv]
      exact hΦ
    · have h0 : (((he.toOpenPartialHomeomorph e).symm.trans Φ) ⟨(x, t), hz⟩).1 0 = 0 := by
        rw [← hez, OpenPartialHomeomorph.trans_apply, he.toOpenPartialHomeomorph_left_inv, hΦ0,
          hΘ0]
        exact (wedgeHomeomorph_snd_eq_zero_iff _).2 (Or.inl ⟨rfl, le_rfl⟩)
      exact iff_of_true h0 (Or.inl ht)
  · obtain ⟨Θ, hΘ, hΘ0⟩ := S.exists_productChart hx
    have hpos : 0 < d x := ((hz.1.trans hz.2).lt_of_ne fun h => hx ((hd0 x).1 h.symm))
    rcases hz.2.lt_or_eq with hlt | heq
    · obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpace_chart_of_ambient
        (Θ.restrOpen {p | p.2 < d p.1} (isOpen_lt continuous_snd (d.continuous.comp continuous_fst)))
        (S.pinched d) (fun p hp => ⟨fun h => (hΘ0 p hp.1).2.symm ▸ h.1,
          fun h => ⟨(hΘ0 p hp.1).2 ▸ h, le_of_lt hp.2⟩⟩) ⟨(x, t), hz⟩ ⟨hΘ t, hlt⟩
      refine ⟨Φ, hΦ, ?_⟩
      rw [hΦ0]
      show Θ (x, t) 0 = 0 ↔ _
      rw [(hΘ0 _ (hΘ t)).2]
      exact ⟨Or.inl, fun h => h.resolve_right hlt.ne⟩
    · let shear : (S.carrier × ℝ) ≃ₜ (S.carrier × ℝ) :=
        { toFun := fun p => (p.1, d p.1 - p.2)
          invFun := fun p => (p.1, d p.1 - p.2)
          left_inv := fun p => by simp
          right_inv := fun p => by simp
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpace_chart_of_ambient
        ((shear.toOpenPartialHomeomorph.trans Θ).restrOpen {p | 0 < p.2}
          (isOpen_lt continuous_const continuous_snd))
        (S.pinched d) (fun p hp => by
          show p ∈ S.pinched d ↔ 0 ≤ Θ (p.1, d p.1 - p.2) 0
          rw [(hΘ0 (p.1, d p.1 - p.2) hp.1.2).2, sub_nonneg]
          exact ⟨fun h => h.2, fun h => ⟨le_of_lt hp.2, h⟩⟩) ⟨(x, t), hz⟩
        ⟨⟨trivial, hΘ _⟩, show 0 < t from lt_of_lt_of_eq hpos heq.symm⟩
      refine ⟨Φ, hΦ, ?_⟩
      rw [hΦ0]
      show Θ (x, d x - t) 0 = 0 ↔ _
      rw [(hΘ0 _ (hΘ _)).2, sub_eq_zero]
      exact ⟨fun h => Or.inr h.symm, fun _ => heq.symm⟩

/-- **The pinched cylinder is a manifold** whose boundary is its bottom and top. -/
theorem isTopologicalManifold_pinched (hk : IsClosedEmbedding k) (hk0 : ∀ y, k (y, 0) = y)
    (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) (hdk : ∀ p, d (k p) = p.2)
    (hd0 : ∀ x, d x = 0 ↔ x ∈ S.boundary) :
    IsTopologicalManifold 3 (S.pinched d) ∧
      manifoldBoundary 3 (S.pinched d) = {z | z.1.2 = 0 ∨ z.1.2 = d z.1.1} := by
  have : CompactSpace (S.pinched d) := isCompact_iff_compactSpace.1 isCompact_pinched
  have h := exists_chart_pinched hk hk0 hop hdk hd0
  refine ⟨isTopologicalManifold_of_compactSpace fun z =>
    ⟨(h z).choose, (h z).choose_spec.1⟩, Set.ext fun z => ?_⟩
  obtain ⟨Φ, hΦ, hΦ0⟩ := h z
  exact (mem_boundary_iff_of_mem_source Φ hΦ).trans hΦ0

end Surface.OneBoundary
