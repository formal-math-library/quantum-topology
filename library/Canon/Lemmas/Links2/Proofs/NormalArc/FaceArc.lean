import Canon.Lemmas.Links2.NormalArc.Ends
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.RimLoop
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideProgress
import Canon.Published2.NormalArc

/-!
# Face arcs are normal arcs

`Canon.IsFaceArc` speaks of a path in the triangle of the plane with the vertices `(0, 0)`,
`(1, 0)`, `(0, 1)`, and the official `Published2.NormalArc.IsNormalArc` of a subset of the triangle
of barycentric coordinates.  A path is a face arc exactly when it runs once along a normal arc.

## Main results

* `Published2.Links.FaceArc.isNormalArc_iff`: the normal arcs are the images of the face arcs.
* `Published2.Links.FaceArc.isFaceArc_iff`: the face arcs are the injective paths whose images are
  normal arcs.
-/

open Set Topology

namespace Published2.Links.FaceArc

open NormalArc Canon

/-- The point of the triangle in the plane with the barycentric coordinates `x`. -/
noncomputable def planePoint (x : stdSimplex ℝ (Fin 3)) : EuclideanPlane := stdTriangleCombo x

/-- The barycentric coordinates of the point `planePoint x` are the coordinates of `x`. -/
theorem coord_planePoint (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    stdTriangleCoord k (planePoint x) = x k :=
  stdTriangleCoord_combo (by rw [← Fin.sum_univ_three]; exact stdSimplex.sum_eq_one x) k

/-- Different coordinates give different points. -/
theorem injective_planePoint : Function.Injective planePoint := fun x y h =>
  Subtype.ext (funext fun k => (coord_planePoint x k).symm.trans (h ▸ coord_planePoint y k))

/-- The point depends continuously on its coordinates. -/
theorem continuous_planePoint : Continuous planePoint := by
  have h : ∀ k, Continuous fun x : stdSimplex ℝ (Fin 3) => x k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  exact (((h 0).smul continuous_const).add ((h 1).smul continuous_const)).add
    ((h 2).smul continuous_const)

/-- Every point of the triangle has barycentric coordinates. -/
theorem exists_planePoint_eq {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    ∃ x, planePoint x = z := by
  refine ⟨⟨fun k => stdTriangleCoord k z, mem_stdTriangle_iff_coord.1 hz, ?_⟩,
    eq_of_stdTriangleCoord_eq fun k => coord_planePoint _ k⟩
  rw [Fin.sum_univ_three]
  exact sum_stdTriangleCoord z

/-- The open triangle is where no coordinate vanishes. -/
theorem planePoint_mem_interior_iff {x : stdSimplex ℝ (Fin 3)} :
    planePoint x ∈ stdTriangleInterior ↔ ¬∃ k, x k = 0 := by
  rw [mem_stdTriangleInterior_iff_coord, not_exists]
  exact forall_congr' fun k => by
    rw [coord_planePoint]
    exact (x.2.1 k).lt_iff_ne.trans ne_comm

/-- The open side from the vertex `k` to the vertex `k + 1` is where the coordinate of the third
vertex is the only one that vanishes. -/
theorem planePoint_mem_side_iff {x : stdSimplex ℝ (Fin 3)} {k : Fin 3} :
    planePoint x ∈ stdTriangleSide k ↔ ∀ j, x j = 0 ↔ j = k + 2 := by
  have hx : x 0 + x 1 + x 2 = 1 := by rw [← Fin.sum_univ_three]; exact stdSimplex.sum_eq_one x
  constructor
  · intro h
    have h1 : planePoint x 0 = x 1 := coord_planePoint x 1
    have h2 : planePoint x 1 = x 2 := coord_planePoint x 2
    have hc := stdTriangleSide_coord h
    rw [h1, h2] at hc
    rcases hc with ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ <;> intro j <;>
      fin_cases j <;> simp <;> linarith
  · intro h
    have hpos : ∀ j, j ≠ k + 2 → 0 < x j := fun j hj =>
      (x.2.1 j).lt_of_ne fun h0 => hj ((h j).1 h0.symm)
    have h0 : x (k + 2) = 0 := (h _).2 rfl
    refine ⟨x k, x (k + 1), hpos _ (by simp), hpos _ (by simp), ?_, ?_⟩
    · fin_cases k <;> simp at h0 ⊢ <;> linarith
    · fin_cases k <;> simp [planePoint, stdTriangleCombo] at h0 ⊢ <;> simp [h0, add_comm]

/-- The path in the plane that runs along a path in the triangle of barycentric coordinates. -/
noncomputable def planePath (γ : unitInterval → stdSimplex ℝ (Fin 3)) (t : ℝ) : EuclideanPlane :=
  planePoint (γ (projIcc 0 1 zero_le_one t))

/-- The path in the plane has the image of the path in the triangle. -/
theorem image_planePath (γ : unitInterval → stdSimplex ℝ (Fin 3)) :
    planePath γ '' Icc 0 1 = planePoint '' range γ := by
  ext z
  simp only [mem_image, mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, by simp [planePath]⟩

/-- A path that runs once along a normal arc is a face arc. -/
theorem isFaceArc_planePath {γ : unitInterval → stdSimplex ℝ (Fin 3)} (hγ : IsEmbedding γ)
    (hb : ∀ t, (∃ k, γ t k = 0) ↔ t = 0 ∨ t = 1) {i j : Fin 3} (hij : i ≠ j)
    (h0 : ∀ k, γ 0 k = 0 ↔ k = i) (h1 : ∀ k, γ 1 k = 0 ↔ k = j) : IsFaceArc (planePath γ) where
  continuousOn :=
    (continuous_planePoint.comp (hγ.continuous.comp continuous_projIcc)).continuousOn
  injOn s hs t ht h := by
    have := hγ.injective (injective_planePoint h)
    rwa [projIcc_of_mem _ hs, projIcc_of_mem _ ht, Subtype.mk.injEq] at this
  mapsTo t ht := planePoint_mem_interior_iff.2 fun h => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rcases (hb _).1 h with h | h <;>
      rw [projIcc_of_mem _ ht', ← Subtype.coe_inj] at h
    exacts [ht.1.ne' h, ht.2.ne h]
  exists_sides := by
    have hk : ∀ k : Fin 3, k + 1 + 2 = k := by decide
    refine ⟨i + 1, j + 1, fun h => hij (add_right_cancel h), ?_, ?_⟩
    · rw [planePath, projIcc_left, planePoint_mem_side_iff, hk]
      exact h0
    · rw [planePath, projIcc_right, planePoint_mem_side_iff, hk]
      exact h1

/-- The triangle of barycentric coordinates is embedded in the plane. -/
theorem isEmbedding_planePoint : IsEmbedding planePoint :=
  (continuous_planePoint.isClosedEmbedding injective_planePoint).isEmbedding

/-- The image of a face arc is a normal arc. -/
theorem exists_isNormalArc {u : ℝ → EuclideanPlane} (hu : IsFaceArc u) :
    ∃ A, IsNormalArc A ∧ u '' Icc 0 1 = planePoint '' A := by
  choose γ hγ using fun t : unitInterval => exists_planePoint_eq (hu.mapsTo_stdTriangle t.2)
  have hcont : Continuous γ := isEmbedding_planePoint.continuous_iff.2 <| by
    rw [show planePoint ∘ γ = (Icc (0 : ℝ) 1).domRestrict u from funext hγ]
    exact hu.continuousOn.domRestrict
  have hinj : Function.Injective γ := fun s t h =>
    Subtype.ext (hu.injOn s.2 t.2 (by rw [← hγ, ← hγ, h]))
  have hb : ∀ (t : unitInterval) {k}, u t ∈ stdTriangleSide k → ∀ j, γ t j = 0 ↔ j = k + 2 :=
    fun t k h => planePoint_mem_side_iff.1 (hγ t ▸ h)
  obtain ⟨k, l, hkl, h0, h1⟩ := hu.exists_sides
  refine ⟨range γ, ⟨γ, (hcont.isClosedEmbedding hinj).isEmbedding, rfl, fun t => ⟨fun h => ?_, ?_⟩,
    k + 2, l + 2, fun h => hkl (add_right_cancel h), hb 0 h0, hb 1 h1⟩, ?_⟩
  · by_contra ht
    rw [not_or] at ht
    refine planePoint_mem_interior_iff.1 (?_ : planePoint (γ t) ∈ _) h
    exact hγ t ▸ hu.mapsTo
      ⟨unitInterval.pos_iff_ne_zero.2 ht.1, unitInterval.lt_one_iff_ne_one.2 ht.2⟩
  · rintro (rfl | rfl)
    exacts [⟨_, (hb 0 h0 _).2 rfl⟩, ⟨_, (hb 1 h1 _).2 rfl⟩]
  · rw [← range_comp, show planePoint ∘ γ = u ∘ Subtype.val from funext hγ, range_comp,
      Subtype.range_coe]

/-- **Normal arcs agree.**  A subset of the triangle is a normal arc, in the official sense, exactly
when it is the image of a path that is a face arc in the sense of `Canon.IsFaceArc`. -/
theorem isNormalArc_iff {A : Set (stdSimplex ℝ (Fin 3))} :
    IsNormalArc A ↔ ∃ u, IsFaceArc u ∧ u '' Icc 0 1 = planePoint '' A := by
  constructor
  · rintro ⟨γ, hγ, rfl, hb, i, j, hij, h0, h1⟩
    exact ⟨planePath γ, isFaceArc_planePath hγ hb hij h0 h1, image_planePath γ⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨B, hB, h'⟩ := exists_isNormalArc hu
    exact injective_planePoint.image_injective (h'.symm.trans h) ▸ hB

/-- **Face arcs agree with normal arcs.**  A path in the plane is a face arc in the sense of
`Canon.IsFaceArc` exactly when it runs, continuously and without repetition, along a normal arc in
the official sense. -/
theorem isFaceArc_iff {u : ℝ → EuclideanPlane} :
    IsFaceArc u ↔ ContinuousOn u (Icc 0 1) ∧ InjOn u (Icc 0 1) ∧
      ∃ A, IsNormalArc A ∧ u '' Icc 0 1 = planePoint '' A := by
  refine ⟨fun hu => ⟨hu.continuousOn, hu.injOn, exists_isNormalArc hu⟩, ?_⟩
  rintro ⟨hc, hi, _, ⟨γ, hγ, rfl, hb, i, j, hij, h0, h1⟩, hA⟩
  have hem : IsEmbedding (planePoint ∘ γ) := isEmbedding_planePoint.comp hγ
  have hex : ∀ t : unitInterval, ∃ s, (planePoint ∘ γ) s = u t := fun t => by
    obtain ⟨_, ⟨s, rfl⟩, h⟩ := hA ▸ mem_image_of_mem u t.2
    exact ⟨s, h⟩
  choose φ hφ using hex
  have hφc : Continuous φ := hem.continuous_iff.2 <| by
    rw [show (planePoint ∘ γ) ∘ φ = (Icc (0 : ℝ) 1).domRestrict u from funext hφ]
    exact hc.domRestrict
  have hφb : Function.Bijective φ := by
    refine ⟨fun s t h => Subtype.ext (hi s.2 t.2 (by rw [← hφ, ← hφ, h])), fun s => ?_⟩
    obtain ⟨t, ht, h⟩ := hA.symm ▸ mem_image_of_mem planePoint (mem_range_self (f := γ) s)
    exact ⟨⟨t, ht⟩, hem.injective ((hφ _).trans h)⟩
  have hends := ends_of_bijective hφc hφb
  have hk : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have hside : ∀ (t s : unitInterval) {k}, φ t = s → (∀ l, γ s l = 0 ↔ l = k) →
      u t ∈ stdTriangleSide (k + 1) := fun t s k hts h => by
    rw [← hφ, hts]
    exact planePoint_mem_side_iff.2 (by rwa [hk])
  refine ⟨hc, hi, fun t ht => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t' : unitInterval, (t' : ℝ) = t := ⟨⟨t, Ioo_subset_Icc_self ht⟩, rfl⟩
    have ht0 : t ≠ 0 := unitInterval.pos_iff_ne_zero.1 ht.1
    have ht1 : t ≠ 1 := unitInterval.lt_one_iff_ne_one.1 ht.2
    rw [← hφ]
    refine planePoint_mem_interior_iff.2 fun h => ?_
    rcases (hb _).1 h with h | h <;> rcases hends with ⟨a, b⟩ | ⟨a, b⟩
    exacts [ht0 (hφb.1 (h.trans a.symm)), ht1 (hφb.1 (h.trans b.symm)),
      ht1 (hφb.1 (h.trans b.symm)), ht0 (hφb.1 (h.trans a.symm))]
  · rcases hends with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨i + 1, j + 1, fun h => hij (add_right_cancel h), hside 0 0 a h0, hside 1 1 b h1⟩
    · exact ⟨j + 1, i + 1, fun h => hij (add_right_cancel h).symm, hside 0 1 a h1, hside 1 0 b h0⟩

end Published2.Links.FaceArc
