import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Published2.GluedStar

/-!
# The open star of a vertex

A point of a tetrahedron lies in the open star of a vertex exactly when its barycentric coordinate
at a corner that lies at the vertex is positive. So the open star is open.

## Main results

* `Published2.GluedStar.corners_perm`: glued corners lie at the same point.
* `Published2.GluedStar.tetrahedronMap_mem_openStar_iff`: the points of the star.
* `Published2.GluedStar.interior_subset_openStar_iff`: the edges, faces and tetrahedra of the star.
* `Published2.GluedStar.isOpen_openStar`: the star is open.
-/

namespace Published2.GluedStar

open TuraevViro hiding truncatedTetrahedron

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (p : M)

/-- A vertex is a point of the tetrahedron unless it is ideal. -/
theorem single_mem_iff (I : Fin 4 → Prop) (a : Fin 4) :
    (Pi.single a 1 : Fin 4 → ℝ) ∈ TuraevViro.truncatedTetrahedron I ↔ ¬I a := by
  refine ⟨fun h ha => ?_, fun h => ⟨single_mem_stdSimplex ℝ a, fun b hb => ?_⟩⟩
  · have := h.2 a ha
    norm_num at this
  · rw [Pi.single_eq_of_ne (by rintro rfl; exact h hb)]
    norm_num

/-- An ideal vertex lies at no point. -/
theorem not_ideal_of_mem {t : T.Tet} {a : Fin 4} (h : (t, a) ∈ corners T p) : ¬T.ideal t a := by
  obtain ⟨x, hx, -⟩ := h
  exact (single_mem_iff _ _).1 (hx ▸ x.2)

/-- A vertex lies at the same point as the vertex that it is glued to. -/
theorem corners_perm (f : T.Face) {a : Fin 4} (ha : a ≠ (T.side (f, false)).2) :
    ((T.side (f, true)).1, T.perm f a) ∈ corners T p ↔
      ((T.side (f, false)).1, a) ∈ corners T p := by
  have key (h : ¬T.ideal (T.side (f, false)).1 a)
      (h' : ¬T.ideal (T.side (f, true)).1 (T.perm f a)) :
      T.tetrahedronMap (T.side (f, true)).1 ⟨_, (single_mem_iff _ _).2 h'⟩ =
        T.tetrahedronMap (T.side (f, false)).1 ⟨_, (single_mem_iff _ _).2 h⟩ := by
    refine congrArg T.homeo (Quot.sound ⟨f, rfl, Pi.single_eq_of_ne ha.symm 1, rfl, ?_⟩).symm
    funext b
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  constructor
  · intro h
    have h' := not_ideal_of_mem T p h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨_, rfl, (key (fun h => h' ((T.ideal_perm f a ha).2 h)) h').symm.trans
      (congrArg _ (Subtype.ext hx.symm))⟩
  · intro h
    have h' := not_ideal_of_mem T p h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨_, rfl, (key h' (fun h => h' ((T.ideal_perm f a ha).1 h))).trans
      (congrArg _ (Subtype.ext hx.symm))⟩

/-- A point on a face has a positive coordinate at a corner at `p` from both sides of the face or
from none. -/
theorem exists_corner_pos_iff {P Q : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)}
    (h : GlueStep T.side T.perm T.ideal P Q) :
    (∃ a, (P.1, a) ∈ corners T p ∧ 0 < (P.2 : Fin 4 → ℝ) a) ↔
      ∃ a, (Q.1, a) ∈ corners T p ∧ 0 < (Q.2 : Fin 4 → ℝ) a := by
  obtain ⟨t, y⟩ := P
  obtain ⟨u, z⟩ := Q
  obtain ⟨f, rfl, h0, rfl, h⟩ := h
  refine Iff.trans (exists_congr fun a => ?_) (T.perm f).surjective.exists.symm
  have hz : (z : Fin 4 → ℝ) (T.perm f a) = (y : Fin 4 → ℝ) a := (congrFun h _).trans (by simp)
  rw [hz]
  refine and_congr_left fun ha => (corners_perm T p f ?_).symm
  rintro rfl
  exact ha.ne' h0

/-- **The points of the star**: a point of a tetrahedron lies in the star of `p` exactly when its
coordinate at a corner at `p` is positive. -/
theorem tetrahedronMap_mem_openStar_iff {t : T.Tet}
    {y : TuraevViro.truncatedTetrahedron (T.ideal t)} : T.tetrahedronMap t y ∈ openStar T p ↔
      ∃ a, (t, a) ∈ corners T p ∧ 0 < (y : Fin 4 → ℝ) a := by
  classical
  constructor
  · rintro ⟨u, s, ⟨a, ha, hc⟩, x, hx, hxy⟩
    exact (QuotInvariant.iff_of_mk_eq
      (S := fun P : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t) =>
        ∃ a, (P.1, a) ∈ corners T p ∧ 0 < (P.2 : Fin 4 → ℝ) a)
      (fun _ _ => exists_corner_pos_iff T p) (T.homeo.injective hxy)).1 ⟨a, hc, (hx a).2 ha⟩
  · rintro ⟨a, hc, ha⟩
    exact ⟨t, Finset.univ.filter fun b => 0 < (y : Fin 4 → ℝ) b, ⟨a, by simpa using ha, hc⟩, y,
      fun b => by simp, rfl⟩

/-- **The simplices of the star**: the interior of an edge, a face or a tetrahedron lies in the star
of `p` exactly when the simplex has a vertex at `p`. -/
theorem interior_subset_openStar_iff {t : T.Tet} {s : Finset (Fin 4)} (hs : s.Nontrivial) :
    (∀ y : TuraevViro.truncatedTetrahedron (T.ideal t), (∀ a, 0 < (y : Fin 4 → ℝ) a ↔ a ∈ s) →
      T.tetrahedronMap t y ∈ openStar T p) ↔ ∃ a ∈ s, (t, a) ∈ corners T p := by
  simp only [tetrahedronMap_mem_openStar_iff]
  refine ⟨fun h => ?_, fun ⟨a, ha, hc⟩ y hy => ⟨a, hc, (hy a).2 ha⟩⟩
  have hc : (2 : ℝ) ≤ s.card := by exact_mod_cast Finset.one_lt_card_iff_nontrivial.2 hs
  have h0 : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨a, hca, ha⟩ := h ⟨fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0,
    ⟨fun a => by
      beta_reduce
      split_ifs
      exacts [h0.le, le_rfl], by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (by linarith)]⟩,
    fun a _ => by
      beta_reduce
      split_ifs
      · exact (inv_anti₀ two_pos hc).trans (by norm_num)
      · norm_num⟩
    fun a => by by_cases ha : a ∈ s <;> simp [ha, hs.nonempty]
  refine ⟨a, ?_, hca⟩
  by_contra hs'
  simp [hs'] at ha

/-- **The open star is open.** -/
theorem isOpen_openStar : IsOpen (openStar T p) := by
  rw [← T.homeo.isOpen_preimage]
  refine (isQuotientMap_quot_mk (r := GlueStep T.side T.perm T.ideal)).isOpen_preimage.1
    (isOpen_sigma_iff.2 fun t => ?_)
  have h : IsOpen (⋃ a ∈ {a | (t, a) ∈ corners T p},
      {y : TuraevViro.truncatedTetrahedron (T.ideal t) | 0 < (y : Fin 4 → ℝ) a}) :=
    isOpen_biUnion fun a _ =>
      isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)
  convert h using 1
  ext y
  exact (tetrahedronMap_mem_openStar_iff T p).trans (by simp)

end Published2.GluedStar
