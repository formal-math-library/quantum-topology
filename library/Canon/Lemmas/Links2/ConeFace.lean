import Canon.Published2.ConeFace
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

/-!
# Faces of a polyhedral cone and tight inequalities

A face of a polyhedral cone is determined by the inequalities that are tight on it. They are the
inequalities that are tight at a point in its relative interior.

## Main results

* `Published2.ConeFace.tight_injOn`: a face is determined by its tight inequalities.
* `Published2.ConeFace.mem_tight_image_nontrivialFaces`: the sets of inequalities that belong to
  the nontrivial faces.
-/

namespace Published2.ConeFace

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] {a : ι → Module.Dual 𝕜 E} {F : PointedCone 𝕜 E} {x y : E}

/-- The inequalities `0 ≤ a i x` that are tight on `F`. -/
def tight (a : ι → Module.Dual 𝕜 E) (F : PointedCone 𝕜 E) : Set ι :=
  {i | ∀ x ∈ F, a i x = 0}

/-- The points of the cone are those that satisfy all the inequalities. -/
theorem mem_polyhedralCone : x ∈ polyhedralCone a ↔ ∀ i, 0 ≤ a i x :=
  Set.forall_mem_range

/-- Finitely many inequalities `ε v ≤ u` hold together for a small positive `ε`. -/
theorem exists_pos_forall_mul_le [Finite ι] {u v : ι → 𝕜} (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i, u i = 0 → v i ≤ 0) : ∃ ε : 𝕜, 0 < ε ∧ ε < 1 ∧ ∀ i, ε * v i ≤ u i := by
  have key (i : ι) : ∃ δ : Set.Ioi (0 : 𝕜), ∀ ε : 𝕜, 0 < ε → ε ≤ δ → ε * v i ≤ u i := by
    rcases le_or_gt (v i) 0 with hv | hv
    · exact ⟨⟨1, one_pos⟩, fun ε hε _ => (mul_nonpos_of_nonneg_of_nonpos hε.le hv).trans (hu i)⟩
    · have hui : 0 < u i := (hu i).lt_of_ne fun e => hv.not_ge (h i e.symm)
      exact ⟨⟨u i / v i, div_pos hui hv⟩, fun ε _ hδ => (le_div_iff₀ hv).1 hδ⟩
  choose δ hδ using key
  obtain ⟨M, hM⟩ := Finite.exists_ge δ
  have h2 : (0 : 𝕜) < 1 / 2 := by positivity
  exact ⟨min M (1 / 2), lt_min M.2 h2, (min_le_right _ _).trans_lt one_half_lt_one,
    fun i => hδ i _ (lt_min M.2 h2) ((min_le_left _ _).trans (hM i))⟩

variable [Finite ι]

/-- A face contains every point of the cone at which the inequalities that are tight at some point
of the face are tight. -/
theorem mem_of_tight (hF : F.IsFaceOf (polyhedralCone a)) (hx : x ∈ F)
    (hy : y ∈ polyhedralCone a) (h : ∀ i, a i x = 0 → a i y = 0) : y ∈ F := by
  have hx' := mem_polyhedralCone.1 (hF.le hx)
  obtain ⟨ε, hε, -, hle⟩ := exists_pos_forall_mul_le hx' fun i hi => (h i hi).le
  refine hF.mem_of_smul_add_mem (y := x - ε • y) hy (mem_polyhedralCone.2 fun i => ?_) hε
    (by simpa using hx)
  simpa using hle i

/-- Every face has a point at which no inequality is tight but those that are tight on the whole
face. -/
theorem exists_interior (hF : F ≤ polyhedralCone a) :
    ∃ x ∈ F, ∀ i, a i x = 0 → i ∈ tight a F := by
  classical
  have := Fintype.ofFinite ι
  have key (i : ι) : ∃ x ∈ F, a i x = 0 → ∀ y ∈ F, a i y = 0 := by
    by_contra! h
    obtain ⟨h0, y, hy, hne⟩ := h 0 F.zero_mem
    exact hne (h y hy).1
  choose z hz h using key
  refine ⟨∑ i, z i, F.sum_mem fun i _ => hz i, fun i hi => h i ?_⟩
  rw [map_sum] at hi
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mem_polyhedralCone.1 (hF (hz j)) i).1 hi i (Finset.mem_univ i)

/-- A face is determined by the inequalities that are tight on it. -/
theorem tight_injOn : Set.InjOn (tight a) {F | F.IsFaceOf (polyhedralCone a)} := by
  have key {F G : PointedCone 𝕜 E} (hF : F.IsFaceOf (polyhedralCone a))
      (hG : G.IsFaceOf (polyhedralCone a)) (h : tight a F = tight a G) : F ≤ G := fun y hy => by
    obtain ⟨x, hx, hx'⟩ := exists_interior hG.le
    exact mem_of_tight hG hx (hF.le hy) fun i hi => (h.ge (hx' i hi) : _) y hy
  exact fun F hF G hG h => (key hF hG h).antisymm (key hG hF h.symm)

/-- The sets of tight inequalities of the nontrivial faces are those of the points of the cone at
which not all inequalities are tight, but some that is not tight on the whole cone. -/
theorem mem_tight_image_nontrivialFaces {I : Set ι} :
    I ∈ tight a '' nontrivialFaces a ↔ I ≠ Set.univ ∧
      (∃ x ∈ polyhedralCone a, I = {i | a i x = 0}) ∧
        ∃ i ∈ I, ∃ y ∈ polyhedralCone a, a i y ≠ 0 := by
  constructor
  · rintro ⟨F, ⟨hF, hne, hne'⟩, rfl⟩
    obtain ⟨x, hx, hx'⟩ := exists_interior hF.le
    refine ⟨fun h => hne' (hF.lineal_le.antisymm' fun y hy => ⟨hF.le hy, ?_⟩),
      ⟨x, hF.le hx, Set.ext fun i => ⟨fun h => h x hx, hx' i⟩⟩, ?_⟩
    · refine mem_polyhedralCone.2 fun i => ?_
      rw [map_neg, (h.ge (Set.mem_univ i) : _) y hy, neg_zero]
    · by_contra! h
      exact hne (hF.le.antisymm fun y hy => mem_of_tight hF hx hy fun i hi => h i (hx' i hi) y hy)
  · rintro ⟨hI, ⟨x, hx, rfl⟩, i, hi, y, hy, hne⟩
    let F : PointedCone 𝕜 E := polyhedralCone a ⊓ (⨅ j ∈ {j | a j x = 0}, (a j).ker : Submodule 𝕜 E)
    have hF {z : E} : z ∈ F ↔ z ∈ polyhedralCone a ∧ ∀ j, a j x = 0 → a j z = 0 := by simp [F]
    have hxF : x ∈ F := hF.2 ⟨hx, fun _ => id⟩
    refine ⟨F, ⟨⟨fun z hz => (hF.1 hz).1, fun {u v c} hu hv hc h => hF.2 ⟨hu, fun j hj => ?_⟩⟩,
      fun h => hne ((hF.1 (h ▸ hy)).2 i hi), fun h => hI (Set.eq_univ_of_forall fun j => ?_)⟩,
      Set.ext fun j => ⟨fun h => h x hxF, fun h z hz => (hF.1 hz).2 j h⟩⟩
    · have h0 := (hF.1 h).2 j hj
      rw [map_add, map_smul, smul_eq_mul] at h0
      have h1 := mul_nonneg hc.le (mem_polyhedralCone.1 hu j)
      have h2 := mem_polyhedralCone.1 hv j
      exact (mul_eq_zero.1 (by linarith : c * a j u = 0)).resolve_left hc.ne'
    · have h1 := mem_polyhedralCone.1 (PointedCone.mem_lineal.1 (h.le hxF)).2 j
      rw [map_neg, neg_nonneg] at h1
      exact h1.antisymm (mem_polyhedralCone.1 hx j)

end Published2.ConeFace
