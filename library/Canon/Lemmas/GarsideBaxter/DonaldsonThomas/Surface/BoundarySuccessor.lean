/-
The cusps that follow each other along the boundary.
-/
import Canon.Lemmas.FareySet.FareyUnique
import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.SurfaceLift

/-!
# The rotation of the cusps along the boundary

A cusp `x` follows the cusp `v` along the boundary when no cusp lies between them on the
counterclockwise arc from `v` to `x`.  Such a pair is a lift of a boundary edge.  Sending every
cusp that has a follower to it and fixing the others is a permutation of the cusps that commutes
with the group and preserves the cyclic order: the rotation of the special points, read on the
Farey set, with no homeomorphism of the surface.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_boundaryRotation`: the permutation.
* `GarsideBaxter.DonaldsonThomas.isFollower_iff_isBoundaryEdge`: the followers are the second ends
  of the boundary sides of the faces.
-/

open FareySet FareySet.IdealTriangulation

namespace GarsideBaxter.DonaldsonThomas

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {p : X → S}
  {cusp : C → Filter X} {ι : Type*}

/-- The cusp `x` follows `v` along the boundary: they differ and the counterclockwise arc from
`v` to `x` has no cusp between them. -/
def IsFollower (v x : C) : Prop := v ≠ x ∧ ∀ c, ¬ sbtw v c x

/-- At most one cusp follows a given one. -/
theorem IsFollower.unique {v x x' : C} (h : IsFollower v x) (h' : IsFollower v x') : x = x' := by
  by_contra hne
  rcases sbtw_or_sbtw h.1 h'.1 hne with hs | hs
  · exact h'.2 x hs
  · exact h.2 x' hs

/-- A cusp follows at most one cusp. -/
theorem IsFollower.unique_left {v v' x : C} (h : IsFollower v x) (h' : IsFollower v' x) :
    v = v' := by
  by_contra hne
  rcases sbtw_or_sbtw hne h.1 h'.1 with hs | hs
  · exact h.2 v' hs
  · exact h'.2 v hs.cyclic_right

/-- A pair along the boundary is a lift of an edge. -/
theorem IsFollower.isEdge (T : FareySet.IdealTriangulation G p cusp ι) {v x : C}
    (h : IsFollower v x) : T.IsEdge s(v, x) := by
  by_contra hno
  obtain ⟨t, -, a, b, c, d, hab, -, h1, h2⟩ := T.exists_crosses s(v, x) (by simpa using h.1)
    (Option.not_isSome_iff_eq_none.1 hno)
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.2 c h1
  · exact h.2 d h2

/-- The group permutes the pairs along the boundary. -/
theorem IsFollower.smul [IsFareyAction G C] {v x : C} (h : IsFollower v x) (g : G) :
    IsFollower (g • v) (g • x) := by
  refine ⟨fun e => h.1 (smul_left_cancel g e), fun c hc => h.2 (g⁻¹ • c) ?_⟩
  rw [← sbtw_smul_iff g]
  simpa using hc

/-- A cusp on a boundary side has finitely many edges. -/
theorem finite_setOf_isEdge_of_isFollower (T : FareySet.IdealTriangulation G p cusp ι) {v u : C}
    (h : IsFollower v u ∨ IsFollower u v) : {w | T.IsEdge s(v, w)}.Finite := by
  have := T.isFareyAction
  have := T.finite_index
  have hstab : ∀ g : G, g • v = v → g = 1 := by
    intro g hg
    rcases h with h | h
    · refine T.eq_one_of_smul_eq g v u h.1 hg ?_
      have h' := h.smul g
      rw [hg] at h'
      exact h'.unique h
    · refine T.eq_one_of_smul_eq g u v h.1 ?_ hg
      have h' := h.smul g
      rw [hg] at h'
      exact h'.unique_left h
  suffices hfib : ∀ i, {w | T.label s(v, w) = some i}.Finite from
    (Set.finite_iUnion hfib).subset fun w hw => by
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hw
      exact Set.mem_iUnion.2 ⟨i, hi⟩
  intro i
  rcases Set.eq_empty_or_nonempty {w | T.label s(v, w) = some i} with h0 | ⟨w₀, hw₀⟩
  · rw [h0]
    exact Set.finite_empty
  have hg : ∀ {w w' : C}, T.label s(v, w) = some i → T.label s(v, w') = some i → w ≠ w' →
      ∃ g : G, g • v = w' ∧ g • w = v := by
    intro w w' hw hw' hne
    obtain ⟨g, ⟨g1, g2⟩ | hg⟩ := T.exists_smul_eq_mk hw hw'
    · rw [hstab g g1, one_smul] at g2
      exact absurd g2 hne
    · exact ⟨g, hg⟩
  by_cases h2 : ∃ w₁, T.label s(v, w₁) = some i ∧ w₀ ≠ w₁
  · obtain ⟨w₁, hw₁, hne₁⟩ := h2
    refine (Set.toFinite {w₀, w₁}).subset fun w hw => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hno
    push Not at hno
    obtain ⟨g, g1, g2⟩ := hg hw₀ hw₁ hne₁
    obtain ⟨g', g1', g2'⟩ := hg hw₀ hw (Ne.symm hno.1)
    obtain ⟨k, k1, k2⟩ := hg hw₁ hw (Ne.symm hno.2)
    have hk : k = g⁻¹ := by
      refine eq_inv_of_mul_eq_one_left (hstab _ ?_)
      rw [mul_smul, g1, k2]
    rw [hk, inv_smul_eq_iff] at k1
    exact hno.1 (smul_left_cancel g (k1.symm.trans g2.symm))
  · push Not at h2
    exact (Set.toFinite {w₀}).subset fun w hw => (h2 w hw).symm

/-- A cusp follows some cusp exactly when some cusp follows it. -/
theorem exists_isFollower_iff (T : FareySet.IdealTriangulation G p cusp ι) (v : C) :
    (∃ x, IsFollower v x) ↔ ∃ x, IsFollower x v := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  constructor
  · rintro ⟨u, hu⟩
    have hW := finite_setOf_isEdge_of_isFollower T (Or.inl hu)
    obtain ⟨w, hw, hmax⟩ := Set.exists_max_image _ id hW ⟨u, hu.isEdge T⟩
    have hvw : T.IsEdge s(w, v) := by rw [Sym2.eq_swap]; exact hw
    refine ⟨w, hvw.ne, fun c hc => ?_⟩
    obtain ⟨z, hz, -, hzv⟩ := T.exists_face hvw hc
    have hle := hmax z (show T.IsEdge s(v, z) by rw [Sym2.eq_swap]; exact hzv)
    have := hbot w
    have := hbot z
    simp only [hL, id] at hz hle
    grind
  · rintro ⟨u, hu⟩
    have hW := finite_setOf_isEdge_of_isFollower T (Or.inr hu)
    obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ id hW
      ⟨u, show T.IsEdge s(v, u) by rw [Sym2.eq_swap]; exact hu.isEdge T⟩
    refine ⟨w, hw.ne, fun c hc => ?_⟩
    obtain ⟨z, hz, hvz, -⟩ := T.exists_face hw hc
    have hle := hmin z hvz
    have := hbot w
    have := hbot z
    simp only [hL, id] at hz hle
    grind

/-- **The rotation of the cusps along the boundary.**  There is a permutation of the cusps that
commutes with the group, preserves the cyclic order, sends each cusp to the one that follows it
along the boundary and fixes the cusps that none follows. -/
theorem exists_boundaryRotation (T : FareySet.IdealTriangulation G p cusp ι) :
    ∃ φ : C ≃ C, (∀ (g : G) c, φ (g • c) = g • φ c) ∧
      (∀ a b c, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) ∧
      (∀ v x, IsFollower v x → φ v = x) ∧ ∀ v, φ v ≠ v → IsFollower v (φ v) := by
  classical
  have := T.isFareyAction
  let f : C → C := fun v => if h : ∃ x, IsFollower v x then h.choose else v
  have hf1 : ∀ v x, IsFollower v x → f v = x := fun v x h => by
    simp only [f, dif_pos (⟨x, h⟩ : ∃ x, IsFollower v x)]
    exact (Exists.choose_spec (⟨x, h⟩ : ∃ x, IsFollower v x)).unique h
  have hf2 : ∀ v, f v ≠ v → IsFollower v (f v) := fun v hv => by
    by_cases h : ∃ x, IsFollower v x
    · obtain ⟨x, hx⟩ := h
      rwa [hf1 v x hx]
    · exact absurd (dif_neg h) hv
  have hfix : ∀ v, f v = v → ¬ ∃ x, IsFollower v x := fun v hv ⟨x, hx⟩ =>
    hx.1 (hv.symm.trans (hf1 v x hx))
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : f a = a <;> by_cases hb : f b = b
    · exact ha.symm.trans (hab.trans hb)
    · exact absurd ((exists_isFollower_iff T a).2 ⟨b, ha ▸ hab ▸ hf2 b hb⟩) (hfix a ha)
    · exact absurd ((exists_isFollower_iff T b).2 ⟨a, hb ▸ hab.symm ▸ hf2 a ha⟩) (hfix b hb)
    · exact (hf2 a ha).unique_left (hab ▸ hf2 b hb)
  have hsurj : Function.Surjective f := by
    intro x
    by_cases h : ∃ v, IsFollower v x
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, hf1 v x hv⟩
    · exact ⟨x, dif_neg fun hx => h ((exists_isFollower_iff T x).1 hx)⟩
  have hmono : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c) := by
    intro a b c habc
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have hab : f a ≠ f b := hinj.ne fun e => by rw [e] at habc; exact sbtw_irrefl_left habc
    have hbc : f b ≠ f c := hinj.ne fun e => by rw [e] at habc; exact sbtw_irrefl_right habc
    have hac : f a ≠ f c := hinj.ne fun e => by rw [e] at habc; exact sbtw_irrefl_left_right habc
    have key : ∀ v z, f v = v ∨ ¬ sbtw v z (f v) := fun v z =>
      (em (f v = v)).imp id fun hv => (hf2 v hv).2 z
    have k1 := key a b
    have k2 := key b a
    have k3 := key b c
    have k4 := key c a
    have := hbot (f a)
    have := hbot (f b)
    have := hbot (f c)
    have := hbot b
    have := hbot c
    simp only [hL] at habc k1 k2 k3 k4 ⊢
    grind
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun g c => ?_, fun a b c => ⟨fun h => ?_, hmono a b c⟩,
    fun v x h => hf1 v x h, fun v h => hf2 v h⟩
  · change f (g • c) = g • f c
    by_cases hc : f c = c
    · rw [hc]
      by_contra hgc
      refine hfix c hc ⟨g⁻¹ • f (g • c), ?_⟩
      simpa using (hf2 _ hgc).smul g⁻¹
    · exact hf1 _ _ ((hf2 c hc).smul g)
  · change sbtw (f a) (f b) (f c) at h
    by_contra hno
    have hab : a ≠ b := fun e => by rw [e] at h; exact sbtw_irrefl_left h
    have hbc : b ≠ c := fun e => by rw [e] at h; exact sbtw_irrefl_right h
    have hac : a ≠ c := fun e => by rw [e] at h; exact sbtw_irrefl_left_right h
    rcases sbtw_or_sbtw hab hac hbc with h1 | h1
    · exact hno h1
    · exact sbtw_asymm h.cyclic_left (hmono _ _ _ h1)

/-- The first side of a lifted corner runs along the boundary exactly when it lies over a
boundary edge of the triangulation of the surface. -/
theorem isFollower_iff_isBoundaryEdge (T : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    {μ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label μ.side π) {v x y : C} (hc : IsCorner T.label v x y) :
    IsFollower v x ↔ μ.IsBoundaryEdge (μ.side (π (v, x, y)).1 (π (v, x, y)).2) := by
  have := T.isFareyAction
  have h : LiesOver G T.label μ.side := ⟨π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩
  have hiff := h.isInnerEdge_iff (μ.side (π (v, x, y)).1 (π (v, x, y)).2)
  have hlab := hπ.label_eq v x y hc
  refine ⟨fun hf => ?_, fun hb => ?_⟩
  · by_contra hb
    obtain ⟨c, hc'⟩ := hiff.2 hb v x hlab
    exact hf.2 c hc'
  · have hni : ¬ T.IsInnerEdge _ := fun hin => hiff.1 hin hb
    simp only [IsInnerEdge, not_forall, not_exists] at hni
    obtain ⟨a, b, hab, hno⟩ := hni
    have hab' : IsFollower a b := ⟨(T.isEdge_of_label_eq_some hab).ne, hno⟩
    obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hab hlab
    · exact g1 ▸ g2 ▸ hab'.smul g
    · exact absurd hc.1.cyclic_left ((g1 ▸ g2 ▸ hab'.smul g : IsFollower x v).2 y)

end GarsideBaxter.DonaldsonThomas
