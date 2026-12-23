/-
Surgery of a smooth sphere along a curve of a regular level with free inside.
-/
import Canon.Lemmas.Knot.SpanningLevelSet
import Canon.Lemmas.Knot.SpanningStepInside
import Canon.Lemmas.Knot.SphereSurgery.Product
import Canon.Lemmas.Topology.ComponentCount

/-!
# Surgery of a smooth sphere along an innermost curve of a regular level

Let `S` be a smooth sphere of `ℝ³`, let the plane `x = a` be transverse to `S`, and let a smooth
Jordan curve of the plane be a component of the cut of `S` by the plane whose inside contains no
point of `S`.  Cutting `S` along the curve and closing the two wounds by parallel copies of the
disc that the curve bounds gives two disjoint smooth spheres `S₁`, `S₂`, to both of which the
plane is still transverse, with fewer curves in their cuts by the plane.

The change happens in a compact set `N`, which can be taken inside any given neighbourhood `O`
of the closed disc: off `N` the union `S₁ ∪ S₂` is `S`; in `N` the sphere `S₁` lies below the
plane and `S₂` above it; and `S₁ \ N`, `S₂ \ N` are connected.  Moreover, for a given compact set
`A` (a strand of a knot) that meets the plane only over the open disc, there is an open set `W`
which contains the part of `A` in a slab `|x - a| < ε` and in which `S₁` is the plane
`x = a - t` and `S₂` the plane `x = a + t`, with `0 < t < ε`: the caps are flat where the strand
crosses them.

The new pieces of `S₁ ∪ S₂` lie in the open solid cylinder over the open disc, a connected open
set that misses `S`.  The curve has two sides in `S`: the part `S₁ \ N` with the points of `S` in
`N` below the plane, and the part `S₂ \ N` with those above; both are connected and relatively
open in `S`, and near the curve all points of `S` lie in `N`.

The surgery is `Knot.IsSmoothSphere.exists_compression_of_jordan`, made after the flow box
`Knot.exists_diffeomorph_product_of_transverse`, which preserves the first coordinate; so flat
pieces of caps stay flat on the way back.

## Main statements

* `Knot.IsSmoothSphere.image_diffeomorph`: the image of a smooth sphere under a diffeomorphism
  of `ℝ³` is a smooth sphere.
* `Knot.forall_planeCoord_notMem_of_mem_connectedComponentIn`: a component of a cut that starts
  off a closed and open part of the cut stays off it.
* `Knot.connectedComponentIn_level_subset`, `Knot.card_connectedComponents_level_lt`: the cut of
  each of two disjoint closed pieces is a union of components of the old cut, fewer of them.
* `Knot.isConnected_diff_union_levelBox`: a side of the cut curve on a surface that is a
  product near the plane and is cut in two there.
* `Knot.IsSmoothSphere.exists_surgery_sides_of_inside`: the surgery, with the position of the new
  pieces and the two sides of the curve in the sphere.
* `Knot.IsSmoothSphere.exists_surgery_of_inside`: the surgery.
-/

open scoped Manifold ContDiff
open Set Module Bruschlinsky

namespace Knot

/-- The distance of a point of `ℝ³` from its projection to the plane `x = a`. -/
theorem dist_levelPoint_planeCoord (p : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    dist p (levelPoint a (planeCoord p)) = |p 0 - a| := by
  rw [EuclideanSpace.dist_eq]
  simp [levelPoint, planeCoord, Fin.sum_univ_three, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

/-- The box `|x - a| ≤ δ` over a compact set of the plane is compact. -/
theorem isCompact_levelBox {K : Set ℂ} (hK : IsCompact K) (a δ : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} := by
  have h1 : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ planeCoord ⁻¹' K ∧ p 0 = a ∧
      (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) p ≤ 0} := by
    have : {p : EuclideanSpace ℝ (Fin 3) | p ∈ planeCoord ⁻¹' K ∧ p 0 = a ∧
        (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) p ≤ 0} = levelPoint a '' K := by
      ext p
      constructor
      · rintro ⟨hpK, hpa, -⟩
        exact ⟨planeCoord p, hpK, by rw [← hpa, levelPoint_planeCoord]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, rfl, le_rfl⟩
    rw [this]
    exact hK.image (continuous_levelPoint a)
  have h2 := isCompact_slab (U := planeCoord ⁻¹' K)
    (fun p q hp h1 h2 => by rw [mem_preimage, planeCoord_eq_of_eq h1 h2]; exact hp)
    (g := fun _ => (0 : ℝ)) (fun _ _ _ _ => rfl) h1 δ
  have h3 : {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} =
      {p : EuclideanSpace ℝ (Fin 3) | p ∈ planeCoord ⁻¹' K ∧ |p 0 - a| ≤ δ ∧
        (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) p ≤ 0} := by
    ext p
    exact ⟨fun hp => ⟨hp.2, hp.1, le_rfl⟩, fun hp => ⟨hp.2.1, hp.1⟩⟩
  rw [h3]
  exact h2

/-- The image of a smooth sphere under a diffeomorphism of `ℝ³` is a smooth sphere. -/
theorem IsSmoothSphere.image_diffeomorph {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    IsSmoothSphere (Φ '' S) := by
  have h1 := hS.isSpanning.image_diffeomorph Φ
  rw [image_empty] at h1
  have := hS.finite
  let e : ↥S ≃ₜ ↥(Φ '' S) := Φ.toHomeomorph.image S
  refine ⟨h1, Module.Finite.equiv (pullbackEquiv e.symm), ?_⟩
  rw [← hS.finrank_eq_zero]
  exact (pullbackEquiv e.symm).finrank_eq.symm

/-- Let a closed set `J` of the plane be separated from the rest of the cut of `S` by the plane
`x = a`.  Then the connected component in the cut of a point whose plane coordinate is off `J`
has all its plane coordinates off `J`. -/
theorem forall_planeCoord_notMem_of_mem_connectedComponentIn
    {S : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ} {J : Set ℂ} (hJ : IsClosed J)
    (hcl : IsClosed (levelPoint a ⁻¹' S \ J)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) (hpJ : planeCoord p ∉ J) :
    ∀ q ∈ connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p,
      planeCoord q ∉ J := by
  intro q hq hqJ
  have hKL := connectedComponentIn_subset (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p
  have hKpre : IsPreconnected
      (connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p) :=
    isPreconnected_connectedComponentIn
  have hcont : Continuous planeCoord := contDiff_planeCoord.continuous
  have hmem : ∀ y ∈ S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a},
      levelPoint a (planeCoord y) ∈ S := fun y hy => by
    rw [← hy.2, levelPoint_planeCoord]
    exact hy.1
  have hsub : connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆
      planeCoord ⁻¹' J ∪ planeCoord ⁻¹' (levelPoint a ⁻¹' S \ J) := by
    intro y hy
    by_cases hyJ : planeCoord y ∈ J
    · exact Or.inl hyJ
    · exact Or.inr ⟨hmem y (hKL hy), hyJ⟩
  obtain ⟨y, -, hy1, hy2⟩ := (isPreconnected_closed_iff.1 hKpre) _ _ (hJ.preimage hcont)
    (hcl.preimage hcont) hsub ⟨q, hq, hqJ⟩ ⟨p, mem_connectedComponentIn hp, hmem p hp, hpJ⟩
  exact hy2.2 hy1

/-- **A piece of a split cut is a union of components.**  Let `T`, `T'` be disjoint closed sets
whose points on the plane `x = a` are together the points of the cut of `S` off a closed set `J`
of the plane that is separated from the rest of the cut.  Then `T` contains the whole connected
component in the cut of `S` of each of its points on the plane. -/
theorem connectedComponentIn_level_subset {S T T' : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    {J : Set ℂ} (hJ : IsClosed J) (hcl : IsClosed (levelPoint a ⁻¹' S \ J)) (hT : IsClosed T)
    (hT' : IsClosed T') (hTT' : Disjoint T T')
    (hc : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = a → (p ∈ T ∪ T' ↔ p ∈ S ∧ planeCoord p ∉ J))
    {p : EuclideanSpace ℝ (Fin 3)} (hpT : p ∈ T) (hpa : p 0 = a) :
    connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ T := by
  have hp := (hc p hpa).1 (Or.inl hpT)
  have hKL := connectedComponentIn_subset (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p
  have hKJ := forall_planeCoord_notMem_of_mem_connectedComponentIn hJ hcl (p := p)
    ⟨hp.1, hpa⟩ hp.2
  have hsub : connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆
      T ∪ T' := fun q hq => (hc q (hKL hq).2).2 ⟨(hKL hq).1, hKJ q hq⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn
      (F := S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) (x := p))) T T' hT hT' hsub
    (by rw [Set.disjoint_iff_inter_eq_empty.1 hTT', inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn ⟨hp.1, hpa⟩)) (Set.disjoint_left.1 hTT' hpT)

/-- **A piece of a cut that misses a curve has fewer components.**  Let the cut of `S` by the
plane `x = a` have finitely many components and contain a point with plane coordinate in `J`.
If the points of `T` on the plane are points of the cut of `S` with plane coordinates off `J`,
and `T` contains the component in the cut of `S` of each of them, then the cut of `T` has fewer
components than the cut of `S`. -/
theorem card_connectedComponents_level_lt {S T : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    {J : Set ℂ} [Finite (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}))]
    {z : ℂ} (hz : z ∈ J) (hzS : levelPoint a z ∈ S)
    (hT : ∀ p ∈ T, p 0 = a → p ∈ S ∧ planeCoord p ∉ J)
    (hTsat : ∀ p ∈ T, p 0 = a →
      connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ T) :
    Nat.card (ConnectedComponents ↥(T ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
      Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) := by
  have hYX : T ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a} ⊆
      S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a} :=
    fun p hp => ⟨(hT p hp.1 hp.2).1, hp.2⟩
  refine (Set.card_connectedComponents_lt hYX ?_
    fun y hy => subset_inter (hTsat y hy.1 hy.2)
      fun p hp => (connectedComponentIn_subset _ y hp).2).2
  intro heq
  have hmem : levelPoint a z ∈ S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a} := ⟨hzS, rfl⟩
  rw [← heq] at hmem
  exact (hT _ hmem.1 hmem.2).2 hz

/-- The point of the plane `x = c` with complex coordinate `z` depends continuously on the pair
`(c, z)`. -/
theorem continuous_levelPoint_prod : Continuous fun q : ℝ × ℂ => levelPoint q.1 q.2 := by
  have h : (fun q : ℝ × ℂ => levelPoint q.1 q.2) = fun q =>
      q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + complexPlaneInclL q.2 := by
    funext q
    rw [levelPoint_eq_single_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [h]
  fun_prop

/-- **A side of a cut curve on a surface that is cut in two.**  Let the set `S` be a product in
the slab `|x - a| < ε`, and let the points of `S` in the box `|x - a| ≤ δ` over a set `K` of the
plane be the points over a nonempty subset `J` of `K`, with `δ < ε`.  Let `T₁`, `T₂` be disjoint
closed sets whose union agrees with `S` off the box, let `T₁` minus the box be connected, and let
`T₂` lie in the box on the side `σ (x - a) < 0` of the plane, `σ = ± 1`.  Then `S` without `T₂`
and without the part `σ (x - a) ≤ 0` of the box is connected: it consists of `T₁` minus the box
and of the half `0 < σ (x - a)` of the band of `S` in the box. -/
theorem isConnected_diff_union_levelBox {S T₁ T₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {a ε δ σ : ℝ} {J K : Set ℂ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (hδε : δ < ε)
    (hprod : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε →
      (p ∈ S ↔ levelPoint a (planeCoord p) ∈ S))
    (hJK : J ⊆ K) (hJS : ∀ z ∈ J, levelPoint a z ∈ S)
    (hKJ : ∀ z ∈ K, levelPoint a z ∈ S → z ∈ J)
    (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂) (hdisj : Disjoint T₁ T₂)
    (hoff : ∀ p, ¬ (|p 0 - a| ≤ δ ∧ planeCoord p ∈ K) → (p ∈ T₁ ∪ T₂ ↔ p ∈ S))
    (hside : ∀ p ∈ T₂, |p 0 - a| ≤ δ → planeCoord p ∈ K → σ * (p 0 - a) < 0)
    (hconn : IsConnected (T₁ \ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K})) :
    IsConnected (S \ (T₂ ∪ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} ∩
      {p | σ * (p 0 - a) ≤ 0})) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the points of the band on the side `σ`
  have h0 : ∀ (s : ℝ) (z : ℂ), σ * (levelPoint (a + σ * s) z 0 - a) = s := fun s z => by
    rw [levelPoint_apply_zero, add_sub_cancel_left, ← mul_assoc, hσσ, one_mul]
  have habs : ∀ (s : ℝ) (z : ℂ), 0 ≤ s → |levelPoint (a + σ * s) z 0 - a| = s := fun s z hs => by
    rw [abs_eq_sign_mul hσ (by rw [h0]; exact hs), h0]
  have hcont : ∀ z : ℂ, Continuous fun s : ℝ => levelPoint (a + σ * s) z := fun z =>
    continuous_levelPoint_prod.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
  have hbandS : ∀ z ∈ J, ∀ s : ℝ, 0 ≤ s → s < ε → levelPoint (a + σ * s) z ∈ S :=
    fun z hz s hs hsε => by
      rw [hprod _ (by rw [habs s z hs]; exact hsε), planeCoord_levelPoint]
      exact hJS z hz
  -- the outer part of the band lies in `T₁`
  have hout : ∀ z ∈ J, ∀ s : ℝ, δ < s → s < ε → levelPoint (a + σ * s) z ∈
      T₁ \ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} := by
    intro z hz
    have hbox : ∀ s : ℝ, δ < s → levelPoint (a + σ * s) z ∉
        {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} := fun s hs hB => by
      have h1 := hB.1
      rw [habs s z (hδ.le.trans hs.le)] at h1
      exact absurd h1 (not_le.2 hs)
    have hpre : IsPreconnected ((fun s : ℝ => levelPoint (a + σ * s) z) '' Ioo δ ε) :=
      isPreconnected_Ioo.image _ (hcont z).continuousOn
    have hsub : (fun s : ℝ => levelPoint (a + σ * s) z) '' Ioo δ ε ⊆ T₁ ∪ T₂ := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hoff _ (hbox s hs.1)).2 (hbandS z hz s (hδ.le.trans hs.1.le) hs.2)
    have hrim : levelPoint (a + σ * δ) z ∈
        closure ((fun s : ℝ => levelPoint (a + σ * s) z) '' Ioo δ ε) := by
      refine image_closure_subset_closure_image (hcont z) ⟨δ, ?_, rfl⟩
      rw [closure_Ioo hδε.ne]
      exact ⟨le_rfl, hδε.le⟩
    have hT : (fun s : ℝ => levelPoint (a + σ * s) z) '' Ioo δ ε ⊆ T₁ := by
      rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hpre) T₁ T₂ hT₁ hT₂ hsub
        (by rw [Set.disjoint_iff_inter_eq_empty.1 hdisj, inter_empty]) with h | h
      · exact h
      · have hr := closure_minimal h hT₂ hrim
        have h1 := hside _ hr (by rw [habs δ z hδ.le]) (hJK hz)
        rw [h0] at h1
        exact absurd h1 (not_lt.2 hδ.le)
    exact fun s hs hsε => ⟨hT ⟨s, ⟨hs, hsε⟩, rfl⟩, hbox s hs⟩
  -- the band on the side `σ` lies in the set
  have hband : ∀ z ∈ J, (fun s : ℝ => levelPoint (a + σ * s) z) '' Ioo 0 ε ⊆
      S \ (T₂ ∪ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} ∩ {p | σ * (p 0 - a) ≤ 0}) := by
    rintro z hz _ ⟨s, hs, rfl⟩
    refine ⟨hbandS z hz s hs.1.le hs.2, ?_⟩
    rintro (h | h)
    · rcases le_or_gt s δ with hsδ | hsδ
      · have h1 := hside _ h (by rw [habs s z hs.1.le]; exact hsδ) (hJK hz)
        rw [h0] at h1
        exact absurd h1 (not_lt.2 hs.1.le)
      · exact Set.disjoint_left.1 hdisj (hout z hz s hsδ hs.2).1 h
    · have h1 : σ * (levelPoint (a + σ * s) z 0 - a) ≤ 0 := h.2
      rw [h0] at h1
      exact absurd h1 (not_le.2 hs.1)
  have hrest : T₁ \ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} ⊆
      S \ (T₂ ∪ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} ∩ {p | σ * (p 0 - a) ≤ 0}) := by
    rintro p ⟨hp, hpB⟩
    refine ⟨(hoff p hpB).1 (Or.inl hp), ?_⟩
    rintro (h | h)
    · exact Set.disjoint_left.1 hdisj hp h
    · exact hpB h.1
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  refine ⟨⟨x₀, hrest hx₀⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
  by_cases hyB : y ∈ {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K}
  · -- a point of the band
    have hy0 : 0 < σ * (y 0 - a) := by
      by_contra h
      exact hy.2 (Or.inr ⟨hyB, not_lt.1 h⟩)
    have hyabs : |y 0 - a| = σ * (y 0 - a) := abs_eq_sign_mul hσ hy0.le
    have hyε : σ * (y 0 - a) < ε := by
      rw [← hyabs]
      exact lt_of_le_of_lt hyB.1 hδε
    have hzJ : planeCoord y ∈ J :=
      hKJ _ hyB.2 ((hprod y (by rw [hyabs]; exact hyε)).1 hy.1)
    have hyeq : levelPoint (a + σ * (σ * (y 0 - a))) (planeCoord y) = y := by
      rw [← mul_assoc, hσσ, one_mul, add_sub_cancel, levelPoint_planeCoord]
    have hmid : levelPoint (a + σ * ((δ + ε) / 2)) (planeCoord y) ∈
        T₁ \ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} :=
      hout _ hzJ _ (by linarith) (by linarith)
    refine ⟨T₁ \ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K} ∪
      (fun s : ℝ => levelPoint (a + σ * s) (planeCoord y)) '' Ioo 0 ε,
      union_subset hrest (hband _ hzJ), Or.inl hx₀, Or.inr ⟨σ * (y 0 - a), ⟨hy0, hyε⟩, hyeq⟩, ?_⟩
    exact hconn.isPreconnected.union _ hmid
      ⟨(δ + ε) / 2, ⟨by linarith, by linarith⟩, rfl⟩
      (isPreconnected_Ioo.image _ (hcont _).continuousOn)
  · -- a point off the box
    refine ⟨T₁ \ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ K}, hrest, hx₀, ⟨?_, hyB⟩,
      hconn.isPreconnected⟩
    rcases (hoff y hyB).2 hy.1 with h | h
    · exact h
    · exact absurd (Or.inl h) hy.2

/-- **Surgery of a smooth sphere along a curve with free inside.**  Let `S` be a smooth sphere,
let the plane `x = a` be transverse to `S`, and let `γ` be a smooth Jordan curve of the plane
whose points lie on `S`, which is separated from the rest of the cut of `S` by the plane, and
whose inside contains no point of `S`.  Let `O` be an open set that contains the closed disc of
`γ` in the plane, and `A` a compact set whose points on the plane lie over the inside of `γ`.
Then there are disjoint smooth spheres `S₁`, `S₂`, to which the plane is still transverse, a
compact set `N ⊆ O`, an open set `W` and numbers `0 < t < ε` such that:

* `N` lies in the slab `|x - a| < ε`, off `N` the union `S₁ ∪ S₂` is `S`, in `N` the sphere `S₁`
  lies below the plane and `S₂` above it, and `S₁ \ N`, `S₂ \ N` are connected;
* `W` lies in the slab, misses `S`, contains the part of `A` in the slab, and in `W` the sphere
  `S₁` is the plane `x = a - t` and `S₂` is the plane `x = a + t`;
* the union `S₁ ∪ S₂` meets the plane in the cut of `S` without the curve, each of the two
  spheres contains the whole component in the cut of `S` of each of its points on the plane, and
  its cut has fewer components than the cut of `S`;
* the points of `S₁ ∪ S₂` off `S` lie in a preconnected open set `U` that misses `S` and contains
  `W` and the open disc of `γ` in the plane: the new pieces are on the side of the disc;
* `S` without `S₂` and the part `a ≤ x` of `N`, and `S` without `S₁` and the part `x ≤ a` of
  `N`, are connected: these are the two sides of the curve in `S`, the first made of `S₁ \ N` and
  of the points of `S` in `N` below the plane, the second of `S₂ \ N` and of those above;
* the points of `S` in a neighbourhood `V` of the curve lie in `N`. -/
theorem IsSmoothSphere.exists_surgery_sides_of_inside {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) {a : ℝ} (hreg : IsRegularLevel ∅ S a) {γ : Circle → ℂ}
    (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S)
    (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hcell : levelPoint a '' Jordan.cell (range γ) ⊆ O)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsCompact A)
    (hAin : ∀ p ∈ A, p 0 = a → planeCoord p ∈ Jordan.inside (range γ)) :
    ∃ (S₁ S₂ N W : Set (EuclideanSpace ℝ (Fin 3))) (t ε : ℝ), 0 < t ∧ t < ε ∧
      IsSmoothSphere S₁ ∧ IsSmoothSphere S₂ ∧ Disjoint S₁ S₂ ∧
      IsRegularLevel ∅ S₁ a ∧ IsRegularLevel ∅ S₂ a ∧
      IsCompact N ∧ N ⊆ O ∧ (∀ p ∈ N, |p 0 - a| < ε) ∧
      (∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) ∧
      (∀ p ∈ N, p ∈ S₁ → p 0 < a) ∧ (∀ p ∈ N, p ∈ S₂ → a < p 0) ∧
      IsConnected (S₁ \ N) ∧ IsConnected (S₂ \ N) ∧
      IsOpen W ∧ (∀ p ∈ W, |p 0 - a| < ε) ∧ Disjoint W S ∧
      (∀ p ∈ A, |p 0 - a| < ε → p ∈ W) ∧
      (∀ p ∈ W, (p ∈ S₁ ↔ p 0 = a - t) ∧ (p ∈ S₂ ↔ p 0 = a + t)) ∧
      (∀ p, p 0 = a → (p ∈ S₁ ∪ S₂ ↔ p ∈ S ∧ planeCoord p ∉ range γ)) ∧
      (∀ p ∈ S₁, p 0 = a →
        connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ S₁) ∧
      (∀ p ∈ S₂, p 0 = a →
        connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ S₂) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ IsPreconnected U ∧ Disjoint U S ∧
        levelPoint a '' Jordan.inside (range γ) ⊆ U ∧ W ⊆ U ∧ ∀ p ∈ S₁ ∪ S₂, p ∉ S → p ∈ U) ∧
      IsConnected (S \ (S₂ ∪ N ∩ {p | a ≤ p 0})) ∧ IsConnected (S \ (S₁ ∪ N ∩ {p | p 0 ≤ a})) ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ levelPoint a '' range γ ⊆ V ∧ S ∩ V ⊆ N := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0 - a| :=
    continuous_abs.comp (((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).sub continuous_const)
  have hpc : Continuous planeCoord := contDiff_planeCoord.continuous
  -- the flow box at the level `a`
  have hslab : IsClosed {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| ≤ 1} :=
    isClosed_le hc0 continuous_const
  obtain ⟨ε₀, hε₀, Φ, -, hΦ0, hΦc, -, hΦF, -⟩ :=
    exists_diffeomorph_product_of_transverse (a := a) (η := 1) one_pos
      (hS.isCompact.inter_right hslab) isClosed_empty (empty_subset S)
      (fun p hp _ => hS.isSpanning.interior p hp) (fun p hp _ => absurd hp (notMem_empty p))
      (fun p hp hpa => hreg.1 p hp.1 hpa) hreg.2
  have hΦs0 : ∀ q, Φ.symm q 0 = q 0 := fun q => by
    have h1 := hΦ0 (Φ.symm q)
    rw [Φ.apply_symm_apply] at h1
    exact h1.symm
  have hΦsc : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = a → Φ.symm p = p := fun p hp =>
    (Φ.toEquiv.symm_apply_eq).2 (hΦc p hp).symm
  -- membership in images
  have hmem : ∀ (T : Set (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)),
      (p ∈ Φ.symm '' T ↔ Φ p ∈ T) := by
    intro T p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [Φ.apply_symm_apply]
    · intro h
      exact ⟨Φ p, h, Φ.symm_apply_apply p⟩
  have hmemS : ∀ p : EuclideanSpace ℝ (Fin 3), (Φ p ∈ Φ '' S ↔ p ∈ S) := fun p =>
    ⟨fun ⟨q, hq, hqe⟩ => Φ.injective hqe ▸ hq, fun h => mem_image_of_mem _ h⟩
  have hlev : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = a → (p ∈ Φ '' S ↔ p ∈ S) := by
    intro p hp
    rw [← hΦc p hp, hmemS, hΦc p hp]
  have hlevs : ∀ (T : Set (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)),
      p 0 = a → (p ∈ Φ.symm '' T ↔ p ∈ T) := by
    intro T p hp
    rw [hmem, hΦc p hp]
  -- the image of the sphere
  have hS' : IsSmoothSphere (Φ '' S) := hS.image_diffeomorph Φ
  have hreg' : IsRegularLevel ∅ (Φ '' S) a := by
    have h1 := hreg.image_diffeomorph Φ hΦ0
    rwa [image_empty] at h1
  have hprod₀ : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε₀ →
      (p ∈ Φ '' S ↔ levelPoint a (planeCoord p) ∈ Φ '' S) := by
    intro p hp
    rw [hlev _ (levelPoint_apply_zero a _)]
    have h1 := Set.ext_iff.1 hΦF p
    simp only [mem_inter_iff, mem_ofPred_eq, hp, and_true, true_and] at h1
    exact h1
  have hpre : levelPoint a ⁻¹' (Φ '' S) = levelPoint a ⁻¹' S := by
    ext z
    exact hlev _ (levelPoint_apply_zero a z)
  -- a compact part of the open disc that holds the strand near the plane
  have hIo : IsOpen (Jordan.inside (range γ)) :=
    Jordan.isOpen_inside (isCompact_range hγ).isClosed
  have hA0 : IsCompact (A ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a}) :=
    hA.inter_right (isClosed_eq (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const)
  obtain ⟨Q, hQc, hQ₀Q, hQin⟩ := exists_compact_between (hA0.image hpc) hIo
    (by
      rintro _ ⟨p, ⟨hpA, hpa⟩, rfl⟩
      exact hAin p hpA hpa)
  have hcellc : IsCompact (Jordan.cell (range γ)) := by
    have h1 := (isCompact_cell_and_isNull hγ hinj (φ := id) continuous_id
      Function.injective_id).1
    rwa [image_id] at h1
  -- a thin slab: the box over the closed disc goes back into `O`
  obtain ⟨ρ₁, hρ₁, hbox⟩ : ∃ ρ₁ > 0, ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ρ₁ →
      planeCoord p ∈ Jordan.cell (range γ) → Φ.symm p ∈ O := by
    obtain ⟨r, hr, hrO⟩ := (hcellc.image (continuous_levelPoint a)).exists_thickening_subset_open
      (hO.preimage Φ.symm.continuous) (by
        rintro _ ⟨z, hz, rfl⟩
        show Φ.symm (levelPoint a z) ∈ O
        rw [hΦsc _ (levelPoint_apply_zero a z)]
        exact hcell ⟨z, hz, rfl⟩)
    refine ⟨r, hr, fun p hp hpcell => hrO ?_⟩
    rw [Metric.mem_thickening_iff]
    exact ⟨levelPoint a (planeCoord p), ⟨planeCoord p, hpcell, rfl⟩, by
      rw [dist_levelPoint_planeCoord]
      exact hp⟩
  -- a thin slab: the strand lies over the interior of `Q`
  obtain ⟨ρ₂, hρ₂, hAQ⟩ : ∃ ρ₂ > 0, ∀ p ∈ A, |p 0 - a| < ρ₂ →
      planeCoord (Φ p) ∈ interior Q := by
    have hVo : IsOpen {p : EuclideanSpace ℝ (Fin 3) | planeCoord (Φ p) ∈ interior Q} :=
      isOpen_interior.preimage (hpc.comp Φ.continuous)
    have hA' : IsCompact (A \ {p : EuclideanSpace ℝ (Fin 3) | planeCoord (Φ p) ∈ interior Q}) :=
      hA.diff hVo
    rcases (A \ {p : EuclideanSpace ℝ (Fin 3) | planeCoord (Φ p) ∈ interior Q}).eq_empty_or_nonempty
      with hemp | hne
    · refine ⟨1, one_pos, fun p hpA _ => ?_⟩
      by_contra hpV
      have : p ∈ A \ {p : EuclideanSpace ℝ (Fin 3) | planeCoord (Φ p) ∈ interior Q} := ⟨hpA, hpV⟩
      rw [hemp] at this
      exact this
    · obtain ⟨p₀, hp₀, hmin⟩ := hA'.exists_isMinOn hne hc0.continuousOn
      have hpos : 0 < |p₀ 0 - a| := by
        refine lt_of_le_of_ne (abs_nonneg _) fun h0 => hp₀.2 ?_
        have hpa : p₀ 0 = a := by
          have := abs_eq_zero.1 h0.symm
          linarith
        show planeCoord (Φ p₀) ∈ interior Q
        rw [hΦc p₀ hpa]
        exact hQ₀Q ⟨p₀, ⟨hp₀.1, hpa⟩, rfl⟩
      refine ⟨|p₀ 0 - a|, hpos, fun p hpA hp => ?_⟩
      by_contra hpV
      exact absurd (hmin (a := p) ⟨hpA, hpV⟩) (not_le.2 hp)
  -- the compression of the image in a thin slab
  have hε : 0 < min ε₀ (min ρ₁ ρ₂) := lt_min hε₀ (lt_min hρ₁ hρ₂)
  have hεε₀ : min ε₀ (min ρ₁ ρ₂) ≤ ε₀ := min_le_left _ _
  have hερ₁ : min ε₀ (min ρ₁ ρ₂) ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hερ₂ : min ε₀ (min ρ₁ ρ₂) ≤ ρ₂ := (min_le_right _ _).trans (min_le_right _ _)
  generalize min ε₀ (min ρ₁ ρ₂) = ε at hε hεε₀ hερ₁ hερ₂
  obtain ⟨S₁, S₂, δ, t, ht0, htδ, hδε, hsph₁, hsph₂, hdisj, hoff, hlow, hup, hconn₁, hconn₂,
      hflat, hcut, hregs⟩ :=
    hS'.exists_compression_of_jordan hε (fun p hp => hprod₀ p (lt_of_lt_of_le hp hεε₀)) hγ hinj
      hsm (fun z hz => (hlev _ (levelPoint_apply_zero a z)).2 (hγS z hz))
      (by rw [hpre]; exact hcl)
      (fun z hz h => hin z hz ((hlev _ (levelPoint_apply_zero a z)).1 h)) hQc hQin
  obtain ⟨hreg₁, hreg₂⟩ := hregs hreg'
  -- the cut of the two new spheres
  have hcut' : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = a →
      (p ∈ Φ.symm '' S₁ ∪ Φ.symm '' S₂ ↔ p ∈ S ∧ planeCoord p ∉ range γ) := by
    intro p hpa
    rw [mem_union, hlevs S₁ p hpa, hlevs S₂ p hpa, ← mem_union, hcut p hpa, hlev p hpa]
  have hsph₁' : IsSmoothSphere (Φ.symm '' S₁) := hsph₁.image_diffeomorph Φ.symm
  have hsph₂' : IsSmoothSphere (Φ.symm '' S₂) := hsph₂.image_diffeomorph Φ.symm
  have hΦsinj : Function.Injective (Φ.symm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    Φ.symm.injective
  have hdisj' : Disjoint (Φ.symm '' S₁) (Φ.symm '' S₂) :=
    (Set.disjoint_image_iff hΦsinj).2 hdisj
  have hJc : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hsat₁ : ∀ p ∈ Φ.symm '' S₁, p 0 = a →
      connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ Φ.symm '' S₁ :=
    fun p hp hpa => connectedComponentIn_level_subset hJc hcl hsph₁'.isClosed hsph₂'.isClosed
      hdisj' hcut' hp hpa
  have hsat₂ : ∀ p ∈ Φ.symm '' S₂, p 0 = a →
      connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ Φ.symm '' S₂ :=
    fun p hp hpa => connectedComponentIn_level_subset hJc hcl hsph₂'.isClosed hsph₁'.isClosed
      hdisj'.symm (fun p hpa => by rw [union_comm]; exact hcut' p hpa) hp hpa
  -- the count of the components of the cuts
  have hfin : Finite (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) :=
    hS.isSpanning.finite_connectedComponents_level hreg
  -- the product structure in the slab, and the change off the box
  have hprod : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε →
      (p ∈ Φ '' S ↔ levelPoint a (planeCoord p) ∈ Φ '' S) :=
    fun p hp => hprod₀ p (lt_of_lt_of_le hp hεε₀)
  have hSlev : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε →
      (p ∈ S ↔ levelPoint a (planeCoord (Φ p)) ∈ S) := fun p hp => by
    rw [← hmemS p, hprod (Φ p) (by rw [hΦ0]; exact hp), hlev _ (levelPoint_apply_zero a _)]
  have hoff' : ∀ p, p ∉ Φ.symm '' {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)} →
      (p ∈ Φ.symm '' S₁ ∪ Φ.symm '' S₂ ↔ p ∈ S) := by
    intro p hpN
    rw [hmem] at hpN
    rw [mem_union, hmem, hmem, ← mem_union, hoff (Φ p) hpN, hmemS]
  -- the open solid cylinder over the open disc
  have hUpre : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| < ε ∧
      planeCoord (Φ p) ∈ Jordan.inside (range γ)} := by
    have h1 : IsPreconnected ((fun q : ℝ × ℂ => levelPoint q.1 q.2) ''
        (Ioo (a - ε) (a + ε) ×ˢ Jordan.inside (range γ))) :=
      (isPreconnected_Ioo.prod (Jordan.isConnected_inside_range hγ hinj).isPreconnected).image _
        continuous_levelPoint_prod.continuousOn
    have h2 : {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| < ε ∧
        planeCoord (Φ p) ∈ Jordan.inside (range γ)} =
        Φ.symm '' ((fun q : ℝ × ℂ => levelPoint q.1 q.2) ''
          (Ioo (a - ε) (a + ε) ×ˢ Jordan.inside (range γ))) := by
      ext p
      rw [hmem]
      constructor
      · rintro ⟨hpε, hpin⟩
        rw [abs_sub_lt_iff] at hpε
        refine ⟨(p 0, planeCoord (Φ p)), ⟨⟨by linarith, by linarith⟩, hpin⟩, ?_⟩
        show levelPoint (p 0) (planeCoord (Φ p)) = Φ p
        rw [← hΦ0 p, levelPoint_planeCoord]
      · rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, hq⟩
        have h0 : p 0 = s := by
          rw [← hΦ0 p, ← hq]
          exact levelPoint_apply_zero s z
        have hz' : planeCoord (Φ p) = z := by
          rw [← hq]
          exact planeCoord_levelPoint s z
        refine ⟨?_, hz' ▸ hz⟩
        rw [h0, abs_sub_lt_iff]
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [h2]
    exact h1.image _ Φ.symm.continuous.continuousOn
  -- the two sides of the curve
  have hcellS : ∀ z ∈ Jordan.cell (range γ), levelPoint a z ∈ Φ '' S → z ∈ range γ :=
    fun z hz hzS => hz.elim
      (fun h => absurd ((hlev _ (levelPoint_apply_zero a z)).1 hzS) (hin z h)) id
  have hγS' : ∀ z ∈ range γ, levelPoint a z ∈ Φ '' S :=
    fun z hz => (hlev _ (levelPoint_apply_zero a z)).2 (hγS z hz)
  have htrans : ∀ (T H : Set (EuclideanSpace ℝ (Fin 3))) (σ : ℝ),
      (∀ p : EuclideanSpace ℝ (Fin 3), σ * (p 0 - a) ≤ 0 ↔ p ∈ H) →
      (∀ p : EuclideanSpace ℝ (Fin 3), Φ p ∈ H ↔ p ∈ H) →
      Φ.symm '' (Φ '' S \ (T ∪ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)} ∩
        {p | σ * (p 0 - a) ≤ 0})) = S \ (Φ.symm '' T ∪
        Φ.symm '' {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)} ∩ H) := by
    intro T H σ hH hΦH
    ext p
    rw [hmem]
    constructor
    · rintro ⟨hpS, hp⟩
      refine ⟨(hmemS p).1 hpS, ?_⟩
      rintro (h | ⟨hB, ha⟩)
      · exact hp (Or.inl ((hmem T p).1 h))
      · exact hp (Or.inr ⟨(hmem _ p).1 hB, (hH (Φ p)).2 ((hΦH p).2 ha)⟩)
    · rintro ⟨hpS, hp⟩
      refine ⟨(hmemS p).2 hpS, ?_⟩
      rintro (h | ⟨hB, ha⟩)
      · exact hp (Or.inl ((hmem T p).2 h))
      · exact hp (Or.inr ⟨(hmem _ p).2 hB, (hΦH p).1 ((hH (Φ p)).1 ha)⟩)
  have hside₁ : IsConnected (S \ (Φ.symm '' S₂ ∪
      Φ.symm '' {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)} ∩
      {p | a ≤ p 0})) := by
    have h1 := (isConnected_diff_union_levelBox (σ := -1) (K := Jordan.cell (range γ))
      (Or.inr rfl) (ht0.trans htδ) hδε hprod (fun z hz => Or.inr hz) hγS' hcellS
      hsph₁.isClosed hsph₂.isClosed hdisj hoff
      (fun p hp hpδ hpc => by linarith [hup p hp hpδ hpc]) hconn₁).image _
      Φ.symm.continuous.continuousOn
    rwa [htrans S₂ {p | a ≤ p 0} (-1)
      (fun p => ⟨fun h => by show a ≤ p 0; linarith, fun h => by
        have : a ≤ p 0 := h
        linarith⟩)
      (fun p => by show a ≤ Φ p 0 ↔ a ≤ p 0; rw [hΦ0])] at h1
  have hside₂ : IsConnected (S \ (Φ.symm '' S₁ ∪
      Φ.symm '' {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)} ∩
      {p | p 0 ≤ a})) := by
    have h1 := (isConnected_diff_union_levelBox (σ := 1) (K := Jordan.cell (range γ))
      (Or.inl rfl) (ht0.trans htδ) hδε hprod (fun z hz => Or.inr hz) hγS' hcellS
      hsph₂.isClosed hsph₁.isClosed hdisj.symm
      (fun p hp => by rw [union_comm]; exact hoff p hp)
      (fun p hp hpδ hpc => by linarith [hlow p hp hpδ hpc]) hconn₂).image _
      Φ.symm.continuous.continuousOn
    rwa [htrans S₁ {p | p 0 ≤ a} 1
      (fun p => ⟨fun h => by show p 0 ≤ a; linarith, fun h => by
        have : p 0 ≤ a := h
        linarith⟩)
      (fun p => by show Φ p 0 ≤ a ↔ p 0 ≤ a; rw [hΦ0])] at h1
  refine ⟨Φ.symm '' S₁, Φ.symm '' S₂,
    Φ.symm '' {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)},
    {p | |p 0 - a| < ε ∧ planeCoord (Φ p) ∈ interior Q}, t, ε, ht0, htδ.trans hδε, hsph₁',
    hsph₂', hdisj', ?_, ?_, (isCompact_levelBox hcellc a δ).image Φ.symm.continuous, ?_, ?_,
    hoff', ?_, ?_, ?_, ?_, (isOpen_lt hc0 continuous_const).inter
      (isOpen_interior.preimage (hpc.comp Φ.continuous)), fun p hp => hp.1, ?_, ?_, ?_, hcut',
    hsat₁, hsat₂,
    card_connectedComponents_level_lt (mem_range_self 1) (hγS _ (mem_range_self 1))
      (fun p hp hpa => (hcut' p hpa).1 (Or.inl hp)) hsat₁,
    card_connectedComponents_level_lt (mem_range_self 1) (hγS _ (mem_range_self 1))
      (fun p hp hpa => (hcut' p hpa).1 (Or.inr hp)) hsat₂,
    ⟨{p | |p 0 - a| < ε ∧ planeCoord (Φ p) ∈ Jordan.inside (range γ)},
      (isOpen_lt hc0 continuous_const).inter (hIo.preimage (hpc.comp Φ.continuous)), hUpre,
      ?_, ?_, fun p hp => ⟨hp.1, hQin (interior_subset hp.2)⟩, ?_⟩, hside₁, hside₂,
    {p | |p 0 - a| < δ ∧ planeCoord (Φ p) ∉ levelPoint a ⁻¹' S \ range γ},
    (isOpen_lt hc0 continuous_const).inter (hcl.isOpen_compl.preimage (hpc.comp Φ.continuous)),
    ?_, ?_⟩
  · have h1 := hreg₁.image_diffeomorph Φ.symm hΦs0
    rwa [image_empty] at h1
  · have h1 := hreg₂.image_diffeomorph Φ.symm hΦs0
    rwa [image_empty] at h1
  · rintro _ ⟨q, ⟨hqδ, hqc⟩, rfl⟩
    exact hbox q (lt_of_le_of_lt hqδ (hδε.trans_le hερ₁)) hqc
  · rintro _ ⟨q, ⟨hqδ, hqc⟩, rfl⟩
    rw [hΦs0]
    exact lt_of_le_of_lt hqδ hδε
  · intro p hpN hp
    rw [hmem] at hpN hp
    have h1 := hlow (Φ p) hp hpN.1 hpN.2
    rwa [hΦ0] at h1
  · intro p hpN hp
    rw [hmem] at hpN hp
    have h1 := hup (Φ p) hp hpN.1 hpN.2
    rwa [hΦ0] at h1
  · rw [← image_sdiff hΦsinj]
    exact hconn₁.image _ Φ.symm.continuous.continuousOn
  · rw [← image_sdiff hΦsinj]
    exact hconn₂.image _ Φ.symm.continuous.continuousOn
  · rw [Set.disjoint_left]
    rintro p ⟨hpε, hpQ⟩ hpS
    have h1 : Φ p ∈ Φ '' S := mem_image_of_mem _ hpS
    rw [hprod₀ (Φ p) (by rw [hΦ0]; exact lt_of_lt_of_le hpε hεε₀),
      hlev _ (levelPoint_apply_zero a _)] at h1
    exact hin _ (hQin (interior_subset hpQ)) h1
  · intro p hpA hpε
    exact ⟨hpε, hAQ p hpA (lt_of_lt_of_le hpε hερ₂)⟩
  · rintro p ⟨hpε, hpQ⟩
    have h1 := hflat (Φ p) (by rw [hΦ0]; exact hpε) (interior_subset hpQ)
    rw [hΦ0] at h1
    rw [hmem, hmem]
    exact h1
  · -- the cylinder misses the sphere
    rw [Set.disjoint_left]
    rintro p ⟨hpε, hpin⟩ hpS
    exact hin _ hpin ((hSlev p hpε).1 hpS)
  · -- the cylinder contains the open disc
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨by rw [levelPoint_apply_zero, sub_self, abs_zero]; exact ht0.trans (htδ.trans hδε),
      ?_⟩
    show planeCoord (Φ (levelPoint a z)) ∈ Jordan.inside (range γ)
    rw [hΦc _ (levelPoint_apply_zero a z), planeCoord_levelPoint]
    exact hz
  · -- the new pieces lie in the cylinder
    intro p hp hpS
    have hpN : p ∈ Φ.symm '' {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)} := by
      by_contra hpN
      exact hpS ((hoff' p hpN).1 hp)
    rw [hmem] at hpN
    have hpε : |p 0 - a| < ε := by
      rw [← hΦ0 p]
      exact lt_of_le_of_lt hpN.1 hδε
    refine ⟨hpε, hpN.2.elim id fun hzγ => ?_⟩
    exact absurd ((hSlev p hpε).2 (hγS _ hzγ)) hpS
  · -- the neighbourhood of the curve
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨by rw [levelPoint_apply_zero, sub_self, abs_zero]; exact ht0.trans htδ, ?_⟩
    show planeCoord (Φ (levelPoint a z)) ∉ levelPoint a ⁻¹' S \ range γ
    rw [hΦc _ (levelPoint_apply_zero a z), planeCoord_levelPoint]
    exact fun h => h.2 hz
  · rintro p ⟨hpS, hpδ, hpγ⟩
    rw [hmem]
    refine ⟨by rw [hΦ0]; exact hpδ.le, Or.inr ?_⟩
    by_contra hzγ
    exact hpγ ⟨(hSlev p (hpδ.trans hδε)).1 hpS, hzγ⟩

/-- **Surgery of a smooth sphere along a curve with free inside.**  Let `S` be a smooth sphere,
let the plane `x = a` be transverse to `S`, and let `γ` be a smooth Jordan curve of the plane
whose points lie on `S`, which is separated from the rest of the cut of `S` by the plane, and
whose inside contains no point of `S`.  Let `O` be an open set that contains the closed disc of
`γ` in the plane, and `A` a compact set whose points on the plane lie over the inside of `γ`.
Then there are disjoint smooth spheres `S₁`, `S₂`, to which the plane is still transverse, a
compact set `N ⊆ O`, an open set `W` and numbers `0 < t < ε` such that:

* `N` lies in the slab `|x - a| < ε`, off `N` the union `S₁ ∪ S₂` is `S`, in `N` the sphere `S₁`
  lies below the plane and `S₂` above it, and `S₁ \ N`, `S₂ \ N` are connected;
* `W` lies in the slab, misses `S`, contains the part of `A` in the slab, and in `W` the sphere
  `S₁` is the plane `x = a - t` and `S₂` is the plane `x = a + t`;
* the union `S₁ ∪ S₂` meets the plane in the cut of `S` without the curve, each of the two
  spheres contains the whole component in the cut of `S` of each of its points on the plane, and
  its cut has fewer components than the cut of `S`. -/
theorem IsSmoothSphere.exists_surgery_of_inside {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) {a : ℝ} (hreg : IsRegularLevel ∅ S a) {γ : Circle → ℂ}
    (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S)
    (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hcell : levelPoint a '' Jordan.cell (range γ) ⊆ O)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsCompact A)
    (hAin : ∀ p ∈ A, p 0 = a → planeCoord p ∈ Jordan.inside (range γ)) :
    ∃ (S₁ S₂ N W : Set (EuclideanSpace ℝ (Fin 3))) (t ε : ℝ), 0 < t ∧ t < ε ∧
      IsSmoothSphere S₁ ∧ IsSmoothSphere S₂ ∧ Disjoint S₁ S₂ ∧
      IsRegularLevel ∅ S₁ a ∧ IsRegularLevel ∅ S₂ a ∧
      IsCompact N ∧ N ⊆ O ∧ (∀ p ∈ N, |p 0 - a| < ε) ∧
      (∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) ∧
      (∀ p ∈ N, p ∈ S₁ → p 0 < a) ∧ (∀ p ∈ N, p ∈ S₂ → a < p 0) ∧
      IsConnected (S₁ \ N) ∧ IsConnected (S₂ \ N) ∧
      IsOpen W ∧ (∀ p ∈ W, |p 0 - a| < ε) ∧ Disjoint W S ∧
      (∀ p ∈ A, |p 0 - a| < ε → p ∈ W) ∧
      (∀ p ∈ W, (p ∈ S₁ ↔ p 0 = a - t) ∧ (p ∈ S₂ ↔ p 0 = a + t)) ∧
      (∀ p, p 0 = a → (p ∈ S₁ ∪ S₂ ↔ p ∈ S ∧ planeCoord p ∉ range γ)) ∧
      (∀ p ∈ S₁, p 0 = a →
        connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ S₁) ∧
      (∀ p ∈ S₂, p 0 = a →
        connectedComponentIn (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a}) p ⊆ S₂) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = a})) := by
  obtain ⟨S₁, S₂, N, W, t, ε, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, -⟩ :=
    hS.exists_surgery_sides_of_inside hreg hγ hinj hsm hγS hcl hin hO hcell hA hAin
  exact ⟨S₁, S₂, N, W, t, ε, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩

end Knot
