/-
The glued four-manifold is the identification space of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Hausdorff
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.OpenHandlebodyEnd

/-!
# The glued manifold and the identification space

The manifold glued from the products of the interval and three open handlebodies is the
identification space of the product of the triangle and the surface and those of the sides of the
triangle and the handlebodies.

## Main results

* `FloerAnalysis.TripleManifold.exists_isHandlebodyOf`: an open handlebody contains a handlebody.
* `FloerAnalysis.TripleManifold.IsGluing.exists_homeomorph`: the homeomorphism.
-/

open Set Topology Function Filter
open scoped Manifold

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3

/-- An open handlebody contains the handlebody of its circles. -/
theorem exists_isHandlebodyOf {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) 1 S] {V : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] [IsManifold (𝓡 3) 1 V] {d : ℕ}
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV : Manifold.Orientation (𝓡 3) V}
    {a : Fin d → Circle → S} {k : S × ℝ → V} (h : IsOpenHandlebody oS oV a k) :
    ∃ (e : ↥(k '' (univ ×ˢ Ioi 0))ᶜ ≃ₜ handlebody d) (ι : S → handlebody d),
      (∀ p, (e.symm (ι p) : V) = k (p, 0)) ∧ IsHandlebodyOf a ι := by
  obtain ⟨e, he⟩ := h.exists_homeomorph
  have h0 (p : S) : k (p, 0) ∈ (k '' (univ ×ˢ Ioi 0))ᶜ := by
    rintro ⟨q, hq, hqp⟩
    rw [h.injective hqp] at hq
    exact (mem_Ioi.1 hq.2).false
  have hr (x : ↥(k '' (univ ×ˢ Ioi 0))ᶜ) :
      e x ∈ range (fun p => e ⟨k (p, 0), h0 p⟩) ↔ (x : V) ∈ k '' (univ ×ˢ {0}) := by
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨(p, 0), ⟨trivial, rfl⟩, congrArg Subtype.val (e.injective hp)⟩
    · rintro ⟨⟨p, t⟩, ⟨-, rfl⟩, hp⟩
      exact ⟨p, congrArg e (Subtype.ext hp)⟩
  refine ⟨e, fun p => e ⟨k (p, 0), h0 p⟩, fun p => by rw [e.symm_apply_apply], ?_, fun u => ?_,
    fun i => ?_⟩
  · exact e.isEmbedding.comp
      ((h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)).codRestrict _ h0)
  · obtain ⟨x, rfl⟩ := e.surjective u
    rw [hr, he]
  · obtain ⟨F, hF, hFr, hb, hc⟩ := h.exists_disc i
    refine ⟨fun w => e ⟨F w, hFr ⟨w, rfl⟩⟩, e.isEmbedding.comp (hF.codRestrict _ _),
      fun w => by rw [hr, hb], fun w u hw => ?_⟩
    exact congrArg e (Subtype.ext (hc w u hw))

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] {k : ∀ i, S × ℝ → V i}
  {X : Type} [TopologicalSpace X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}

/-- A point of one of the products over the triangle and the surface lies in its end. -/
theorem IsGluing.exists_toPlane_eq_of_eq (h : IsGluing k j f) (hk : ∀ i, Injective (k i))
    {i l : Fin 3} {q : unitInterval × S × ℝ} {y : unitInterval × V i}
    (hy : f (toPlane l q) = j i y) :
    ∃ q', Prod.map id (k i) q' = y ∧ toPlane i q' = toPlane l q := by
  rw [← h.apply_end] at hy
  by_cases hil : i = l
  · subst hil
    exact ⟨q, (h.isOpenEmbedding i).injective hy, rfl⟩
  · obtain ⟨q', q₁, h1, h2, h3⟩ := h.exists_toPlane_eq i l y _ hy.symm hil
    exact ⟨q', h1, h3.trans (congrArg _ (injective_id.prodMap (hk l) h2))⟩

/-- The map is injective on the product of the triangle and the surface. -/
theorem IsGluing.injOn (h : IsGluing k j f) (hk : ∀ i, Injective (k i)) :
    InjOn f (triangle ×ˢ univ) := fun p hp p' hp' hpp => by
  obtain ⟨i, hi, -⟩ := exists_toPlane_ofPlane hp.1
  obtain ⟨l, hl, -⟩ := exists_toPlane_ofPlane hp'.1
  rw [← hi, ← hl, ← h.apply_end l] at hpp
  obtain ⟨q, h1, h2⟩ := h.exists_toPlane_eq_of_eq hk hpp
  rw [← hi, ← h2, injective_id.prodMap (hk l) h1, hl]

/-- The glued space is covered by the product of the triangle and the surface and those of the
interval and the handlebodies. -/
theorem IsGluing.exists_mem (h : IsGluing k j f) (hk : ∀ i, Injective (k i)) (x : X) :
    (∃ q : ℂ × S, q.1 ∈ triangle ∧ f q = x) ∨
      ∃ (i : Fin 3) (r : unitInterval) (v : ↥(k i '' (univ ×ˢ Ioi 0))ᶜ), j i (r, v) = x := by
  obtain ⟨i, ⟨r, v⟩, rfl⟩ := h.exists_eq x
  by_cases hv : v ∈ k i '' (univ ×ˢ Ioi 0)
  · obtain ⟨⟨p, t⟩, ht, rfl⟩ := hv
    set s := toPlane i (r, p, t) with hs
    have hsT : s.1 ∈ largeTriangle := toPlane_mem_largeTriangle i (r, p, t)
    rw [show j i (r, k i (p, t)) = f s from h.apply_end i (r, p, t)]
    by_cases h1 : s.1 ∈ triangle
    · exact .inl ⟨s, h1, rfl⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have h2 : 0 < coord i s.1 := by
      rw [hs, coord_toPlane]
      exact not_le.1 fun h2 => ht.2.not_ge (tanh_nonpos_iff.1 h2)
    have h3 : coord l s.1 ∈ Ioo (-1) 1 := by
      have h4 := coord_add_coord_add_coord l s.1
      have h5 := (coord_toPlane_mem_Ioo i (r, p, t)).2
      refine ⟨?_, (not_le.1 hl).trans one_pos⟩
      rcases eq_or_eq_add i l with rfl | rfl | rfl
      · exact absurd h2.le hl
      · linarith [hsT (l + 2)]
      · linarith [hsT (l + 1)]
    refine .inr ⟨l, (ofPlane l s).1, ⟨k l (ofPlane l s).2, ?_⟩, ?_⟩
    · rintro ⟨q, hq, hql⟩
      rw [hk l hql] at hq
      exact (Real.artanh_neg ⟨h3.1, not_le.1 hl⟩).not_gt hq.2
    · exact (h.apply_end l (ofPlane l s)).trans (by rw [toPlane_ofPlane hsT h3])
  · exact .inr ⟨i, r, ⟨v, hv⟩, rfl⟩

/-- Over the sides of the triangle the surface is the boundary of the handlebodies. -/
theorem IsGluing.apply_side (h : IsGluing k j f) {i : Fin 3} (t : side i) (p : S) :
    f (t, p) = j i (projIcc 0 1 zero_le_one (ray i t), k i (p, 0)) := by
  have h1 : ofPlane i ((t : ℂ), p) = (projIcc 0 1 zero_le_one (ray i t), p, 0) := by
    simp [ofPlane, t.2.2]
  calc f (t, p) = f (toPlane i (ofPlane i (t, p))) := by
        rw [toPlane_ofPlane (triangle_subset_largeTriangle t.2.1) (by simp [t.2.2])]
    _ = _ := (h.apply_end i _).symm
    _ = _ := by rw [h1]; rfl

variable {d : ℕ} {e : ∀ i, ↥(k i '' (univ ×ˢ Ioi 0))ᶜ ≃ₜ handlebody d}
  {ι : Fin 3 → S → handlebody d}

/-- A point over the triangle is a point of the product of a side and a handlebody only where these
are glued. -/
theorem IsGluing.mk_eq_mk (h : IsGluing k j f) (hk : ∀ i, Injective (k i))
    (hι : ∀ i p, ((e i).symm (ι i p) : V i) = k i (p, 0)) {i : Fin 3} {t : triangle} {p : S}
    {t' : side i} {u : handlebody d}
    (hu : f (t, p) = j i (projIcc 0 1 zero_le_one (ray i t'), (e i).symm u)) :
    (Quot.mk _ (.inl (t, p)) : Space ι) = Quot.mk _ (.inr ⟨i, t', u⟩) := by
  obtain ⟨l, hl, -⟩ := exists_toPlane_ofPlane (q := ((t : ℂ), p)) t.2
  rw [← hl] at hu
  obtain ⟨⟨r, p', s⟩, h1, h2⟩ := h.exists_toPlane_eq_of_eq hk hu
  rw [hl] at h2
  obtain rfl : p' = p := congrArg Prod.snd h2
  have h3 : polar i r (Real.tanh s) = t := congrArg Prod.fst h2
  have h4 : r = projIcc 0 1 zero_le_one (ray i t') := congrArg Prod.fst h1
  have h5 : k i (p', s) = (e i).symm u := congrArg Prod.snd h1
  have h6 : s ≤ 0 := not_lt.1 fun h6 => ((e i).symm u).2 ⟨(p', s), ⟨trivial, h6⟩, h5⟩
  have h7 : Real.tanh s = 0 := by
    refine (tanh_nonpos_iff.2 h6).antisymm ?_
    rw [← coord_polar i r (Real.tanh s), h3]
    exact t.2 i
  obtain rfl : s = 0 := by rw [← Real.artanh_tanh s, h7, Real.artanh_zero]
  obtain rfl : ι i p' = u := (e i).symm.injective (Subtype.ext ((hι i p').trans h5))
  obtain rfl : t = ⟨t', t'.2.1⟩ := Subtype.ext <| by
    rw [← h3, h7, h4, projIcc_of_mem _ (ray_mem_Icc (triangle_subset_largeTriangle t'.2.1) i)]
    exact polar_ray_of_mem_side t'.2
  exact Quot.sound (Glued.mk i t' p')

variable [TopologicalSpace S]

/-- The map is continuous on the product of the triangle and the surface. -/
theorem IsGluing.continuous_triangle (h : IsGluing k j f) (hk : ∀ i, Continuous (k i)) :
    Continuous fun q : triangle × S => f (q.1, q.2) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨i, -, hi⟩ := exists_toPlane_ofPlane (q := ((q.1 : ℂ), q.2)) q.1.2
  have h1 : Continuous fun q : triangle × S => ((q.1 : ℂ), q.2) := by fun_prop
  have h2 : ContinuousAt
      (fun q : triangle × S => j i (Prod.map id (k i) (ofPlane i (q.1, q.2)))) q :=
    ((h.isOpenEmbedding i).continuous.comp (continuous_id.prodMap (hk i))).continuousAt.comp
      (ContinuousAt.comp (f := fun q : triangle × S => ((q.1 : ℂ), q.2)) (x := q)
        (continuousAt_ofPlane hi) h1.continuousAt)
  refine h2.congr ?_
  filter_upwards [((contDiff_coord i).continuous.comp (continuous_fst.comp h1)).continuousAt
    |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds hi)] with p hp
  rw [h.apply_end, toPlane_ofPlane (triangle_subset_largeTriangle p.1.2) hp]

/-- The identification space is compact. -/
theorem compactSpace_space [CompactSpace S] (ι : Fin 3 → S → handlebody d) :
    CompactSpace (Space ι) := by
  have h1 : CompactSpace triangle := isCompact_iff_compactSpace.1 isCompact_triangle
  have h2 (i : Fin 3) : CompactSpace (side i) := isCompact_iff_compactSpace.1
    (isCompact_triangle.inter_right (isClosed_eq (contDiff_coord i).continuous continuous_const))
  have h3 : CompactSpace (handlebody d) := isCompact_iff_compactSpace.1 (isCompact_handlebody d)
  exact inferInstanceAs (CompactSpace (Quot (Glued ι)))

/-- **The glued manifold is the identification space** of the product of the triangle and the
surface and those of the sides and the handlebodies. -/
theorem IsGluing.exists_homeomorph [CompactSpace S] [T2Space X] (h : IsGluing k j f)
    (hk : ∀ i, IsOpenEmbedding (k i)) (hι : ∀ i p, ((e i).symm (ι i p) : V i) = k i (p, 0)) :
    ∃ H : Space ι ≃ₜ X, (∀ (t : triangle) p, H (Quot.mk _ (.inl (t, p))) = f (t, p)) ∧
      ∀ i (t : side i) u, H (Quot.mk _ (.inr ⟨i, t, u⟩)) =
        j i (projIcc 0 1 zero_le_one (ray i t), (e i).symm u) := by
  have hki (i : Fin 3) := (hk i).injective
  let g : Pieces S d → X := Sum.elim (fun q => f (q.1, q.2)) fun q =>
    j q.1 (projIcc 0 1 zero_le_one (ray q.1 q.2.1), ((e q.1).symm q.2.2 : V q.1))
  have hg (a b : Pieces S d) (hab : Glued ι a b) : g a = g b := by
    obtain ⟨i, t, p⟩ := hab
    exact (h.apply_side t p).trans (by rw [← hι]; rfl)
  have hgc : Continuous g := by
    refine continuous_sumElim.2 ⟨h.continuous_triangle fun i => (hk i).continuous,
      continuous_sigma fun i => ?_⟩
    have h1 : Continuous fun t : side i => ray i t := continuous_iff_continuousAt.2 fun t =>
      (contDiffAt_ray (by simp [t.2.2])).continuousAt.comp continuous_subtype_val.continuousAt
    exact (h.isOpenEmbedding i).continuous.comp ((continuous_projIcc.comp (h1.comp
      continuous_fst)).prodMk (continuous_subtype_val.comp ((e i).symm.continuous.comp
      continuous_snd)))
  let G : Space ι → X := Quot.lift g hg
  have hGi : Injective G := by
    rintro ⟨⟨t, p⟩ | ⟨i, t, u⟩⟩ ⟨⟨t', p'⟩ | ⟨l, t', u'⟩⟩ hab
    · have h1 := h.injOn hki ⟨t.2, trivial⟩ ⟨t'.2, trivial⟩ hab
      obtain rfl : t = t' := Subtype.ext (congrArg Prod.fst h1)
      obtain rfl : p = p' := congrArg Prod.snd h1
      rfl
    · exact h.mk_eq_mk hki hι hab
    · exact (h.mk_eq_mk hki hι hab.symm).symm
    have h1 : j i (projIcc 0 1 zero_le_one (ray i t), (e i).symm u) =
      j l (projIcc 0 1 zero_le_one (ray l t'), (e l).symm u') := hab
    by_cases hil : i = l
    · subst hil
      have h2 := (h.isOpenEmbedding i).injective h1
      obtain rfl : u = u' := (e i).symm.injective (Subtype.ext (congrArg Prod.snd h2))
      obtain rfl : t = t' := by
        have h3 (t : side i) : polar i (projIcc (0 : ℝ) 1 zero_le_one (ray i t)) 0 = t := by
          rw [projIcc_of_mem _ (ray_mem_Icc (triangle_subset_largeTriangle t.2.1) i)]
          exact polar_ray_of_mem_side t.2
        rw [Subtype.ext_iff, ← h3 t, ← h3 t']
        exact congrArg (fun r : unitInterval => polar i r 0) (congrArg Prod.fst h2)
      rfl
    · obtain ⟨q, q', h2, h3, h4⟩ := h.exists_toPlane_eq i l _ _ h1 hil
      have h5 {i : Fin 3} {q : unitInterval × S × ℝ} {r} {u : handlebody d}
          (hq : Prod.map id (k i) q = (r, ((e i).symm u : V i))) :
          coord i (toPlane i q).1 ≤ 0 := by
        rw [coord_toPlane, tanh_nonpos_iff]
        exact not_lt.1 fun h5 => ((e i).symm u).2 ⟨q.2, ⟨trivial, h5⟩, congrArg Prod.snd hq⟩
      have h6 : (toPlane i q).1 ∈ triangle :=
        mem_triangle_of_coord_nonpos (toPlane_mem_largeTriangle i q) hil (h5 h2) (h4 ▸ h5 h3)
      exact (h.mk_eq_mk hki hι (t := ⟨_, h6⟩) (p := (toPlane i q).2)
        ((h.apply_end i q).symm.trans (congrArg _ h2))).symm.trans
        (h.mk_eq_mk hki hι ((congrArg f h4).trans ((h.apply_end l q').symm.trans (congrArg _ h3))))
  have hGs : Surjective G := fun x => by
    obtain ⟨q, hq, rfl⟩ | ⟨i, r, v, rfl⟩ := h.exists_mem hki x
    · exact ⟨Quot.mk _ (.inl (⟨q.1, hq⟩, q.2)), rfl⟩
    · refine ⟨Quot.mk _ (.inr ⟨i, ⟨polar i r 0, polar_mem_side i r.2⟩, e i v⟩), ?_⟩
      show j i (projIcc 0 1 zero_le_one (ray i (polar i r 0)), ((e i).symm (e i v) : V i)) = _
      rw [ray_polar i r neg_one_lt_zero, projIcc_val, (e i).symm_apply_apply]
  have := compactSpace_space ι
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hGi, hGs⟩)
    (continuous_quot_lift _ hgc), fun _ _ => rfl, fun _ _ _ => rfl⟩

end FloerAnalysis.TripleManifold
