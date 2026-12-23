/-
Knotted trivalent graphs in the 3-sphere from ribbon graphs in another space.
-/
import Canon.Lemmas.Knot.LocallyPlanar
import Canon.Lemmas.Knot.TrivalentGraph.Basic
import Canon.Lemmas.Knot.TrivalentGraph.Immersed
import Canon.Topology.Knot.KnottedTrivalentGraph

/-!
# Knotted trivalent graphs from ribbon graphs in an ambient space

The library's `RibbonTrivalentGraph X` is a ribbon trivalent graph in any space `X`, given by
maps of the plane.  A continuous injective map of `X` into the 3-sphere under which the ribbon is
locally planar and its pieces are piecewise smoothly immersed carries it to a
`Knot.KnottedTrivalentGraph` with the same pieces: `Knot.KTG.ofAmbient`.
-/

open Set Metric
open scoped ContDiff

namespace Knot.KTG

variable {X : Type*} [TopologicalSpace X] (Γ : RibbonTrivalentGraph X)

/-- Two points of the discs with the same image are the same point of the same disc. -/
theorem ambient_disc_inj {v w : Fin Γ.nV} {p q : ℝ × ℝ} (hp : p ∈ closedBall (0 : ℝ × ℝ) 1)
    (hq : q ∈ closedBall (0 : ℝ × ℝ) 1) (h : Γ.disc v p = Γ.disc w q) : v = w ∧ p = q := by
  have := Γ.injOn (x₁ := (Sum.inl v, p)) (x₂ := (Sum.inl w, q)) hp hq h
  exact ⟨Sum.inl.inj (Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

/-- Two inner points of the bands with the same image are the same point of the same band. -/
theorem ambient_band_inj_of_mem_Ioo {i k : Fin Γ.nE} {p q : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : Γ.band i p = Γ.band k q) : i = k ∧ p = q := by
  have := Γ.injOn (x₁ := (Sum.inr (Sum.inl i), p)) (x₂ := (Sum.inr (Sum.inl k), q)) hp hq h
  exact ⟨Sum.inl.inj (Sum.inr.inj (Prod.mk.inj this).1), (Prod.mk.inj this).2⟩

/-- Two points of the first turns of the closed bands with the same image are the same point of
the same closed band. -/
theorem ambient_ring_inj {j k : Fin Γ.nC} {p q : ℝ × ℝ}
    (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hq : q ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : Γ.ring j p = Γ.ring k q) : j = k ∧ p = q := by
  have := Γ.injOn (x₁ := (Sum.inr (Sum.inr j), p)) (x₂ := (Sum.inr (Sum.inr k), q)) hp hq h
  exact ⟨Sum.inr.inj (Sum.inr.inj (Prod.mk.inj this).1), (Prod.mk.inj this).2⟩

/-- A point of a disc is not an inner point of a band. -/
theorem ambient_disc_ne_band_of_mem_Ioo {v : Fin Γ.nV} {i : Fin Γ.nE} {p q : ℝ × ℝ}
    (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Γ.disc v p ≠ Γ.band i q := by
  intro h
  have := Γ.injOn (x₁ := (Sum.inl v, p)) (x₂ := (Sum.inr (Sum.inl i), q)) hp hq h
  exact Sum.inl_ne_inr (Prod.mk.inj this).1

/-- A point of a disc is not a point of the first turn of a closed band. -/
theorem ambient_disc_ne_ring_of_mem_Ico {v : Fin Γ.nV} {j : Fin Γ.nC} {p q : ℝ × ℝ}
    (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) (hq : q ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Γ.disc v p ≠ Γ.ring j q := by
  intro h
  have := Γ.injOn (x₁ := (Sum.inl v, p)) (x₂ := (Sum.inr (Sum.inr j), q)) hp hq h
  exact Sum.inl_ne_inr (Prod.mk.inj this).1

/-- An inner point of a band is not a point of the first turn of a closed band. -/
theorem ambient_band_ne_ring_of_mem {i : Fin Γ.nE} {j : Fin Γ.nC} {p q : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hq : q ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Γ.band i p ≠ Γ.ring j q := by
  intro h
  have := Γ.injOn (x₁ := (Sum.inr (Sum.inl i), p)) (x₂ := (Sum.inr (Sum.inr j), q)) hp hq h
  exact Sum.inl_ne_inr (Sum.inr.inj (Prod.mk.inj this).1)

/-- Every point of a closed band is a point of its first turn. -/
theorem ambient_exists_ring_eq (j : Fin Γ.nC) (t s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Γ.ring j (t, s) = Γ.ring j q := by
  have hσ : Function.Involutive fun a : ℝ => ((Γ.twist j : ℤ) : ℝ) * a := by
    intro a
    rcases Int.units_eq_one_or (Γ.twist j) with h | h <;> simp [h]
  obtain ⟨t₀, ht₀, a₀, ha₀, h⟩ := exists_fundamental (fun t a => Γ.ring j (t, a)) _ hσ
    (fun t a => Γ.ring_periodic j t a) t s
  refine ⟨(t₀, a₀), ⟨ht₀, ?_⟩, h⟩
  rcases ha₀ with rfl | rfl
  · exact hs
  · rcases Int.units_eq_one_or (Γ.twist j) with h | h
    · simpa [h] using hs
    · simpa [h] using (⟨by linarith [hs.2], by linarith [hs.1]⟩ : -1 ≤ -s ∧ -s ≤ 1)

/-- The end of a band is a boundary point of a disc. -/
theorem ambient_band_end (i : Fin Γ.nE) (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ p ∈ closedBall (0 : ℝ × ℝ) 1, ‖p‖ = 1 ∧
      Γ.disc (Γ.ends (i, b)) p = Γ.band i (if b then 1 else 0, s) := by
  obtain ⟨p, hp, h⟩ := Γ.band_end i b s hs
  exact ⟨p, sphere_subset_closedBall hp, mem_sphere_zero_iff_norm.1 hp, h⟩

/-- A band meets a disc at its two ends only. -/
theorem ambient_disc_eq_band {v : Fin Γ.nV} {i : Fin Γ.nE} {p : ℝ × ℝ} {t s : ℝ}
    (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (h : Γ.disc v p = Γ.band i (t, s)) : t = 0 ∨ t = 1 := by
  by_contra hne
  rw [not_or] at hne
  exact ambient_disc_ne_band_of_mem_Ioo Γ hp
    ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩, hs⟩ h

/-- Two points of the bands, ends included, with the same image are the same point of the same
band. -/
theorem ambient_band_inj {i k : Fin Γ.nE} {t s t' s' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (h : Γ.band i (t, s) = Γ.band k (t', s')) : i = k ∧ t = t' ∧ s = s' := by
  have hcase : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      (∃ b : Bool, t = if b then 1 else 0) ∨ t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · exact .inl ⟨false, by simp [← h0]⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · exact .inl ⟨true, by simp [h1]⟩
    · exact .inr ⟨h0, h1⟩
  rcases hcase ht with ⟨b, rfl⟩ | hti <;> rcases hcase ht' with ⟨b', rfl⟩ | hti'
  · have := Γ.injOn_end (x₁ := ((i, b), s)) (x₂ := ((k, b'), s')) ⟨mem_univ _, hs⟩
      ⟨mem_univ _, hs'⟩ h
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.1, by rw [this.1.2], this.2⟩
  · obtain ⟨p, hp, -, hd⟩ := ambient_band_end Γ i b hs
    exact absurd (hd.trans h) (ambient_disc_ne_band_of_mem_Ioo Γ hp ⟨hti', hs'⟩)
  · obtain ⟨p, hp, -, hd⟩ := ambient_band_end Γ k b' hs'
    exact absurd (hd.trans h.symm) (ambient_disc_ne_band_of_mem_Ioo Γ hp ⟨hti, hs⟩)
  · have := ambient_band_inj_of_mem_Ioo Γ (p := (t, s)) (q := (t', s')) ⟨hti, hs⟩ ⟨hti', hs'⟩ h
    simp only [Prod.mk.injEq] at this
    exact this

/-- A point of a disc is not a point of a closed band. -/
theorem ambient_disc_ne_ring {v : Fin Γ.nV} {j : Fin Γ.nC} {p : ℝ × ℝ} {t s : ℝ}
    (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    Γ.disc v p ≠ Γ.ring j (t, s) := by
  obtain ⟨q, hq, h⟩ := ambient_exists_ring_eq Γ j t s hs
  rw [h]
  exact ambient_disc_ne_ring_of_mem_Ico Γ hp hq

/-- A point of a band is not a point of a closed band. -/
theorem ambient_band_ne_ring {i : Fin Γ.nE} {j : Fin Γ.nC} {t s t' s' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) :
    Γ.band i (t, s) ≠ Γ.ring j (t', s') := by
  intro h
  by_cases hti : t ∈ Ioo (0 : ℝ) 1
  · obtain ⟨q, hq, hr⟩ := ambient_exists_ring_eq Γ j t' s' hs'
    exact ambient_band_ne_ring_of_mem Γ ⟨hti, hs⟩ hq (h.trans hr)
  · have hb : ∃ b : Bool, t = if b then 1 else 0 := by
      rcases ht.1.eq_or_lt with h0 | h0
      · exact ⟨false, by simp [← h0]⟩
      rcases ht.2.eq_or_lt with h1 | h1
      · exact ⟨true, by simp [h1]⟩
      · exact absurd ⟨h0, h1⟩ hti
    obtain ⟨b, rfl⟩ := hb
    obtain ⟨p, hp, -, hd⟩ := ambient_band_end Γ i b hs
    exact ambient_disc_ne_ring Γ hp hs' (hd.trans h)

/-- Under the map `f` the discs, bands and closed bands of `Γ` are piecewise smoothly immersed. -/
def PiecesImmersed (f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  (∀ v, IsPiecewiseImmersed Subtype.val
      fun p : closedBall (0 : ℝ × ℝ) 1 => (f (Γ.disc v p) : EuclideanSpace ℝ (Fin 4))) ∧
    (∀ i, IsPiecewiseImmersed (fun q : unitInterval × Icc (-1 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ)))
      fun q => (f (Γ.band i (q.1, q.2)) : EuclideanSpace ℝ (Fin 4))) ∧
    ∀ j, IsPiecewiseImmersed (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)))
      fun q => (f (Γ.ring j (q.1, q.2)) : EuclideanSpace ℝ (Fin 4))

variable (f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hf : Continuous f)
  (hi : Function.Injective f) (hp : IsLocallyPlanar (f '' Γ.ribbon)) (hs : PiecesImmersed Γ f)

/-- The union of the images of the pieces of a ribbon graph under a map is the image of its
ribbon. -/
theorem iUnion_range_pieces :
    (⋃ v, range fun p : closedBall (0 : ℝ × ℝ) 1 => f (Γ.disc v p)) ∪
        (⋃ i, range fun q : unitInterval × Icc (-1 : ℝ) 1 => f (Γ.band i (q.1, q.2))) ∪
        (⋃ j, range fun q : ℝ × Icc (-1 : ℝ) 1 => f (Γ.ring j (q.1, q.2))) =
      f '' Γ.ribbon := by
  rw [RibbonTrivalentGraph.ribbon, RibbonTrivalentGraph.discs, image_union, image_union]
  refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_
  · ext x
    simp only [mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨v, p, rfl⟩
      exact ⟨_, ⟨v, p, p.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, p, hp, rfl⟩, rfl⟩
      exact ⟨v, ⟨p, hp⟩, rfl⟩
  · ext x
    simp only [mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨i, q, rfl⟩
      exact ⟨_, ⟨i, (q.1, q.2), ⟨q.1.2, q.2.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      exact ⟨i, (⟨t, ht⟩, ⟨s, hs⟩), rfl⟩
  · ext x
    simp only [mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨j, q, rfl⟩
      exact ⟨_, ⟨j, (q.1, q.2), ⟨mem_univ _, q.2.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, ⟨t, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
      exact ⟨j, (t, ⟨s, hs⟩), rfl⟩

/-- A ribbon trivalent graph in a space `X`, in the library's earlier form, carried into the
3-sphere by a continuous injective map `f` with locally planar image of the ribbon and piecewise
smoothly immersed images of the pieces: the knotted
trivalent graph with the same vertices and edges whose discs, bands and closed bands are the
images under `f` of the given ones. -/
noncomputable def ofAmbient : Knot.KnottedTrivalentGraph where
  nV := Γ.nV
  nE := Γ.nE
  nC := Γ.nC
  ends := Γ.ends
  card_ends := Γ.card_ends
  disc v := ⟨fun p => f (Γ.disc v p),
    hf.comp (continuousOn_iff_continuous_domRestrict.1 (Γ.continuousOn_disc v))⟩
  band i := ⟨fun q => f (Γ.band i (q.1, q.2)),
    hf.comp ((Γ.continuousOn_band i).comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩)⟩
  ring j := ⟨fun q => f (Γ.ring j (q.1, q.2)), hf.comp ((Γ.continuous_ring j).comp (by fun_prop))⟩
  twist := Γ.twist
  ring_periodic j t s s' h := by
    show f (Γ.ring j (t + 1, (s : ℝ))) = f (Γ.ring j (t, (s' : ℝ)))
    rw [Γ.ring_periodic, h]
  band_end i b s := by
    obtain ⟨p, hp, hn, h⟩ := ambient_band_end Γ i b s.2
    refine ⟨⟨p, hp⟩, hn, ?_⟩
    show f (Γ.disc _ p) = f (Γ.band i (((if b then 1 else 0 : unitInterval) : ℝ), (s : ℝ)))
    rw [h]
    cases b <;> simp
  injective_disc := by
    rintro ⟨v, p⟩ ⟨w, q⟩ h
    obtain ⟨rfl, hpq⟩ := ambient_disc_inj Γ p.2 q.2 (hi h)
    rw [Subtype.ext hpq]
  injective_band := by
    rintro ⟨i, t, s⟩ ⟨k, t', s'⟩ h
    obtain ⟨rfl, htt, hss⟩ := ambient_band_inj Γ t.2 s.2 t'.2 s'.2 (hi h)
    rw [Subtype.ext htt, Subtype.ext hss]
  injOn_ring := by
    rintro ⟨j, t, s⟩ ht ⟨k, t', s'⟩ ht' h
    obtain ⟨rfl, hq⟩ := ambient_ring_inj Γ (p := (t, s)) (q := (t', s')) ⟨ht, s.2⟩ ⟨ht', s'.2⟩
      (hi h)
    simp only [Prod.mk.injEq] at hq
    rw [hq.1, Subtype.ext hq.2]
  disc_eq_band v p i q h := by
    rcases ambient_disc_eq_band Γ p.2 q.1.2 q.2.2 (hi h) with h0 | h1
    · exact .inl (Subtype.ext h0)
    · exact .inr (Subtype.ext h1)
  disc_ne_ring v p j q h := ambient_disc_ne_ring Γ p.2 q.2.2 (hi h)
  band_ne_ring i p j q h := ambient_band_ne_ring Γ p.1.2 p.2.2 q.2.2 (hi h)
  isPiecewiseImmersed_disc := hs.1
  isPiecewiseImmersed_band := hs.2.1
  isPiecewiseImmersed_ring := hs.2.2
  isLocallyPlanar := by
    convert hp
    exact iUnion_range_pieces Γ f

/-- The graph carried into the 3-sphere has the vertices of the given graph. -/
@[simp]
theorem ofAmbient_nV : (ofAmbient Γ f hf hi hp hs).nV = Γ.nV :=
  rfl

/-- The discs of the graph carried into the 3-sphere are the images of the given discs. -/
theorem iUnion_range_ofAmbient_disc :
    ⋃ v, range ((ofAmbient Γ f hf hi hp hs).disc v) = f '' Γ.discs := by
  ext x
  simp only [mem_iUnion, mem_range, RibbonTrivalentGraph.discs, mem_image]
  constructor
  · rintro ⟨v, p, rfl⟩
    exact ⟨_, ⟨v, p, p.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, p, hp, rfl⟩, rfl⟩
    exact ⟨v, ⟨p, hp⟩, rfl⟩

/-- The ribbon of the graph carried into the 3-sphere is the image of the given ribbon. -/
theorem ribbon_ofAmbient :
    (⋃ v, range ((ofAmbient Γ f hf hi hp hs).disc v)) ∪ (⋃ i, range ((ofAmbient Γ f hf hi hp hs).band i)) ∪
      ⋃ j, range ((ofAmbient Γ f hf hi hp hs).ring j) = f '' Γ.ribbon :=
  iUnion_range_pieces Γ f

/-- A ribbon graph of a normed space with piecewise smoothly immersed pieces keeps such pieces
under a map into the 3-sphere that is a smooth immersion into `ℝ⁴`. -/
theorem piecesImmersed_of_immersion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Γ : RibbonTrivalentGraph V} {f : V → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ContDiff ℝ ∞ fun x => (f x : EuclideanSpace ℝ (Fin 4)))
    (hfi : ∀ x, Function.Injective (fderiv ℝ (fun x => (f x : EuclideanSpace ℝ (Fin 4))) x))
    (hd : ∀ v, IsPiecewiseImmersed Subtype.val
      fun p : closedBall (0 : ℝ × ℝ) 1 => Γ.disc v p)
    (hb : ∀ i, IsPiecewiseImmersed
      (fun q : unitInterval × Icc (-1 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ)))
      fun q => Γ.band i (q.1, q.2))
    (hr : ∀ j, IsPiecewiseImmersed (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)))
      fun q => Γ.ring j (q.1, q.2)) :
    PiecesImmersed Γ f :=
  ⟨fun v => (hd v).comp hf hfi fun _ => rfl, fun i => (hb i).comp hf hfi fun _ => rfl,
    fun j => (hr j).comp hf hfi fun _ => rfl⟩

end Knot.KTG
