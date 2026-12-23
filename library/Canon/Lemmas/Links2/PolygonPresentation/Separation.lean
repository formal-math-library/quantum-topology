/-
Small neighbourhoods of the points of a space made of polygons.
-/
import Canon.Lemmas.Links2.NonseparatingPoint
import Canon.Lemmas.Links2.PolygonPresentation
import Canon.Lemmas.MarkedSurface.Numbering.Sweep
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Topology.Separation.Connected

/-!
# Small neighbourhoods of the points of a space made of polygons

A space with a polygonal presentation is a compact Hausdorff space, and none of its points separates
its small neighbourhoods.  Conversely, if such a space is a quotient of polygons whose sides are
glued in pairs, and if at most corners are identified further, then the corners, too, are identified
only where the gluing of the sides requires it.

## Main results

* `Published2.PolygonPresentation.t2Space`
* `Published2.PolygonPresentation.isNonseparating`
* `Published2.PolygonPresentation.eq_iff_eqvGen_glued`
-/

open Filter Metric Set Topology unitInterval

namespace Published2.PolygonPresentation

section Polygons

variable {F : Type} {n : F → ℕ} {pair : (Σ f, Fin (n f)) → Σ f, Fin (n f)}
  {b : (Σ f, Fin (n f)) → Bool}

/-- The inclusion of a polygon is continuous. -/
theorem continuous_polygon (f : F) :
    Continuous (Sigma.mk (β := fun _ : F => closedBall (0 : ℂ) 1) f) :=
  continuous_sigmaMk

/-- A side is run through continuously. -/
theorem continuous_sidePoint (s : Σ f, Fin (n f)) :
    Continuous (sidePoint s : I → Σ _ : F, closedBall (0 : ℂ) 1) :=
  (continuous_polygon s.1).comp
    ((continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))).subtype_mk _)

/-- The pairs of points that correspond to each other on glued sides form a closed set. -/
theorem isClosed_glued [Finite F] :
    IsClosed {p : (Σ _ : F, closedBall (0 : ℂ) 1) × Σ _ : F, closedBall (0 : ℂ) 1 |
      Glued pair b p.1 p.2} := by
  have h : {p : (Σ _ : F, closedBall (0 : ℂ) 1) × Σ _ : F, closedBall (0 : ℂ) 1 |
      Glued pair b p.1 p.2} =
      ⋃ s, range fun t => (sidePoint s t, sidePoint (pair s) (cond (b s) t (σ t))) := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_range, Prod.mk.injEq]
    exact exists_congr fun s => exists_congr fun t => and_congr eq_comm eq_comm
  rw [h]
  refine isClosed_iUnion_of_finite fun s => (isCompact_range ?_).isClosed
  refine (continuous_sidePoint s).prodMk ((continuous_sidePoint _).comp ?_)
  cases b s
  · exact continuous_symm
  · exact continuous_id

/-- A polygon has no isolated point. -/
theorem neBot_punctured (y : Σ _ : F, closedBall (0 : ℂ) 1) : (𝓝[≠] y).NeBot := by
  obtain ⟨f, z⟩ := y
  refine ⟨fun h => ?_⟩
  have h1 : IsOpen ({z} : Set (closedBall (0 : ℂ) 1)) := by
    have h2 := (isOpen_singleton_iff_punctured_nhds _).2 h
    have h3 := h2.preimage (continuous_polygon f)
    convert h3 using 1
    ext w
    simp
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.connectedSpace ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  have : Nontrivial (closedBall (0 : ℂ) 1) :=
    ⟨⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  exact (inferInstance : (𝓝[≠] z).NeBot).ne ((isOpen_singleton_iff_punctured_nhds z).1 h1)

/-- No point of a polygon separates its small neighbourhoods. -/
theorem isNonseparating_polygon (y : Σ _ : F, closedBall (0 : ℂ) 1) : IsNonseparating y := by
  obtain ⟨f, z⟩ := y
  let j : closedBall (0 : ℂ) 1 → Σ _ : F, closedBall (0 : ℂ) 1 := fun w => ⟨f, w⟩
  have hj : Continuous j := continuous_polygon f
  have hj' : IsOpenMap j :=
    (isOpenMap_sigmaMk : IsOpenMap (Sigma.mk (β := fun _ : F => closedBall (0 : ℂ) 1) f))
  refine .of_isPreconnected fun N hN => ?_
  obtain ⟨ε, hε, hN'⟩ := Metric.mem_nhds_iff.1 (hj.continuousAt.preimage_mem_nhds hN)
  refine ⟨j '' ball z ε, image_subset_iff.2 hN', (hj' _ isOpen_ball).mem_nhds
    ⟨z, mem_ball_self hε, rfl⟩, ?_⟩
  have h : IsPreconnected ({w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ ball (z : ℂ) ε} \ {z}) :=
    MarkedSurface.isPreconnected_disc_diff_finite isOpen_ball (convex_ball _ _) (finite_singleton z)
  have h1 : j '' ball z ε \ {⟨f, z⟩} =
      j '' ({w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ ball (z : ℂ) ε} \ {z}) := by
    rw [image_sdiff (f := j) fun _ _ h => eq_of_heq (Sigma.mk.inj h).2, image_singleton]
    rfl
  rw [h1]
  exact h.image _ hj.continuousOn

/-- Corresponding points of glued sides are limits of other such pairs of points. -/
theorem exists_near_of_glued {x y : Σ _ : F, closedBall (0 : ℂ) 1} (h : Glued pair b x y)
    {N N' : Set (Σ _ : F, closedBall (0 : ℂ) 1)} (hN : N ∈ 𝓝[≠] x) (hN' : N' ∈ 𝓝[≠] y) :
    ∃ z ∈ N, ∃ z' ∈ N', Glued pair b z z' := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  have hd : Dense (univ \ {0, 1, t} : Set I) := dense_univ.sdiff_finite (toFinite _)
  have := mem_closure_iff_nhdsWithin_neBot.1 (hd t)
  have key (q : Σ f, Fin (n f)) {u : I → I} (hu : Continuous u) (hi : Function.Injective u)
      (h01 : ∀ r, u r = 0 ∨ u r = 1 → r = 0 ∨ r = 1) :
      Tendsto (fun r => (sidePoint q (u r) : Σ _ : F, closedBall (0 : ℂ) 1))
        (𝓝[univ \ {0, 1, t}] t) (𝓝[≠] sidePoint q (u t)) := by
    have hc := ((continuous_sidePoint q).comp hu).continuousAt (x := t)
    refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun r hr h => hr.2 ?_⟩
    by_cases h' : u r = 0 ∨ u r = 1
    · exact (h01 r h').imp_right Or.inl
    · exact Or.inr (Or.inr (hi (eq_of_sidePoint_eq (fun h => h' (Or.inl h))
        (fun h => h' (Or.inr h)) h).2))
  have hb : Continuous (fun r => cond (b s) r (σ r)) ∧
      Function.Injective fun r => cond (b s) r (σ r) := by
    cases b s
    · exact ⟨continuous_symm, symm_involutive.injective⟩
    · exact ⟨continuous_id, fun _ _ h => h⟩
  obtain ⟨r, h1, h2⟩ := (((key s continuous_id Function.injective_id fun _ => id).eventually hN).and
    ((key (pair s) hb.1 hb.2 fun r => (cond_symm_eq_iff (b s) r).1).eventually hN')).exists
  exact ⟨_, h1, _, h2, s, r, rfl, rfl⟩

/-- Suppose that no point of a Hausdorff space `X` separates its small neighbourhoods.  If `X` is
covered by finitely many polygons whose sides are glued in pairs, and if at most corners are glued
further, then points have the same image exactly when the gluing of the sides requires it. -/
theorem eq_iff_eqvGen_glued [Finite F] {X : Type*} [TopologicalSpace X] [T2Space X]
    (hX : ∀ x : X, IsNonseparating x) {f : (Σ _ : F, closedBall (0 : ℂ) 1) → X} (hf : Continuous f)
    (hs : Function.Surjective f)
    (h1 : ∀ s t, f (sidePoint (pair s) (cond (b s) t (σ t))) = f (sidePoint s t))
    (h2 : ∀ x y, f x = f y → x = y ∨ Glued pair b x y ∨
      ∃ s s' : Σ f, Fin (n f), x = sidePoint s 0 ∧ y = sidePoint s' 0)
    (x y : Σ _ : F, closedBall (0 : ℂ) 1) :
    f x = f y ↔ Relation.EqvGen (Glued pair b) x y := by
  refine ⟨fun h => ?_, map_eq_of_eqvGen h1⟩
  rcases h2 x y h with rfl | h' | ⟨s, s', rfl, rfl⟩
  · exact .refl x
  · exact .rel _ _ h'
  have := neBot_punctured (F := F)
  refine eqvGen_of_isNonseparating hf hf.isClosedMap hs isClosed_glued
    (C := range fun s : Σ f, Fin (n f) => sidePoint s 0) (finite_range _) ?_ ?_ ?_ ⟨s, rfl⟩
    ⟨s', rfl⟩ h (hX _)
  · exact fun x y h => map_eq_of_eqvGen h1 (.rel _ _ h)
  · rintro _ _ ⟨s, t, rfl, rfl⟩ ⟨q, hq⟩
    obtain ⟨q', hq'⟩ := exists_eq_corner (pair s)
      ((cond_symm_eq_iff (b s) t).2 (eq_zero_or_one_of_eq_corner hq.symm))
    exact ⟨q', hq'.symm⟩
  · intro x y hxy
    refine (h2 x y hxy).imp_right (Or.imp_right ?_)
    rintro ⟨s, s', rfl, rfl⟩
    exact ⟨⟨s, rfl⟩, ⟨s', rfl⟩⟩

end Polygons

section Presentation

variable {X : Type*} [TopologicalSpace X] (P : PolygonPresentation X)

include P in
/-- A space with a polygonal presentation is compact. -/
theorem compactSpace : CompactSpace X := by
  have := P.finite_face
  exact P.isQuotientMap_map.surjective.compactSpace P.isQuotientMap_map.continuous

include P in
/-- A space with a polygonal presentation is Hausdorff. -/
theorem t2Space : T2Space X := by
  have := P.finite_face
  refine P.isQuotientMap_map.t2Space_of_isClosed_ker ?_
  have hfin : {p : (Σ _ : P.Face, closedBall (0 : ℂ) 1) × Σ _ : P.Face, closedBall (0 : ℂ) 1 |
      P.map p.1 = P.map p.2 ∧ ∃ s s' : Σ f, Fin (P.numSides f), p.1 = sidePoint s 0 ∧
        p.2 = sidePoint s' 0}.Finite := by
    refine (finite_range fun q : (Σ f, Fin (P.numSides f)) × Σ f, Fin (P.numSides f) =>
      ((sidePoint q.1 0, sidePoint q.2 0) : (Σ _ : P.Face, closedBall (0 : ℂ) 1) ×
        Σ _ : P.Face, closedBall (0 : ℂ) 1)).subset ?_
    rintro ⟨x, y⟩ ⟨-, s, s', rfl, rfl⟩
    exact ⟨(s, s'), rfl⟩
  convert (isClosed_diagonal.union (isClosed_glued (pair := P.pair) (b := P.isParallel))).union
    hfin.isClosed using 1
  ext ⟨x, y⟩
  constructor
  · intro h
    rcases P.eq_or_of_map_eq x y h with rfl | h' | h'
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr h')
    · exact Or.inr ⟨h, h'⟩
  · rintro ((h | h) | h)
    · exact congrArg P.map h
    · exact (P.map_eq_map_iff _ _).2 (.rel _ _ h)
    · exact h.1

/-- Only finitely many points of the polygons have the same image. -/
theorem finite_fibre (x : X) : (P.map ⁻¹' {x}).Finite := by
  have := P.finite_face
  obtain ⟨a, rfl⟩ := P.isQuotientMap_map.surjective x
  have hC := finite_range fun s : Σ f, Fin (P.numSides f) =>
    (sidePoint s 0 : Σ _ : P.Face, closedBall (0 : ℂ) 1)
  by_cases ha : ∃ (s : Σ f, Fin (P.numSides f)) (t : I), ¬ (t = 0 ∨ t = 1) ∧ a = sidePoint s t
  · obtain ⟨s, t, ht, rfl⟩ := ha
    refine (hC.insert (sidePoint s t)).insert (sidePoint (P.pair s) (cond (P.isParallel s) t (σ t)))
      |>.subset fun y hy => ?_
    rcases P.eq_or_of_map_eq _ y hy.symm with rfl | ⟨q, r, h, rfl⟩ | ⟨-, q, -, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨rfl, rfl⟩ := eq_of_sidePoint_eq (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) h
      exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨q, rfl⟩)
  · refine (hC.insert a).subset fun y hy => ?_
    rcases P.eq_or_of_map_eq _ y hy.symm with rfl | ⟨q, r, rfl, rfl⟩ | ⟨-, q, -, rfl⟩
    · exact Or.inl rfl
    · have hr : r = 0 ∨ r = 1 := by_contra fun hr => ha ⟨q, r, hr, rfl⟩
      obtain ⟨q', h⟩ := exists_eq_corner (P.pair q) ((cond_symm_eq_iff (P.isParallel q) r).2 hr)
      exact Or.inr ⟨q', h.symm⟩
    · exact Or.inr ⟨q, rfl⟩

include P in
/-- No point of a space with a polygonal presentation separates its small neighbourhoods. -/
theorem isNonseparating (x : X) : IsNonseparating x :=
  .of_isQuotientMap P.isQuotientMap_map (P.finite_fibre x) (fun y _ => isNonseparating_polygon y)
    (fun _ _ h => (P.map_eq_map_iff _ _).2 (.rel _ _ h))
    (fun _ _ hy hy' => (P.map_eq_map_iff _ _).1 (hy.trans hy'.symm))
    fun _ _ h _ hN _ hN' => by
      obtain ⟨z, hz, z', hz', h⟩ := exists_near_of_glued h hN hN'
      exact ⟨z, hz, z', hz', (P.map_eq_map_iff _ _).2 (.rel _ _ h)⟩

end Presentation

end Published2.PolygonPresentation
