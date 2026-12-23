/-
The ends of a finite covering of the complement of a flat subset of codimension two.
-/
import Canon.Lemmas.FurtherTheory.BranchedCover.LocalModel
import Canon.Lemmas.FurtherNotions.BranchedCover.Completion

/-!
# The ends of a finite covering

Let `q : X → S` be a covering with finite fibres of the complement of a subset `B` of `S`.  Near a
point of `S` the complement of `B` is unwound by a map `f` of a simply connected space: by a chart
off `B`, and by the exponential function in a copy of `ℂ × F` in which `B` is the axis.  The images
of the lifts of `f` to `X` are disjoint or equal, and they are the ends of `q` at the point.

## Main definitions

* `FurtherNotions.IsUnwinding B y f`: the map `f` unwinds the complement of `B` near the point `y`.

## Main results

* `FurtherNotions.isUnwinding_expCover`: the exponential function unwinds the complement of an axis.
* `FurtherNotions.IsUnwinding.isEnd_range`: the images of the lifts are ends.
* `FurtherNotions.IsUnwinding.exists_finite_cover`: they are finitely many and cover a neighbourhood.
-/

open Set Topology Filter

namespace FurtherNotions

variable {X S A : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace A]
  {q : X → S} {B : Set S} {y : S}

/-- The map `f` unwinds the complement of `B` near the point `y`: it is an open map to this
complement that reaches all of it near `y`, two points with the same value are exchanged by a map over
the identity, and the preimages of arbitrarily small neighbourhoods of `y` are connected. -/
structure IsUnwinding (B : Set S) (y : S) (f : C(A, S)) : Prop where
  /-- The values are not in the subset. -/
  notMem : ∀ a, f a ∈ Bᶜ
  /-- The map is open. -/
  isOpenMap : IsOpenMap f
  /-- Two points with the same value are exchanged by a map over the identity. -/
  exists_deck : ∀ a b, f a = f b → ∃ T : C(A, A), T b = a ∧ ∀ c, f (T c) = f c
  /-- Near the point all of the complement is reached. -/
  exists_nhds : ∃ U, IsOpen U ∧ y ∈ U ∧ U \ B ⊆ range f
  /-- Small neighbourhoods of the point have connected preimages. -/
  exists_isConnected : ∀ N ∈ 𝓝 y, ∃ U ⊆ N, IsOpen U ∧ y ∈ U ∧ IsConnected (f ⁻¹' U)

namespace IsUnwinding

variable [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {f : C(A, S)}
  (h : IsUnwinding B y f) (hcov : IsCoveringMapOn q Bᶜ)

include h hcov

/-- Two lifts that agree at a point are equal. -/
theorem eq_of_lift {s s' : C(A, X)} (hs : ∀ a, q (s a) = f a) (hs' : ∀ a, q (s' a) = f a) {a : A}
    (e : s a = s' a) : s = s' :=
  (hcov.existsUnique_continuousMap_lifts f (a₀ := a) (e₀ := s a) (hs a) h.notMem).unique
    ⟨rfl, funext hs⟩ ⟨e.symm, funext hs'⟩

/-- Two lifts with a common value have the same image. -/
theorem range_subset_range {s s' : C(A, X)} (hs : ∀ a, q (s a) = f a) (hs' : ∀ a, q (s' a) = f a)
    {a b : A} (e : s a = s' b) : range s' ⊆ range s := by
  obtain ⟨T, hT, hfT⟩ := h.exists_deck a b (by rw [← hs, ← hs', e])
  have h1 : s' = s.comp T := h.eq_of_lift hcov hs' (fun c => (hs _).trans (hfT c)) (a := b)
    (by rw [ContinuousMap.comp_apply, hT, e])
  rintro _ ⟨c, rfl⟩
  exact ⟨T c, by rw [h1]; rfl⟩

omit [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] in
/-- A lift is an open map. -/
theorem isOpenMap_lift {s : C(A, X)} (hs : ∀ a, q (s a) = f a) : IsOpenMap s := by
  refine FurtherTheory.isOpenMap_of_lift (p := q) s.continuous
    (by rw [show q ∘ s = f from funext hs]; exact h.isOpenMap)
    (hcov.isLocalHomeomorphOn.mono ?_)
  rintro _ ⟨a, rfl⟩
  show q (s a) ∈ Bᶜ
  exact hs a ▸ h.notMem a

/-- Every point over a value of the map is in the image of a lift. -/
theorem exists_lift {x : X} {a : A} (hx : q x = f a) :
    ∃ s : C(A, X), (∀ a, q (s a) = f a) ∧ s a = x := by
  obtain ⟨s, ⟨hsa, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f hx h.notMem
  exact ⟨s, congrFun hs, hsa⟩

variable (hq : Continuous q) (hqB : ∀ x, q x ∉ B)

include hq hqB

/-- The image of a lift is an end. -/
theorem isEnd_range {s : C(A, X)} (hs : ∀ a, q (s a) = f a) : IsEnd q y (range s) := by
  obtain ⟨U₀, hU₀, hy, hU₀f⟩ := h.exists_nhds
  refine ⟨(h.isOpenMap_lift hcov hs).isOpen_range, ⟨U₀, hU₀, hy, ?_⟩, fun N hN => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxs⟩
    obtain ⟨a, ha⟩ := hU₀f ⟨hx, hqB x⟩
    obtain ⟨s', hs', rfl⟩ := h.exists_lift hcov ha.symm
    filter_upwards [(hU₀.preimage hq).mem_nhds hx, (h.isOpenMap_lift hcov hs').isOpen_range.mem_nhds ⟨a, rfl⟩]
    rintro _ hU ⟨b, rfl⟩
    exact ⟨hU, fun ⟨c, hc⟩ => hxs (h.range_subset_range hcov hs hs' hc ⟨a, rfl⟩)⟩
  · obtain ⟨U, hUN, hU, hyU, hc⟩ := h.exists_isConnected N hN
    refine ⟨U, hUN, hU, hyU, ?_⟩
    rw [← image_preimage_eq_inter_range, ← preimage_comp, show q ∘ s = f from funext hs]
    exact hc.image _ s.continuous.continuousOn

omit hq in
/-- If the fibres are finite, then finitely many images of lifts cover the points over a
neighbourhood. -/
theorem exists_finite_cover (hfin : ∀ y, (q ⁻¹' {y}).Finite) :
    ∃ 𝒞 : Set (Set X), 𝒞.Finite ∧ (∀ C ∈ 𝒞, ∃ s : C(A, X), (∀ a, q (s a) = f a) ∧ C = range s) ∧
      ∃ U ∈ 𝓝 y, q ⁻¹' U ⊆ ⋃₀ 𝒞 := by
  obtain ⟨U₀, hU₀, hy, hU₀f⟩ := h.exists_nhds
  refine ⟨{C | ∃ s : C(A, X), (∀ a, q (s a) = f a) ∧ C = range s}, ?_, fun _ hC => hC, U₀,
    hU₀.mem_nhds hy, fun x hx => ?_⟩
  · obtain ⟨a₀⟩ : Nonempty A := inferInstance
    have hl : ∀ x ∈ q ⁻¹' {f a₀}, ∃ s : C(A, X), (∀ a, q (s a) = f a) ∧ s a₀ = x :=
      fun x hx => h.exists_lift hcov hx
    choose l hl hla using hl
    have := (hfin (f a₀)).to_subtype
    refine (finite_range fun x : q ⁻¹' {f a₀} => range (l x x.2)).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    have hx : s a₀ ∈ q ⁻¹' {f a₀} := hs a₀
    exact ⟨⟨s a₀, hx⟩, congrArg (fun s : C(A, X) => range s)
      (h.eq_of_lift hcov (hl _ hx) hs (hla _ hx))⟩
  · obtain ⟨a, ha⟩ := hU₀f ⟨hx, hqB x⟩
    obtain ⟨s, hs, hsa⟩ := h.exists_lift hcov ha.symm
    exact ⟨_, ⟨s, hs, rfl⟩, a, hsa⟩

omit [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] hq hqB in
/-- If the map is an embedding, then the end of a lift is a point of the covering space. -/
theorem nhds_eq_endFilter (hf : IsEmbedding f) {s : C(A, X)} (hs : ∀ a, q (s a) = f a) (a : A) :
    𝓝 (s a) = endFilter q (f a) (range s) := by
  rw [endFilter, ← map_comap, comap_comap, show q ∘ s = f from funext hs, ← hf.nhds_eq_comap]
  exact le_antisymm ((h.isOpenMap_lift hcov hs).nhds_le a) (s.continuous.tendsto a)

end IsUnwinding

/-- An open embedding of a space with a basis of connected open sets unwinds the complement of a set
that it misses. -/
theorem isUnwinding_of_isOpenEmbedding [LocallyConnectedSpace A] {f : C(A, S)}
    (hf : IsOpenEmbedding f) (hB : ∀ a, f a ∉ B) (a : A) : IsUnwinding B (f a) f where
  notMem := hB
  isOpenMap := hf.isOpenMap
  exists_deck b c e := ⟨ContinuousMap.id A, (hf.injective e).symm, fun _ => rfl⟩
  exists_nhds := ⟨_, hf.isOpen_range, ⟨a, rfl⟩, sdiff_subset⟩
  exists_isConnected N hN := by
    obtain ⟨V, hVN, hV, haV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› a _
      (f.continuous.continuousAt hN)
    exact ⟨f '' V, image_subset_iff.2 hVN, hf.isOpenMap _ hV, ⟨a, haV, rfl⟩,
      by rwa [hf.injective.preimage_image]⟩

/-- In an open copy of `ℂ × F` in which a set is the axis, the exponential function unwinds the
complement of the set. -/
theorem isUnwinding_expCover {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℂ × F → S}
    (hc : IsOpenEmbedding c) (hB : ∀ a, c a ∈ B ↔ a.1 = 0) (t : F) :
    IsUnwinding B (c (0, t)) (FurtherTheory.expCover hc.continuous) where
  notMem a h := Complex.exp_ne_zero a.1 ((hB _).1 h)
  isOpenMap := hc.isOpenMap.comp (Complex.isOpenMap_exp.prodMap IsOpenMap.id)
  exists_deck a b e := by
    have e1 : (Complex.exp a.1, a.2) = (Complex.exp b.1, b.2) := hc.injective e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst e1)
    refine ⟨⟨fun d => (d.1 + n * (2 * Real.pi * Complex.I), d.2), by fun_prop⟩,
      Prod.ext hn.symm (congrArg Prod.snd e1).symm, fun d => ?_⟩
    exact congrArg c (Prod.ext (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩) rfl)
  exists_nhds := by
    refine ⟨_, hc.isOpen_range, ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    refine ⟨(Complex.log a.1, a.2), congrArg c (Prod.ext (Complex.exp_log fun h => ?_) rfl)⟩
    exact ha ((hB a).2 h)
  exists_isConnected N hN := by
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (hc.continuous.continuousAt hN)
    refine ⟨c '' Metric.ball (0, t) ε, image_subset_iff.2 hεN, hc.isOpenMap _ Metric.isOpen_ball,
      ⟨_, Metric.mem_ball_self hε, rfl⟩, ?_⟩
    have h1 : FurtherTheory.expCover hc.continuous ⁻¹' (c '' Metric.ball (0, t) ε) =
        {w : ℂ | w.re < Real.log ε} ×ˢ Metric.ball t ε := by
      ext a
      show c (Complex.exp a.1, a.2) ∈ c '' Metric.ball (0, t) ε ↔ _
      rw [hc.injective.mem_set_image, ← ball_prod_same, mem_prod, mem_prod, mem_ball_zero_iff,
        Complex.norm_exp, mem_ofPred_eq, ← Real.lt_log_iff_exp_lt hε]
    rw [h1]
    exact ⟨⟨((Real.log ε - 1 : ℝ), t), by simp, Metric.mem_ball_self hε⟩,
      (convex_halfSpace_re_lt _).isPreconnected.prod (convex_ball t ε).isPreconnected⟩

end FurtherNotions
