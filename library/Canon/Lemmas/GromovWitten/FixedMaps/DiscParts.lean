/-
The discs of a fixed stable map with boundary.
-/
import Canon.Lemmas.BareCurves.HolomorphicEmbedding
import Canon.Lemmas.GromovWitten.FixedMaps.Discs
import Canon.Lemmas.GromovWitten.FixedMaps.FixedDiscs

/-!
# The discs of a fixed stable map with boundary

The part with boundary of a stable map to the resolved conifold that the circle fixes is a family of
discs.

## Main results

* `GromovWitten.FixedMaps.exists_isBiholomorphism_of_bijective`: bijective holomorphic maps of
  compact surfaces are biholomorphisms.
* `GromovWitten.FixedMaps.BorderedMap.exists_discFamily`: the part with boundary of a fixed map.
* `GromovWitten.FixedMaps.BorderedMap.coord_eq_zero`: the other part, the nodes and the marks.
-/

open BareCurves BorderedRiemannSurface EuclideanHalfSpace Filter Function Set SkeinCount Topology
open Canon.Models CayleyDisc FloerTheory.BorderedNice
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

/-- **A bijective holomorphic map of compact surfaces with boundary is a biholomorphism.** -/
theorem exists_isBiholomorphism_of_bijective {S T : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] [CompactSpace S] {f : S → T}
    (hf : IsHolomorphic f) (hb : Bijective f) :
    ∃ e : S ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ T, IsBiholomorphism e ∧ ⇑e = f := by
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf.1
  have hi : IsOpenEmbedding fun p : (⊤ : TopologicalSpace.Opens S) => f p :=
    E.isOpenEmbedding.comp (⊤ : TopologicalSpace.Opens S).isOpenEmbedding'
  have hf' := isHolomorphic_comp_coe hf ⊤
  let e : S ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ T :=
    { toEquiv := Equiv.ofBijective f hb
      contMDiff_toFun := contMDiffOn_univ.1 (contMDiffOn_of_isHolomorphic hi hf').1
      contMDiff_invFun := fun y => by
        have : Nonempty S := ⟨(hb.2 y).choose⟩
        obtain ⟨g, hg, hgs, -⟩ := exists_leftInverse_of_isHolomorphic hi hf'
        have h1 : f '' (⊤ : TopologicalSpace.Opens S) = univ :=
          (image_univ (f := f)).trans hb.2.range_eq
        rw [h1] at hgs
        convert contMDiffOn_univ.1 hgs y using 1
        funext z
        obtain ⟨p, rfl⟩ := hb.2 z
        exact ((Equiv.ofBijective f hb).symm_apply_apply p).trans (hg p trivial).symm }
  exact ⟨e, FurtherProofs.OoguriVafa.isBiholomorphism_of_isHolomorphic hf, rfl⟩

/-- A map to a family of discs is holomorphic if its values in the plane are. -/
theorem isHolomorphic_of_val {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {ι : Type} {f : S → DiscFamily ι} (hf : Continuous f)
    (h : IsHolomorphicMap ℂ fun s => val (f s).2) : IsHolomorphic f := by
  refine ⟨hf, fun c hc e' he' => ?_⟩
  obtain ⟨i, b, rfl⟩ := DiscFamily.exists_chart he'
  refine isHolomorphicInside_of_eventuallyEq fun z hz hs =>
    ⟨fun u => cayley b (val (f (c.symm (ofComplex u))).2), ?_, ?_⟩
  · have h1 : DifferentiableAt ℂ (fun u => val (f (c.symm (ofComplex u))).2) z :=
      ((isHolomorphicMap_iff.1 h).2 c hc).differentiableAt
        ((isOpen_insideTarget c).mem_nhds ⟨hz, hs.1⟩)
    obtain ⟨q, hq, hqs⟩ := hs.2
    refine ((h1.const_add _).const_mul _).div (h1.const_sub _) (sub_ne_zero.2 fun h2 => hq ?_)
    exact (congrArg (fun p : DiscFamily ι => val p.2) hqs).trans h2.symm
  · obtain ⟨q, -, hqs⟩ := hs.2
    have h1 : ContinuousAt (fun u => f (c.symm (ofComplex u))) z :=
      hf.continuousAt.comp (continuousAt_insideParam hs.1)
    filter_upwards [h1.eventually ((DiscFamily.isOpenEmbedding_mk i).isOpen_range.mem_nhds
      ⟨q, hqs⟩)] with u ⟨r, hr⟩
    have h2 : (CayleyDisc.chart b).lift_openEmbedding (DiscFamily.isOpenEmbedding_mk i)
        (DiscFamily.mk i r) = CayleyDisc.chart b r :=
      OpenPartialHomeomorph.lift_openEmbedding_apply _ _
    rw [comp_apply, comp_apply, ← hr, h2]
    exact toComplex_chart b r

/-- Being holomorphic is local. -/
theorem isHolomorphicMap_of_eventuallyEq {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → ℂ}
    (h : ∀ s, ∃ g, IsHolomorphicMap ℂ g ∧ f =ᶠ[𝓝 s] g) : IsHolomorphicMap ℂ f := by
  refine isHolomorphicMap_iff.2 ⟨continuous_iff_continuousAt.2 fun s => ?_, fun c hc z hz => ?_⟩
  · obtain ⟨g, hg, hfg⟩ := h s
    exact hg.1.continuousAt.congr hfg.symm
  · obtain ⟨g, hg, hfg⟩ := h (insideParam c z)
    exact ((((isHolomorphicMap_iff.1 hg).2 c hc).differentiableAt ((isOpen_insideTarget c).mem_nhds
      hz)).congr_of_eventuallyEq ((continuousAt_insideParam hz.2).eventually
        hfg)).differentiableWithinAt

/-- The points of the boundary circles of finitely many discs. -/
theorem mem_range_discLoop {h : ℕ} {j : Fin h} {p : DiscFamily (Fin h)} :
    p ∈ range (discLoop j) ↔ p.1 = j ∧ ‖val p.2‖ = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, (DiscFamily.mem_boundary_iff j _).1 (((isBoundaryLoops_discLoop h).1 j).2 t).2.1⟩
  · obtain ⟨i, q⟩ := p
    rintro ⟨rfl, hq⟩
    obtain ⟨⟨k, t⟩, ⟨-, ht⟩, -⟩ :=
      (isBoundaryLoops_discLoop h).2 _ ((DiscFamily.mem_boundary_iff i q).2 hq)
    obtain ⟨rfl, -⟩ := DiscFamily.mk_eq_mk.1 ht
    exact ⟨t, ht⟩

/-- A number with finitely many multiples `c ^ w • v` is `0`. -/
theorem eq_zero_of_finite_zpow_smul {V : Set ℂ} (hV : V.Finite) {w : ℤ} (hw : w ≠ 0) {v : ℂ}
    (h : ∀ c : Circle, c ^ w • v ∈ V) : v = 0 := by
  by_contra hv
  have : Nontrivial Circle := ⟨_, _, Circle.exp_pi_ne_one⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  refine infinite_univ (Finite.of_finite_image (f := fun c : Circle => c • v)
    (hV.subset ?_) fun a _ b _ hab => Circle.ext (mul_right_cancel₀ hv hab))
  rintro _ ⟨c, -, rfl⟩
  have h1 : Circle.exp (Complex.arg c / w) ^ w = c := by
    refine (Circle.ext ?_).trans (Circle.exp_arg c)
    rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  have h2 := h (Circle.exp (Complex.arg c / w))
  rwa [h1] at h2

namespace BorderedMap

variable {P Q : ℕ} {ε : ℝ} {g n d h : ℕ} {μ : Fin h → ℕ} {u : BorderedMap P Q ε g n d μ}

/-- **The part with boundary of a fixed stable map**: `h` discs, with the
map `t ↦ (t^(Q μ_j), t^(P μ_j), 0, 0)`. -/
theorem exists_discFamily (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j)
    (hu : u.toModuli ∈ fixedLocus P Q ε g n d μ) :
    ∃ e : u.curve.bordered ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ DiscFamily (Fin h), IsBiholomorphism e ∧
      (∀ j, e '' range (u.curve.loop j) = range (discLoop j)) ∧
        ∀ s, u.coord (.inr s) = discCoord P Q μ (e s) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.curve.bordered
  have hγ := u.curve.isBoundaryLoops
  choose a ha hab haK using exists_disc hP hQ hPQ hμ hu
  choose i hi using u.curve.exists_loop
  have hiK (s) : s ∈ connectedComponent (u.curve.loop (i s) 0) :=
    (connectedComponent_eq (hi s)).le mem_connectedComponent
  have hiu {s j} (hs : s ∈ connectedComponent (u.curve.loop j 0)) : i s = j := by
    have h1 : u.curve.loop (i s) 0 ∈ connectedComponent (u.curve.loop j 0) :=
      (connectedComponent_eq hs).ge (hi s)
    obtain ⟨θ, -, h2⟩ := exists_coord_eq_exp hP hQ hμ hu ((hγ.1 (i s)).2 0).2.1
    obtain ⟨h3, h4⟩ := haK j _ h1
    have h5 : ‖a j (u.curve.loop (i s) 0)‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_pos hP (hμ j)).ne').1 ?_
      rw [← norm_pow]
      refine (congrArg norm ((congrFun h4 1).symm.trans h2)).trans ?_
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (P * θ)
    obtain ⟨t, ht⟩ := h3.1 h5
    exact (hγ.eq_iff ht).1.symm
  have hloc (s) : ∀ᶠ s' in 𝓝 s, i s' = i s := by
    filter_upwards [isOpen_connectedComponent.mem_nhds (hiK s)] with s' hs' using hiu hs'
  have hb : IsHolomorphicMap ℂ fun s => a (i s) s :=
    isHolomorphicMap_of_eventuallyEq fun s => ⟨a (i s), ha _, (hloc s).mono fun s' hs' => by
      beta_reduce
      rw [hs']⟩
  have hb1 (s) : ‖a (i s) s‖ ≤ 1 := mem_closedBall_zero_iff.1 ((hab _).mapsTo (hiK s))
  let f (s : u.curve.bordered) : DiscFamily (Fin h) :=
    DiscFamily.mk (i s) ⟨a (i s) s, mem_closedBall_zero_iff.2 (hb1 s)⟩
  have hf : Continuous f := continuous_iff_continuousAt.2 fun s => by
    refine ContinuousAt.congr (f := fun s' => DiscFamily.mk (i s)
      ⟨a (i s') s', mem_closedBall_zero_iff.2 (hb1 s')⟩) ?_ ((hloc s).mono fun s' hs' => ?_)
    · exact (DiscFamily.isOpenEmbedding_mk _).continuous.continuousAt.comp
        (hb.1.subtype_mk _).continuousAt
    · exact DiscFamily.mk_eq_mk.2 ⟨hs'.symm, rfl⟩
  have hfb : Bijective f := by
    refine ⟨fun s t hst => ?_, fun p => ?_⟩
    · obtain ⟨h1, h2⟩ := DiscFamily.mk_eq_mk.1 hst
      have h3 : a (i s) s = a (i t) t := congrArg val h2
      rw [h1] at h3
      exact (hab (i t)).injOn (h1 ▸ hiK s) (hiK t) h3
    · obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
      obtain ⟨s, hs, hq⟩ := (hab j).surjOn (mem_closedBall_zero_iff.2 (norm_val_le q))
      refine ⟨s, DiscFamily.mk_eq_mk.2 ⟨hiu hs, val_injective ?_⟩⟩
      show a (i s) s = val q
      rw [hiu hs, hq]
  obtain ⟨e, he, hef⟩ := exists_isBiholomorphism_of_bijective (isHolomorphic_of_val hf hb) hfb
  refine ⟨e, he, fun j => ?_, fun s => ?_⟩
  · ext p
    obtain ⟨s, rfl⟩ := hfb.2 p
    rw [hef, hfb.1.mem_set_image, mem_range_discLoop]
    constructor
    · rintro ⟨t, rfl⟩
      have h1 : i (u.curve.loop j t) = j := hiu ((isPreconnected_range
        (hγ.1 j).1.continuous).subset_connectedComponent (mem_range_self 0) (mem_range_self t))
      exact ⟨h1, (haK _ _ (hiK _)).1.2 (h1.symm ▸ mem_range_self t)⟩
    · rintro ⟨rfl, h1⟩
      exact (haK _ s (hiK s)).1.1 h1
  · rw [hef]
    exact (haK _ s (hiK s)).2

/-- The coordinates `x`, `y`, `z`, `w` of a fixed stable map are `0` on the part without boundary,
at the nodes and at the marked points. -/
theorem coord_eq_zero (hP : 0 < P) (hQ : 0 < Q) (hu : u.toModuli ∈ fixedLocus P Q ε g n d μ)
    {p : u.curve.carrier} (hp : p ∈ range Sum.inl ∪ u.curve.specialSet) : u.coord p = 0 := by
  have hV : (u.coord '' (range Sum.inl ∪ u.curve.specialSet)).Finite := by
    rw [image_union, ← range_comp]
    exact (u.coord_closed.isLocallyConstant.range_finite).union ((finite_range _).image _)
  funext i
  have hw : (![Q, P, -Q, -P] : Fin 4 → ℤ) i ≠ 0 := by
    fin_cases i <;> simp [hP.ne', hQ.ne']
  refine eq_zero_of_finite_zpow_smul (hV.image fun v => v i) hw fun c => ?_
  obtain ⟨e, e', -, h1, h2, -, h3⟩ := toModuli_mem_fixedLocus.1 hu c
  refine ⟨_, ⟨_, ?_, (h3 p).1⟩, rfl⟩
  rcases hp with ⟨q, rfl⟩ | ⟨(⟨k, b⟩ | k), rfl⟩
  · exact .inl ⟨_, rfl⟩
  · right
    obtain ⟨l, hl⟩ := h1.le (mem_image_of_mem _ (mem_range_self k))
    have h4 : e.toEquiv.sumCongr e'.toEquiv (if b then (u.curve.node k).2 else (u.curve.node k).1) ∈
        s((u.curve.node l).1, (u.curve.node l).2) := hl.ge (by cases b <;> simp)
    rcases Sym2.mem_iff.1 h4 with h4 | h4
    · exact ⟨.inl (l, false), h4.symm⟩
    · exact ⟨.inl (l, true), h4.symm⟩
  · exact .inr ⟨.inr k, (h2 k).symm⟩

/-- The special points on the discs of a fixed stable map are the centres. -/
theorem eq_discCentre (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)
    (hu : u.toModuli ∈ fixedLocus P Q ε g n d μ) {s : u.curve.bordered}
    (hs : .inr s ∈ u.curve.specialSet) {p : DiscFamily (Fin h)}
    (hp : u.coord (.inr s) = discCoord P Q μ p) : p = discCentre p.1 := by
  have h1 := congrFun (hp.symm.trans (coord_eq_zero hP hQ hu (.inr hs))) 1
  exact DiscFamily.mk_eq_mk.2
    ⟨rfl, val_injective ((pow_eq_zero_iff (mul_pos hP (hμ p.1)).ne').1 h1)⟩

end BorderedMap

end GromovWitten.FixedMaps
