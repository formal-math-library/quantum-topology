/-
Two cobordisms with the same abstract surface and differently embedded: a product cobordism with
a torus that links it, and the same product with a torus far away.
-/
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.Knot.CircleWinding
import Mathlib.Topology.UrysohnsLemma

/-!
# A linked torus

A closed surface is added to a disjoint cobordism, and translated in `ℝ³`.  With these two
operations the cylinder over the circle of radius `5 / 4` of the plane `y = 0` with centre
`(3 / 4, 0, 0)` gets either the torus `Knot.torusCobordism`, one of whose loops links the circle
once, or the translate of this torus by `(5, 0, 0)`.  The two cobordisms have homeomorphic
surfaces, each is the image of the other under a map that is homotopic to the identity relative
to the ends, and no isotopy relative to the ends carries one to the other: it would shrink the
linking loop in the complement of the cylinder, while the winding number of this loop is `1`.

## Main definitions

* `Knot.LinkCobordism.addClosed`, `Knot.LinkCobordism.translateClosed`: adding a disjoint closed
  surface, and translating a closed surface.
* `Knot.LinkedTorus.circle`, `Knot.LinkedTorus.near`, `Knot.LinkedTorus.far`: the circle and the
  two cobordisms.

## Main results

* `Knot.LinkedTorus.not_isotopicB`: the two cobordisms are not isotopic.
* `Knot.LinkedTorus.nonempty_homeomorph_surface`: their surfaces are homeomorphic.
* `Knot.LinkedTorus.exists_homotopy`: a homotopy relative to the ends carries one onto the other.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A closed cobordism has no point at a height outside the open unit interval. -/
theorem height_mem_Ioo_of_closed (T : LinkCobordism (unlink 0) (unlink 0))
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ T.carrier) : 0 < p.2 ∧ p.2 < 1 := by
  obtain ⟨ε, hε, h0⟩ := T.bottom'
  obtain ⟨ε', hε', h1⟩ := T.top'
  constructor
  · by_contra h
    exact notMem_carrier_of_fin_zero _ p.1 (((h0 p.2 (by linarith [not_lt.1 h])).1 p.1).1 hp)
  · by_contra h
    exact notMem_carrier_of_fin_zero _ p.1 (((h1 p.2 (by linarith [not_lt.1 h])).1 p.1).1 hp)

/-- The carrier of a closed cobordism is compact. -/
theorem isCompact_carrier_of_closed (T : LinkCobordism (unlink 0) (unlink 0)) :
    IsCompact T.carrier := by
  have h : T.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = T.carrier :=
    Set.inter_eq_left.2 fun p hp =>
      ⟨(height_mem_Ioo_of_closed T hp).1.le, (height_mem_Ioo_of_closed T hp).2.le⟩
  exact h ▸ T.isCompact'

open Classical in
/-- The cobordism `S` together with the disjoint closed surface `T`. -/
def addClosed (S : LinkCobordism L₀ L₁) (T : LinkCobordism (unlink 0) (unlink 0))
    (hS : IsClosed S.carrier) (hd : Disjoint S.carrier T.carrier) : LinkCobordism L₀ L₁ where
  carrier := S.carrier ∪ T.carrier
  coframe p := if p ∈ T.carrier then T.coframe p else S.coframe p
  exists_chart' := by
    rintro p (hp | hp)
    · obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' _ hp
      refine ⟨V, φ, hφ.of_inter_eq (U₀ := T.carrierᶜ)
        T.isCompact_carrier_of_closed.isClosed.isOpen_compl
        ?_ (fun r hr => Set.disjoint_left.1 hd (hφ.mapsTo hr))
        (fun r hr => ?_), q, hq, rfl⟩
      · ext x
        constructor
        · rintro ⟨hx, hx'⟩
          exact ⟨Or.inl hx, hx'⟩
        · rintro ⟨hx | hx, hx'⟩
          · exact ⟨hx, hx'⟩
          · exact (hx' hx).elim
      · rw [if_neg (Set.disjoint_left.1 hd (hφ.mapsTo hr))]
    · obtain ⟨V, φ, hφ, q, hq, rfl⟩ := T.exists_chart' _ hp
      refine ⟨V, φ, hφ.of_inter_eq (U₀ := S.carrierᶜ) hS.isOpen_compl
        ?_ (fun r hr => Set.disjoint_right.1 hd (hφ.mapsTo hr))
        (fun r hr => ?_), q, hq, rfl⟩
      · ext x
        constructor
        · rintro ⟨hx, hx'⟩
          exact ⟨Or.inr hx, hx'⟩
        · rintro ⟨hx | hx, hx'⟩
          · exact (hx' hx).elim
          · exact ⟨hx, hx'⟩
      · rw [if_pos (hφ.mapsTo hr)]
  isCompact' := by
    rw [Set.union_inter_distrib_right]
    exact S.isCompact'.union T.isCompact'
  bottom' := by
    obtain ⟨ε, hε, h⟩ := S.bottom'
    obtain ⟨ε', hε', h'⟩ := T.bottom'
    refine ⟨min ε ε', lt_min hε hε', fun t ht => ?_⟩
    have hT : ∀ x, (x, t) ∉ T.carrier := fun x hx => notMem_carrier_of_fin_zero _ x
      (((h' t (ht.trans_le (min_le_right _ _))).1 x).1 hx)
    obtain ⟨hc, hf⟩ := h t (ht.trans_le (min_le_left _ _))
    refine ⟨fun x => ⟨fun hx => hx.elim (hc x).1 fun h => (hT x h).elim,
      fun hx => Or.inl ((hc x).2 hx)⟩, fun i s => ?_⟩
    rw [if_neg (hT _)]
    exact hf i s
  top' := by
    obtain ⟨ε, hε, h⟩ := S.top'
    obtain ⟨ε', hε', h'⟩ := T.top'
    refine ⟨min ε ε', lt_min hε hε', fun t ht => ?_⟩
    have hT : ∀ x, (x, t) ∉ T.carrier := fun x hx => notMem_carrier_of_fin_zero _ x
      (((h' t (by linarith [min_le_right ε ε'])).1 x).1 hx)
    obtain ⟨hc, hf⟩ := h t (by linarith [min_le_left ε ε'])
    refine ⟨fun x => ⟨fun hx => hx.elim (hc x).1 fun h => (hT x h).elim,
      fun hx => Or.inl ((hc x).2 hx)⟩, fun i s => ?_⟩
    rw [if_neg (hT _)]
    exact hf i s

/-- The translation `(x, t) ↦ (x + e, t)` of `ℝ³ × ℝ`. -/
def spaceShift (e : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  Homeomorph.addRight (e, 0)

/-- The translation moves `(x, t)` to `(x + e, t)`. -/
theorem spaceShift_apply (e : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spaceShift e p = (p.1 + e, p.2) :=
  Prod.ext rfl (add_zero _)

/-- A closed surface translated by a vector of `ℝ³`. -/
def translateClosed (T : LinkCobordism (unlink 0) (unlink 0)) (e : EuclideanSpace ℝ (Fin 3)) :
    LinkCobordism (unlink 0) (unlink 0) where
  carrier := spaceShift e '' T.carrier
  coframe p := T.coframe (p.1 - e, p.2)
  exists_chart' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := T.exists_chart' _ hp
    have hc : ContDiff ℝ ∞ (spaceShift e) := contDiff_id.add contDiff_const
    refine ⟨V, spaceShift e ∘ φ, hφ.comp_homeomorph (spaceShift e) hc fun r hr => ?_, q, hq, rfl⟩
    have hd : ∀ x, fderiv ℝ (spaceShift e) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := fun x =>
      ((hasFDerivAt_id x).add_const ((e, 0) : EuclideanSpace ℝ (Fin 3) × ℝ)).fderiv
    rw [hd, spaceShift_apply, add_sub_cancel_right]
    exact hφ.wedge_pos hr
  isCompact' := by
    refine (T.isCompact_carrier_of_closed.image (spaceShift e).continuous).of_isClosed_subset
      ?_ Set.inter_subset_left
    exact (T.isCompact_carrier_of_closed.image (spaceShift e).continuous).isClosed.inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  bottom' := by
    obtain ⟨ε, hε, h⟩ := T.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ⟨?_,
      fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩
    rintro ⟨p, hp, hpx⟩
    rw [spaceShift_apply, Prod.mk.injEq] at hpx
    exact (notMem_carrier_of_fin_zero _ p.1 (((h p.2 (hpx.2 ▸ ht)).1 p.1).1 hp)).elim
  top' := by
    obtain ⟨ε, hε, h⟩ := T.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ⟨?_,
      fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩
    rintro ⟨p, hp, hpx⟩
    rw [spaceShift_apply, Prod.mk.injEq] at hpx
    exact (notMem_carrier_of_fin_zero _ p.1 (((h p.2 (hpx.2 ▸ ht)).1 p.1).1 hp)).elim

end LinkCobordism

namespace LinkedTorus

/-- The circle of radius `5 / 4` of the plane `y = 0` with centre `(3 / 4, 0, 0)`, as a curve. -/
def curve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 4 + 5 / 4 * Real.cos s, 0, 5 / 4 * Real.sin s]

/-- The circle is smooth. -/
theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [curve] <;> fun_prop

/-- The velocity of the circle does not vanish. -/
theorem deriv_curve_ne_zero (s : ℝ) : deriv curve s ≠ 0 := by
  intro h
  have hd : HasDerivAt curve (deriv curve s) s :=
    (contDiff_curve.differentiable (by simp)).differentiableAt.hasDerivAt
  have h0 : HasDerivAt (fun t => curve t 0) 0 s := by
    have := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd
    simpa [h, Function.comp_def] using this
  have h2 : HasDerivAt (fun t => curve t 2) 0 s := by
    have := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd
    simpa [h, Function.comp_def] using this
  have h0' : HasDerivAt (fun t => curve t 0) (5 / 4 * -Real.sin s) s := by
    simpa [curve] using ((Real.hasDerivAt_cos s).const_mul (5 / 4 : ℝ)).const_add (3 / 4 : ℝ)
  have h2' : HasDerivAt (fun t => curve t 2) (5 / 4 * Real.cos s) s := by
    simpa [curve] using (Real.hasDerivAt_sin s).const_mul (5 / 4 : ℝ)
  have e0 := h0.unique h0'
  have e2 := h2.unique h2'
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- The circle is periodic. -/
theorem periodic_curve : Function.Periodic curve (2 * Real.pi) := fun s => by
  simp [curve]

/-- The circle is injective modulo its period. -/
theorem curve_injective {s t : ℝ} (h : curve s = curve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [curve] at h0 h2
  refine unknotCurve_injective ?_
  simp [unknotCurve, h0, h2]

/-- The circle of radius `5 / 4` of the plane `y = 0` with centre `(3 / 4, 0, 0)`, as a knot. -/
def circle : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => curve) (fun _ => contDiff_curve) (fun _ => periodic_curve)
    (fun _ => deriv_curve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curve_injective h⟩)

/-- The equations of the circle. -/
theorem eqn_of_mem_circle {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ circle.carrier) :
    x 1 = 0 ∧ (x 0 - 3 / 4) ^ 2 + x 2 ^ 2 = 25 / 16 := by
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
  show curve s 1 = 0 ∧ (curve s 0 - 3 / 4) ^ 2 + curve s 2 ^ 2 = 25 / 16
  simp [curve]
  linear_combination (25 / 16 : ℝ) * Real.cos_sq_add_sin_sq s

/-- The vector by which the far torus is translated. -/
def shift : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 5

/-- The torus misses the cylinder over the circle. -/
theorem disjoint_near :
    Disjoint (LinkCobordism.cylinder circle).carrier torusCobordism.carrier := by
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨h1, h2⟩ := eqn_of_mem_circle hp
  obtain ⟨h3, h4⟩ : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 ∧ p.1 2 ^ 2 + (p.2 - 1 / 2) ^ 2 = 1 / 16 := hp'
  rw [h1] at h3
  have h5 : p.1 0 = 1 ∨ p.1 0 = -1 := sq_eq_one_iff.1 (by linarith)
  rcases h5 with h5 | h5 <;> rw [h5] at h2 <;> nlinarith [sq_nonneg (p.2 - 1 / 2)]

/-- A point of the translated torus is on the far side of the plane `x = 4`. -/
theorem four_le_of_mem_far {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ (torusCobordism.translateClosed shift).carrier) : 4 ≤ p.1 0 := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [LinkCobordism.spaceShift_apply]
  have h3 : q.1 0 ^ 2 + q.1 1 ^ 2 = 1 := hq.1
  simp [shift]
  nlinarith [sq_nonneg (q.1 1)]

/-- The translated torus misses the cylinder over the circle. -/
theorem disjoint_far :
    Disjoint (LinkCobordism.cylinder circle).carrier
      (torusCobordism.translateClosed shift).carrier := by
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨-, h2⟩ := eqn_of_mem_circle hp
  nlinarith [four_le_of_mem_far hp', sq_nonneg (p.1 2)]

/-- The cylinder over the circle is closed. -/
theorem isClosed_cylinder : IsClosed (LinkCobordism.cylinder circle).carrier :=
  circle.isCompact_carrier.isClosed.preimage continuous_fst

/-- The cylinder over the circle with the torus that links it. -/
def near : LinkCobordism circle circle :=
  (LinkCobordism.cylinder circle).addClosed torusCobordism isClosed_cylinder disjoint_near

/-- The cylinder over the circle with the torus far away. -/
def far : LinkCobordism circle circle :=
  (LinkCobordism.cylinder circle).addClosed (torusCobordism.translateClosed shift)
    isClosed_cylinder disjoint_far

/-- The function `(x, t) ↦ ((25/16 - (x₀ - 3/4)² - x₂² - x₁²) · 2/3, x₁)`, whose zeros are on
the cylinder over the circle. -/
def windingMap (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℂ :=
  ⟨(25 / 16 - (p.1 0 - 3 / 4) ^ 2 - p.1 2 ^ 2 - p.1 1 ^ 2) * (2 / 3), p.1 1⟩

/-- The zeros of `windingMap` are on the cylinder over the circle. -/
theorem mem_cylinder_of_windingMap_eq_zero {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : windingMap p = 0) : p ∈ (LinkCobordism.cylinder circle).carrier := by
  have h1 : p.1 1 = 0 := congrArg Complex.im hp
  have h0 : (25 / 16 - (p.1 0 - 3 / 4) ^ 2 - p.1 2 ^ 2 - p.1 1 ^ 2) * (2 / 3) = 0 :=
    congrArg Complex.re hp
  rw [h1] at h0
  have h3 : ((p.1 0 - 3 / 4) * (4 / 5)) ^ 2 + (p.1 2 * (4 / 5)) ^ 2 = 1 := by nlinarith
  obtain ⟨θ, hθc, hθs⟩ : ∃ θ : ℝ, Real.cos θ = (p.1 0 - 3 / 4) * (4 / 5) ∧
      Real.sin θ = p.1 2 * (4 / 5) := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective
      ⟨⟨(p.1 0 - 3 / 4) * (4 / 5), p.1 2 * (4 / 5)⟩, by
        simp [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_apply, ← sq, h3]⟩
    refine ⟨θ, ?_, ?_⟩
    · simpa [Complex.exp_ofReal_mul_I_re] using congrArg (fun z : Circle => (z : ℂ).re) hθ
    · simpa [Complex.exp_ofReal_mul_I_im] using congrArg (fun z : Circle => (z : ℂ).im) hθ
  refine Set.mem_iUnion.2 ⟨0, θ, ?_⟩
  show curve θ = p.1
  ext i
  fin_cases i
  · simp [curve, hθc]
    ring
  · simp [curve, h1]
  · simp [curve, hθs]
    ring

/-- The loop of the torus that links the circle. -/
def loop (z : Circle) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[(z : ℂ).re, (z : ℂ).im, 0], 3 / 4)

/-- The linking loop lies on the torus. -/
theorem loop_mem (z : Circle) : loop z ∈ torusCobordism.carrier := by
  refine ⟨?_, by simp [loop]; norm_num⟩
  have := z.normSq_coe
  rw [Complex.normSq_apply] at this
  simpa [loop, sq] using this

/-- `windingMap` takes the linking loop to the unit circle, by the identity. -/
theorem windingMap_loop (z : Circle) : windingMap (loop z) = z := by
  have := z.normSq_coe
  rw [Complex.normSq_apply] at this
  apply Complex.ext
  · simp only [windingMap, loop, PiLp.toLp_apply]
    simp
    linear_combination (-2 / 3 : ℝ) * this
  · simp [windingMap, loop]

/-- **The linked torus cannot be pulled away.** -/
theorem not_isotopicB : ¬ near.IsotopicB far := by
  rintro ⟨ψ, -, -, hfix, him, -⟩
  set g := (ψ 1).toHomeomorph
  set C := (LinkCobordism.cylinder circle).carrier with hC
  set T := torusCobordism.carrier
  set T' := (torusCobordism.translateClosed shift).carrier
  have himg : g '' (C ∪ T) = C ∪ T' := him
  -- the cylinder is connected and has fixed points
  have hconn : IsPreconnected C := by
    have : C = (fun q : ℝ × ℝ => (curve q.1, q.2)) '' Set.univ := by
      ext ⟨x, t⟩
      constructor
      · intro hx
        obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 hx
        exact ⟨(s, t), trivial, Prod.ext hs rfl⟩
      · rintro ⟨q, -, hq⟩
        exact Set.mem_iUnion.2 ⟨0, q.1, congrArg Prod.fst hq⟩
    rw [this]
    exact isPreconnected_univ.image _
      (((contDiff_curve.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn)
  set b : EuclideanSpace ℝ (Fin 3) × ℝ := (curve 0, -1) with hb
  have hbC : b ∈ C := Set.mem_iUnion.2 ⟨0, 0, rfl⟩
  have hgb : g b = b := hfix 1 b (Or.inl (by norm_num [hb]))
  have hclT : ∀ U : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsClosed U → Disjoint C U →
      ∀ h : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ), h b = b →
        h '' C ⊆ C ∪ U → h '' C ⊆ C := by
    intro U hU hd h hhb hsub
    rintro _ ⟨x, hx, rfl⟩
    by_contra hxC
    have hxU : h x ∈ U := (hsub ⟨x, hx, rfl⟩).resolve_left hxC
    obtain ⟨y, -, hyC, hyU⟩ := isPreconnected_closed_iff.1 (hconn.image h h.continuous.continuousOn)
      C U isClosed_cylinder hU hsub ⟨b, ⟨b, hbC, hhb⟩, hbC⟩ ⟨h x, ⟨x, hx, rfl⟩, hxU⟩
    exact Set.disjoint_left.1 hd hyC hyU
  have hgC : g '' C ⊆ C :=
    hclT T' (LinkCobordism.isCompact_carrier_of_closed _).isClosed disjoint_far g hgb
      ((Set.image_mono Set.subset_union_left).trans himg.le)
  have hgC' : g.symm '' C ⊆ C := by
    refine hclT T (LinkCobordism.isCompact_carrier_of_closed _).isClosed disjoint_near g.symm ?_ ?_
    · rw [Homeomorph.symm_apply_eq, hgb]
    · rintro _ ⟨x, hx, rfl⟩
      have : x ∈ g '' (C ∪ T) := himg.ge (Or.inl hx)
      obtain ⟨y, hy, rfl⟩ := this
      rwa [g.symm_apply_apply]
  -- the image of the linking loop lies on the far torus
  have hloop : ∀ z, 4 ≤ (g (loop z)).1 0 := by
    intro z
    rcases himg.le ⟨loop z, Or.inr (loop_mem z), rfl⟩ with h | h
    · have := hgC' ⟨_, h, g.symm_apply_apply _⟩
      exact absurd (loop_mem z) (Set.disjoint_left.1 disjoint_near this)
    · exact four_le_of_mem_far h
  -- so it shrinks in the complement of the cylinder
  set c : EuclideanSpace ℝ (Fin 3) × ℝ := (shift, 1 / 2) with hc
  set K : unitInterval × Circle → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun w => g.symm ((1 - (w.1 : ℝ)) • g (loop w.2) + (w.1 : ℝ) • c) with hKdef
  have hK : ∀ w, windingMap (K w) ≠ 0 := by
    intro w h0
    have hmem := mem_cylinder_of_windingMap_eq_zero h0
    have hmem' : g (K w) ∈ C := hgC ⟨_, hmem, rfl⟩
    rw [hKdef, Homeomorph.apply_symm_apply] at hmem'
    obtain ⟨-, h2⟩ := eqn_of_mem_circle hmem'
    have hw0 := w.1.2.1
    have hw1 := w.1.2.2
    have h4 := hloop w.2
    simp [hc, shift] at h2
    nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hw1)]
  have hloopc : Continuous loop := by
    refine Continuous.prodMk ?_ continuous_const
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const
  have hKc : Continuous fun w => windingMap (K w) := by
    have h1 : Continuous K := g.symm.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (g.continuous.comp (hloopc.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
    have h2 : Continuous windingMap := by
      unfold windingMap
      refine Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk ?_ ?_) <;> fun_prop
    exact h2.comp h1
  let H : unitInterval × Circle → Circle := fun w =>
    ⟨(‖windingMap (K w)‖ : ℂ)⁻¹ * windingMap (K w), by
      simp [Submonoid.unitSphere, norm_ne_zero_iff.2 (hK w)]⟩
  have hH : Continuous H := by
    refine Continuous.subtype_mk ?_ _
    refine (Continuous.inv₀ (Complex.continuous_ofReal.comp hKc.norm) fun w => ?_).mul hKc
    simp [hK w]
  have h0 : ∀ z, H (0, z) = z ^ (1 : ℤ) := by
    intro z
    apply Subtype.ext
    simp [H, K, windingMap_loop, Circle.norm_coe]
  have := Circle.zpow_nullhomotopic H hH h0 (H (1, 1)) fun z => Subtype.ext (by simp [H, K])
  exact one_ne_zero this

/-- A homotopy relative to the ends carries the first cobordism onto the second one: a
continuous map of the slab into itself, homotopic to the identity by maps that fix the points of
height at most `0` or at least `1`. -/
theorem exists_homotopy :
    ∃ F : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) → EuclideanSpace ℝ (Fin 3) × ℝ,
      Continuous (fun w : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => F w.1 w.2) ∧
      (∀ p, F 0 p = p) ∧ (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → F u p = p) ∧
      (∀ u p, (F u p).2 = p.2) ∧ F 1 '' near.carrier = far.carrier ∧
        Set.InjOn (F 1) near.carrier := by
  have hC := isClosed_cylinder
  set E : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    (LinkCobordism.cylinder circle).carrier ∪ {p | p.2 ≤ 0} ∪ {p | 1 ≤ p.2}
  have hE : IsClosed E :=
    (hC.union (isClosed_le continuous_snd continuous_const)).union
      (isClosed_le continuous_const continuous_snd)
  have hd : Disjoint E torusCobordism.carrier := by
    rw [Set.disjoint_left]
    rintro p ((hp | hp) | hp) hp'
    · exact Set.disjoint_left.1 disjoint_near hp hp'
    · linarith [(LinkCobordism.height_mem_Ioo_of_closed _ hp').1, show p.2 ≤ 0 from hp]
    · linarith [(LinkCobordism.height_mem_Ioo_of_closed _ hp').2, show 1 ≤ p.2 from hp]
  obtain ⟨c, hc0, hc1, -⟩ := exists_continuous_zero_one_of_isClosed hE
    (LinkCobordism.isCompact_carrier_of_closed _).isClosed hd
  refine ⟨fun u p => (p.1 + (u * c p) • shift, p.2), ?_, fun p => by simp, fun u p hp => ?_,
    fun _ _ => rfl, ?_, ?_⟩
  · exact ((continuous_fst.comp continuous_snd).add
      ((continuous_fst.mul (c.continuous.comp continuous_snd)).smul continuous_const)).prodMk
      (continuous_snd.comp continuous_snd)
  · have : c p = 0 := hc0 (hp.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    simp [this]
  · show _ '' (_ ∪ _) = _ ∪ _
    rw [Set.image_union]
    congr 1
    · refine Set.EqOn.image_eq_self fun p hp => ?_
      simp [show c p = 0 from hc0 (Or.inl (Or.inl hp))]
    · refine Set.image_congr fun p hp => ?_
      simp [show c p = 1 from hc1 hp, LinkCobordism.spaceShift_apply]
  · rintro p (hp | hp) q (hq | hq) hpq
    · simpa [show c p = 0 from hc0 (Or.inl (Or.inl hp)),
        show c q = 0 from hc0 (Or.inl (Or.inl hq))] using hpq
    · exfalso
      have e : p = LinkCobordism.spaceShift shift q := by
        simpa [show c p = 0 from hc0 (Or.inl (Or.inl hp)), show c q = 1 from hc1 hq,
          LinkCobordism.spaceShift_apply] using hpq
      exact Set.disjoint_left.1 disjoint_far hp ⟨q, hq, e.symm⟩
    · exfalso
      have e : q = LinkCobordism.spaceShift shift p := by
        simpa [show c q = 0 from hc0 (Or.inl (Or.inl hq)), show c p = 1 from hc1 hp,
          LinkCobordism.spaceShift_apply] using hpq.symm
      exact Set.disjoint_left.1 disjoint_far hq ⟨p, hp, e.symm⟩
    · refine (LinkCobordism.spaceShift shift).injective ?_
      simpa [show c p = 1 from hc1 hp, show c q = 1 from hc1 hq,
        LinkCobordism.spaceShift_apply] using hpq

/-- The two cobordisms have homeomorphic surfaces. -/
theorem nonempty_homeomorph_surface : Nonempty (near.surface ≃ₜ far.surface) := by
  obtain ⟨F, hF, -, -, hFt, him, hinj⟩ := exists_homotopy
  have hc : Continuous (F 1) := hF.comp (continuous_const.prodMk continuous_id)
  have himg : F 1 '' near.surface = far.surface := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, h0, h1⟩, rfl⟩
      refine ⟨him ▸ Set.mem_image_of_mem _ hp, ?_⟩
      simp [hFt, h0, h1]
    · rintro ⟨hq, hq'⟩
      rw [← him] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simp only [Set.mem_ofPred_eq, hFt] at hq'
      exact ⟨p, ⟨hp, hq'⟩, rfl⟩
  have : CompactSpace near.surface := isCompact_iff_compactSpace.1 near.isCompact'
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.Set.imageOfInjOn (F 1) near.surface (hinj.mono Set.inter_subset_left)).trans
      (Equiv.setCongr himg)) ?_⟩
  exact (hc.comp continuous_subtype_val).subtype_mk _

end LinkedTorus

end Knot
