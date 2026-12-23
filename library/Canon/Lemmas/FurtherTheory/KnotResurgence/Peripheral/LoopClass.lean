/-
Peripheral classes paired with maps of the cusp tori to the circle.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.SpineCalculus.Peripheral.Displacement
import Canon.Lemmas.SpineCalculus.Peripheral.FluxClass
import Canon.Lemmas.Topology.CircleDegree

/-!
# The class of a simple essential curve is primitive

A map `ℓ` of the truncation surface to the circle gives a functional on the peripheral homology,
the displacement of `ℓ` along the spokes, whose value on the class of a normal loop is the degree
of `ℓ` on a curve that the loop represents.  An injective curve on a cusp torus that is not
null-homotopic there is a coordinate circle of that torus, so some functional is one on it and
vanishes on the other cusps.

## Main results

* `SpineCalculus.Peripheral.exists_functional_degree`: the functional of a map to the circle.
* `SpineCalculus.Peripheral.exists_dual_loopClass`: functionals dual to the classes of loops
  representing simple essential curves on different cusps.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop AlgebraicTopology
open Set Topology Simplicial Opposite CategoryTheory
open scoped unitInterval

universe u

namespace SpineCalculus.Peripheral

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A lift of a map to the circle on one truncation triangle. -/
theorem exists_triangle_lift (hI : ∀ t a, T.ideal t a) (ℓ : C(T.truncationSurface, Circle))
    (t : T.Tet) (a : Fin 4) : ∃ G : C(trianglePoints a, ℝ), ∀ x, ∀ hx,
      Circle.exp (G x) = ℓ ⟨surfaceMap T ⟨(t, a), x⟩, hx⟩ := by
  have hmem : ∀ x : trianglePoints a, triangleMap T t a x ∈ T.truncationSurface := fun x =>
    range_surfaceMap hI ▸ ⟨⟨(t, a), x⟩, rfl⟩
  have := (convex_trianglePoints a).contractibleSpace ⟨_, (centreDot a).2⟩
  have := (convex_trianglePoints a).locallyPathConnectedSpace
  let g : C(trianglePoints a, Circle) :=
    ℓ.comp ⟨fun x => ⟨_, hmem x⟩, (triangleMap T t a).continuous.subtype_mk hmem⟩
  obtain ⟨e₀, he⟩ := Circle.exp_surjective (g (centreDot a))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g (centreDot a) e₀ he
  exact ⟨G, fun x hx => congrFun hG x⟩

/-- The displacement along a spoke, from a lift on its triangle. -/
theorem displacementOn_spoke (hI : ∀ t a, T.ideal t a) (ℓ : C(T.truncationSurface, Circle))
    (t : T.Tet) (a : Fin 4) (G : C(trianglePoints a, ℝ))
    (hG : ∀ x, ∀ hx, Circle.exp (G x) = ℓ ⟨surfaceMap T ⟨(t, a), x⟩, hx⟩) (b : Fin 4) :
    displacementOn ℓ (spoke T t a b) =
      (G (midDot a b) - G (centreDot a)) / (2 * Real.pi) := by
  have hm : ∀ z, SingularSimplex.toMap (triangleSimplex T t a ![centreDot a, midDot a b]) z =
      surfaceMap T ⟨(t, a), affineIn ![centreDot a, midDot a b] z⟩ := fun z => by
    rw [triangleSimplex, SingularSimplex.toMap_ofMap]
    rfl
  have hmem : ∀ z, SingularSimplex.toMap (triangleSimplex T t a ![centreDot a, midDot a b]) z ∈
      T.truncationSurface := toMap_triangleSimplex_mem hI t a _
  rw [spoke, segmentClass, displacementOn_single ℓ _ hmem (G.comp (affineIn _)) fun z =>
    (hG _ ((hm z) ▸ hmem z)).trans (congrArg ℓ (Subtype.ext (hm z).symm))]
  have hv : ∀ i, affineIn ![centreDot a, midDot a b] (stdSimplex.vertex i) =
      ![centreDot a, midDot a b] i := fun i => Subtype.ext (by
    fin_cases i <;> funext d <;> simp [affineIn, SingularSimplex.affine_apply, Fin.sum_univ_two])
  simp [hv]

/-- **The degree functional.** The displacement of a map to the circle along the spokes is an
integer on every class, and on the class of a loop it is the degree of the map along a realising
curve. -/
theorem exists_functional_degree (hT : T.IsOrientedIdeal) (ℓ : C(T.truncationSurface, Circle)) :
    ∃ φ : T.PeripheralHomology →+ ℤ, ∀ (L : T.CuspLoop) {x : M} (γ : Path x x) (c : C(Circle, M)),
      L.IsRealization γ → (∀ s : I, c (Circle.exp (2 * Real.pi * s)) = γ s) →
        ∀ hc : ∀ θ, c θ ∈ T.truncationSurface,
          φ (loopClass L) = Circle.degree (ℓ.comp ⟨_, c.continuous.subtype_mk hc⟩) := by
  classical
  have hI := hT.1
  choose G hG using exists_triangle_lift hI ℓ
  let D : T.PeripheralHomology →+ ℝ :=
    (displacementOn ℓ).toAddMonoidHom.comp (fluxClass hT rfl)
  have hD : ∀ φ : T.peripheralCycles, D (QuotientAddGroup.mk φ) = ∑ t, ∑ a, ∑ b,
      (φ.1 t a b : ℝ) * ((G t a (midDot a b) - G t a (centreDot a)) / (2 * Real.pi)) := fun φ => by
    show displacementOn ℓ (fluxClass hT rfl (QuotientAddGroup.mk φ)) = _
    rw [fluxClass_mk, chainClass_peripheralChain hI]
    simp only [map_sum, map_zsmul, displacementOn_spoke hI ℓ _ _ _ (hG _ _), zsmul_eq_mul]
  have hint : ∀ x, ∃ n : ℤ, (n : ℝ) = D x := by
    intro x
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    -- a lift chosen at each point
    choose e he using fun y : T.truncationSurface => Circle.exp_surjective (ℓ y)
    let e' : M → ℝ := fun P => if hP : P ∈ T.truncationSurface then e ⟨P, hP⟩ else 0
    have hd : ∀ t a (x : trianglePoints a), ∃ m : ℤ,
        G t a x = e' (surfaceMap T ⟨(t, a), x⟩) + m * (2 * Real.pi) := fun t a x => by
      have hx : surfaceMap T ⟨(t, a), x⟩ ∈ T.truncationSurface :=
        range_surfaceMap hI ▸ ⟨_, rfl⟩
      refine Circle.exp_eq_exp.1 ?_
      rw [hG t a x hx, show e' (surfaceMap T ⟨(t, a), x⟩) = e ⟨_, hx⟩ from dif_pos hx, he]
    choose m hm using hd
    let F : singularChain M 0 →ₗ[ℤ] ℝ := Finsupp.linearCombination ℤ
      fun τ => e' (SingularSimplex.toMap τ (stdSimplex.vertex 0))
    have hF := congrArg F (boundary_spokes_eq_zero φ)
    simp only [map_sum, map_zsmul, map_sub, map_zero, F, Finsupp.linearCombination_single,
      one_smul, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap, ContinuousMap.const_apply,
      zsmul_eq_mul] at hF
    refine ⟨∑ t, ∑ a, ∑ b, φ.1 t a b * (m t a (midDot a b) - m t a (centreDot a)), ?_⟩
    rw [hD, ← sub_eq_zero, ← mul_eq_zero_iff_right (neg_ne_zero.2 Real.two_pi_pos.ne'), ← hF]
    push_cast
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, hm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    field_simp
    ring
  choose φ hφ using hint
  refine ⟨AddMonoidHom.mk' φ fun x y => Int.cast_injective (α := ℝ) (by
    push_cast; rw [hφ, hφ, hφ, map_add]), fun L P γ c hγ hc hcmem => ?_⟩
  refine Int.cast_injective (α := ℝ) ?_
  rw [AddMonoidHom.mk'_apply, hφ]
  obtain ⟨F, hF⟩ := Circle.exists_lift (ℓ.comp ⟨_, c.continuous.subtype_mk hcmem⟩)
  set N : ℝ := ((L.n + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  let E : ℕ → ℝ := fun j => F (2 * Real.pi * (j / N))
  have hstep : ∀ i : Fin (L.n + 1),
      G (L.step i).1 ((L.step i).2 0) (midDot ((L.step i).2 0) ((L.step i).2 3)) -
        G (L.step i).1 ((L.step i).2 0) (midDot ((L.step i).2 0) ((L.step i).2 2)) =
          E (i + 1) - E i := by
    intro i
    rcases hst : L.step i with ⟨t, π⟩
    have hmem : ∀ s : I, segmentPoint π s ∈ trianglePoints (π 0) := fun s =>
      ⟨(segmentPoint_mem π s fun _ => False).1, by simp [segmentPoint]⟩
    have hu : ∀ s : I, ((i : ℕ) + (s : ℝ)) / N ∈ Icc (0 : ℝ) 1 := fun s => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by
        rw [hN]; exact_mod_cast i.2
      exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) s.2.1) hN0.le,
        (div_le_one hN0).2 (by linarith [s.2.2])⟩
    have hγi : ∀ s : I, γ ⟨_, hu s⟩ = surfaceMap T ⟨(t, π 0), segmentPoint π s, hmem s⟩ := by
      intro s
      have h1 := hγ i s
      rw [show ((L.n : ℝ) + 1) = N by rw [hN]; push_cast; ring] at h1
      rw [← γ.extend_apply (hu s), h1, surfaceMap_apply]
      exact congrArg (fun p => T.homeo (Quot.mk _ p))
        (Sigma.subtype_ext (congrArg Prod.fst hst) (by simp [hst]))
    have hcont : Continuous fun s : I => (⟨segmentPoint π s, hmem s⟩ : trianglePoints (π 0)) := by
      refine (continuous_pi fun b => ?_).subtype_mk _
      simp only [segmentPoint, Function.comp_apply]
      generalize π.symm b = j
      fin_cases j <;> simp <;> fun_prop
    have hexp : ∀ s : I, Circle.exp (G t (π 0) ⟨segmentPoint π s, hmem s⟩) =
        Circle.exp (F (2 * Real.pi * (((i : ℕ) + (s : ℝ)) / N))) := by
      intro s
      rw [hG t _ _ (range_surfaceMap hI ▸ ⟨_, rfl⟩), hF]
      refine congrArg ℓ (Subtype.ext ?_)
      exact ((hc ⟨_, hu s⟩).trans (hγi s)).symm
    have := sub_eq_sub_of_lifts
      ⟨fun s : I => G t (π 0) ⟨segmentPoint π s, hmem s⟩, (G t (π 0)).continuous.comp hcont⟩
      ⟨fun s : I => F (2 * Real.pi * (((i : ℕ) + (s : ℝ)) / N)), by fun_prop⟩ hexp 0 1
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, add_zero] at this
    have hend : ∀ (s : I) (k : Fin 4), (s : ℝ) = (if k = 3 then 1 else 0) → (k = 2 ∨ k = 3) →
        (⟨segmentPoint π s, hmem s⟩ : trianglePoints (π 0)) = midDot (π 0) (π k) := by
      intro s k hs hk
      refine Subtype.ext (funext fun d => ?_)
      obtain ⟨d, rfl⟩ := π.surjective d
      rcases hk with rfl | rfl <;>
        fin_cases d <;> simp [segmentPoint, midDot, hs]
    rw [hend 0 2 (by simp) (Or.inl rfl), hend 1 3 (by simp) (Or.inr rfl)] at this
    simpa [E] using this
  rw [show loopClass L = QuotientAddGroup.mk ⟨loopFlux L, loopFlux_mem_peripheralCycles L⟩ from rfl,
    hD]
  have htel : ∑ i : Fin (L.n + 1), (E (i + 1) - E i) =
      Circle.degree (ℓ.comp ⟨_, c.continuous.subtype_mk hcmem⟩) * (2 * Real.pi) := by
    rw [Fin.sum_univ_eq_sum_range fun j => E (j + 1) - E j, Finset.sum_range_sub]
    have h1 := Circle.lift_add_two_pi F.continuous hF 0
    simp only [E, Nat.cast_zero, zero_div, mul_zero, ← hN, div_self hN0.ne', mul_one]
    rw [zero_add] at h1
    linarith
  have hswap : ∀ g : T.Tet → Fin 4 → Fin 4 → ℝ,
      ∑ t, ∑ a, ∑ b, (loopFlux L t a b : ℝ) * g t a b = ∑ i,
        (g (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) -
          g (L.step i).1 ((L.step i).2 0) ((L.step i).2 2)) := fun g => by
    simp only [← Fintype.sum_prod_type']
    simp only [loopFlux, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [sub_mul, Finset.sum_sub_distrib, exitSide, entrySide]
  rw [← mul_div_cancel_right₀ (Circle.degree (ℓ.comp ⟨_, c.continuous.subtype_mk hcmem⟩) : ℝ)
    Real.two_pi_pos.ne', ← htel, Finset.sum_div, hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hstep i]
  ring

/-- A map of one cusp torus to the circle extends to the surface by one on the other tori. -/
theorem exists_coordinate_cusp (hT : T.IsTorusCusped) (h : T.Cusp)
    (π : C(T.cuspTorus h, Circle)) :
    ∃ ℓ : C(T.truncationSurface, Circle),
      (∀ (y : T.cuspTorus h) (hy : (y : M) ∈ T.truncationSurface), ℓ ⟨y, hy⟩ = π y) ∧
      ∀ h', h' ≠ h → ∀ (y : M) (_ : y ∈ T.cuspTorus h') (hy : y ∈ T.truncationSurface),
        ℓ ⟨y, hy⟩ = 1 := by
  classical
  have := t2Space T
  let H : ∀ k, T.cuspTorus k ≃ₜ Circle × Circle := fun k =>
    (nonempty_homeomorph_cuspTorus hT k).some
  let en := (Fintype.equivFin T.Cusp).symm
  let e : Fin (Fintype.card T.Cusp) → Circle × Circle → M := fun i w => ((H (en i)).symm w : M)
  have hr : ∀ i, range (e i) = T.cuspTorus (en i) := fun i =>
    ((H (en i)).symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have hin : ∀ w, e (en.symm h) w ∈ T.cuspTorus h := fun w => by
    have := (hr (en.symm h)).subset (mem_range_self w)
    rwa [en.apply_symm_apply] at this
  obtain ⟨ℓ, h1, h2⟩ := exists_coordinate (e := e) (S := T.truncationSurface)
    (fun i => IsEmbedding.subtypeVal.comp (H (en i)).symm.isEmbedding)
    (fun i j hij => by
      show Disjoint (range (e i)) (range (e j))
      rw [hr, hr]
      exact pairwise_disjoint_cuspTorus hT.1.1 (en.injective.ne hij))
    (by simp only [hr, ← iUnion_cuspTorus hT.1.1]; exact en.surjective.iUnion_comp T.cuspTorus)
    (en.symm h) (π.comp ⟨fun w => ⟨e (en.symm h) w, hin w⟩,
      ((IsEmbedding.subtypeVal.comp
        (H (en (en.symm h))).symm.isEmbedding).continuous).subtype_mk hin⟩)
  refine ⟨ℓ, fun y hy => ?_, fun h' hne y hy' hy => ?_⟩
  · obtain ⟨w, hw⟩ : (y : M) ∈ range (e (en.symm h)) := by
      rw [hr, en.apply_symm_apply]; exact y.2
    have e1 : (⟨y, hy⟩ : T.truncationSurface) = ⟨e (en.symm h) w, hw ▸ hy⟩ := Subtype.ext hw.symm
    rw [e1, h1]
    exact congrArg π (Subtype.ext hw)
  · obtain ⟨w, hw⟩ : y ∈ range (e (en.symm h')) := by rwa [hr, en.apply_symm_apply]
    have e1 : (⟨y, hy⟩ : T.truncationSurface) = ⟨e (en.symm h') w, hw ▸ hy⟩ := Subtype.ext hw.symm
    rw [e1, h2 _ (en.symm.injective.ne hne)]

/-- **A simple essential curve is a coordinate**: some map of its torus to the circle has degree
one on it. -/
theorem exists_degree_eq_one (hT : T.IsTorusCusped) (h : T.Cusp) (μ : C(Circle, M))
    (hinj : Function.Injective μ) (hmem : ∀ θ, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, l θ ∈ T.cuspTorus h) :
    ∃ π : C(T.cuspTorus h, Circle),
      Circle.degree (π.comp ⟨_, μ.continuous.subtype_mk hmem⟩) = 1 := by
  obtain ⟨H⟩ := nonempty_homeomorph_cuspTorus hT h
  have hcont : Continuous fun θ => H ⟨μ θ, hmem θ⟩ :=
    H.continuous.comp (μ.continuous.subtype_mk hmem)
  have hnull : ¬(⟨_, hcont⟩ : C(Circle, Circle × Circle)).Nullhomotopic := by
    rintro ⟨w, ⟨K⟩⟩
    refine hess ⟨(H.symm w : M), ⟨{
      toFun := fun p => (H.symm (K p) : M)
      continuous_toFun := continuous_subtype_val.comp (H.symm.continuous.comp (map_continuous K))
      map_zero_left := fun θ => by simp
      map_one_left := fun θ => by simp
      prop' := fun s θ => (H.symm (K (s, θ))).2 }⟩⟩
  obtain ⟨f, hf⟩ := Jordan.exists_homeomorph_torus_meridian hcont
    (H.injective.comp fun x y e => hinj (congrArg Subtype.val e)) hnull
  refine ⟨⟨fun y => (f.symm (H y)).1,
    continuous_fst.comp (f.symm.continuous.comp H.continuous)⟩, ?_⟩
  rw [show (⟨fun y => (f.symm (H y)).1, _⟩ : C(T.cuspTorus h, Circle)).comp
      ⟨_, μ.continuous.subtype_mk hmem⟩ = ContinuousMap.id Circle from ?_, Circle.degree_id]
  refine ContinuousMap.ext fun θ => ?_
  show (f.symm (H ⟨μ θ, hmem θ⟩)).1 = θ
  rw [show f.symm (H ⟨μ θ, hmem θ⟩) = (θ, 1) from f.symm_apply_eq.2 (hf θ).symm]

/-- A representing loop has a realising curve on the surface with the degree of the curve that it
represents. -/
theorem exists_realization_degree_eq (hI : ∀ t a, T.ideal t a) (ℓ : C(T.truncationSurface, Circle))
    {L : T.CuspLoop} {μ : C(Circle, M)} (hL : L.Represents μ)
    (hμ : ∀ θ, μ θ ∈ T.truncationSurface) :
    ∃ (x : M) (γ : Path x x) (c : C(Circle, M)) (hcmem : ∀ θ, c θ ∈ T.truncationSurface),
      L.IsRealization γ ∧ (∀ s : I, c (Circle.exp (2 * Real.pi * s)) = γ s) ∧
        Circle.degree (ℓ.comp ⟨_, c.continuous.subtype_mk hcmem⟩) =
          Circle.degree (ℓ.comp ⟨_, μ.continuous.subtype_mk hμ⟩) := by
  obtain ⟨P, γ, c, hγ, hc, ⟨H⟩⟩ := exists_realization_of_represents hL
  have hS : ∀ s θ, H (s, θ) ∈ T.truncationSurface := fun s θ => by
    obtain ⟨h, hh⟩ := H.prop s θ
    exact iUnion_cuspTorus hI ▸ mem_iUnion.2 ⟨h, hh⟩
  have hcmem : ∀ θ, c θ ∈ T.truncationSurface := fun θ => by simpa using hS 0 θ
  exact ⟨P, γ, c, hcmem, hγ, hc,
    Circle.degree_eq_of_homotopic ⟨{
      toFun := fun p => ℓ ⟨H p, hS p.1 p.2⟩
      continuous_toFun := ℓ.continuous.comp ((map_continuous H).subtype_mk _)
      map_zero_left := fun θ => congrArg ℓ (Subtype.ext (H.map_zero_left θ))
      map_one_left := fun θ => congrArg ℓ (Subtype.ext (H.map_one_left θ)) }⟩⟩

open Classical in
/-- **The classes of simple essential curves on different cusps have dual functionals.** -/
theorem exists_dual_loopClass {ι : Type*} (hT : T.IsTorusCusped) (c : ι → T.Cusp)
    (hc : Function.Injective c) (L : ι → T.CuspLoop) (μ : ι → C(Circle, M))
    (hinj : ∀ i, Function.Injective (μ i)) (hmem : ∀ i θ, μ i θ ∈ T.cuspTorus (c i))
    (hess : ∀ i, ¬∃ b, (μ i).HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, l θ ∈ T.cuspTorus (c i))
    (hrep : ∀ i, (L i).Represents (μ i)) (i : ι) :
    ∃ φ : T.PeripheralHomology →+ ℤ, ∀ j, φ (loopClass (L j)) = if i = j then 1 else 0 := by
  have hS : ∀ j θ, μ j θ ∈ T.truncationSurface := fun j θ =>
    iUnion_cuspTorus hT.1.1 ▸ mem_iUnion.2 ⟨_, hmem j θ⟩
  obtain ⟨π, hπ⟩ := exists_degree_eq_one hT (c i) (μ i) (hinj i) (hmem i) (hess i)
  obtain ⟨ℓ, h1, h2⟩ := exists_coordinate_cusp hT (c i) π
  obtain ⟨φ, hφ⟩ := exists_functional_degree hT.1 ℓ
  refine ⟨φ, fun j => ?_⟩
  obtain ⟨P, γ, κ, hκ, hγ, hγκ, hdeg⟩ := exists_realization_degree_eq hT.1.1 ℓ (hrep j) (hS j)
  rw [hφ (L j) γ κ hγ hγκ hκ, hdeg]
  split_ifs with hij
  · subst hij
    refine Eq.trans (congrArg Circle.degree ?_) hπ
    exact ContinuousMap.ext fun θ => h1 ⟨μ i θ, hmem i θ⟩ (hS i θ)
  · refine Eq.trans (congrArg Circle.degree ?_) (Circle.degree_const 1)
    exact ContinuousMap.ext fun θ => h2 (c j) (hc.ne (Ne.symm hij)) _ (hmem j θ) (hS j θ)

end SpineCalculus.Peripheral

end
