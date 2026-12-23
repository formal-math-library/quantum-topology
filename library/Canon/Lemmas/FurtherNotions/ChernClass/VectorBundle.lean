/-
Complex vector bundles over manifolds and their Chern classes.
-/
import Canon.Lemmas.GromovWitten.ChernClass.TorusQuotient
import Canon.Lemmas.GromovWitten.Orbibundle.AtBasic

/-!
# Chern classes of complex vector bundles over manifolds

A complex vector bundle over a manifold is an orbibundle whose groups are trivial.  So its Chern
classes exist, they are unique, and the last one is the Euler class.

## Main definitions

* `FurtherNotions.ChernClass.orbibundle`: a complex vector bundle over a manifold as an orbibundle.

## Main results

* `GromovWitten.Orbibundle.isChernClasses_iff_coeff`: the Chern classes of an orbibundle.
* `GromovWitten.Orbibundle.thomCocycle_apply_eq_one`: the value of its Thom cocycle on the fibres.
-/

open AlgebraicTopology Set Topology StableMappingClass.Moduli Polynomial Bundle GromovWitten
  ModuliIntersectionData OpenCochains

noncomputable section

namespace GromovWitten.Orbibundle

variable {D m : ℕ} {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
  {chart : B → OrbifoldChart D B} {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- **The Chern classes** of an orbibundle of weights one are the coefficients of its equivariant
Euler class. -/
theorem isChernClasses_iff_coeff [T2Space B] (hw : ∀ i, w i = 1) {c : ℕ → ComplexCohomology B} :
    IsChernClasses E.proj (m + 1) c ↔
      ∀ j, c j = if j ≤ m + 1 then E.eulerPolynomial.coeff (m + 1 - j) else 0 := by
  have key (c : ℕ → ComplexCohomology B) {j : ℕ} (hj : j ≤ m + 1) :
      (∑ i ∈ Finset.range (m + 2), C (c i) * X ^ (m + 1 - i)).coeff (m + 1 - j) = c j := by
    rw [finsetSum_coeff, Finset.sum_eq_single j (fun i hi h => ?_) fun h => ?_, coeff_C_mul_X_pow,
      if_pos rfl]
    · have := Finset.mem_range.1 hi
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · exact absurd (Finset.mem_range.2 (by omega)) h
  refine (E.isChernClasses_iff hw).trans ⟨fun ⟨h1, h2⟩ j => ?_, fun h => ⟨fun j hj => ?_, ?_⟩⟩
  · split_ifs with hj
    · rw [h2, key c hj]
    · exact h1 j (by omega)
  · rw [h, if_neg (by omega)]
  · refine Polynomial.ext fun k => ?_
    rcases le_or_gt k (m + 1) with hk | hk
    · rw [← Nat.sub_sub_self hk, key c (Nat.sub_le _ _), h, if_pos (Nat.sub_le _ _)]
    · rw [coeff_eq_zero_of_natDegree_lt (E.natDegree_eulerPolynomial_le.trans_lt hk)]
      refine (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _
        fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)) hk)).symm

/-- **The Thom cocycle** has the value one on the positive simplices round zero of a fibre, in all
linear coordinates. -/
theorem thomCocycle_apply_eq_one (b : B) (A : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ))
    {p : Fin (2 * (m + 1) + 1) → (Fin (m + 1) → ℂ)} (hp : IsPositiveSimplexAtZero p) {s}
    (hs : IsAffineSimplex (fun v => (E.chartAt b).toFun (0, A v)) p s) : E.thomCocycle.1 s = 1 := by
  let x : ↥(E.orbiChart b).source := ⟨0, (E.chartAt b).zero_mem⟩
  let l : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ) := (A : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ))
  have hl : MapsTo l {0}ᶜ {0}ᶜ := mapsTo_linear_compl_zero A.injective
  have hx := (E.orbiChart b).mapsTo_fibre x
  refine Eq.trans ?_ (apply_eq_one_of_originClass
    (relativeCocycleMap ℂ ℂ _ (((E.orbiChart b).fibre x).comp l) (hx.comp hl) E.thomCocycle) ?_ hp
      (s := SingularSimplex.ofMap (SingularSimplex.affine p)) fun t => by
        rw [SingularSimplex.toMap_ofMap])
  · refine congrArg E.thomCocycle.1 ?_
    refine (SingularSimplex.ofMap_toMap s).symm.trans ?_
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext (f := SingularSimplex.toMap s)
      (g := (((E.orbiChart b).fibre x).comp l).comp (SingularSimplex.affine p)) fun t => ?_)
    refine (hs t (sum_complex_mem_ball hp.1 t)).trans ?_
    exact congrArg (fun v => (E.chartAt b).toFun (0, A v)) (affine_eq_sum_complex p t).symm
  · refine (relativeCohomology.map_mk ℂ ℂ _ _ _ _).symm.trans ?_
    rw [← relativeCohomology.map_map ℂ ℂ (2 * (m + 1)) _ _ hx hl, E.map_fibre_thomCocycle,
      map_linear_eq ℂ A.injective]

end GromovWitten.Orbibundle

namespace FurtherNotions.ChernClass

section Chart

variable {B : Type} [TopologicalSpace B] {d : ℕ} [ChartedSpace (Fin d → ℂ) B] {b : B} {U : Set B}

/-- A ball around the coordinates of a point, over an open set. -/
theorem exists_radius (hU : IsOpen U) (hb : b ∈ U) : ∃ ε > 0, ∀ v ∈ Metric.ball (0 : Fin d → ℂ) ε,
    chartAt (Fin d → ℂ) b b + v ∈ (chartAt (Fin d → ℂ) b).target ∧
      (chartAt (Fin d → ℂ) b).symm (chartAt (Fin d → ℂ) b b + v) ∈ U := by
  let φ := chartAt (Fin d → ℂ) b
  have h1 : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ b) :=
    (φ.isOpen_inter_preimage_symm hU).mem_nhds
      ⟨φ.map_source (mem_chart_source _ b), by
        rwa [mem_preimage, φ.left_inv (mem_chart_source _ b)]⟩
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ε, hε, fun v hv => h ?_⟩
  rwa [Metric.mem_ball, dist_self_add_left, ← dist_zero_right]

/-- The chart of a manifold at a point, over an open set, as an orbifold chart with trivial
group. -/
def manifoldChart (hU : IsOpen U) (hb : b ∈ U) : OrbifoldChart d B where
  G := Unit
  act := 1
  source := Metric.ball 0 (exists_radius (d := d) hU hb).choose
  isOpen_source := Metric.isOpen_ball
  convex_source := convex_ball _ _
  zero_mem := Metric.mem_ball_self (exists_radius hU hb).choose_spec.1
  act_mem _ _ h := h
  toFun v := (chartAt (Fin d → ℂ) b).symm (chartAt (Fin d → ℂ) b b + v)
  continuousOn := (chartAt (Fin d → ℂ) b).continuousOn_symm.comp (by fun_prop)
    fun v hv => ((exists_radius hU hb).choose_spec.2 v hv).1
  isOpen_image S hS h := by
    rw [← image_image (chartAt (Fin d → ℂ) b).symm (chartAt (Fin d → ℂ) b b + ·)]
    refine (chartAt (Fin d → ℂ) b).isOpen_image_symm_of_subset_target
      ((Homeomorph.addLeft _).isOpenMap _ h) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ((exists_radius hU hb).choose_spec.2 v (hS hv)).1
  eq_iff v hv w hw := by
    rw [(chartAt (Fin d → ℂ) b).symm.injOn.eq_iff ((exists_radius hU hb).choose_spec.2 v hv).1
      ((exists_radius hU hb).choose_spec.2 w hw).1, add_right_inj]
    exact ⟨fun h => ⟨1, h⟩, fun ⟨_, h⟩ => h⟩

/-- The chart lies over the open set. -/
theorem manifoldChart_mem (hU : IsOpen U) (hb : b ∈ U) {v : Fin d → ℂ}
    (hv : v ∈ (manifoldChart hU hb).source) : (manifoldChart hU hb).toFun v ∈ U :=
  ((exists_radius hU hb).choose_spec.2 v hv).2

/-- The chart is centred at the point. -/
theorem manifoldChart_zero (hU : IsOpen U) (hb : b ∈ U) :
    (manifoldChart (d := d) hU hb).toFun 0 = b := by
  refine (congrArg _ (add_zero _)).trans ?_
  exact (chartAt (Fin d → ℂ) b).left_inv (mem_chart_source _ b)

end Chart

variable {B : Type} [TopologicalSpace B] (d r : ℕ) [ChartedSpace (Fin d → ℂ) B] (E : B → Type)
  [TopologicalSpace (TotalSpace (Fin r → ℂ) E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (Fin r → ℂ) E] [VectorBundle ℂ (Fin r → ℂ) E]

/-- A complex vector bundle over a manifold, as an orbibundle. -/
def orbibundle : Orbibundle (v := r) (fun b : B => manifoldChart (d := d)
    (trivializationAt (Fin r → ℂ) E b).open_baseSet (mem_baseSet_trivializationAt _ E b))
    fun _ => 1 where
  Total := TotalSpace (Fin r → ℂ) E
  proj := ⟨π (Fin r → ℂ) E, FiberBundle.continuous_proj _ E⟩
  zero := ⟨zeroSection (Fin r → ℂ) E, Trivialization.continuous_zeroSection ℂ⟩
  scale a x := ⟨x.1, a • x.2⟩
  chartAt b :=
    let e := trivializationAt (Fin r → ℂ) E b
    let c := manifoldChart (d := d) e.open_baseSet (mem_baseSet_trivializationAt _ E b)
    { source := c.source
      isOpen_source := c.isOpen_source
      convex_source := c.convex_source
      zero_mem := c.zero_mem
      source_subset := Subset.rfl
      act_mem := c.act_mem
      rep := 1
      toFun := fun p => ⟨c.toFun p.1, e.symm _ p.2⟩
      continuousOn := (e.continuousOn_symm.comp
        ((c.continuousOn.comp continuousOn_fst fun _ h => h.1).prodMk continuousOn_snd)
          fun _ h => ⟨manifoldChart_mem _ _ h.1, trivial⟩).congr fun _ _ => rfl
      isOpen_image := fun O hO h => by
        have h1 : IsOpen ((fun p : (Fin d → ℂ) × (Fin r → ℂ) => (c.toFun p.1, p.2)) '' O) := by
          refine isOpen_iff_mem_nhds.2 ?_
          rintro _ ⟨p, hp, rfl⟩
          obtain ⟨W, W', hW, hW', hp1, hp2, hO'⟩ := isOpen_prod_iff.1 h p.1 p.2 hp
          refine Filter.mem_of_superset (prod_mem_nhds ((c.isOpen_image W (fun u hu =>
            (hO (hO' (mk_mem_prod hu hp2))).1) hW).mem_nhds ⟨p.1, hp1, rfl⟩) (hW'.mem_nhds hp2)) ?_
          rintro ⟨_, y⟩ ⟨⟨u, hu, rfl⟩, hy⟩
          exact ⟨(u, y), hO' ⟨hu, hy⟩, rfl⟩
        convert e.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target h1 ?_ using 1
        · rw [image_image]
          refine image_congr fun p hp => ?_
          exact e.mk_symm (manifoldChart_mem _ _ (hO hp).1) _
        · rintro _ ⟨p, hp, rfl⟩
          exact e.mem_target.2 (manifoldChart_mem _ _ (hO hp).1)
      eq_iff := fun u hu u' hu' y y' => by
        constructor
        · intro h
          have h1 := congrArg e h
          rw [e.apply_mk_symm (manifoldChart_mem _ _ hu),
            e.apply_mk_symm (manifoldChart_mem _ _ hu')] at h1
          obtain ⟨γ, hγ⟩ := (c.eq_iff u hu u' hu').1 (congrArg Prod.fst h1)
          exact ⟨γ, hγ, congrArg Prod.snd h1⟩
        · rintro ⟨γ, hu, hy⟩
          obtain rfl : u = u' := hu
          obtain rfl : y = y' := hy
          rfl
      proj_apply := fun _ _ _ => rfl }
  apply_zero b := manifoldChart_zero _ _
  exists_eq x := by
    let e := trivializationAt (Fin r → ℂ) E x.1
    have h : ∀ b, b = x.1 → (⟨b, e.symm b (e x).2⟩ : TotalSpace (Fin r → ℂ) E) = x := by
      rintro _ rfl
      exact congrArg (TotalSpace.mk x.1)
        (e.symm_proj_apply x (mem_baseSet_trivializationAt _ E x.1))
    exact ⟨(e x).2, h _ (manifoldChart_zero _ _)⟩
  zero_apply b u hu := by
    refine congrArg (TotalSpace.mk _) ?_
    exact (map_zero ((trivializationAt (Fin r → ℂ) E b).symmₗ ℂ _)).symm.trans
      (Trivialization.symmₗ_apply (R := ℂ) _ (manifoldChart_mem _ _ hu) 0)
  scale_apply b u hu t y := by
    refine congrArg (TotalSpace.mk _) ?_
    rw [Orbibundle.weightScale_one fun _ => rfl]
    let e := trivializationAt (Fin r → ℂ) E b
    have h := manifoldChart_mem e.open_baseSet (mem_baseSet_trivializationAt _ E b) hu
    exact (congrArg (t • ·) (e.symmₗ_apply (R := ℂ) h y)).symm.trans
      ((map_smul (e.symmₗ ℂ _) t y).symm.trans (e.symmₗ_apply (R := ℂ) h (t • y)))
  exists_linear b b' u hu u' hu' h := by
    let e := trivializationAt (Fin r → ℂ) E b
    let e' := trivializationAt (Fin r → ℂ) E b'
    have h' : ∀ x ∈ e.baseSet, ∀ x' ∈ e'.baseSet, x = x' → ∃ A : (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ),
        ∀ y, (⟨x, e.symm x y⟩ : TotalSpace (Fin r → ℂ) E) = ⟨x', e'.symm x' (A y)⟩ := by
      rintro x hx _ hx' rfl
      refine ⟨e.coordChangeL ℂ e' x, fun y => congrArg (TotalSpace.mk x) ?_⟩
      rw [e.coordChangeL_apply e' ⟨hx, hx'⟩, e'.symm_apply_apply_mk hx']
    exact h' _ (manifoldChart_mem _ _ hu) _ (manifoldChart_mem _ _ hu') h
  weight_pos _ := one_pos

/-- The action of the complex numbers on the orbibundle is the multiplication in the fibres. -/
theorem mulAction_eq (h : MulAction ℂ (TotalSpace (Fin r → ℂ) E))
    (hE : ∀ (a : ℂ) (x : TotalSpace (Fin r → ℂ) E), a • x = ⟨x.1, a • x.2⟩) :
    h = Orbibundle.instMulActionComplexTotal (orbibundle d r E) :=
  MulAction.ext (funext fun a => funext (hE a))

end FurtherNotions.ChernClass

end
