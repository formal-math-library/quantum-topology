/-
Nodal curves joined with spheres at some of their points.
-/
import Canon.Lemmas.GromovWitten.Hodge.PullbackLimit
import Canon.Lemmas.GromovWitten.VirtualClass.GluedNear
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoin

/-!
# Nodal curves joined with spheres

The curve of a polar map is a stable curve joined with spheres at some of its marks.  Coordinates at
the branches and at these marks give ones at the branches of the joined curve.

## Main definitions

* `StableMappingClass.Moduli.IsSphereJoin`: a nodal curve is another one joined with spheres.

## Main results

* `GromovWitten.IsPolarJoin.isSphereJoin`: the curve of a polar map.
* `StableMappingClass.Moduli.IsSphereJoin.exists_isCoordinateSystem`: coordinates at its branches.
* `StableMappingClass.Moduli.NodalCurve.IsNearlyWithinBy.comp_equiv`: other indices for the nodes of
  nodal data.
-/

open Function Set Metric Topology OnePoint RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace StableMappingClass.Moduli

/-- Families of pairs with the same unordered pairs differ by an exchange of the indices. -/
theorem exists_equiv_of_pairs {κ κ' X : Type*} {p : κ × Bool → X} {q : κ' × Bool → X}
    (hp : Injective p) (hq : Injective q)
    (h : (range fun k => s(p (k, false), p (k, true))) =
      range fun k => s(q (k, false), q (k, true))) :
    ∃ e : κ × Bool ≃ κ' × Bool, (∀ s, q (e s) = p s) ∧ ∀ k, (e (k, true)).1 = (e (k, false)).1 := by
  have hpair : ∀ k, ∃ k' b, q (k', b) = p (k, false) ∧ q (k', !b) = p (k, true) := fun k => by
    obtain ⟨k', hk'⟩ := h.subset (mem_range_self k)
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk'
    exacts [⟨k', false, h1, h2⟩, ⟨k', true, h2, h1⟩]
  have hpair' : ∀ k', ∃ k b, p (k, b) = q (k', false) ∧ p (k, !b) = q (k', true) := fun k' => by
    obtain ⟨k, hk⟩ := h.superset (mem_range_self k')
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
    exacts [⟨k, false, h1, h2⟩, ⟨k, true, h2, h1⟩]
  have hr : range p = range q := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨k, _ | _⟩, rfl⟩ <;> obtain ⟨k', b, h1, h2⟩ := hpair k
      exacts [⟨_, h1⟩, ⟨_, h2⟩]
    · rintro _ ⟨⟨k, _ | _⟩, rfl⟩ <;> obtain ⟨k', b, h1, h2⟩ := hpair' k
      exacts [⟨_, h1⟩, ⟨_, h2⟩]
  let e := (Equiv.ofInjective p hp).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective q hq).symm)
  have he : ∀ s, q (e s) = p s := fun s => Equiv.apply_ofInjective_symm hq _
  refine ⟨e, he, fun k => ?_⟩
  obtain ⟨k', b, h1, h2⟩ := hpair k
  rw [hq ((he _).trans h1.symm), hq ((he _).trans h2.symm)]

namespace NodalCurve

variable {n : ℕ} {X ι κ κ' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A neck may be read from its other end. -/
theorem IsNeck.symm {D : NodalCurve n} {A B N : Set D.carrier} (hN : D.IsNeck A B N) :
    D.IsNeck B A N := by
  obtain ⟨a, ha, hr, h0, h1, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, hU, hP, hQ⟩ := hN
  · obtain ⟨b, hb, hbr, hb0, hb1⟩ := exists_cylinder_reverse ha
    exact .inl ⟨b, hb, hbr.trans hr, hb0.trans h1, hb1.trans h0, hd⟩
  · exact .inr ⟨q, p, Q, P, by rwa [Sym2.eq_swap], hPQ.symm, by rwa [union_comm], hQ, hP⟩

/-- The notion of curves nearly within nodal data, for curves without marked points. -/
theorem isNearlyWithinBy_elim0_iff {D : NodalCurve 0} {z : ι × Bool → OpenPartialHomeomorph X ℂ}
    {r ε : ℝ} {h : X → D.carrier} : D.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε h ↔
      ∃ (U : Set X) (neck : ι → Set D.carrier), IsOpen U ∧ core z r ⊆ U ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U ∧ InjOn h U ∧ HasDilatationLE h (core z r) ε ∧
        Disjoint (h '' core z r) D.branchSet ∧
        (∀ k, D.IsNeck (h '' rim (z (k, false)) r) (h '' rim (z (k, true)) r) (neck k) ∧
          neck k ∩ h '' core z r = h '' rim (z (k, false)) r ∪ h '' rim (z (k, true)) r) ∧
        Pairwise (Disjoint on neck) ∧ h '' core z r ∪ ⋃ k, neck k = univ := by
  have hs : D.specialSet = D.branchSet := by
    rw [specialSet, range_eq_empty, union_empty]
  simp only [IsNearlyWithinBy, core_sumElim_elim0, hs, Sum.elim_inl, iUnion_of_empty, union_empty,
    IsEmpty.forall_iff, true_and]
  constructor
  · rintro ⟨U, neck, cap, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨U, neck, h1, h2, h3, h4, h5, h6, h7, fun k l hkl => h8 (Sum.inl_injective.ne hkl), h9⟩
  · rintro ⟨U, neck, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨U, neck, Fin.elim0, h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
    rintro (k | i) (l | i') hkl
    exacts [h8 fun h => hkl (congrArg _ h), i'.elim0, i.elim0, i.elim0]

/-- **Other indices for the pairs** of nodal data. -/
theorem IsNearlyWithinBy.comp_equiv {D : NodalCurve 0} {z : κ' × Bool → OpenPartialHomeomorph X ℂ}
    {r ε : ℝ} {h : X → D.carrier} (hD : D.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε h)
    {e : κ × Bool ≃ κ' × Bool} (he : ∀ k, (e (k, true)).1 = (e (k, false)).1) :
    D.IsNearlyWithinBy (Sum.elim (fun s => z (e s)) Fin.elim0) r ε h := by
  rw [isNearlyWithinBy_elim0_iff] at hD ⊢
  obtain ⟨U, neck, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hD
  have hc : core (fun s => z (e s)) r = core z r := by
    ext x
    exact (e.surjective.forall (p := fun s => x ∉ (z s).symm '' ball 0 r)).symm
  have hb : ∀ k, e (k, true) = ((e (k, false)).1, !(e (k, false)).2) := fun k => by
    refine Prod.ext (he k) (Bool.eq_not.2 fun h => ?_)
    simpa using e.injective (Prod.ext (he k) h)
  have hinj : ∀ k l, (e (k, false)).1 = (e (l, false)).1 → k = l := fun k l hkl => by
    by_cases h : (e (k, false)).2 = (e (l, false)).2
    · exact congrArg Prod.fst (e.injective (Prod.ext hkl h))
    · refine congrArg Prod.fst (e.injective (a₁ := (k, true)) (a₂ := (l, false)) ?_)
      rw [hb]
      exact Prod.ext hkl (Bool.not_eq.2 h)
  refine ⟨U, fun k => neck (e (k, false)).1, h1, hc ▸ h2, h3, h4, hc ▸ h5, hc ▸ h6, fun k => ?_,
    fun k l hkl => h8 fun h => hkl (hinj k l h), ?_⟩
  · beta_reduce
    rw [hb, hc]
    obtain ⟨k', _ | _⟩ := e (k, false)
    · exact h7 k'
    · exact ⟨(h7 k').1.symm, (h7 k').2.trans (union_comm _ _)⟩
  · rw [hc, ← h9]
    congr 1
    refine Subset.antisymm (iUnion_subset fun k => subset_iUnion neck _)
      (iUnion_subset fun k' => ?_)
    obtain ⟨⟨k, b⟩, hk⟩ := e.surjective (k', false)
    refine subset_iUnion_of_subset k ?_
    cases b
    · rw [hk]
    · rw [← he, hk]

end NodalCurve

/-- The nodal curve `D` is the nodal curve `C` **joined with spheres** at the points `q k` with
`k ∈ J`: the point `q k` and the point `0` of the sphere are the branches of a node.  The curves
have no marked points, and `i` and `j k` are the embeddings of the curve and of the spheres. -/
structure IsSphereJoin {K : Type*} (C : NodalCurve 0) (q : K → C.carrier) (J : Set K)
    (D : NodalCurve 0) (i : C.carrier → D.carrier) (j : K → OnePoint ℂ → D.carrier) : Prop where
  curve : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧ IsOpenEmbedding i
  sphere : ∀ k ∈ J, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k) ∧ IsOpenEmbedding (j k)
  ne : ∀ k ∈ J, ∀ x y, i x ≠ j k y
  eq_of_eq : ∀ k ∈ J, ∀ l ∈ J, ∀ y y', j k y = j l y' → k = l
  mem_range : ∀ x, x ∈ range i ∨ ∃ k ∈ J, x ∈ range (j k)
  mem_nodePairs : ∀ z, z ∈ D.nodePairs ↔ z ∈ Sym2.map i '' C.nodePairs ∨
    ∃ k ∈ J, z = s(i (q k), j k ((0 : ℂ) : OnePoint ℂ))

namespace IsSphereJoin

variable {K : Type*} {C D : NodalCurve 0} {q : K → C.carrier} {J : Set K}
  {i : C.carrier → D.carrier} {j : K → OnePoint ℂ → D.carrier}

/-- The branches of a curve joined with spheres. -/
theorem mem_branchSet (h : IsSphereJoin C q J D i j) {x : D.carrier} (hx : x ∈ D.branchSet) :
    x ∈ i '' C.branchSet ∨ ∃ k ∈ J, x = i (q k) ∨ x = j k ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨z, hz, hxz⟩ := D.mem_branchSet_iff_exists_pair.1 hx
  obtain ⟨w, hw, rfl⟩ | ⟨k, hk, rfl⟩ := (h.mem_nodePairs z).1 hz
  · obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hxz
    exact .inl ⟨y, C.mem_branchSet_iff_exists_pair.2 ⟨w, hw, hy⟩, rfl⟩
  · exact .inr ⟨k, hk, Sym2.mem_iff.1 hxz⟩

/-- The branches on the curve. -/
theorem apply_mem_branchSet (h : IsSphereJoin C q J D i j) {x : C.carrier}
    (hx : i x ∈ D.branchSet) : x ∈ C.branchSet ∨ ∃ k ∈ J, x = q k := by
  obtain ⟨y, hy, he⟩ | ⟨k, hk, he | he⟩ := h.mem_branchSet hx
  · exact .inl (h.curve.2.injective he ▸ hy)
  · exact .inr ⟨k, hk, h.curve.2.injective he⟩
  · exact (h.ne k hk _ _ he).elim

/-- The branches on a sphere. -/
theorem eq_zero_of_mem_branchSet (h : IsSphereJoin C q J D i j) {k : K} (hk : k ∈ J)
    {y : OnePoint ℂ} (hy : j k y ∈ D.branchSet) : y = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨x, -, he⟩ | ⟨l, hl, he | he⟩ := h.mem_branchSet hy
  · exact (h.ne k hk _ _ he).elim
  · exact (h.ne k hk _ _ he.symm).elim
  · obtain rfl := h.eq_of_eq k hk l hl _ _ he
    exact (h.sphere k hk).2.injective he

/-- A neck of the curve off the spheres. -/
theorem isNeck (h : IsSphereJoin C q J D i j) {A B N : Set C.carrier} (hN : C.IsNeck A B N)
    (hq : ∀ k ∈ J, q k ∉ N) : D.IsNeck (i '' A) (i '' B) (i '' N) := by
  refine hN.image Subset.rfl h.curve.2.continuous.continuousOn h.curve.2.injective.injOn
    (fun x hx => ?_) fun w hw => (h.mem_nodePairs _).2 (.inl ⟨w, hw, rfl⟩)
  simp only [NodalCurve.specialSet, range_eq_empty, union_empty]
  refine ⟨fun hb => (h.apply_mem_branchSet hb).resolve_right ?_, fun hb => ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact hq k hk hx
  · obtain ⟨z, hz, hxz⟩ := C.mem_branchSet_iff_exists_pair.1 hb
    exact D.mem_branchSet_iff_exists_pair.2
      ⟨_, (h.mem_nodePairs _).2 (.inl ⟨z, hz, rfl⟩), Sym2.mem_map.2 ⟨x, hxz, rfl⟩⟩

/-- Coordinates at the branches and at the points `q k` of a curve give **coordinates at the
branches** of the curve joined with spheres at these points. -/
theorem exists_isCoordinateSystem [Nonempty C.carrier] (h : IsSphereJoin C q univ D i j)
    {w : Fin C.nodes × Bool → OpenPartialHomeomorph C.carrier ℂ}
    {m : K → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim C.branch q) (Sum.elim w m)) :
    ∃ (Z : (Fin C.nodes ⊕ K) × Bool → OpenPartialHomeomorph D.carrier ℂ)
      (e : Fin D.nodes × Bool ≃ (Fin C.nodes ⊕ K) × Bool),
      (∀ l b v, (Z (.inl l, b)).symm v = i ((w (l, b)).symm v)) ∧
      (∀ k v, (Z (.inr k, false)).symm v = i ((m k).symm v)) ∧
      (∀ k (v : ℂ), (Z (.inr k, true)).symm v = j k v) ∧
      (∀ l, (e (l, true)).1 = (e (l, false)).1) ∧ IsCoordinateSystem D.branch fun s => Z (e s) := by
  have hj := fun k => h.sphere k (mem_univ k)
  let τ : (Fin C.nodes ⊕ K) × Bool ≃ ((Fin C.nodes × Bool) ⊕ K) ⊕ K :=
    (Equiv.sumProdDistrib _ _ _).trans ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum K))).trans (Equiv.sumAssoc _ _ _).symm)
  let p : ((Fin C.nodes × Bool) ⊕ K) ⊕ K → D.carrier :=
    Sum.elim (fun a => i (Sum.elim C.branch q a)) fun k => j k ((0 : ℂ) : OnePoint ℂ)
  let Z : ((Fin C.nodes × Bool) ⊕ K) ⊕ K → OpenPartialHomeomorph D.carrier ℂ :=
    Sum.elim (fun a => imageCoordinate h.curve.2 (Sum.elim w m a)) fun k =>
      imageCoordinate (hj k).2 chartZero
  have hZ : IsCoordinateSystem p Z := by
    refine ⟨?_, ?_⟩
    · rintro (a | k)
      · obtain ⟨h1, h2, h3, h4⟩ := hz.1 a
        exact ⟨imageCoordinate_mem _ _ h.curve.1 h1,
          (apply_mem_source_imageCoordinate h.curve.2 _).2 h2,
          (imageCoordinate_apply h.curve.2 _ _).trans h3,
          (target_imageCoordinate h.curve.2 (Sum.elim w m a)).symm ▸ h4⟩
      · refine ⟨imageCoordinate_mem _ _ (hj k).1
          (IsManifold.subset_maximalAtlas chartZero_mem_atlas),
          (apply_mem_source_imageCoordinate (hj k).2 _).2 ?_,
          (imageCoordinate_apply (hj k).2 _ _).trans (chartZero_coe 0), ?_⟩
        · simp [chartZero_source]
        · exact (target_imageCoordinate (hj k).2 chartZero).symm ▸ chartZero_target ▸ subset_univ _
    · rintro (a | k) (b | l) hab <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
      · exact disjoint_left.1 (hz.2 fun h => hab (congrArg _ h)) (mem_image_of_mem _ hu)
          ⟨v, hv, h.curve.2.injective he⟩
      · exact h.ne l (mem_univ l) _ _ he.symm
      · exact h.ne k (mem_univ k) _ _ he
      · exact hab (congrArg _ (h.eq_of_eq k (mem_univ k) l (mem_univ l) _ _ he.symm))
  have hp : Injective p := fun s t hst => by
    have h0 : ∀ s, (Z s).symm 0 = p s := fun s => by
      rw [← (hZ.1 s).2.2.1, (Z s).left_inv (hZ.1 s).2.1]
    exact (hZ.eq_of_symm_eq (v := 0) (w := 0) (by simp) (by simp)
      ((h0 s).trans (hst.trans (h0 t).symm))).1
  obtain ⟨e, he, he'⟩ := exists_equiv_of_pairs (p := D.branch) (q := fun s => p (τ s))
    D.injective_branch (hp.comp τ.injective) (by
      refine Set.ext fun z => (h.mem_nodePairs z).trans ⟨?_, ?_⟩
      · rintro (⟨_, ⟨l, rfl⟩, rfl⟩ | ⟨k, -, rfl⟩)
        exacts [⟨.inl l, rfl⟩, ⟨.inr k, rfl⟩]
      · rintro ⟨l | k, rfl⟩
        exacts [.inl ⟨_, ⟨l, rfl⟩, rfl⟩, .inr ⟨k, mem_univ k, rfl⟩])
  refine ⟨fun s => Z (τ s), e, fun l b v => ?_, fun k v => rfl, fun k v => rfl, he', fun s => ?_,
    hZ.2.comp_of_injective (τ.injective.comp e.injective)⟩
  · rfl
  · exact he s ▸ hZ.1 (τ (e s))

end IsSphereJoin

end StableMappingClass.Moduli

open StableMappingClass.Moduli

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ}

/-- **The curve of a polar map** that is a function on a stable curve joined with spheres. -/
theorem IsPolarJoin.isSphereJoin {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    {f : C.carrier → ℂ} {P : PolarMap μ} {t : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
    {j : Fin n → OnePoint ℂ → P.curve.carrier} (h : IsPolarJoin C x f P t i j) {K : Type*}
    {e : K → Fin n} (he : Injective e) {J : Set K} (hJ : ∀ k, (x k).1 = 0 ↔ k ∈ e '' J) :
    IsSphereJoin (toNodalCurve C).unmarked (fun k => C.mark (e k)) J P.curve.unmarked i
      fun k => j (e k) where
  curve := h.curve
  sphere k hk := h.sphere _ ((hJ _).2 (mem_image_of_mem e hk))
  ne k hk y w hyw := by
    have := @h.bijective.1 (.inl y) (.inr (⟨e k, (hJ _).2 (mem_image_of_mem e hk)⟩, w)) hyw
    cases this
  eq_of_eq k hk l hl y y' hyy := by
    have := @h.bijective.1 (.inr (⟨e k, (hJ _).2 (mem_image_of_mem e hk)⟩, y))
      (.inr (⟨e l, (hJ _).2 (mem_image_of_mem e hl)⟩, y')) hyy
    exact he (congrArg (fun p => p.1.1) (Sum.inr_injective this))
  mem_range y := by
    obtain ⟨y | ⟨⟨k, hk⟩, w⟩, rfl⟩ := h.bijective.2 y
    · exact .inl ⟨y, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := (hJ k).1 hk
      exact .inr ⟨l, hl, w, rfl⟩
  mem_nodePairs z := (h.mem_nodePairs z).trans (or_congr Iff.rfl
    ⟨fun ⟨k, hk, hz⟩ => by obtain ⟨l, hl, rfl⟩ := (hJ k).1 hk; exact ⟨l, hl, hz⟩,
      fun ⟨l, hl, hz⟩ => ⟨e l, (hJ _).2 (mem_image_of_mem e hl), hz⟩⟩)

end GromovWitten
