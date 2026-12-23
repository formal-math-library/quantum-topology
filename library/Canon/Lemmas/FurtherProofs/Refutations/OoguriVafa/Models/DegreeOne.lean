/-
Closed holomorphic curves of degree one in the zero section of the resolved conifold.
-/
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ConformalMap
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.RiemannSphere

/-!
# Curves of degree one in the zero section

A closed holomorphic curve in the zero section takes each regular value as often as its degree says.
If it is constant on no component and has degree one, then it is injective, as holomorphic maps are
open, and so it is the parametrisation of the zero section by the Riemann sphere.

## Main result

* `FurtherProofs.OoguriVafa.isIsomorphic_sphereCurve`: curves with the class of the sphere.
-/

open AlgebraicTopology ConifoldTransition ContactCurves.SkeinScheme Filter Function JHolomorphic
open Set SkeinCount Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherProofs.OoguriVafa

attribute [local instance] SphereSurface.charts SphereSurface.surface

section Sphere

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : S → Fin 3 → ℝ}

/-- A holomorphic map to the sphere that is not constant near a point is open there, and near the
point it takes the value only there and has no other critical points; off the south pole. -/
theorem eventually_injective_of_ne (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v) {p : S}
    (hp : n p 2 ≠ -1) (hne : ¬ ∀ᶠ q in 𝓝 p, n q = n p) :
    (∀ᶠ q in 𝓝[≠] p, Injective (mvfderiv (𝓡∂ 2) n q) ∧ n q ≠ n p) ∧
      𝓝[{a | a ⬝ᵥ a = 1}] (n p) ≤ map n (𝓝 p) := by
  have hd : ∀ q, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) n q := hn.mdifferentiable (by simp)
  have hN : IsOpen {q | n q 2 ≠ -1} :=
    isOpen_ne_fun ((continuous_apply 2).comp hn.continuous) continuous_const
  have hl : ∀ q, n q 2 ≠ -1 → linePoint (lineCoord (n q)) = n q := fun q =>
    linePoint_lineCoord (h1 q)
  obtain ⟨h2, h3⟩ := eventually_injective_mvfderiv (f := fun q => lineCoord (n q)) hS hN hp
    (fun q hq => (mvfderiv_lineCoord_comp (hd q) hq 0).1) (fun q hq v => by
      rw [(mvfderiv_lineCoord_comp (hd q) hq _).2, (mvfderiv_lineCoord_comp (hd q) hq _).2, ht]
      exact fderiv_lineCoord_cross (h1 q) hq (dotProduct_mvfderiv hn h1 q v))
    fun h => hne (by
      filter_upwards [h, hN.mem_nhds hp] with q hq hq'
      rw [← hl q hq', ← hl p hp]
      exact congrArg linePoint hq)
  refine ⟨?_, fun V hV => ?_⟩
  · filter_upwards [h2, nhdsWithin_le_nhds (hN.mem_nhds hp)] with q hq hq'
    refine ⟨fun v w hvw => hq.1 ?_, fun h => hq.2 (congrArg lineCoord h)⟩
    exact (mvfderiv_lineCoord_comp (hd q) hq' v).2.trans ((congrArg (fderiv ℝ lineCoord (n q))
      hvw).trans (mvfderiv_lineCoord_comp (hd q) hq' w).2.symm)
  · have h4 := h3 (image_mem_map (inter_mem (mem_map.1 hV) (hN.mem_nhds hp)))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((contDiffAt_lineCoord hp).continuousAt.eventually_mem h4), nhdsWithin_le_nhds
      ((continuous_apply 2).continuousAt.eventually_ne hp)] with y hy hy' hy2
    obtain ⟨q, hq, hqy⟩ := hy'
    rw [← linePoint_lineCoord hy hy2, ← hqy, hl q hq.2]
    exact hq.1

/-- A holomorphic map to the sphere that is not constant near a point is open there, and near the
point it takes the value only there and has no other critical points. -/
theorem eventually_injective (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v) {p : S}
    (hne : ¬ ∀ᶠ q in 𝓝 p, n q = n p) :
    (∀ᶠ q in 𝓝[≠] p, Injective (mvfderiv (𝓡∂ 2) n q) ∧ n q ≠ n p) ∧
      𝓝[{a | a ⬝ᵥ a = 1}] (n p) ≤ map n (𝓝 p) := by
  rcases ne_or_eq (n p 2) (-1) with hp | hp
  · exact eventually_injective_of_ne hS hn h1 ht hp hne
  have hi : Injective halfTurn := involutive_halfTurn.injective
  obtain ⟨h2, h3⟩ := eventually_injective_of_ne (n := halfTurn ∘ n) (p := p) hS
    (halfTurn.contDiff.contMDiff.comp hn) (fun q => (halfTurn_dotProduct_self _).trans (h1 q))
    (fun q v => by
      rw [mvfderiv_halfTurn_comp hn, mvfderiv_halfTurn_comp hn, ht]
      exact halfTurn_cross _ _) (by simp [halfTurn_apply, hp]; norm_num)
    fun h => hne (h.mono fun q hq => hi hq)
  refine ⟨h2.mono fun q hq => ⟨fun v w hvw => hq.1 ((mvfderiv_halfTurn_comp hn q v).trans
    ((congrArg halfTurn hvw).trans (mvfderiv_halfTurn_comp hn q w).symm)),
    fun h => hq.2 (congrArg halfTurn h)⟩, fun V hV => ?_⟩
  have h4 : Tendsto halfTurn (𝓝[{a | a ⬝ᵥ a = 1}] n p) (𝓝[{a | a ⬝ᵥ a = 1}] (halfTurn ∘ n) p) :=
    halfTurn.continuous.continuousWithinAt.tendsto_nhdsWithin fun a ha =>
      (halfTurn_dotProduct_self a).trans ha
  have h5 : halfTurn ⁻¹' V ∈ map (halfTurn ∘ n) (𝓝 p) := by
    refine mem_map.2 (mem_of_superset (mem_map.1 hV) fun q hq => ?_)
    show halfTurn (halfTurn (n q)) ∈ V
    rwa [involutive_halfTurn]
  refine mem_of_superset (h4 (h3 h5)) fun a ha => ?_
  have h6 : halfTurn (halfTurn a) ∈ V := ha
  rwa [involutive_halfTurn] at h6

/-- A holomorphic map to the sphere that is constant on no component is not constant near any
point. -/
theorem not_eventually_eq (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v)
    (hb : ∀ p, ∃ q ∈ connectedComponent p, n q ≠ n p) (p : S) : ¬ ∀ᶠ q in 𝓝 p, n q = n p := by
  set A : Set S := {p | ∀ᶠ q in 𝓝 p, n q = n p}
  have hAo : ∀ p ∈ A, ∀ᶠ q in 𝓝 p, q ∈ A ∧ n q = n p := fun p hp => by
    have hp' : ∀ᶠ q in 𝓝 p, n q = n p := hp
    filter_upwards [hp'.eventually_nhds, hp'] with q hq hq'
    exact ⟨hq.mono fun r hr => hr.trans hq'.symm, hq'⟩
  have hAc : IsClosed A := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    have h2 := (eventually_injective hS hn h1 ht hp).1
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with q hq hqA
    rcases eq_or_ne q p with rfl | hqp
    · exact hp hqA
    have h3 : n =ᶠ[𝓝 q] fun _ => n q := hqA
    have h4 : mvfderiv (𝓡∂ 2) n q = 0 := h3.mfderiv_eq.trans mfderiv_const
    have h5 : Injective (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℝ) := h4 ▸ (hq hqp).1
    obtain ⟨v, w, hvw⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin 2))
    exact hvw (h5 rfl)
  intro hp
  have hB : IsClopen (A ∩ {q | n q = n p}) := by
    refine ⟨hAc.inter (isClosed_eq hn.continuous continuous_const),
      isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
    filter_upwards [hAo q hq.1] with r hr
    exact ⟨hr.1, hr.2.trans hq.2⟩
  obtain ⟨q, hq, hqp⟩ := hb p
  exact hqp (hB.connectedComponent_subset ⟨hp, rfl⟩ hq).2

/-- A holomorphic map to the sphere that is constant on no component takes each value finitely often
and has finitely many critical points. -/
theorem finite_of_not_eventually_eq [CompactSpace S] (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v)
    (hne : ∀ p, ¬ ∀ᶠ q in 𝓝 p, n q = n p) :
    (∀ y p, ∀ᶠ q in 𝓝[≠] p, n q ≠ y) ∧ (∀ y, {p | n p = y}.Finite) ∧
      {p | ¬ Injective (mvfderiv (𝓡∂ 2) n p)}.Finite := by
  have hf : ∀ C : Set S, (∀ p, ∀ᶠ q in 𝓝[≠] p, q ∉ C) → C.Finite := fun C hC => by
    by_contra h
    obtain ⟨p, hp⟩ := Set.Infinite.exists_accPt_principal h
    exact accPt_iff_frequently_nhdsNE.1 hp (hC p)
  have hy : ∀ y p, ∀ᶠ q in 𝓝[≠] p, n q ≠ y := fun y p => by
    rcases eq_or_ne (n p) y with rfl | h
    · exact (eventually_injective hS hn h1 ht (hne p)).1.mono fun q hq => hq.2
    · exact nhdsWithin_le_nhds (hn.continuous.continuousAt.eventually_ne h)
  exact ⟨hy, fun y => hf _ (hy y), hf _ fun p =>
    (eventually_injective hS hn h1 ht (hne p)).1.mono fun q hq h => h hq.1⟩

/-- **Degree one.**  A holomorphic map to the sphere that is constant on no component and takes no
regular value twice is injective. -/
theorem injective_of_regular [CompactSpace S] (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v)
    (hne : ∀ p, ¬ ∀ᶠ q in 𝓝 p, n q = n p)
    (h : ∀ p q, n p = n q → (∀ r, n r = n p → Injective (mvfderiv (𝓡∂ 2) n r)) → p = q) :
    Injective n := fun p q hpq => by
  by_contra hpq'
  obtain ⟨hy, -, hc⟩ := finite_of_not_eventually_eq hS hn h1 ht hne
  obtain ⟨V, W, hV, hW, hpV, hqW, hVW⟩ := t2_separation hpq'
  have h2 := (eventually_injective hS hn h1 ht (hne q)).2 (image_mem_map (hW.mem_nhds hqW))
  rw [← hpq] at h2
  have h3 := (tendsto_nhdsWithin_iff.2 ⟨hn.continuous.tendsto p, .of_forall h1⟩).eventually h2
  have h4 : ∀ᶠ r in 𝓝[≠] p, ∀ c ∈ {p | ¬ Injective (mvfderiv (𝓡∂ 2) n p)}, n r ≠ n c :=
    (eventually_all_finite hc).2 fun c _ => hy (n c) p
  obtain ⟨r, -, hr, ⟨w, hw, hwr⟩, hrV⟩ := ((BorderedRiemannSurface.frequently_mem_interior
    p).and_eventually (h4.and (nhdsWithin_le_nhds (inter_mem h3 (hV.mem_nhds hpV))))).exists
  have h5 := h r w hwr.symm fun r' hr' => by_contra fun hi => hr r' hi hr'.symm
  exact disjoint_left.1 hVW hrV (h5 ▸ hw)

/-- A holomorphic map of degree one to the Riemann sphere takes each regular value exactly once. -/
theorem existsUnique_of_hasClass (hS : (𝓡∂ 2).boundary S = ∅) {f : S → OnePoint ℂ}
    (hf : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) f) (hh : BorderedRiemannSurface.IsHolomorphic f)
    (hA : HasClass (∅ : Set (OnePoint ℂ)) f (sphereClass id)) {y : OnePoint ℂ}
    (hy : {p | f p = y}.Finite) (hd : ∀ p, f p = y → Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p)) :
    ∃! p, f p = y := by
  have hi : ∀ {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T],
      (𝓡∂ 2).boundary T = ∅ → ∀ p : T, (𝓡∂ 2).IsInteriorPoint p := fun hT p => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h => notMem_empty p (hT ▸ h)
  have hS' := SphereSurface.boundary_eq_empty
  obtain ⟨hc, hL, z, hz, hfz⟩ := hasClass_iff.1 hA
  obtain ⟨_, hL', w, hw, hw'⟩ := hasClass_iff.1 hasClass_id
  have hid : singularChainPush 2 (ContinuousMap.id (OnePoint ℂ)) w = w := by
    have h : singularSimplexMap 2 (ContinuousMap.id (OnePoint ℂ)) = id :=
      funext fun s => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  have h1 : HomologousRel {y}ᶜ (singularChainPush 2 ⟨f, hc⟩ z) w := by
    refine HomologousRel.mono (empty_subset _) ?_
    have h2 := homologousRel_of_relChainClass_eq (d := 1) (push_mem hc hL hz)
      (push_mem continuous_id hL' hw) (hfz.symm.trans hw')
    exact hid ▸ h2
  have : Fintype {p | f p = y} := hy.fintype
  have h2 := Manifold.homologousRel_push_sum_signs (o := BorderedRiemannSurface.orientation S)
    (o' := BorderedRiemannSurface.orientation (OnePoint ℂ)) finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (x := ((↑) : {p | f p = y} → S)) Subtype.val_injective
    (fun p => hi hS p) (z := z) (singularChainsIn_mono (by simp [hS]) 1 hz.2.1)
    (fun p => hz.2.2 p (hi hS p)) ⟨f, hc⟩ (hi hS' y) (fun p => p.2) (fun p hp => ⟨⟨p, hp⟩, rfl⟩)
    (fun p => hf p) (ε := fun _ => 1) (fun p => Or.inl ⟨rfl, preservesAt_orientation hh (hi hS p)
      (hf p) (hd p p.2)⟩) (hw.2.2 y (hi hS' y))
  have : IsManifold (𝓡∂ 2) ∞ (OnePoint ℂ) := inferInstance
  have h3 : ∑ _p : {p | f p = y}, (1 : ℤ) = 1 := by
    by_contra h
    refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero finrank_euclideanSpace_fin
      (hi hS' y) (hw.2.2 y (hi hS' y)) (sub_ne_zero.2 h) ?_
    have h4 := (h2.symm.trans h1).add (HomologousRel.refl _ (-w))
    rwa [add_neg_cancel, ← sub_one_zsmul] at h4
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, Nat.cast_eq_one, Fintype.card_eq_one_iff] at h3
  obtain ⟨p, hp⟩ := h3
  exact ⟨p, p.2, fun q hq => congrArg Subtype.val (hp ⟨q, hq⟩)⟩

omit [BorderedRiemannSurface S] in
/-- A map that a conformal immersion in three-space sends to a conformal map is conformal. -/
theorem mfderiv_turn_of_comp {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
    {m : T → Fin 3 → ℝ} (hm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hi : ∀ p, Injective (mvfderiv (𝓡∂ 2) m p))
    (htm : ∀ p v, mvfderiv (𝓡∂ 2) m p (turn v) = m p ⨯₃ mvfderiv (𝓡∂ 2) m p v)
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v) {f : S → T}
    (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (h : ∀ p, m (f p) = n p) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡∂ 2) (𝓡∂ 2) f p (turn v) =
      turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v : EuclideanSpace ℝ (Fin 2)) := by
  have h1 := ((hm (f p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show m ∘ f = n from funext h] at h1
  have h2 : ∀ v, mvfderiv (𝓡∂ 2) n p v =
      mvfderiv (𝓡∂ 2) m (f p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) := DFunLike.congr_fun h1.mfderiv
  refine hi (f p) ((h2 _).symm.trans ((ht p v).trans ?_))
  exact (congrArg₂ (· ⨯₃ ·) (h p).symm (h2 v)).trans (htm (f p) _).symm

end Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set X}

/-- A holomorphic curve in the zero section with the class of the sphere is the sphere. -/
theorem isIsomorphic_sphereCurve (h : IsComplexConifold e J) {P : C(OnePoint ℂ, X)}
    (hP : ∀ z, e (P z) = (sphereVector z, 0)) (hinj : Injective P)
    (hL : ∀ x ∈ L, e x ∉ zeroSection) {u : BareMap L} (hu : u.IsHolomorphic fun _ => J)
    (h0 : ∀ p, e (u.toFun p) ∈ zeroSection)
    {d : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2 →+ ℤ × ℤ}
    (hd : d (relativeSphereClass L P) = (0, 2))
    (hA : HasClass L u.toFun (relativeSphereClass L P)) :
    u.IsIsomorphic (sphereCurve L P hinj) := by
  have he := h.isSmoothEmbedding
  have hS : (𝓡∂ 2).boundary u.carrier = ∅ := eq_empty_of_forall_notMem fun p hp =>
    hL _ (u.mapsTo_boundary hp) (h0 p)
  have hS' := SphereSurface.boundary_eq_empty
  have hJ : ∀ p (v : EuclideanSpace ℝ (Fin 2)), curveDeriv (E := E) u.toFun p (turn v) =
      structureAt J (u.toFun p) (curveDeriv u.toFun p v) := fun p v => by
    have h2 : curveDeriv (E := E) u.toFun p (EuclideanSpace.single 0 1) =
      structureAt J (u.toFun p) (curveDeriv u.toFun p (EuclideanSpace.single 1 1)) := hu.2 p
    have h3 : ∀ w : E, structureAt J (u.toFun p) (structureAt J (u.toFun p) w) = -w :=
      DFunLike.congr_fun (h.comp_self (u.toFun p))
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    have hv' : turn v = v 1 • EuclideanSpace.single 0 1 - v 0 • EuclideanSpace.single 1 1 := rfl
    rw [hv', map_sub, map_smul, map_smul, h2]
    conv_rhs => rw [hv, map_add, map_smul, map_smul, h2, map_add, map_smul, map_smul, h3]
    module
  -- the map to the sphere
  let n : u.carrier → Fin 3 → ℝ := fun q => (e (u.toFun q)).1
  have hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n :=
    contDiff_fst.contMDiff.comp (he.contMDiff.comp hu.1)
  have h1 : ∀ p, n p ⬝ᵥ n p = 1 := fun p => (h0 p).1.1
  have ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v :=
    mvfderiv_fst_turn he.contMDiff h.mfderiv_apply hu.1 hJ h0
  have hun : ∀ p q, n p = n q → u.toFun p = u.toFun q := fun p q hpq =>
    he.isEmbedding.injective (Prod.ext hpq ((h0 p).2.trans (h0 q).2.symm))
  have hne := not_eventually_eq hS hn h1 ht fun p =>
    (u.isBare p).imp fun q hq => ⟨hq.1, fun h => hq.2 (hun _ _ h)⟩
  -- the map to the Riemann sphere
  let f : u.carrier → OnePoint ℂ := fun q => zeroSectionHomeomorph.symm ⟨e (u.toFun q), h0 q⟩
  have hfn : ∀ q, sphereVector (f q) = n q := fun q =>
    congrArg (fun x => x.1.1) (zeroSectionHomeomorph.apply_symm_apply ⟨e (u.toFun q), h0 q⟩)
  have hPf : P ∘ f = u.toFun := funext fun q => he.isEmbedding.injective
    ((hP _).trans (Prod.ext (hfn q) (h0 q).2.symm))
  have hvi : Injective sphereVector := fun a b h =>
    bijective_sphereVector.1 (Subtype.ext (Prod.ext h rfl))
  have hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f := Manifold.contMDiff_of_comp_eq_of_injective_mfderiv
    contMDiff_sphereVector hvi injective_mvfderiv_sphereVector hn hfn
  have hft := mfderiv_turn_of_comp contMDiff_sphereVector injective_mvfderiv_sphereVector
    mvfderiv_sphereVector_turn ht hf hfn
  have hfh := isHolomorphic_of_mfderiv_turn hS' hf hft
  -- its degree
  have hfA : HasClass (∅ : Set (OnePoint ℂ)) f (sphereClass id) := by
    obtain ⟨B, hB, -⟩ := existsUnique_hasClass (L := (∅ : Set (OnePoint ℂ))) hf.continuous
      (by rw [hS]; exact mapsTo_empty _ _)
    obtain ⟨k, rfl⟩ := bijective_zsmul_sphereClass.2 B
    have h2 := hB.map P (mapsTo_empty P ∅)
    rw [map_zsmul, map_sphereClass P continuous_id, hPf] at h2
    have h3 := h2.map (ContinuousMap.id X) (mapsTo_empty _ L)
    rw [map_zsmul] at h3
    have h4 := (existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).unique hA h3
    have h5 : ((0, 2) : ℤ × ℤ) = k • (0, 2) :=
      hd.symm.trans ((congrArg d h4).trans ((map_zsmul d k _).trans (congrArg (k • ·) hd)))
    have h6 : (2 : ℤ) = k * 2 := congrArg Prod.snd h5
    obtain rfl : k = 1 := by omega
    simpa using hB
  have hdf : ∀ p, Injective (mvfderiv (𝓡∂ 2) n p) → Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p) := by
    intro p hp
    have h2 := ((contMDiff_sphereVector (f p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show sphereVector ∘ f = n from funext hfn] at h2
    have h3 : ∀ v, mvfderiv (𝓡∂ 2) n p v = mvfderiv (𝓡∂ 2) sphereVector (f p)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) := DFunLike.congr_fun h2.mfderiv
    exact fun v w hvw => hp ((h3 v).trans ((congrArg _ hvw).trans (h3 w).symm))
  have hfi : ∀ p q, f p = f q ↔ n p = n q := fun p q =>
    ⟨fun h => (hfn p).symm.trans ((congrArg sphereVector h).trans (hfn q)), fun h =>
      hvi ((hfn p).trans (h.trans (hfn q).symm))⟩
  have hfu := fun {y : OnePoint ℂ} => existsUnique_of_hasClass hS (hf.mdifferentiable (by simp)) hfh
    hfA (y := y)
  have hni : Injective n := injective_of_regular hS hn h1 ht hne fun p q hpq hr =>
    (hfu (y := f p) (((finite_of_not_eventually_eq hS hn h1 ht hne).2.1 (n p)).subset fun r hr =>
      (hfi r p).1 hr) fun r hr' => hdf r (hr r ((hfi r p).1 hr'))).unique rfl ((hfi q p).2 hpq.symm)
  have : Nonempty u.carrier := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    obtain ⟨p, -⟩ := hfu (y := OnePoint.infty) (toFinite _) fun p => isEmptyElim p
    exact isEmptyElim p
  have hui : Injective u.toFun := fun p q hpq => hni (congrArg (fun x => (e x).1) hpq)
  have hnd := injective_mvfderiv_fst he.contMDiff h.mfderiv_apply hu.1 hJ h0 hS
    he.isEmbedding.injective hui
  have hnr := range_fst_eq he.contMDiff h.mfderiv_apply hu.1 hJ h0 hS he.isEmbedding.injective hui
  -- the inverse
  have hfb : Bijective f := by
    refine ⟨fun p q hpq => hni ((hfi p q).1 hpq), fun z => ?_⟩
    obtain ⟨p, hp⟩ := hnr.ge (sphereVector_mem z).1.1
    exact ⟨p, hvi ((hfn p).trans hp)⟩
  let φ := Equiv.ofBijective f hfb
  have hgn : ∀ z, n (φ.symm z) = sphereVector z := fun z =>
    (hfn _).symm.trans (congrArg sphereVector (φ.apply_symm_apply z))
  have hg : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ.symm :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hn hni hnd contMDiff_sphereVector hgn
  exact ⟨⟨φ, hf, hg⟩, ⟨hfh, isHolomorphic_of_mfderiv_turn hS hg
    (mfderiv_turn_of_comp hn hnd ht mvfderiv_sphereVector_turn hg hgn)⟩, hPf⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
