/-
The curves which cut a surface into pieces of negative Euler characteristic are essential.
-/
import Canon.Bridge.Proofs.Surface.BorderedGroup
import Canon.FockGoncharov.HigherTeichmuller.Anosov.Proofs.Cocompact
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Essential
import Canon.Lemmas.Checks.SurfaceCurves.BoundaryDiscs
import Canon.Lemmas.FundamentalGroup.CirclePowers
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.InjectiveOpen
import Canon.Lemmas.Surface.PlaneCoveredCurves

/-!
# Essential curves

Disjoint simple closed curves in the interior of a compact surface leave pieces of negative Euler
characteristic.  Then no power of such a curve or of a boundary circle is null-homotopic: the curve
would bound a disc, and an innermost disc would be one of the pieces.

## Main results

* `FurtherTheorems.FibredClass.exists_homeomorph_ball`: an innermost disc is a piece.
* `FurtherTheorems.FibredClass.not_homotopic_refl_of_pieces`: the curves and the boundary circles are
  essential.
-/

open Set Metric Function Topology Surface
open scoped Manifold Real

noncomputable section

namespace FurtherTheorems.FibredClass

variable {S : Type} [TopologicalSpace S] {g n : ℕ}

/-- The fundamental group of a compact surface has no torsion. -/
theorem isMulTorsionFree_fundamentalGroup (hS : IsOfType S g n 0) (x : S) :
    IsMulTorsionFree (FundamentalGroup S x) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact GarsideBaxter.Fuchsian.isMulTorsionFree_fundamentalGroup hS x
  · obtain ⟨e⟩ := hS.nonempty_mulEquiv_freeGroup hn x
    exact e.injective.isMulTorsionFree e.toMonoidHom

/-- An embedded open disc of a compact surface is open and does not meet the boundary. -/
theorem isOpen_disc (hS : IsOfType S g n 0) {f : closedBall (0 : ℂ) 1 → S} (hf : IsEmbedding f) :
    IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → IsPlanarAt (f z) := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := hS
  let B : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  have h := StableMappingClass.EarleEells.isOpenEmbedding_of_injective_into
    (StandardModel.exists_chart g) e (M := B)
    (f := fun z => f ⟨z, ball_subset_closedBall z.2⟩) (hf.continuous.comp (by fun_prop))
    fun z w h => Subtype.ext (Subtype.mk.inj (hf.injective h))
  refine ⟨?_, fun z hz => h.2 ⟨z, mem_ball_zero_iff.2 hz⟩⟩
  convert h.1.isOpen_range using 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_ball_zero_iff.2 hz⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, mem_ball_zero_iff.1 z.2, rfl⟩

variable {ι : Type*} [Finite ι] {C : ι → Set S}

/-- **An innermost disc is a piece.**  The rim of a closed disc lies in the boundary or is one of
some disjoint simple closed curves.  Then one of the pieces which the boundary and these curves
leave is an open disc. -/
theorem exists_homeomorph_ball [T2Space S] (hS : IsOfType S g n 0)
    (hC : ∀ i, IsSimpleClosedCurve (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j))
    {f : closedBall (0 : ℂ) 1 → S} (hf : IsEmbedding f)
    (hr : f '' {z | ‖(z : ℂ)‖ = 1} ⊆ {x | ¬ IsPlanarAt x} ∪ ⋃ i, C i)
    (hr' : ∀ i, C i ⊆ f '' {z | ‖(z : ℂ)‖ = 1} ∨ Disjoint (C i) (f '' {z | ‖(z : ℂ)‖ = 1})) :
    ∃ x ∈ ({x | ¬ IsPlanarAt x} ∪ ⋃ i, C i)ᶜ, Nonempty
      (ball (0 : ℂ) 1 ≃ₜ connectedComponentIn ({x | ¬ IsPlanarAt x} ∪ ⋃ i, C i)ᶜ x) := by
  -- induction on the number of curves in the open disc
  induction h : {i | C i ⊆ f '' {z | ‖(z : ℂ)‖ < 1}}.ncard using Nat.strong_induction_on
    generalizing f with | _ N ih => ?_
  subst h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨hUo, hUp⟩ := isOpen_disc hS hf
  set U := f '' {z | ‖(z : ℂ)‖ < 1}
  set K := f '' {z | ‖(z : ℂ)‖ = 1}
  have hUK : Disjoint U K := by
    refine (disjoint_image_iff hf.injective).2 (disjoint_left.2 fun z hz hz' => ?_)
    exact (show ‖(z : ℂ)‖ < 1 from hz).ne hz'
  have hrange : range f = U ∪ K := by
    rw [← image_union, ← image_univ]
    congr 1
    exact (eq_univ_of_forall fun z => (mem_closedBall_zero_iff.1 z.2).lt_or_eq).symm
  have hcl : IsOpen (range f)ᶜ := (isCompact_range hf.continuous).isClosed.isOpen_compl
  have hdis : Disjoint U (range f)ᶜ :=
    disjoint_compl_right_iff_subset.2 (hrange ▸ subset_union_left)
  -- connected sets off the rim
  have hconn : ∀ A : Set S, IsPreconnected A → Disjoint A K → (A ∩ U).Nonempty → A ⊆ U :=
    fun A hA hAK hne => hA.subset_left_of_subset_union hUo hcl hdis (fun x hx => by
      by_cases h : x ∈ range f
      · exact .inl ((hrange ▸ h : x ∈ U ∪ K).resolve_right (disjoint_left.1 hAK hx))
      · exact .inr h) hne
  by_cases hj : ∃ j, (C j ∩ U).Nonempty
  · -- a smaller disc
    obtain ⟨j, hj⟩ := hj
    have hjU : C j ⊆ U := by
      refine hconn _ (hC j).isConnected.isPreconnected ((hr' j).resolve_left fun h => ?_) hj
      obtain ⟨x, hx, hxU⟩ := hj
      exact disjoint_left.1 hUK hxU (h hx)
    obtain ⟨γ, hγ, hγj⟩ := hC j
    have hmem : ∀ u, γ u ∈ U := fun u => hjU (hγj ▸ mem_range_self u)
    let w : Circle → closedBall (0 : ℂ) 1 := fun u =>
      hf.toHomeomorph.symm ⟨γ u, image_subset_range _ _ (hmem u)⟩
    have hw : ∀ u, f (w u) = γ u := fun u =>
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨γ u, _⟩)
    have hwc : Continuous w := hf.toHomeomorph.symm.continuous.comp (hγ.continuous.subtype_mk _)
    obtain ⟨f', hf', hr1, hr2⟩ := Jordan.exists_isEmbedding_closedBall
      (γ := fun u => (w u : ℂ)) (by fun_prop) fun u v h => hγ.injective (by
        rw [← hw, ← hw, Subtype.ext h])
    have hwb : range (fun u => (w u : ℂ)) ⊆ ball 0 1 := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨z, hz, hzu⟩ := hmem u
      rw [← hw, hf.injective.eq_iff] at hzu
      subst hzu
      exact mem_ball_zero_iff.2 hz
    have hfb : ∀ z, f' z ∈ ball (0 : ℂ) 1 := fun z => by
      have h := hr2.subset (mem_range_self z)
      rcases h with h | h
      · exact Jordan.inside_subset_of_convex (convex_ball 0 1) (isCompact_range (by fun_prop)) hwb h
      · exact hwb h
    let F : closedBall (0 : ℂ) 1 → S := fun z => f ⟨f' z, ball_subset_closedBall (hfb z)⟩
    have hF : IsEmbedding F := hf.comp (hf'.codRestrict _ fun z => ball_subset_closedBall (hfb z))
    have hFU : ∀ z, F z ∈ U := fun z => ⟨_, mem_ball_zero_iff.1 (hfb z), rfl⟩
    have hFj : F '' {z | ‖(z : ℂ)‖ = 1} = C j := by
      rw [← hγj]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨u, hu⟩ := hr1.subset (mem_image_of_mem f' hz)
        exact ⟨u, (hw u).symm.trans (congrArg f (Subtype.ext hu))⟩
      · rintro ⟨u, rfl⟩
        obtain ⟨z, hz, hzu⟩ := hr1.superset (mem_range_self u)
        exact ⟨z, hz, (congrArg f (Subtype.ext hzu)).trans (hw u)⟩
    have hlt : {i | C i ⊆ F '' {z | ‖(z : ℂ)‖ < 1}} ⊂ {i | C i ⊆ U} := by
      refine (Set.ssubset_iff_of_subset fun i hi => ?_).2 ⟨j, hjU, fun h => ?_⟩
      · refine subset_trans (b := F '' {z | ‖(z : ℂ)‖ < 1}) hi ?_
        rintro _ ⟨z, -, rfl⟩
        exact hFU z
      · obtain ⟨z, hz, hz1⟩ := hFj.superset (hγj ▸ mem_range_self (1 : Circle))
        obtain ⟨z', hz', hz1'⟩ := h (hγj ▸ mem_range_self (1 : Circle))
        rw [← hz1, hF.injective.eq_iff] at hz1'
        exact (show ‖(z' : ℂ)‖ < 1 from hz').ne (hz1' ▸ hz)
    refine ih _ (ncard_lt_ncard hlt (toFinite _)) hF ?_ ?_ rfl
    · rw [hFj]
      exact (subset_iUnion C j).trans subset_union_right
    · intro i
      rw [hFj]
      by_cases hij : i = j
      · exact .inl (hij ▸ Subset.rfl)
      · exact .inr (hd hij)
  · -- the disc is a piece
    push Not at hj
    have hUZ : U ⊆ ({x | ¬ IsPlanarAt x} ∪ ⋃ i, C i)ᶜ := by
      rintro x hxU (hx | hx)
      · obtain ⟨z, hz, rfl⟩ := hxU
        exact hx (hUp z hz)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact (hj i).subset ⟨hi, hxU⟩
    let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hx₀ : f z₀ ∈ U := ⟨z₀, by simp [z₀], rfl⟩
    have hUr : (range fun z : ball (0 : ℂ) 1 => f ⟨z, ball_subset_closedBall z.2⟩) = U := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨_, mem_ball_zero_iff.1 z.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, mem_ball_zero_iff.2 hz⟩, rfl⟩
    have hg : IsEmbedding fun z : ball (0 : ℂ) 1 => f ⟨z, ball_subset_closedBall z.2⟩ :=
      hf.comp (IsEmbedding.inclusion ball_subset_closedBall)
    have hUc : IsPreconnected U := by
      have : PreconnectedSpace (ball (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
      exact hUr ▸ isPreconnected_range hg.continuous
    refine ⟨f z₀, hUZ hx₀, ⟨hg.toHomeomorph.trans (Homeomorph.setCongr (hUr.trans ?_))⟩⟩
    refine (hUc.subset_connectedComponentIn hx₀ hUZ).antisymm
      (hconn _ isPreconnected_connectedComponentIn ?_ ⟨_, mem_connectedComponentIn (hUZ hx₀), hx₀⟩)
    exact disjoint_left.2 fun x hx hxK => connectedComponentIn_subset _ _ hx (hr hxK)

/-- **The curves between pieces of negative Euler characteristic are essential**, and so are the
boundary circles: no positive power `s ↦ c (m s)` of such a curve `c` is null-homotopic. -/
theorem not_homotopic_refl_of_pieces [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (hS : IsOfType S g n 0) (hC : ∀ i, IsSimpleClosedCurve (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hCb : ∀ i, Disjoint (C i) ((𝓡∂ 2).boundary S))
    (hp : ∀ x ∈ ((𝓡∂ 2).boundary S ∪ ⋃ i, C i)ᶜ, ∃ a b, 3 ≤ 2 * a + b ∧
      IsOfType (connectedComponentIn ((𝓡∂ 2).boundary S ∪ ⋃ i, C i)ᶜ x) a 0 b)
    {c : ℝ → S} (hc : Continuous c) (hper : ∀ t, c (t + 1) = c t)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k)
    (hcC : (∃ i, range c = C i) ∨ range c ⊆ (𝓡∂ 2).boundary S) {m : ℕ} (hm : 0 < m)
    (γ : Path (c 0) (c 0)) (hγ : ∀ t, γ t = c (m * t)) : ¬ γ.Homotopic (Path.refl (c 0)) := by
  intro h
  rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hCb hp hcC
  -- the loop as a map of the circle
  obtain ⟨δ, hδ⟩ : ∃ δ : C(Circle, S), ∀ t, δ (Circle.exp (2 * π * t)) = c t := by
    have hf : FactorsThrough (⟨fun t => c (t / (2 * π)), by fun_prop⟩ : C(ℝ, S)) Circle.exp := by
      intro s t hst
      obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 hst
      have : (t + k * (2 * π)) / (2 * π) = t / (2 * π) + k := by field_simp
      simp only [ContinuousMap.coe_mk, this]
      simpa using Periodic.int_mul hper k (t / (2 * π))
    refine ⟨Manifold.isQuotientMap_circleExp.lift _ hf, fun t => ?_⟩
    refine (congrArg (fun k : C(ℝ, S) => k (2 * π * t))
      (Manifold.isQuotientMap_circleExp.lift_comp _ hf)).trans ?_
    simp [mul_div_cancel_left₀ t Real.two_pi_pos.ne']
  have hδr : range δ = range c := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨t / (2 * π), by rw [← hδ, mul_div_cancel₀ t Real.two_pi_pos.ne']⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, hδ t⟩
  have hδi : Injective δ := fun z w hzw => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [← mul_div_cancel₀ s Real.two_pi_pos.ne', ← mul_div_cancel₀ t Real.two_pi_pos.ne', hδ,
      hδ] at hzw
    obtain ⟨k, hk⟩ := hinj _ _ hzw
    refine (Circle.exp_eq_exp.2 ⟨k, ?_⟩).symm
    field_simp at hk
    linarith
  have hδe : IsEmbedding δ := (δ.continuous.isClosedEmbedding hδi).isEmbedding
  have h1 : (δ.comp (Circle.zpowMap m)).Nullhomotopic := by
    refine (FundamentalGroup.circleLoop_homotopic_refl_iff _).1
      (Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) h)
    · rw [hγ, ← hδ]
      show δ (Circle.exp (2 * π * t) ^ (m : ℤ)) = _
      rw [← Circle.exp_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_left_comm]
    · rw [Path.refl_apply, ← hδ]
      simp [Circle.zpowMap]
  have h2 : δ.Nullhomotopic := FundamentalGroup.nullhomotopic_of_comp_zpowMap (fun y a ha =>
    have := isMulTorsionFree_fundamentalGroup hS y
    ha.eq_one') (Int.natCast_ne_zero.2 hm.ne') h1
  obtain ⟨f, hf, hfr⟩ := Checks.boundsDisk_iff_isContractibleCurve.2 ⟨δ, hδe, rfl, h2⟩
  rw [hδr] at hfr
  have h3 : range c ⊆ {x | ¬ IsPlanarAt x} ∪ ⋃ i, C i := by
    rcases hcC with ⟨i, hi⟩ | h
    · exact hi.subset.trans ((subset_iUnion C i).trans subset_union_right)
    · exact h.trans subset_union_left
  have h4 : ∀ j, C j ⊆ range c ∨ Disjoint (C j) (range c) := fun j => by
    rcases hcC with ⟨i, hi⟩ | h
    · by_cases hij : j = i
      · exact .inl (by rw [hi, hij])
      · exact .inr (hi ▸ hd hij)
    · exact .inr ((hCb j).mono_right h)
  obtain ⟨x, hx, ⟨e⟩⟩ := exists_homeomorph_ball hS hC hd hf (by rwa [hfr]) (by rwa [hfr])
  obtain ⟨a, b, hab, hT⟩ := hp x hx
  obtain ⟨rfl, rfl⟩ := BordismPresentation.Markings.eq_of_isOfType
    (BordismPresentation.Markings.isOfType_unitDisc.of_homeomorph e) hT
  omega

end FurtherTheorems.FibredClass
