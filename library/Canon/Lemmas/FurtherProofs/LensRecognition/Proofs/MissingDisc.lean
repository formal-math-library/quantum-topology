/-
A thickened disc of a handlebody of genus two missing a primitive curve of its surface.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.BandTwist
import Canon.Lemmas.FloerLinks.Greene.Recognition.CurvePotential
import Canon.Lemmas.FloerLinks.Greene.Recognition.DefiningFunction
import Canon.Lemmas.FloerLinks.Greene.Recognition.PrimitiveWinding
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.SeparatingCurve
import Canon.Lemmas.TopManifold.CollarRestriction
import Canon.Manifold3.TorusDecomposition.Proofs.ThickDisc

/-!
# A disc missing a primitive curve

Let a knot on the surface of a handlebody of genus two be primitive, and let the surface off it
carry the group of the handlebody.  The knot does not separate, as some map to the circle winds
along it; two generators leave a map to the circle winding on a loop of the surface off the knot
which is null in the handlebody, as such maps have rank four; and the loop theorem turns the loop
into a thickened disc whose rim that map winds on, so the rim does not separate.

## Main results

* `FurtherProofs.LensRecognition.exists_winding_null_loop`: the loop;
* `FurtherProofs.LensRecognition.exists_nonseparating_disc_missing`: the disc.
-/

noncomputable section

open Set Metric Topology Bruschlinsky Manifold3 Module Surface
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.LensRecognition

open FloerLinks.Greene

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {H : Set M} {k : Knot.Link (𝓡 3) M 1}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The image of a knot is the range of its descent to the circle. -/
theorem carrier_eq_range_circleDescent (k : Knot.Link (𝓡 3) M 1) :
    k.carrier = range (Manifold.circleDescent (k 0)) := by
  rw [Manifold.range_circleDescent (k.periodic 0)]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => mem_iUnion.2 ⟨0, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rwa [Subsingleton.elim i 0] at hi

/-- **A loop off a primitive curve, null in the handlebody, with a winding on the surface.** -/
theorem exists_winding_null_loop (hH : IsSmoothHandlebody 2 H) (hk : ∀ t, k 0 t ∈ frontier H)
    (hprim : IsPrimitiveCurve H k) (hsub : frontier H \ k.carrier ⊆ H)
    (x : ↥(frontier H \ k.carrier))
    (hsurj : Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x)) :
    ∃ (p : Path x x) (ρ : C(frontier H, Circle)),
      (p.map (continuous_inclusion hsub)).Homotopic (Path.refl _) ∧
      ¬ (p.map ((ρ.comp ⟨Set.inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩ :
        C(↥(frontier H \ k.carrier), Circle)).continuous)).Homotopic (Path.refl _) := by
  obtain ⟨hh⟩ := hH.nonempty_homeomorph_frontier
  have hFH : frontier H ⊆ H := hH.isCompact.isClosed.frontier_subset
  have hXT : IsOfType (standard 2) 2 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  obtain ⟨hfin, -, hrank⟩ := hXT.finrank_H1
  have hM : ∀ z : standard 2, ∃ e : OpenPartialHomeomorph (standard 2) ℂ, z ∈ e.source :=
    fun z => ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) z).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph,
      mem_chart_source (EuclideanSpace ℝ (Fin 2)) z⟩
  have : LocallyPathConnectedSpace (standard 2) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  -- the knot as a circle of the standard surface
  have hmem : ∀ z, Manifold.circleDescent (k 0) z ∈ frontier H := fun z => hk _
  let γF : C(Circle, frontier H) := ⟨fun z => ⟨_, hmem z⟩,
    (Manifold.contMDiff_circleDescent (k.contMDiff 0)
      (k.periodic 0)).continuous.subtype_mk _⟩
  let cS : C(Circle, standard 2) := (hh : C(frontier H, standard 2)).comp γF
  have hcinj : Function.Injective cS := fun a b hab =>
    Manifold.injective_circleDescent (fun _ _ hst => (k.injective hst).2)
      (congrArg Subtype.val (hh.injective hab))
  have hcemb : IsEmbedding cS := (cS.continuous.isClosedEmbedding hcinj).isEmbedding
  have hrange : ∀ y : frontier H, hh y ∈ range cS ↔ (y : M) ∈ k.carrier := fun y => by
    rw [carrier_eq_range_circleDescent k]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val (hh.injective hz)⟩,
      fun ⟨z, hz⟩ => ⟨z, congrArg hh (Subtype.ext hz)⟩⟩
  -- it does not separate
  obtain ⟨u₀, hu₀⟩ := exists_degree_ne_zero_of_isPrimitiveCurve hH hprim
    (γ := (⟨Set.inclusion hFH, continuous_inclusion hFH⟩ : C(frontier H, H)).comp γF)
    fun t => Manifold.circleDescent_exp (k.periodic 0) t
  have hns : IsPreconnected (range cS)ᶜ := by
    by_contra hsep
    refine hu₀ ?_
    rw [← degree_eq_zero_of_not_isPreconnected_compl hcemb hsep ((u₀.comp
      ⟨Set.inclusion hFH, continuous_inclusion hFH⟩).comp (hh.symm : C(standard 2, frontier H)))]
    exact congrArg _ (ContinuousMap.ext fun z => by simp [cS])
  -- the surface off the knot
  let eS : ↥(frontier H \ k.carrier) ≃ₜ ↥(range cS)ᶜ :=
    { toFun := fun s => ⟨hh ⟨s.1, s.2.1⟩, fun h => s.2.2 ((hrange _).1 h)⟩
      invFun := fun z => ⟨(hh.symm z.1).1, (hh.symm z.1).2,
        fun h => z.2 ((hh.apply_symm_apply z.1) ▸ (hrange (hh.symm z.1)).2 h)⟩
      left_inv := fun s => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hopen : IsOpen (range cS)ᶜ := (isCompact_range cS.continuous).isClosed.isOpen_compl
  have hne : ((range cS)ᶜ).Nonempty := ⟨_, (eS x).2⟩
  have : PathConnectedSpace ↥(range cS)ᶜ := isPathConnected_iff_pathConnectedSpace.1
    (hopen.isConnected_iff_isPathConnected.1 ⟨hne, hns⟩)
  have : LocallyPathConnectedSpace ↥(range cS)ᶜ := hopen.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(frontier H \ k.carrier) :=
    eS.symm.surjective.pathConnectedSpace eS.symm.continuous
  have : LocallyPathConnectedSpace ↥(frontier H \ k.carrier) :=
    eS.isOpenEmbedding.locallyPathConnectedSpace
  let ψ : C(↥(frontier H \ k.carrier), standard 2) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range cS)ᶜ, standard 2)).comp
      (eS : C(↥(frontier H \ k.carrier), ↥(range cS)ᶜ))
  -- the two conditions and the map
  obtain ⟨e, he⟩ := exists_surjective_freeGroup_two hH (Set.inclusion hsub x)
  choose γ hγ using fun i : Fin 2 => hsurj (e (FreeGroup.of i))
  let A : H1 (standard 2) →ₗ[ℤ] Fin 2 → ℤ := LinearMap.pi fun i =>
    ((AddMonoidHom.eval (Additive.ofMul (Abelianization.of (γ i)))).comp
      (loopPairing x)).toIntLinearMap.comp (pullback ψ)
  obtain ⟨u, hA, hu⟩ := exists_not_isNull_restrict_compl hM (by simpa using hrank rfl) hcemb A
  set v := u.comp ψ with hv
  have hvnull : ¬ IsNull v := fun h => hu (by
    obtain ⟨F, hF⟩ := IsNull.comp h (eS.symm : C(↥(range cS)ᶜ, ↥(frontier H \ k.carrier)))
    exact ⟨F, fun z => by
      rw [← hF z]
      simp [v, ψ, ContinuousMap.restrict]⟩)
  obtain ⟨a, ha⟩ : ∃ a, loopDegree x v a ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hvnull (isNull_of_loopDegree_eq_one x (MonoidHom.ext hc))
  -- correct it to a loop null in the handlebody
  let L : FreeGroup (Fin 2) →* FundamentalGroup ↥(frontier H \ k.carrier) x := FreeGroup.lift γ
  have hL : (loopDegree x v).comp L = 1 := FreeGroup.ext_hom _ _ fun i => by
    refine Multiplicative.toAdd.injective ?_
    have := congrFun hA i
    simp [A, loopPairing_cls, loopDegree_apply, L, v] at this ⊢
    exact this
  obtain ⟨w, hw⟩ := he (FundamentalGroup.map
    (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x a)
  have hmapL : (FundamentalGroup.map
      (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x).comp
        L = e := FreeGroup.ext_hom _ _ fun i => by simp [L, hγ]
  set n := a * (L w)⁻¹
  have hn : FundamentalGroup.map
      (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x n
        = 1 := by
    rw [map_mul, map_inv, ← MonoidHom.comp_apply, hmapL, ← hw, mul_inv_cancel]
  have hdeg : loopDegree x v n ≠ 1 := by
    rw [map_mul, map_inv, ← MonoidHom.comp_apply, hL]
    simpa using ha
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath n)
  have hnp : n = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by rw [hp]
  refine ⟨p, u.comp (hh : C(frontier H, standard 2)), ?_, fun hnull => hdeg ?_⟩
  · rw [hnp] at hn
    exact Quotient.exact hn
  · rw [hnp, loopDegree_apply]
    refine (congrArg _ ?_).trans (map_one _)
    exact Quotient.sound hnull

open TopManifold unitInterval in
/-- A compact manifold is pushed into its interior: for a positive time no point is sent to the
boundary. -/
theorem exists_push_off_boundary {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (hX : IsTopologicalManifold n X) :
    ∃ G : C(X × I, X), (∀ x, G (x, 0) = x) ∧ ∀ x s, G (x, s) ∈ boundary n X → s = 0 := by
  obtain ⟨k, hk, hk0, hkb, hop⟩ := exists_boundaryCollar hX
  obtain ⟨G, hGk, hG⟩ := exists_collarPush_map hk hop
    ⟨fun p => p.1 ⊔ (⟨1 / 2, by norm_num, by norm_num⟩ : I) * p.2, by fun_prop⟩
    (fun s => sup_eq_left.2 le_one')
  refine ⟨G, fun x => ?_, fun x s hx => ?_⟩ <;> by_cases hxk : x ∈ range k
  · obtain ⟨⟨y, t⟩, rfl⟩ := hxk
    simp [hGk]
  · exact hG x hxk 0
  · obtain ⟨⟨y, t⟩, rfl⟩ := hxk
    rw [hGk] at hx
    exact (mul_eq_zero.1 (le_antisymm (le_sup_right.trans (hkb _ _ hx).le) nonneg')).resolve_left
      fun h => by simpa using congrArg Subtype.val h
  · rw [hG x hxk] at hx
    exact absurd ⟨(⟨x, hx⟩, 0), hk0 _⟩ hxk

/-- **A non-separating thickened disc missing a primitive curve.**  An open thickened disc misses
the knot, meets the handlebody in the solid cylinder and the surface in its round part; a map of
the surface to the circle winds on its middle rim. -/
theorem exists_nonseparating_disc_missing [CompactSpace M] (hH : IsSmoothHandlebody 2 H)
    (hk : ∀ t, k 0 t ∈ frontier H) (hprim : IsPrimitiveCurve H k)
    (hsurj : ∃ (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier)),
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x)) :
    ∃ (d : ℂ × ℝ → M) (ρ : C(frontier H, Circle)) (r : C(Circle, frontier H)),
      IsOpenEmbedding d ∧ Disjoint (range d) k.carrier ∧
      (∀ q, d q ∈ H ↔ ‖q.1‖ ≤ 1) ∧ (∀ q, d q ∈ frontier H ↔ ‖q.1‖ = 1) ∧
      (∀ z : Circle, (r z : M) = d ((z : ℂ), 0)) ∧ Circle.degree (ρ.comp r) ≠ 0 := by
  classical
  obtain ⟨hsub, x, hsurj⟩ := hsurj
  obtain ⟨p, ρ, hpH, hpρ⟩ := exists_winding_null_loop hH hk hprim hsub x hsurj
  obtain ⟨F₀, hF₀⟩ := Port.exists_disc_of_homotopic_refl hpH
  have hrim : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (F₀ ⟨z, sphere_subset_closedBall z.2⟩ : M) ∈ frontier H \ k.carrier := fun z => by
    obtain ⟨θ, rfl⟩ := Port.exists_rimLoop_eq z
    rw [hF₀]
    exact (p θ).2
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(frontier H \ k.carrier)) :=
    ⟨fun z => ⟨_, hrim z⟩, by fun_prop⟩
  have hR : ∀ θ, R (Port.rimLoop θ) = p θ := fun θ => Subtype.ext
    (show (F₀ _ : M) = p θ from congrArg Subtype.val (hF₀ θ))
  -- push the disc off the knot
  obtain ⟨e, he⟩ := hH.exists_homeomorph_handlebody
  have : SecondCountableTopology H := e.isEmbedding.secondCountableTopology
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  obtain ⟨G, hG0, hG⟩ := exists_push_off_boundary
    (TopManifold.isTopologicalManifold_of_forall_exists_chart
      (exists_halfSpaceChart_of_homeomorph_handlebody e))
  let s : EuclideanSpace ℝ (Fin 2) → I := fun q =>
    ⟨max 0 (1 - ‖q‖), le_max_left _ _, max_le zero_le_one (by linarith [norm_nonneg q])⟩
  let F₁ : EuclideanSpace ℝ (Fin 2) → M := fun q =>
    if h : q ∈ closedBall 0 1 then (G (F₀ ⟨q, h⟩, s q) : M) else (x : M)
  have hF₁ : ContinuousOn F₁ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (G.continuous.comp (F₀.continuous.prodMk
      (show Continuous fun q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => s q from
        (continuous_const.max (continuous_const.sub continuous_subtype_val.norm)).subtype_mk
          _)))).congr fun q => ?_
    show _ = F₁ q
    simp only [F₁, dif_pos q.2]
    rfl
  have hs : ∀ {q : EuclideanSpace ℝ (Fin 2)}, q ∈ closedBall 0 1 → (s q = 0 ↔ ‖q‖ = 1) := by
    intro q hq
    rw [mem_closedBall_zero_iff] at hq
    constructor
    · intro h
      have h' : max 0 (1 - ‖q‖) = 0 := congrArg Subtype.val h
      linarith [le_max_right 0 (1 - ‖q‖)]
    · intro h
      exact Subtype.ext (by simp [s, h])
  have hF₁R : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F₁ z = R z := fun z => by
    simp only [F₁, dif_pos (sphere_subset_closedBall z.2),
      (hs (sphere_subset_closedBall z.2)).2 (mem_sphere_zero_iff_norm.1 z.2), hG0]
    rfl
  have hF₁k : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F₁ q ∈ H ∧ F₁ q ∉ k.carrier := by
    intro q hq
    simp only [F₁, dif_pos hq]
    refine ⟨(G _).2, fun hkc => ?_⟩
    have hfr : (G (F₀ ⟨q, hq⟩, s q) : M) ∈ frontier H := by
      rw [carrier_eq_range_circleDescent k, Manifold.range_circleDescent (k.periodic 0)] at hkc
      obtain ⟨t, ht⟩ := hkc
      exact ht ▸ hk t
    have h0 := hG _ _ ((mem_boundary_iff_of_homeomorph_handlebody e _).2 ((he _).1 hfr))
    rw [h0, hG0] at hkc
    exact (hrim ⟨q, mem_sphere_zero_iff_norm.2 ((hs hq).1 h0)⟩).2 hkc
  -- the level and the map
  obtain ⟨W₀, A, hW₀, hHW, hA, hreg, hnonneg, hzero⟩ := exists_defining_function hH
  have hkc : IsClosed k.carrier := by
    rw [carrier_eq_range_circleDescent k]
    exact (isCompact_range (Manifold.contMDiff_circleDescent (k.contMDiff 0)
      (k.periodic 0)).continuous).isClosed
  set W := W₀ \ k.carrier
  let toS : C({y // y ∈ W ∧ A y = 0}, ↥(frontier H \ k.carrier)) :=
    ⟨fun y => ⟨y.1, (hzero _ y.2.1.1).1 y.2.2, y.2.1.2⟩, by fun_prop⟩
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∈ W ∧ A y = 0}) :=
    ⟨fun z => ⟨R z, ⟨hHW (hsub (R z).2), (R z).2.2⟩,
      (hzero _ (hHW (hsub (R z).2))).2 (R z).2.1⟩, by fun_prop⟩
  set v : C(↥(frontier H \ k.carrier), Circle) :=
    ρ.comp ⟨Set.inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩
  have hnull : ¬ ((v.comp toS).comp γ).Nullhomotopic := fun hn => hpρ <|
    Port.homotopic_refl_of_rim_nullhomotopic (γ := p.map v.continuous) hn fun θ => by
      show v (toS (γ (Port.rimLoop θ))) = v (p θ)
      rw [← hR θ]
      rfl
  obtain ⟨d, δ, hd, hdW, hd0, hdle, hδd, hδ⟩ := Canon.exists_thickDisc (hW₀.sdiff hkc)
    (hA.mono sdiff_subset) (fun y hy => hreg y hy.1) hF₁
    (fun q hq => ⟨⟨hHW (hF₁k q hq).1, (hF₁k q hq).2⟩,
      (hnonneg _ (hHW (hF₁k q hq).1)).2 (hF₁k q hq).1⟩) γ (fun z => (hF₁R z).symm)
    (v.comp toS) hnull
  have hdH : ∀ q, d q ∈ H ↔ ‖q.1‖ ≤ 1 := fun q =>
    ((hnonneg _ (hdW (mem_range_self q)).1).symm).trans (hdle q)
  exact ⟨d, ρ, ⟨fun z => ⟨δ z, (toS (δ z)).2.1⟩, by fun_prop⟩, hd,
    disjoint_left.2 fun y hy => (hdW hy).2, hdH,
    fun q => (hzero _ (hdW (mem_range_self q)).1).symm.trans (hd0 q), fun z => hδd z,
    fun h0 => hδ (Circle.degree_eq_zero_iff_nullhomotopic.1 h0)⟩

end FurtherProofs.LensRecognition
