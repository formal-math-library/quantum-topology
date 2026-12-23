/-
The map to the circle of a periodic domain extends over the manifold, up to a multiple.
-/
import Canon.Bridge.Proofs.Heegaard.Pointed
import Canon.Lemmas.FloerAnalysis.Diag.DomainCircleMap
import Canon.Lemmas.FloerAnalysis.Diag.HandlebodyCircleMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.CircleClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.Topology.BruschlinskyUnion
import Canon.Lemmas.Surface.ClosedCohomology

/-!
# The circle map of a periodic domain on the manifold

On the boundary surface of a handlebody of genus `g` the classes of maps to the circle that are
zero on disjoint circles bounding discs in the handlebody, `g` or more of which together do not
separate, have rank at most `g`, and those that come from the handlebody have rank `g`.  So some
multiple of such a class comes from the handlebody.  Of the `g + k - 1` circles of one kind of a
diagram with `k` basepoints, `g` together do not separate.  So a multiple of the map to the
circle of a periodic domain extends to the three-manifold.

## Main results

* `FloerAnalysis.Diag.exists_pow_extends_of_degree_eq_zero`,
  `FloerAnalysis.Diag.exists_pow_extends`: one side.
* `FloerAnalysis.Diag.exists_pow_extends_manifold`, `FloerAnalysis.Diag.exists_circleMap_manifold`:
  both sides.
-/

open Set Function Topology Metric Module
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Diag

open _root_.FloerAnalysis.Diag
open _root_.Bruschlinsky FurtherProofs.RationalSurgery.Bruschlinsky

variable {M : Type*} [TopologicalSpace M]

/-- A map to the circle on the boundary surface that has degree zero on disjoint attaching circles,
`g` or more of which together do not separate, has a positive power that extends over the
handlebody. -/
theorem exists_pow_extends_of_degree_eq_zero {g n m : ℕ} (hm : g ≤ m) (s : Fin m ↪ Fin n)
    {H S : Set M} (hSH : S ⊆ H)
    (e : H ≃ₜ Manifold3.handlebody g)
    (he : ∀ x : H, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] (o : Canon.ManifoldOrientation (𝓡 2) X) (j : X ≃ₜ S)
    {α : Fin n → Circle → M} (hαc : ∀ i, IsEmbedding (α i)) {f : Fin n → Circle → X}
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hfα : ∀ i, (fun x => (j x : M)) '' range (f i) = range (α i))
    (hd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i')))
    (hdisc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u)
    (hconn : IsPreconnected (S \ ⋃ i, range (α (s i))))
    (θ : C(↥S, Circle))
    (hθ : ∀ i (c : C(Circle, ↥S)), (∀ u, (c u : M) = α (s i) u) →
      Circle.degree (θ.comp c) = 0) :
    ∃ (N : ℕ) (Θ : C(↥H, Circle)), N ≠ 0 ∧
      ∀ x : S, Θ ⟨x, hSH x.2⟩ = θ x ^ N := by
  classical
  have : CompactSpace (Manifold3.handlebody g) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
  have : CompactSpace H := e.symm.compactSpace
  have : T2Space H := e.symm.t2Space
  let incl : C(↥S, ↥H) := ⟨inclusion hSH, continuous_inclusion hSH⟩
  -- the boundary surface
  have hSfr : Nonempty (↥S ≃ₜ frontier (Manifold3.handlebody g)) := by
    let k : ↥S → frontier (Manifold3.handlebody g) := fun x => ⟨_, (he (incl x)).1 x.2⟩
    let k' : frontier (Manifold3.handlebody g) → ↥S := fun y =>
      ⟨(e.symm ⟨y, (Manifold3.isClosed_handlebody g).frontier_subset y.2⟩ : M),
        (he _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
    exact ⟨{ toFun := k, invFun := k'
             left_inv := fun x => Subtype.ext (by simp [k, k', incl])
             right_inv := fun y => Subtype.ext (by simp [k, k', incl])
             continuous_toFun := by fun_prop
             continuous_invFun := by fun_prop }⟩
  obtain ⟨ψ⟩ := hSfr
  have hS : Surface.IsOfType ↥S g 0 0 := Surface.isOfType_of_homeomorph_standard
    (ψ.trans (Manifold3.nonempty_homeomorph_frontier_handlebody_standard g).some)
  obtain ⟨hfin, hrk⟩ := hS.finite_and_finrank_H1_of_closed
  have : CompactSpace ↥S := by
    have : CompactSpace (frontier (Manifold3.handlebody g)) := isCompact_iff_compactSpace.1
      ((Manifold3.isCompact_handlebody g).of_isClosed_subset isClosed_frontier
        (Manifold3.isClosed_handlebody g).frontier_subset)
    exact ψ.symm.compactSpace
  have hrange : ∀ i u, α i u ∈ (fun x => (j x : M)) '' range (f i) := fun i u => by
    rw [hfα]
    exact mem_range_self u
  choose pre hpre hprej using hrange
  have hαS : ∀ i u, α i u ∈ S := fun i u => hprej i u ▸ (j (pre i u)).2
  let a : Fin m → C(Circle, ↥S) := fun i =>
    ⟨fun u => ⟨α (s i) u, hαS (s i) u⟩, (hαc (s i)).continuous.subtype_mk _⟩
  let D : H1 ↥S →ₗ[ℤ] Fin m → ℤ := LinearMap.pi fun i => degree (a i)
  -- the classes of the handlebody die on the circles
  have hker : ∀ x : H1 ↥H, D (pullback incl x) = 0 := by
    intro x
    funext i
    obtain ⟨Fd, hFc, hFs, hFb⟩ := hdisc (s i)
    let disc : C(closedBall (0 : ℂ) 1, ↥H) :=
      ⟨fun z => ⟨Fd z, hFs (mem_range_self z)⟩, hFc.subtype_mk _⟩
    let bd : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
        continuous_subtype_val.subtype_mk _⟩
    have hcomp : incl.comp (a i) = disc.comp bd :=
      ContinuousMap.ext fun u => Subtype.ext (hFb (bd u) u rfl).symm
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    show degree (a i) (pullback incl x) = 0
    rw [degree_pullback, hcomp, ← degree_pullback, eq_zero_of_contractibleSpace (pullback disc x),
      map_zero]
  -- the circles are independent
  have hjf : Pairwise fun i i' => Disjoint (range (f i)) (range (f i')) := fun i i' h => by
    refine (disjoint_image_iff (f := fun x => (j x : M))
      (Subtype.val_injective.comp j.injective)).1 ?_
    rw [hfα, hfα]
    exact hd h
  have hfconn : IsPreconnected (⋃ i, range (f (s i)))ᶜ := by
    have hinj : Injective fun x => (j x : M) := Subtype.val_injective.comp j.injective
    have hind : IsInducing fun x => (j x : M) :=
      (IsEmbedding.subtypeVal.comp j.isEmbedding).isInducing
    refine (hind.isPreconnected_image).1 ?_
    have heq : (fun x => (j x : M)) '' (⋃ i, range (f (s i)))ᶜ = S \ ⋃ i, range (α (s i)) := by
      rw [image_compl_eq_range_sdiff_image hinj, image_iUnion]
      congr 1
      · exact (j.surjective.range_comp (Subtype.val : S → M)).trans Subtype.range_coe
      · exact iUnion_congr fun i => hfα (s i)
    rwa [heq]
  have hdual : ∀ i, ∃ v : H1 ↥S, (∀ i', i' ≠ i → D v i' = 0) ∧ D v i ≠ 0 := by
    intro i
    obtain ⟨u, hu, hone⟩ := exists_circleMap_degree_eq_one o (f := fun i => f (s i))
      (fun i => hf (s i)) (hjf.comp_of_injective s.injective) hfconn i
    refine ⟨cls (u.comp (j.symm : C(↥S, X))), fun i' hne => ?_, fun h => ?_⟩
    · show degree (a i') (cls _) = 0
      rw [degree_cls]
      refine isNull_iff_degree_eq_zero.1 ?_
      have : (u.comp (j.symm : C(↥S, X))).comp (a i') = 1 := ContinuousMap.ext fun z => by
        obtain ⟨w, hw⟩ := hpre (s i') z
        have : j.symm (a i' z) = f (s i') w := by
          rw [j.symm_apply_eq, hw]
          exact Subtype.ext (hprej (s i') z).symm
        show u (j.symm (a i' z)) = 1
        rw [this]
        exact hu i' hne w
      rw [this]
      exact isNull_one
    · have hnull : IsNull ((u.comp (j.symm : C(↥S, X))).comp (a i)) :=
        isNull_iff_degree_eq_zero.2 h
      have hk : ∀ z, ∃ w, α (s i) w = j (f (s i) z) := fun z => by
        have : (j (f (s i) z) : M) ∈ range (α (s i)) :=
          hfα (s i) ▸ mem_image_of_mem _ (mem_range_self z)
        exact this
      choose k hk' using hk
      have hkc : Continuous k := by
        rw [(hαc (s i)).continuous_iff,
          show α (s i) ∘ k = fun z => (j (f (s i) z) : M) from funext hk']
        exact continuous_subtype_val.comp (j.continuous.comp (hf (s i)).isEmbedding.continuous)
      have h2 := hnull.comp ⟨k, hkc⟩
      have e2 : ((u.comp (j.symm : C(↥S, X))).comp (a i)).comp ⟨k, hkc⟩ =
          u.comp ⟨f (s i), (hf (s i)).isEmbedding.continuous⟩ := ContinuousMap.ext fun z => by
        show u (j.symm (a i (k z))) = u (f (s i) z)
        rw [show a i (k z) = j (f (s i) z) from Subtype.ext (hk' z), j.symm_apply_apply]
      rw [e2, isNull_iff_degree_eq_zero] at h2
      exact one_ne_zero (hone.symm.trans h2)
  choose v hv0 hv1 using hdual
  have hvind : LinearIndependent ℤ fun i => (⟨D (v i), LinearMap.mem_range_self D _⟩ :
      LinearMap.range D) := by
    refine LinearIndependent.of_comp (LinearMap.range D).subtype ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, comp_apply, Submodule.subtype_apply,
      Pi.zero_apply] at h
    rw [Finset.sum_eq_single i (fun i' _ hne => by rw [hv0 i' i hne.symm, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h
    exact (mul_eq_zero.1 h).resolve_right (hv1 i)
  have hker_le : finrank ℤ (LinearMap.ker D) ≤ g := by
    have h1 := hvind.fintype_card_le_finrank
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker D)
    rw [(LinearMap.quotKerEquivRange D).finrank_eq, hrk] at h2
    rw [Fintype.card_fin] at h1
    omega
  -- the classes of the handlebody are independent
  obtain ⟨u, γ, hγ⟩ := exists_restricted_circleMaps hSH e he
  have hθker : D (cls θ) = 0 := funext fun i =>
    (degree_cls (a i) θ).trans (hθ i (a i) fun _ => rfl)
  -- the dependence
  let fam : Option (Fin g) → LinearMap.ker D := fun o' => o'.elim ⟨cls θ, hθker⟩
    fun i => ⟨pullback incl (cls (u i)), hker _⟩
  have hdep : ¬ LinearIndependent ℤ fam := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_option, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc0, hne⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hc0' : c none • cls θ + ∑ i, c (some i) • pullback incl (cls (u i)) = 0 := by
    have h := congrArg Subtype.val hc0
    rw [Fintype.sum_option, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum] at h
    exact h
  have hcne : c none ≠ 0 := by
    intro h0
    rw [h0, zero_zsmul, zero_add] at hc0'
    have hall : ∀ i, c (some i) = 0 := fun i => by
      have h := congrArg (degree (γ i)) hc0'
      rw [map_sum, map_zero] at h
      simp only [map_zsmul, pullback_cls, degree_cls, incl, hγ, smul_eq_mul, mul_ite, mul_one,
        mul_zero] at h
      simpa using h
    obtain ⟨o', ho'⟩ := hne
    cases o' with
    | none => exact ho' h0
    | some i => exact ho' (hall i)
  set x₀ : H1 ↥H := -(c none).sign • ∑ i, c (some i) • cls (u i)
  have hx₀ : pullback incl x₀ = (c none).natAbs • cls θ := by
    have hs : ∑ i, c (some i) • pullback incl (cls (u i)) = -(c none • cls θ) :=
      eq_neg_of_add_eq_zero_right hc0'
    simp only [x₀, map_zsmul, map_sum]
    rw [hs, zsmul_neg, neg_zsmul, neg_neg, ← mul_zsmul, Int.sign_mul_self_eq_natAbs, natCast_zsmul]
  obtain ⟨Θ₀, hΘ₀⟩ := cls_surjective x₀
  rw [← hΘ₀, pullback_cls] at hx₀
  have hnull : IsNull (θ ^ (c none).natAbs / Θ₀.comp incl) := by
    rw [← cls_eq_cls_iff, hx₀]
    rfl
  obtain ⟨L, hL⟩ := hnull
  have hincl : IsClosedEmbedding (incl : ↥S → ↥H) :=
    incl.continuous.isClosedEmbedding (inclusion_injective hSH)
  obtain ⟨L', hL'⟩ := ContinuousMap.exists_extension hincl L
  refine ⟨(c none).natAbs, ⟨fun x => Θ₀ x * Circle.exp (L' x), Θ₀.continuous.mul
    (Circle.exp.continuous.comp L'.continuous)⟩, Int.natAbs_ne_zero.2 hcne, fun x => ?_⟩
  have h1 := hL x
  rw [ContinuousMap.div_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    div_eq_iff_eq_mul] at h1
  have h2 : L' (incl x) = L x := congrArg (fun k : C(↥S, ℝ) => k x) hL'
  show Θ₀ (incl x) * Circle.exp (L' (incl x)) = _
  rw [h2, h1, mul_comm]

/-- A map to the circle on the boundary surface that has a logarithm off disjoint attaching
circles, `g` or more of which together do not separate, has a positive power that extends over the
handlebody. -/
theorem exists_pow_extends {g n m : ℕ} (hm : g ≤ m) (s : Fin m ↪ Fin n)
    {H S : Set M} (hSH : S ⊆ H)
    (e : H ≃ₜ Manifold3.handlebody g)
    (he : ∀ x : H, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] (o : Canon.ManifoldOrientation (𝓡 2) X) (j : X ≃ₜ S)
    {α : Fin n → Circle → M} (hαc : ∀ i, IsEmbedding (α i)) {f : Fin n → Circle → X}
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hfα : ∀ i, (fun x => (j x : M)) '' range (f i) = range (α i))
    (hd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i')))
    (hdisc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u)
    (hconn : IsPreconnected (S \ ⋃ i, range (α (s i))))
    (θ : C(↥S, Circle)) (F : S → ℝ) (hF : ContinuousOn F {x | (x : M) ∉ ⋃ i, range (α i)})
    (hθF : ∀ x : S, (x : M) ∉ ⋃ i, range (α i) → θ x = Circle.exp (2 * π * F x)) :
    ∃ (N : ℕ) (Θ : C(↥H, Circle)), N ≠ 0 ∧
      ∀ x : S, Θ ⟨x, hSH x.2⟩ = θ x ^ N := by
  classical
  refine exists_pow_extends_of_degree_eq_zero hm s hSH e he o j hαc hf hfα hd hdisc hconn θ
    fun i a hai => ?_
  have hjf : Pairwise fun i i' => Disjoint (range (f i)) (range (f i')) := fun i i' h => by
    refine (disjoint_image_iff (f := fun x => (j x : M))
      (Subtype.val_injective.comp j.injective)).1 ?_
    rw [hfα, hfα]
    exact hd h
  let c : C(Circle, X) := (j.symm : C(↥S, X)).comp a
  have hc : range c ⊆ range (f (s i)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, ⟨w, hw⟩, hx⟩ : α (s i) z ∈ (fun x => (j x : M)) '' range (f (s i)) := by
      rw [hfα]
      exact mem_range_self z
    refine ⟨w, ?_⟩
    show f (s i) w = j.symm (a z)
    rw [eq_comm, j.symm_apply_eq, hw]
    exact Subtype.ext ((hai z).trans hx.symm)
  obtain ⟨c', hh, hoff⟩ := exists_pushedOff o hf hjf (s i) c hc
  have hh' : a.Homotopic ((j : C(X, ↥S)).comp c') := by
    have := (ContinuousMap.Homotopic.refl (j : C(X, ↥S))).comp hh
    have e3 : (j : C(X, ↥S)).comp c = a := ContinuousMap.ext fun z => j.apply_symm_apply _
    rwa [e3] at this
  rw [← degree_cls, degree_eq_of_homotopic hh', degree_cls]
  refine isNull_iff_degree_eq_zero.1 ?_
  have hoff' : ∀ z, (j (c' z) : M) ∉ ⋃ i, range (α i) := fun z h => hoff z <| by
    obtain ⟨i', hi'⟩ := mem_iUnion.1 h
    rw [← hfα i', Function.Injective.mem_set_image
      (f := fun x => (j x : M)) (Subtype.val_injective.comp j.injective)] at hi'
    exact mem_iUnion.2 ⟨i', hi'⟩
  exact ⟨⟨fun z => 2 * π * F (j (c' z)), continuous_const.mul
    (hF.comp_continuous (j.continuous.comp c'.continuous) hoff')⟩, fun z => hθF _ (hoff' z)⟩

/-- A multiple of the map to the circle of a periodic domain of a pointed diagram extends to the
manifold: the map on the surface, with its real lifts, and the extension. -/
theorem exists_pow_extends_manifold [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) {b : Set M} {φ : M → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
      b φ) :
    ∃ (N : ℕ) (Θ : C(M, Circle)) (θ : C(↥(H₁ ∩ H₂), Circle)) (F G : ↥(H₁ ∩ H₂) → ℝ), N ≠ 0 ∧
      (∀ x : ↥(H₁ ∩ H₂), Θ x = θ x ^ N) ∧
      ContinuousOn F {x | (x : M) ∉ Manifold3.circleSet α} ∧
      ContinuousOn G {x | (x : M) ∉ Manifold3.circleSet β} ∧
      (∀ x : ↥(H₁ ∩ H₂), (x : M) ∉ Manifold3.circleSet α → θ x = Circle.exp (2 * π * F x)) ∧
      (∀ x : ↥(H₁ ∩ H₂), (x : M) ∉ Manifold3.circleSet β → θ x = Circle.exp (2 * π * G x)) ∧
      ∀ x : ↥(H₁ ∩ H₂), (x : M) ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β →
        F x - G x = φ x := by
  have hsp := h.isHeegaardSplitting
  obtain ⟨e⟩ := hsp.nonempty_homeomorph_inter
  let ι : frontier (Manifold3.handlebody g) → M := fun x => (e.symm x : M)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hr : range ι = H₁ ∩ H₂ := by
    rw [show ι = Subtype.val ∘ e.symm from rfl, range_comp, e.symm.surjective.range_eq,
      image_univ, Subtype.range_coe]
  have hcc : ∀ (A : Set (frontier (Manifold3.handlebody g)))
      (x y : frontier (Manifold3.handlebody g)), x ∈ A →
      ι y ∈ connectedComponentIn (ι '' A) (ι x) → y ∈ connectedComponentIn A x := by
    intro A x y hx hy
    have hsub : connectedComponentIn (ι '' A) (ι x) ⊆ ι '' A := connectedComponentIn_subset _ _
    have hC : IsPreconnected (ι ⁻¹' connectedComponentIn (ι '' A) (ι x)) := by
      refine (hι.isInducing.isPreconnected_image).1 ?_
      rw [image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
      exact isPreconnected_connectedComponentIn
    exact hC.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem ι hx))
      (fun z hz => hι.injective.mem_set_image.1 (hsub hz)) hy
  have : CompactSpace (frontier (Manifold3.handlebody g)) := isCompact_iff_compactSpace.1
    ((Manifold3.isCompact_handlebody g).of_isClosed_subset isClosed_frontier
      (Manifold3.isClosed_handlebody g).frontier_subset)
  have hX : Canon.IsSurfaceOfType g 0 (frontier (Manifold3.handlebody g)) := by
    obtain ⟨ψ⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard g
    exact (Surface.isSurfaceOfType_standard g).of_homeomorph ψ.symm
  have hpull : ∀ {γ : Circle → M}, IsEmbedding γ → range γ ⊆ H₁ ∩ H₂ →
      ∃ a : Circle → frontier (Manifold3.handlebody g), IsEmbedding a ∧ ι ∘ a = γ := by
    intro γ hγ hs
    choose a ha using fun u => (hr ▸ hs (mem_range_self u) : γ u ∈ range ι)
    have he : ι ∘ a = γ := funext ha
    refine ⟨a, IsEmbedding.of_comp ?_ hι.continuous (he ▸ hγ), he⟩
    rw [hι.continuous_iff, he]
    exact hγ.continuous
  choose a hae ha using fun i => hpull (h.lower_isEmbedding i) (h.lower_subset i)
  choose a' ha'e ha' using fun i => hpull (h.upper_isEmbedding i) (h.upper_subset i)
  have hA : ∀ i, range (α i) = ι '' range (a i) := fun i => by rw [← range_comp, ha]
  have hB : ∀ i, range (β i) = ι '' range (a' i) := fun i => by rw [← range_comp, ha']
  have hcsA : Manifold3.circleSet α = ι '' ⋃ i, range (a i) := by
    rw [image_iUnion]; exact iUnion_congr hA
  have hcsB : Manifold3.circleSet β = ι '' ⋃ i, range (a' i) := by
    rw [image_iUnion]; exact iUnion_congr hB
  have hdis : ∀ {γ : Fin (g + k - 1) → Circle → M} {c}, (∀ i, range (γ i) = ι '' range (c i)) →
      Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) →
      Pairwise fun i i' =>
        Disjoint (range ((c : Fin (g + k - 1) → Circle → _) i)) (range (c i')) :=
    fun {γ c} hc hγ i i' hij => (disjoint_image_iff hι.injective).1
      (hc i ▸ hc i' ▸ hγ hij)
  choose v hv using fun i => (hr ▸ (h.basepoint_mem i).1 : w i ∈ range ι)
  obtain ⟨_, _, o, hsa, hsb, -⟩ := Bridge.exists_smooth_curveSystem hX a a' v hae ha'e
    (hdis hA h.lower_disjoint) (hdis hB h.upper_disjoint) fun p hp => by
      obtain ⟨c, hc⟩ := h.transverse (ι p) ⟨hcsA ▸ mem_image_of_mem ι hp.1,
        hcsB ▸ mem_image_of_mem ι hp.2⟩
      rw [hcsA, hcsB] at hc
      exact Bridge.exists_chart_of_isCrossingChart hι hr hc
  choose fa hfa hfar using hsa
  choose fb hfb hfbr using hsb
  have : LocallyConnectedSpace (frontier (Manifold3.handlebody g)) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyConnectedSpace ↥(H₁ ∩ H₂) := e.isOpenEmbedding.locallyConnectedSpace
  have : CompactSpace ↥(H₁ ∩ H₂) := e.symm.compactSpace
  have hclA : IsClosed (Manifold3.circleSet α) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (h.lower_isEmbedding i).continuous).isClosed
  have hclB : IsClosed (Manifold3.circleSet β) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (h.upper_isEmbedding i).continuous).isClosed
  obtain ⟨θ, F, G, hF, hG, hθF, hθG, hFG⟩ :=
    exists_circleMap_of_isPeriodicDomain hclA hclB h.transverse hφ
  have : ConnectedSpace (frontier (Manifold3.handlebody g)) := hX.connectedSpace
  have hfam : ∀ (γ : Fin (g + k - 1) → Circle → M)
      (c : Fin (g + k - 1) → Circle → frontier (Manifold3.handlebody g)),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c i)) →
      (∀ i, ι '' range (c i) = range (γ i)) →
      Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) →
      (∀ x ∈ (H₁ ∩ H₂) \ Manifold3.circleSet γ,
        ∃! i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet γ) x) →
      ∃ (m : ℕ) (s : Fin m ↪ Fin (g + k - 1)), g ≤ m ∧
        IsPreconnected ((H₁ ∩ H₂) \ ⋃ i, range (γ (s i))) := by
    intro γ c hc hcγ hγd hcomp
    classical
    have hset : Manifold3.circleSet γ = ι '' ⋃ i, range (c i) := by
      rw [image_iUnion]
      exact iUnion_congr fun i => (hcγ i).symm
    obtain ⟨J, hJ, hcard⟩ := exists_finset_circles_isPreconnected_compl o hc
      (hdis (fun i => (hcγ i).symm) hγd) (Finset.univ.image v)
      fun x hx => by
        have hxS : ι x ∈ (H₁ ∩ H₂) \ Manifold3.circleSet γ :=
          ⟨hr ▸ mem_range_self x, by rwa [hset, hι.injective.mem_set_image]⟩
        obtain ⟨i, hi, -⟩ := hcomp _ hxS
        refine ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), ?_⟩
        rw [← hr, hset, ← image_compl_eq_range_sdiff_image hι.injective, ← hv i] at hi
        exact hcc _ _ _ hx hi
    have hW : (Finset.univ.image v).card ≤ k :=
      Finset.card_image_le.trans (Finset.card_univ.trans (Fintype.card_fin k)).le
    refine ⟨J.card, (J.orderEmbOfFin rfl).toEmbedding, by omega, ?_⟩
    have hU : (⋃ i, range (γ (J.orderEmbOfFin rfl i))) = ι '' ⋃ i ∈ J, range (c i) := by
      rw [image_iUnion₂, show (⋃ i ∈ J, ι '' range (c i)) = ⋃ i ∈ (J : Set _), range (γ i) from
        iUnion₂_congr fun i _ => hcγ i, ← Finset.range_orderEmbOfFin J rfl, biUnion_range]
    show IsPreconnected ((H₁ ∩ H₂) \ ⋃ i, range (γ (J.orderEmbOfFin rfl i)))
    rw [hU, ← hr, ← image_compl_eq_range_sdiff_image hι.injective]
    exact hJ.image _ hι.continuous.continuousOn
  obtain ⟨e₁, he₁⟩ := hsp.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := hsp.exists_homeomorph_snd
  obtain ⟨m₁, s₁, hm₁, hs₁⟩ := hfam α fa hfa (fun i => by rw [hfar]; exact (hA i).symm)
    h.lower_disjoint h.lower_component
  obtain ⟨m₂, s₂, hm₂, hs₂⟩ := hfam β fb hfb (fun i => by rw [hfbr]; exact (hB i).symm)
    h.upper_disjoint h.upper_component
  obtain ⟨N₁, Θ₁, hN₁, hΘ₁⟩ := exists_pow_extends hm₁ s₁
    (inter_subset_left : H₁ ∩ H₂ ⊆ H₁) e₁ (fun x => (and_iff_right x.2).trans (he₁ x)) o e.symm
    h.lower_isEmbedding hfa (fun i => by rw [hfar]; exact (hA i).symm) h.lower_disjoint
    (fun i => (h.lower_bounds i).imp fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩)
    hs₁ θ F hF hθF
  obtain ⟨N₂, Θ₂, hN₂, hΘ₂⟩ := exists_pow_extends hm₂ s₂
    (inter_subset_right : H₁ ∩ H₂ ⊆ H₂) e₂ (fun x => (and_iff_left x.2).trans (he₂ x)) o e.symm
    h.upper_isEmbedding hfb (fun i => by rw [hfbr]; exact (hB i).symm) h.upper_disjoint
    (fun i => (h.upper_bounds i).imp fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩)
    hs₂ θ G hG hθG
  have hagree : ∀ (x : M) (h₁ : x ∈ H₁) (h₂ : x ∈ H₂),
      (Θ₁ ^ N₂) ⟨x, h₁⟩ = (Θ₂ ^ N₁) ⟨x, h₂⟩ := fun x h₁ h₂ => by
    rw [ContinuousMap.pow_apply, ContinuousMap.pow_apply, hΘ₁ ⟨x, h₁, h₂⟩, hΘ₂ ⟨x, h₁, h₂⟩,
      ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨Θ, hΘ, -⟩ :=
    exists_continuousMap_union hsp.isClosed_fst hsp.isClosed_snd (Θ₁ ^ N₂) (Θ₂ ^ N₁) hagree
  have hmem : ∀ x, x ∈ H₁ ∪ H₂ := fun x => hsp.union_eq_univ ▸ mem_univ x
  let Θ' : C(M, Circle) := Θ.comp ⟨fun x => ⟨x, hmem x⟩, continuous_id.subtype_mk _⟩
  have hval : ∀ x : ↥(H₁ ∩ H₂), Θ' x = θ x ^ (N₁ * N₂) := fun x => by
    show Θ ⟨(x : M), _⟩ = _
    rw [show (⟨(x : M), hmem x⟩ : ↥(H₁ ∪ H₂)) =
        inclusion subset_union_left (⟨x, x.2.1⟩ : ↥H₁) from rfl,
      hΘ, ContinuousMap.pow_apply, hΘ₁ x, ← pow_mul]
  exact ⟨N₁ * N₂, Θ', θ, F, G, mul_ne_zero hN₁ hN₂, hval, hF, hG, hθF, hθG, hFG⟩

/-- A multiple of the map to the circle of a periodic domain of a pointed diagram extends to the
manifold. -/
theorem exists_circleMap_manifold [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) {b : Set M} {φ : M → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
      b φ) :
    ∃ (N : ℕ) (Θ : C(M, Circle)) (F G : ↥(H₁ ∩ H₂) → ℝ), N ≠ 0 ∧
      ContinuousOn F {x | (x : M) ∉ Manifold3.circleSet α} ∧
      ContinuousOn G {x | (x : M) ∉ Manifold3.circleSet β} ∧
      (∀ x : ↥(H₁ ∩ H₂), (x : M) ∉ Manifold3.circleSet α →
        Θ x = Circle.exp (2 * π * (N * F x))) ∧
      (∀ x : ↥(H₁ ∩ H₂), (x : M) ∉ Manifold3.circleSet β →
        Θ x = Circle.exp (2 * π * (N * G x))) ∧
      ∀ x : ↥(H₁ ∩ H₂), (x : M) ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β →
        F x - G x = φ x := by
  obtain ⟨N, Θ, θ, F, G, hN, hΘ, hF, hG, hθF, hθG, hFG⟩ := exists_pow_extends_manifold h hφ
  refine ⟨N, Θ, F, G, hN, hF, hG, fun x hx => ?_, fun x hx => ?_, hFG⟩
  · rw [hΘ, hθF x hx, ← Circle.exp_nsmul, nsmul_eq_mul]
    ring_nf
  · rw [hΘ, hθG x hx, ← Circle.exp_nsmul, nsmul_eq_mul]
    ring_nf

end FurtherProofs.RationalSurgery.FloerAnalysis.Diag
