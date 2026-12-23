/-
The sphere bounds the three-torus without a ball.
-/
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.Bordism.SignatureBallHom
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The punctured three-torus as a bounding 3-manifold of the sphere

A closed oriented 3-manifold without an open ball is a bordism from the empty surface to the
sphere.  For a ball in the three-torus which misses a circle on which a coordinate has degree one,
the rest is not contractible.  So a sphere bounds other manifolds than the ball.

## Main results

* `FurtherTheory.SignatureCircle.exists_bordism_compl_ball`: a manifold without a ball.
* `FurtherTheory.SignatureCircle.isPreconnected_compl_image_ball`: it is connected.
* `FurtherTheory.SignatureCircle.exists_twoBordism_sphere_not_contractible`: the sphere bounds a
  connected manifold which is not contractible.
* `FurtherTheory.SignatureCircle.exists_discHom_not_contractible`: a disc closed up to a sphere,
  with that manifold.
-/

open BordismB BordismB.ClosedOrientedManifold Set Function Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.SignatureCircle

/-- **A closed 3-manifold without a ball.**  The complement of the open unit ball in an embedded
three-space is a bordism from the empty surface to the sphere. -/
theorem exists_bordism_compl_ball (M : ClosedOrientedManifold 3)
    {i : EuclideanSpace ℝ (Fin 3) → M.carrier} (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i)
    (hinj : Injective i) :
    ∃ (W : BordismB (empty 2) (ClosedOrientedManifold.sphere 2)) (j : W.carrier → M.carrier),
      Continuous j ∧ Injective j ∧ range j = (i '' ball 0 1)ᶜ := by
  let L : ClosedOrientedManifold 2 := ClosedOrientedManifold.sphere 2
  let β : ℝ × L.carrier → M.carrier := fun p => i (radial p)
  have hne : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → -1 < p.1 ∧ ‖radial p‖ = 1 + p.1 :=
    fun p hp => by
    have h1 : -1 < p.1 := by linarith [(abs_lt.1 hp).1]
    exact ⟨h1, norm_radial h1⟩
  have hβ : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β p := fun p hp =>
    (isLocalDiffeomorphAt_radial (hne p hp).1).comp (𝓡 3) M.carrier (hi _)
  have hinjβ : InjOn β {p | |p.1| < 1 / 2} := by
    intro p hp q hq he
    have e : radial p = radial q := hinj he
    have e1 : p.1 = q.1 := by
      have h := congrArg norm e
      rw [(hne p hp).2, (hne q hq).2] at h
      linarith
    refine Prod.ext e1 (Subtype.ext ?_)
    unfold radial at e
    rw [e1] at e
    exact smul_right_injective _ (ne_of_gt (by linarith [(hne q hq).1])) e
  have hP : IsClosed (i '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hi.contMDiff.continuous).isClosed
  have hQ : IsClosed (i '' ball 0 1)ᶜ := (hi.isOpenMap _ isOpen_ball).isClosed_compl
  have hPQ : i '' closedBall 0 1 ∪ (i '' ball 0 1)ᶜ = univ := eq_univ_of_forall fun y =>
    (em (y ∈ i '' ball 0 1)).imp (fun h => image_mono ball_subset_closedBall h) id
  have hsP : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → (β p ∈ i '' closedBall 0 1 ↔ p.1 ≤ 0) :=
    fun p hp => by
    rw [hinj.mem_set_image, mem_closedBall_zero_iff, (hne p hp).2]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hsQ : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → (β p ∈ (i '' ball 0 1)ᶜ ↔ 0 ≤ p.1) :=
    fun p hp => by
    rw [mem_compl_iff, hinj.mem_set_image, mem_ball_zero_iff, not_lt, (hne p hp).2]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hm : i '' closedBall 0 1 ∩ (i '' ball 0 1)ᶜ ⊆ β '' {p | p.1 = 0} := by
    rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    rw [mem_compl_iff, hinj.mem_set_image, mem_ball_zero_iff, not_lt] at hx'
    refine ⟨(0, ⟨x, mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 hx) hx')⟩), rfl, congrArg i ?_⟩
    simp [radial]
  have hU : IsPreconnected {p : ℝ × L.carrier | |p.1| < 1 / 2} := by
    have h : {p : ℝ × L.carrier | |p.1| < 1 / 2} = Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ univ := by
      ext p
      simp [abs_lt]
    have : PreconnectedSpace L.carrier :=
      isPreconnected_iff_preconnectedSpace.1
        (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one).isPreconnected
    rw [h]
    exact isPreconnected_Ioo.prod isPreconnected_univ
  rcases (lineOrientation.prod L.orientation).forall_preservesAt_or_forall_neg
      M.orientation (f := β) (n := ∞) (by simp) hU hβ with ho | ho
  · obtain ⟨-, W, -, j, -, h, -⟩ := exists_outgoingRegions_isGluing M L β one_half_pos hβ hinjβ
      ho hP hQ hPQ hsP hsQ hm
    exact ⟨W, j, h.continuous, h.injective, h.range_eq⟩
  · obtain ⟨-, W, -, j, -, h, -⟩ := exists_outgoingRegions_isGluing M.reverse L β one_half_pos hβ
      hinjβ ho hP hQ hPQ hsP hsQ hm
    exact ⟨W, j, h.continuous, h.injective, h.range_eq⟩

/-- A connected space stays connected without a ball, as the sphere around it is connected. -/
theorem isPreconnected_compl_image_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] {i : EuclideanSpace ℝ (Fin 3) → X} (hi : IsOpenMap i)
    (hc : Continuous i) (hinj : Injective i) : IsPreconnected (i '' ball 0 1)ᶜ := by
  have hQ : IsClosed (i '' ball 0 1)ᶜ := (hi _ isOpen_ball).isClosed_compl
  have hB : IsClosed (i '' closedBall 0 1) := ((isCompact_closedBall _ _).image hc).isClosed
  have hS : IsPreconnected (i '' sphere 0 1) :=
    ((isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one).isPreconnected).image
      _ hc.continuousOn
  have hmeet : ∀ y ∈ i '' closedBall 0 1, y ∈ (i '' ball 0 1)ᶜ → y ∈ i '' sphere 0 1 := by
    rintro _ ⟨x, hx, rfl⟩ hx'
    rw [mem_compl_iff, hinj.mem_set_image, mem_ball_zero_iff, not_lt] at hx'
    exact mem_image_of_mem i
      (mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx) hx'))
  have hSQ : i '' sphere 0 1 ⊆ (i '' ball 0 1)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_compl_iff, hinj.mem_set_image, mem_ball_zero_iff, not_lt]
    exact (mem_sphere_zero_iff_norm.1 hx).ge
  -- a closed part which misses the sphere is empty
  have key : ∀ t t' : Set X, IsClosed t → IsClosed t' → (i '' ball 0 1)ᶜ ⊆ t ∪ t' →
      ¬ ((i '' ball 0 1)ᶜ ∩ (t ∩ t')).Nonempty → ¬ (i '' sphere 0 1 ∩ t').Nonempty →
      ¬ ((i '' ball 0 1)ᶜ ∩ t').Nonempty := fun t t' ht ht' hsub hd hs hne => by
    have hcov : (univ : Set X) ⊆
        ((i '' ball 0 1)ᶜ ∩ t ∪ i '' closedBall 0 1) ∪ ((i '' ball 0 1)ᶜ ∩ t') := fun y _ => by
      by_cases hy : y ∈ i '' ball 0 1
      · exact Or.inl (Or.inr (image_mono ball_subset_closedBall hy))
      · exact (hsub hy).imp (fun h => Or.inl ⟨hy, h⟩) fun h => ⟨hy, h⟩
    obtain ⟨y, -, hy | hy, hy'⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _
      ((hQ.inter ht).union hB) (hQ.inter ht') hcov
      ⟨i 0, mem_univ _, Or.inr ⟨0, by simp, rfl⟩⟩ (hne.imp fun y hy => ⟨mem_univ _, hy⟩)
    · exact hd ⟨y, hy.1, hy.2, hy'.2⟩
    · exact hs ⟨y, hmeet y hy hy'.1, hy'.2⟩
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hsub h h' => by_contra fun hd => ?_
  by_cases hs : (i '' sphere 0 1 ∩ t').Nonempty
  · refine key t' t ht' ht (by rwa [union_comm]) (by rwa [inter_comm t']) (fun hs' => hd ?_) h
    exact (isPreconnected_closed_iff.1 hS t t' ht ht' (hSQ.trans hsub) hs' hs).mono
      (inter_subset_inter_left _ hSQ)
  · exact key t t' ht ht' hsub hd hs h'

/-- **The sphere bounds another manifold than the ball**: the three-torus without a ball. -/
theorem exists_twoBordism_sphere_not_contractible :
    ∃ V : TwoBordism (emptyBordism (empty 1) (empty 1)) (BordismB.sphere 1),
      ConnectedSpace V.carrier ∧ ¬ ContractibleSpace V.carrier := by
  let M : ClosedOrientedManifold 3 := ⟨FlatTorus 3, FlatTorus.orientation 3⟩
  let φ : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  -- the first coordinate, and a circle on which it is the identity
  let u : C(FlatTorus 3, Circle) := ⟨fun q => φ (q 0), φ.continuous.comp (continuous_apply 0)⟩
  let γ : C(Circle, FlatTorus 3) :=
    ⟨fun z => Pi.single 0 (φ.symm z), (continuous_single 0).comp φ.symm.continuous⟩
  have huγ : ∀ z, u (γ z) = z := fun z => by
    change φ ((Pi.single 0 (φ.symm z) : Fin 3 → AddCircle (1 : ℝ)) 0) = z
    rw [Pi.single_eq_same, φ.apply_symm_apply]
  -- a ball which misses the circle
  let x₀ : FlatTorus 3 := Pi.single 1 ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hx₀ : x₀ ∉ range γ := by
    rintro ⟨z, hz⟩
    have h := congrFun (show (Pi.single 0 (φ.symm z) : Fin 3 → AddCircle (1 : ℝ)) =
      Pi.single 1 ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) from hz) 1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h.symm
    have h2 : (2 * n : ℝ) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  obtain ⟨e, -, -, hes, het, hsm, hei, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := 𝓡 3) (M := FlatTorus 3)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3) (x := x₀))
      ((isCompact_range γ.continuous).isClosed.isOpen_compl.mem_nhds hx₀)
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3) ∞ :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := hei.contMDiffOn
      contMDiffOn_invFun := hsm }
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e.symm := fun v =>
    Φ.isLocalDiffeomorphAt _ _ _ (show v ∈ e.target from het ▸ mem_univ v)
  have hi : Injective e.symm := fun a b h =>
    e.symm.injOn (show a ∈ e.target from het ▸ mem_univ a)
      (show b ∈ e.target from het ▸ mem_univ b) h
  obtain ⟨W, j, hj, hji, hjr⟩ := exists_bordism_compl_ball M hd hi
  have hγ : ∀ z, γ z ∈ range j := fun z => by
    rw [hjr]
    rintro ⟨v, -, hv⟩
    exact hes (e.map_target (show v ∈ e.target from het ▸ mem_univ v)) ⟨z, hv.symm⟩
  have hje : Topology.IsEmbedding j := (hj.isClosedEmbedding hji).isEmbedding
  let h : (SignatureBall.toTwoBordism W).carrier ≃ₜ W.carrier :=
    (ModelChange.homeomorph SignatureBall.modelMap W.carrier fun _ =>
      SignatureBall.mem_source _).symm
  refine ⟨SignatureBall.toTwoBordism W, ?_, fun hc => ?_⟩
  · have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
    have hW : ConnectedSpace (range j) := isConnected_iff_connectedSpace.1
      ⟨⟨γ 1, hγ 1⟩, hjr ▸ isPreconnected_compl_image_ball hd.isOpenMap hei.continuous hi⟩
    have := hje.toHomeomorph.symm.surjective.connectedSpace hje.toHomeomorph.symm.continuous
    exact h.symm.surjective.connectedSpace h.symm.continuous
  · have := h.symm.contractibleSpace
    let l : C(Circle, W.carrier) := ⟨fun z => hje.toHomeomorph.symm ⟨γ z, hγ z⟩, by fun_prop⟩
    have hl : (u.comp ⟨j, hj⟩).comp l = ContinuousMap.id Circle := by
      refine ContinuousMap.ext fun z => (congrArg u ?_).trans (huγ z)
      exact congrArg Subtype.val (hje.toHomeomorph.apply_symm_apply ⟨γ z, hγ z⟩)
    have h0 := Bruschlinsky.isNull_iff_degree_eq_zero.1
      (hl ▸ (Bruschlinsky.isNull_of_contractibleSpace (u.comp ⟨j, hj⟩)).comp l)
    exact one_ne_zero (Circle.degree_id.symm.trans h0)

/-- **A disc with another manifold than the ball.**  Over a circle bounded by a disc there is a
1-morphism from any object without points whose surface is a given disc, so that the closed-up
surface is a sphere, and whose bounding 3-manifold is connected and not contractible. -/
theorem exists_discHom_not_contractible (U A : CSig.Obj) (hU : U.manifold = empty 1)
    (hA : A.manifold = circle) (eA : A.bounding.carrier ≃ₜ closedBall (0 : ℂ) 1)
    {W : BordismB (empty 1) circle} (hW : W.Equiv disc) :
    ∃ f : CSig.Hom U A, HEq f.bordism W ∧
      Nonempty (f.closed.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ConnectedSpace f.bounding.carrier ∧ ¬ ContractibleSpace f.bounding.carrier := by
  obtain ⟨M, F₀, hF₀⟩ := U
  obtain ⟨N, F, hF⟩ := A
  obtain rfl : M = empty 1 := hU
  obtain rfl : N = circle := hA
  have : IsEmpty F₀.carrier := CSig.Obj.isEmpty_bounding (⟨empty 1, F₀, hF₀⟩ : CSig.Obj)
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_sphere hW (equiv_disc_of_homeomorph_closedBall F eA)
  obtain ⟨V, hV, hV'⟩ := exists_twoBordism_sphere_not_contractible
  have h₀ : IsGluing F₀ W W (fun w => isEmptyElim w) id :=
    IsGluing.mk (continuous_of_const fun w => isEmptyElim w) continuous_id
      (fun w => isEmptyElim w) injective_id (by simp)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
      (fun w _ => W.orientation.preservesAt_id w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  have := connectedSpace_roundSphere
  exact ⟨{ bordism := W
           closed := BordismB.sphere 1
           inclIn := j₁ ∘ fun w => isEmptyElim w
           inclBordism := j₁
           inclOut := j₂
           isClosedUp := ⟨W, fun w => isEmptyElim w, id, j₁, h₀, h, rfl, rfl⟩
           bounding := V
           componentwise := ⟨fun w => ⟨Classical.arbitrary _, by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _⟩, fun x y _ => by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _⟩ }, HEq.rfl,
    ⟨(Manifold.OverHalfSpace.diffeomorph 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ∞).toHomeomorph.symm⟩, hV, hV'⟩

end FurtherTheory.SignatureCircle
