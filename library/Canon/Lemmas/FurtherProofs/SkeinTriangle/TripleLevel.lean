/-
The bundle between the last two of the three changes of the example.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OddDisc
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OddTorusMap
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Level
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkSlices
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusFloerSlice
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleStep

/-!
# The level without flat connections

Between the last two of the three changes the link shows the picture `0` in the ball.  Then a circle
which belongs to an odd torus bounds a disc off the link, and so there are no flat connections.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_level`
-/

open scoped ContDiff Quaternion
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonFloer.CubeExample (turnEquation)
open SingularCube Orbifold OrbifoldSpace

variable {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}

/-- The four fibres with their equation. -/
private def torusLink : ConeStructure (𝓡 3) CircleSphere where
  zeros := {y | ∃ i, corner i = y.2}
  Index := Unit
  source _ := univ
  equation _ := torusEquation
  isEquationSystem := isEquation_torusEquation.isEquationSystem fun _ => isOpen_univ
  exists_mem_source _ := ⟨(), trivial⟩

/-- The slice lies over the product of a circle and a sphere. -/
private theorem isLocalDiffeomorphAt_torusSlice (x : torusSlice.Slice) :
    OrbifoldSpace.IsLocalDiffeomorphAt (X := torusSlice.Slice) (Y := ConeManifold torusLink)
      (𝓡 3) (𝓡 3) (Homeomorph.refl CircleSphere) x :=
  torusLink.isLocalDiffeomorphAt (X := torusSlice.Slice) (Y := ConeManifold torusLink)
    isSharp_torusSlice ConeManifold.isSharp (π := id) (π' := id)
    (j := (Homeomorph.refl CircleSphere).toOpenPartialHomeomorph) (mem_univ x) (fun _ _ => rfl)
    (injOn_id _) ⟨(), torusRoot, trivial, isRootAt_torusFold (lift (I := 𝓡 3) x)⟩
    (ConeManifold.isCoverAt _) rfl rfl

/-- The ground of the slice, for links which may be changed in `V`. -/
private def torusGround (hS : S.IsOriented torusOrientation) {V : Set CircleSphere}
    (hV : IsClosed V) (h : ∀ y ∈ V, y.1 ≠ -1) : Ground CircleSphere where
  base := S
  link := torusLink
  Space := torusSlice.Slice
  orbifoldSpace := torusSlice.orbifoldSpace
  point := Homeomorph.refl CircleSphere
  isLocalDiffeomorphAt := isLocalDiffeomorphAt_torusSlice
  frame := torusSlice.frame
  det_pos := det_derivMatrix_torusSlice_pos hS
  bundle := torusSlice.bundle
  core := {y | y.1 = -1}
  isClosed_core := isClosed_singleton.preimage continuous_fst
  region := Vᶜ
  isOpen_region := hV.isOpen_compl
  core_subset := fun y hy hyV => h y hyV hy
  agreesAlong := (agreesAlong_torusSlice (hV.isOpen_compl.sdiff
    (isClosed_singleton.preimage continuous_fst)) fun _ hy => hy.2).symm.of_eqOn subset_rfl
      fun _ _ => rfl

/-- The bundle of three changes stands on the ground. -/
private theorem IsTripleStep.isTotal (hG : IsTripleStep Q B S τ G j)
    (hS : S.IsOriented torusOrientation) {V : Set CircleSphere} (hV : IsClosed V)
    (h : ∀ y ∈ V, y.1 ≠ -1) (hBV : B '' closedBall 0 1 ⊆ V) : (torusGround hS hV h).IsTotal G := by
  have h1 (x) (hx : x ∈ ((torusGround hS hV h).still D).source) : x ∈ j.source :=
    hG.source_eq.ge fun _ h' => hx.2.2 (hBV h')
  exact ⟨hG.isPositiveOver, .of_forall fun x hx => ⟨j, h1 x hx, .of_forall hG.apply_eq,
    hG.isIdentification.toIsIdentification⟩, MetricBundle.AgreesAlong.of_eqOn
      ⟨hG.isIdentification.toIsIdentification.isPositive, hG.isIdentification.isCovered⟩ h1
        fun x _ => (hG.apply_eq x).symm, (hG.agreesAlong _ (isClosed_univ.prod
          (torusGround hS hV h).isClosed_core).isOpen_compl fun p hp h' =>
            hp ⟨trivial, h'⟩).symm.of_eqOn subset_rfl fun _ _ => rfl⟩

/-- Between the last two changes the ball shows the picture `0`. -/
private theorem IsTripleStep.isConformalAt_still (hG : IsTripleStep Q B S τ G j)
    (hB : IsTorusBall B) (h₁ : τ 2 + 1 < τ 1) {t : ℝ} (ht : t ∈ Ioo (τ 1 + 1) (τ 0))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 3 / 2) {k : D.Index} (hk : (t, B q) ∈ D.source k) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k)
      ((Q.still 0 ∘ invFunOn B univ) ∘ Prod.snd) (t, B q) := by
  have h2 := hG.isConformalAt_moving (i := 1) (fun l => by
    fin_cases l <;> simp <;> linarith [ht.1, ht.2]) hq hk
  have h3 := (Q.isConformalAt_late 1 (x := (t - τ 1, q)) (.inl (by
    linarith [ht.1]))).comp (φ := fun x : ℝ × EuclideanSpace ℝ (Fin 3) => (x.1 - τ 1, x.2))
      (x := (t, q)) (ContDiff.contMDiff (by fun_prop))
  let φ (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × CircleSphere := (x.1, B x.2)
  have h4 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ
      (t, q) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (hB.isLocalDiffeomorph q)
  exact IsConformalAt.of_comp (φ := φ) (x := (t, q)) ((h2.trans h3).congr .rfl (.of_forall fun x =>
    congrArg (Q.still 0) (hB.injective.injOn.leftInvOn_invFunOn (mem_univ x.2)))) h4

/-- The link between the last two changes. -/
private theorem IsTripleStep.exists_link (hG : IsTripleStep Q B S τ G j) (hB : IsTorusBall B)
    (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) : ∃ C : ConeStructure (𝓡 3) CircleSphere,
      (∀ {t y}, (y ∈ B '' closedBall 0 1 → t ∈ Ioo (τ 1 + 1) (τ 0)) → (t, y) ∈ C.stillSet D) ∧
      (∀ y ∉ B '' closedBall 0 1, y ∈ torusLink.agreeSet C) ∧
      ∀ q ∈ closedBall 0 1, B q ∈ C.zeros ↔ turnEquation 0 (0, q) = 0 := by
  obtain ⟨t₀, ht₀⟩ := exists_between h₀
  have h1 (y : CircleSphere) : ∃ e : CircleSphere → ℂ, ∀ {t k},
      (y ∈ B '' closedBall 0 1 → t ∈ Ioo (τ 1 + 1) (τ 0)) → (t, y) ∈ D.source k →
        IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k) (e ∘ Prod.snd) (t, y) := by
    by_cases hy : y ∈ B '' closedBall 0 1
    · obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨_, fun ht hk => hG.isConformalAt_still hB h₁ (ht ⟨q, hq, rfl⟩)
        ((mem_closedBall_zero_iff.1 hq).trans_lt (by norm_num)) hk⟩
    · exact ⟨_, fun _ hk => hG.isConformalAt hy hk⟩
  refine ⟨D.slice t₀ fun y k hk => (h1 y).imp fun e he => he (fun _ => ht₀) hk,
    fun {t y} ht => ?_, fun y hy => ?_, fun q hq => ?_⟩
  · obtain ⟨e, he⟩ := h1 y
    obtain ⟨k, hk⟩ := D.exists_mem_source (t₀, y)
    obtain ⟨l, hl⟩ := D.exists_mem_source (t, y)
    exact ConeStructure.mem_stillSet_slice hk hl (he (fun _ => ht₀) hk) (he ht hl)
  · obtain ⟨k, hk⟩ := D.exists_mem_source (t₀, y)
    exact ⟨(), k, trivial, hk, (hG.isConformalAt hy hk).comp (φ := fun y => (t₀, y))
      (contMDiff_const.prodMk contMDiff_id)⟩
  · obtain ⟨k, hk⟩ := D.exists_mem_source (t₀, B q)
    have h2 := (hG.isConformalAt_still hB h₁ ht₀
      ((mem_closedBall_zero_iff.1 hq).trans_lt (by norm_num)) hk).eq_zero_iff
    refine (D.isEquationSystem.eq_zero_iff hk).symm.trans (h2.trans ?_)
    show Q.still 0 (invFunOn B univ (B q)) = 0 ↔ _
    rw [hB.injective.injOn.leftInvOn_invFunOn (mem_univ q)]
    exact (Q.isEquation_still 0).eq_zero_iff q

/-- The bundle of the link between the last two changes has no flat connections. -/
private theorem exists_curvature_ne_zero (hB : IsTorusBall B) {hS : S.IsOriented torusOrientation}
    {V : Set CircleSphere} {hV : IsClosed V} {h : ∀ y ∈ V, y.1 ≠ -1} (hBV : V ⊆ range B)
    {C : ConeStructure (𝓡 3) CircleSphere}
    (hC : ∀ y ∉ B '' closedBall 0 1, y ∈ torusLink.agreeSet C)
    (hC₀ : ∀ q ∈ closedBall 0 1, B q ∈ C.zeros ↔ turnEquation 0 (0, q) = 0)
    {S₀ S₁ : MetricFrame (𝓡 3) (ConeManifold C) 3} {B₀ : QuaternionBundle S₀}
    (hB₀ : (torusGround hS hV h).IsLink B₀) {B₁ : QuaternionBundle S₁}
    {U : ConeManifold C → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ x p r, U x (p * r) = U x p * U x r)
    (hc : B₀.toMetricBundle.IsCovered B₁.toMetricBundle (.refl _) U)
    {A : ConeManifold C → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : B₁.IsConnection A) :
    ∃ i k x, B₁.curvature A i k x ≠ 0 := by
  obtain ⟨δ, hδ, hδt, h0⟩ := hB.exists_disc
  let φ (z : ℝ × ℝ) : FlatTorus 3 := FlatTorus.proj
    (z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1) +
      FlatTorus.proj !₂[0, 0, 1 / 4]
  have h1 (z : ℝ × ℝ) : φ z = FlatTorus.proj !₂[z.1, z.2, 1 / 4] := by
    refine (FlatTorus.proj_add _ _).symm.trans (congrArg _ ?_)
    ext i
    fin_cases i <;> simp
  -- the torus and the disc do not meet the link
  have h2 (z : ℝ × ℝ) : torusFold (φ z) ∉ range B := fun ⟨q, hq⟩ => by
    have h3 := hB.pos q
    rw [hq, torusFold, pillow_apply_one_pos_iff, h1, FlatTorus.toPiCircle_proj] at h3
    simp [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring, Circle.coe_exp] at h3
  have h3 (w : ℂ) : δ w ∉ C.zeros := fun hw => by
    by_cases hwB : δ w ∈ B '' closedBall 0 1
    · obtain ⟨q, hq, hqw⟩ := hwB
      exact (h0 w).1 q hq hqw ((hC₀ q hq).1 (hqw ▸ hw))
    · exact (h0 w).2 hwB ((torusEquation_eq_zero_iff _).2
        ((ConeStructure.mem_zeros_iff_of_mem_agreeSet (hC _ hwB)).2 hw))
  have h4 (z : ℝ × ℝ) : torusFold (φ z) ∉ C.zeros := fun hz => by
    have h5 (z : ℝ × ℝ) := mt (image_subset_range B (closedBall 0 1) ·) (h2 z)
    have h6 : δ (Circle.exp (2 * Real.pi * z.2)) = torusFold (φ (0, z.2)) := by rw [hδt, h1]
    refine (h0 _).2 (h6 ▸ h5 (0, z.2)) (h6 ▸ (torusEquation_eq_zero_iff _).2 ?_)
    obtain ⟨i, hi⟩ := (ConeStructure.mem_zeros_iff_of_mem_agreeSet (hC _ (h5 z))).2 hz
    refine ⟨i, hi.trans ?_⟩
    rw [h1, h1]
    simp [torusFold, FlatTorus.toPiCircle_proj]
  have h5 {x : ConeManifold C} (hx : x ∉ C.zeros) :
      lift x ∈ (regular : Set (Cover (𝓡 3) (ConeManifold C))) :=
    ConeManifold.mem_regular_iff.2 (by rwa [proj_lift])
  have h6 := (hB₀.agreesAlong_part.isCovered.trans hc).isOddTorus (fun x => hU x)
    (isOddTorus_torusSlice (FlatTorus.proj !₂[0, 0, 1 / 4]))
    (fun z => ⟨⟨trivial, fun hz => h2 z (hBV hz)⟩, trivial⟩)
    (φ := fun z => ⟨torusFold (φ z), h5 (h4 z)⟩) fun z => rfl
  exact QuaternionBundle.exists_curvature_ne_zero h6 (δ := fun w => ⟨δ w, h5 (h3 w)⟩)
    (hδ.continuous.subtype_mk _)
    (fun t => Subtype.ext ((hδt t).trans (congrArg torusFold (h1 (0, t)).symm))) hA

/-- **The level without flat connections.**  Along the graph of a function whose values over the
ball are between the last two changes, the bundle of three changes is isomorphic to the cylinder
over a closed three-orbifold.  No connection of its bundle is flat, for any metric. -/
theorem IsTripleStep.exists_level (hG : IsTripleStep Q B S τ G j) (hB : IsTorusBall B)
    (hS : S.IsOriented torusOrientation) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) :
    ∃ (L : Orbifold.SliceDatum (𝓡 3)) (q : L.Slice ≃ₜ CircleSphere),
      (∀ {S₁ : MetricFrame (𝓡 3) L.Slice 3} {B₁ : QuaternionBundle S₁}
        {U : L.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}, (∀ x p r, U x (p * r) = U x p * U x r) →
        L.bundle.IsCovered B₁.toMetricBundle (.refl _) U → ∀ {A}, B₁.IsConnection A →
          ∃ i k x, B₁.curvature A i k x ≠ 0) ∧
      ∀ {g : CircleSphere → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ {s a : ℝ}, 0 < s →
        (∀ y ∈ B '' closedBall 0 1, τ 1 + 1 + s * a < g y ∧ g y + s * a < τ 0) →
          ∃ (c : OpenPartialHomeomorph (ℝ × L.Slice) (ConeManifold D))
            (n : ℝ × L.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), c.source = Ioo (-a) a ×ˢ univ ∧
              (∀ p, c p = (g (q p.2) + s * p.1, q p.2)) ∧ L.frame.cylinder.IsPositive R c ∧
                (∀ x p r, n x (p * r) = n x p * n x r) ∧
                  L.bundle.cylinder.IsCovered G.toMetricBundle c n := by
  obtain ⟨C, hC, hC', hC₀⟩ := hG.exists_link hB h₁ h₀
  have hV : IsClosed (B '' closedBall 0 (5 / 4)) :=
    ((isCompact_closedBall 0 _).image hB.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hV' : ∀ y ∈ B '' closedBall 0 (5 / 4), y.1 ≠ -1 := forall_mem_image.2 fun q _ => hB.fst_ne q
  have h1 : closure (B '' closedBall 0 (5 / 4))ᶜ ⊆ (B '' closedBall 0 1)ᶜ := by
    rw [closure_compl, compl_subset_compl]
    refine (image_mono (closedBall_subset_ball (by norm_num))).trans
      (interior_maximal (image_mono ball_subset_closedBall) ?_)
    exact hB.isLocalDiffeomorph.isOpenMap _ isOpen_ball
  obtain ⟨S₀, B₀, hB₀⟩ := Ground.exists_isLink_of_closure_subset (G := torusGround hS hV hV')
    (C := C) fun y hy => hC' y (h1 hy)
  have : CompactSpace (ConeManifold C) := inferInstanceAs (CompactSpace CircleSphere)
  have hd : IsLocallyDouble (𝓡 3) (ConeManifold C) := ConeManifold.isLocallyDouble
  have : IsNearlyDouble (𝓡 3) (ConeManifold C) := ⟨ConeManifold.isSharp,
    fun y => (hasOrder_two_iff.2 hd y).of_dvd (by norm_num), ∅, finite_empty, fun y _ => hd y⟩
  refine ⟨{ Slice := ConeManifold C, frame := S₀, bundle := B₀, term := 0 },
    Homeomorph.refl CircleSphere, fun {_ _ _} hU hc {_} hA =>
      exists_curvature_ne_zero hB (image_subset_range _ _) hC' hC₀ hB₀ hU hc hA,
    fun {g} hg {s a} hs h => ?_⟩
  refine (hG.isTotal hS hV hV' (image_mono
    (closedBall_subset_closedBall (by norm_num)))).exists_isCovered_graph ?_ hB₀ hg hs
      fun p hp => hC fun hy => ?_
  · rintro ⟨t, y⟩ ⟨-, hy⟩
    obtain ⟨k, hk⟩ := D.exists_mem_source (t, y)
    exact ⟨(), k, trivial, hk, hG.isConformalAt (h1 hy) hk⟩
  · have h2 := abs_le.1 (hp : |p.1 - g p.2| ≤ s * a)
    exact ⟨by linarith [(h _ hy).1, h2.1], by linarith [(h _ hy).2, h2.2]⟩

end FurtherProofs.SkeinTriangle
