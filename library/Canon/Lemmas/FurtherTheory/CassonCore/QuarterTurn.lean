/-
A mapping class of the smooth holed torus that acts on the homology as a quarter turn.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.SmoothBoundaryTwist
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TorusSignature
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.BorderedSymplecticBasis
import Canon.Lemmas.Surface.DiscFillingSurjective
import Canon.Lemmas.Surface.TorusCoboundary
import Canon.Surface.MeyerCocycle

/-!
# The quarter turn of the holed torus

The quarter turn of the flat torus keeps the disc that is cut out and turns its rim.  Followed by a
quarter turn of a collar in the other sense it fixes the rim, and so it is a mapping class of the
holed torus.  On the first homology it is the quarter turn of the torus, since the inclusion of the
holed torus is an isomorphism there.

## Main results

* `FurtherTheory.HoledTorus.exists_quarterTurn`: in a symplectic basis `a`, `b` some mapping class
  acts by `a ↦ b`, `b ↦ -a`.
* `FurtherTheory.HoledTorus.homologySignature_quarterTurn`: Meyer's signature of two such classes is
  `-2`.
* `FurtherTheory.HoledTorus.subsingleton_tripleWedge`: in genus one all triple wedges are zero.
-/

open Set Filter Topology Metric
open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.HoledTorus

open FiniteTypeFoundations.HoledFlatTorus FiniteTypeFoundations.TorusSignature
open Manifold Manifold.FlatTorus Surface.FlatTorusExample
open HomologyCylinder.Disc (rotVec rotVec_zero rotVec_rotVec norm_rotVec)

/-- The quarter turn of the plane is a rotation. -/
theorem latticeMap_quarterMatrix (v : Plane) :
    latticeMap quarterMatrix.1 v = rotVec (π / 2) v := by
  refine PiLp.ext fun i => ?_
  rw [latticeMap_apply]
  fin_cases i <;> simp [quarterMatrix, rotVec]

/-- The quarter turn of the torus keeps the image of a set that the rotations keep. -/
theorem mem_image_iff_matrixDiffeo {s : Set Plane} (hs : ∀ θ, ∀ v ∈ s, rotVec θ v ∈ s)
    (q : FlatTorus 2) : q ∈ proj '' s ↔ matrixDiffeo quarterMatrix q ∈ proj '' s := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [matrixDiffeo_proj, latticeMap_quarterMatrix]
    exact ⟨_, hs _ v hv, rfl⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨rotVec (-(π / 2)) w, hs _ w hw, (matrixDiffeo quarterMatrix).injective
      ((matrixDiffeo_proj _ _).trans (Eq.trans ?_ h))⟩
    rw [latticeMap_quarterMatrix, rotVec_rotVec, add_neg_cancel, rotVec_zero]

/-- The quarter turn of the torus keeps the holed torus. -/
theorem matrixDiffeo_mem_holed_iff (q : FlatTorus 2) :
    q ∈ holed ↔ matrixDiffeo quarterMatrix q ∈ holed :=
  not_congr (mem_image_iff_matrixDiffeo (fun θ v hv => by simpa [norm_rotVec] using hv) q)

/-- The quarter turn of the holed torus with the collar turned back. -/
def quarterHomeo : holed ≃ₜ holed :=
  ((matrixDiffeo quarterMatrix).toHomeomorph.subtype matrixDiffeo_mem_holed_iff).trans
    (collarTurn (-1 / 4))

/-- It is smooth in both directions. -/
theorem contMDiff_quarterHomeo :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ quarterHomeo ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ quarterHomeo.symm := by
  refine ⟨fun x => SubdomainChart.contMDiffWithinAt_of_comp_val exists_subdomainChart
      (((contMDiff_turn (-1 / 4)).comp (matrixDiffeo quarterMatrix).contMDiff).comp
        contMDiff_val x),
    fun x => SubdomainChart.contMDiffWithinAt_of_comp_val exists_subdomainChart
      (((matrixDiffeo quarterMatrix).symm.contMDiff.comp (contMDiff_turn (-(-1 / 4)))).comp
        contMDiff_val x)⟩

/-- It fixes the boundary. -/
theorem quarterHomeo_mem_fixing :
    quarterHomeo ∈ Homeomorph.fixing ((𝓡∂ 2).boundary holed) := by
  intro x hx
  have hi : (x : FlatTorus 2) ∉ interior holed := fun h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (SubdomainChart.isInteriorPoint_of_mem_interior exists_subdomainChart h) hx
  obtain ⟨v, hv, e⟩ := exists_of_notMem_interior x.2 hi
  refine Subtype.ext ?_
  change turn (-1 / 4) (matrixDiffeo quarterMatrix x) = x
  rw [← e, matrixDiffeo_proj, latticeMap_quarterMatrix,
    turn_proj _ (by rw [norm_rotVec]; linarith [two_mul_radius_lt, radius_pos]),
    turnAngle_of_norm_le (by rw [norm_rotVec]; exact hv.le), rotVec_rotVec,
    show 2 * π * (-1 / 4) + π / 2 = 0 by ring, rotVec_zero]

/-- It keeps the orientation: off the collar it is the quarter turn of the torus. -/
theorem preserves_quarterHomeo : orientation.Preserves orientation quarterHomeo := by
  intro x
  let D : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) holed holed ∞ :=
    { toEquiv := quarterHomeo.toEquiv
      contMDiff_toFun := contMDiff_quarterHomeo.1
      contMDiff_invFun := contMDiff_quarterHomeo.2 }
  have hrot : ∀ θ, ∀ v ∈ closedBall (0 : Plane) (2 * radius),
      rotVec θ v ∈ closedBall 0 (2 * radius) := fun θ v hv => by simpa [norm_rotVec] using hv
  obtain ⟨c, hc⟩ : ∃ c : FlatTorus 2, c ∉ proj '' closedBall (0 : Plane) (2 * radius) := by
    refine ⟨proj (EuclideanSpace.single 0 (1 / 2)), ?_⟩
    rintro ⟨v, hv, e⟩
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 e 0
    have h1 : |v 0| < 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact ((PiLp.norm_apply_le v 0).trans (mem_closedBall_zero_iff.1 hv)).trans_lt
        two_mul_radius_lt
    rw [abs_lt] at h1
    simp only [PiLp.single_apply, if_pos] at hn
    have ha : (n : ℝ) < 1 := by linarith
    have hb : 0 < (n : ℝ) := by linarith
    norm_cast at ha hb
    omega
  have hc' : c ∈ holed := fun h => hc (image_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [radius_pos]))) h)
  have hval := Manifold.Orientation.preserves_comap (FlatTorus.orientation 2)
    (Subtype.val : holed → FlatTorus 2) (contMDiff_val.of_le (by simp))
    (SubdomainChart.bijective_mfderiv_val exists_subdomainChart)
  have hd : ∀ y : holed, MDifferentiableAt (𝓡∂ 2) (𝓡 2) (Subtype.val : holed → FlatTorus 2) y :=
    fun y => contMDiff_val.mdifferentiable (by simp) y
  have h₁ : orientation.PreservesAt orientation quarterHomeo ⟨c, hc'⟩ := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (hval _) ?_ (hd _)
      (contMDiff_quarterHomeo.1.mdifferentiable (by simp) _)
    refine ((preserves_matrixDiffeo quarterMatrix c).comp (hval ⟨c, hc'⟩)
      ((matrixDiffeo quarterMatrix).mdifferentiable (by simp) c) (hd _)).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_compl_disc.preimage continuous_subtype_val).mem_nhds hc)
          fun p hp => ?_)
    exact (turn_of_notMem _ (mt (mem_image_iff_matrixDiffeo hrot p).2 hp)).symm
  have := isOfType_holed.connectedSpace
  exact h₁.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => D.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)

/-- The quarter turn of the holed torus as a member of the group of diffeomorphisms. -/
def quarterTurn : Surface.diffeoGroup orientation (∅ : Set holed) :=
  ⟨quarterHomeo, ⟨⟨contMDiff_quarterHomeo.1, contMDiff_quarterHomeo.2, preserves_quarterHomeo⟩,
    quarterHomeo_mem_fixing⟩, image_empty _⟩

/-- The inclusion of the holed torus on the first homology. -/
def inclHomology :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of holed)) →ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom

/-- The inclusion is surjective on the first homology. -/
theorem surjective_inclHomology : Function.Surjective inclHomology := by
  have := isOfType_holed.pathConnectedSpace
  have : PathConnectedSpace (FlatTorus 2) := by
    rw [pathConnectedSpace_iff_univ, ← FlatTorus.proj_surjective.range_eq]
    exact isPathConnected_range FlatTorus.continuous_proj
  -- an open disc of the torus in which the removed one is the unit disc
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR0 : 0 < Real.sqrt 2 * radius := mul_pos (by positivity) radius_pos
  have hR1 : Real.sqrt 2 * radius < 1 / 2 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [two_mul_radius_lt, radius_pos]
  set B := OpenPartialHomeomorph.univBall (0 : Plane) (Real.sqrt 2 * radius) with hB
  have hBt : B.target = ball 0 (Real.sqrt 2 * radius) := OpenPartialHomeomorph.univBall_target _ hR0
  have hBs : B.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hmem : ∀ v, B v ∈ ball (0 : Plane) (1 / 2) := fun v =>
    ball_subset_ball hR1.le (hBt ▸ B.map_source (hBs ▸ mem_univ v))
  have hnorm : ∀ v, ‖B v‖ < radius ↔ ‖v‖ < 1 := fun v => by
    have h1 : B v = (Real.sqrt 2 * radius) • ((Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v) + 0 := by
      rw [hB, OpenPartialHomeomorph.univBall, dif_pos hR0]
      rfl
    have h3 : ‖B v‖ ^ 2 * (1 + ‖v‖ ^ 2) = 2 * radius ^ 2 * ‖v‖ ^ 2 := by
      rw [h1, add_zero, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, inv_pow, h2,
        Real.sq_sqrt (by positivity)]
      field_simp
    rw [← sq_lt_sq₀ (norm_nonneg _) radius_pos.le, ← sq_lt_one_iff₀ (norm_nonneg v)]
    have h4 : 0 < radius ^ 2 := pow_pos radius_pos 2
    constructor <;> intro h <;> nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖B v‖]
  have hD : IsOpenEmbedding (B.trans chart) :=
    (B.trans chart).isOpenEmbedding (eq_univ_of_forall fun v =>
      ⟨show v ∈ B.source from hBs ▸ mem_univ v, hmem v⟩)
  have himage : B.trans chart '' ball 0 1 = proj '' ball 0 radius := by
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨B v, mem_ball_zero_iff.2 ((hnorm v).2 (mem_ball_zero_iff.1 hv)), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ B.target := by
        rw [hBt, mem_ball_zero_iff]
        have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
        nlinarith [mem_ball_zero_iff.1 hw, radius_pos]
      refine ⟨B.symm w, mem_ball_zero_iff.2 ((hnorm _).1 ?_), congrArg proj (B.right_inv hw')⟩
      rw [B.right_inv hw']
      exact mem_ball_zero_iff.1 hw
  intro c
  obtain ⟨x₀⟩ := isOfType_holed.nonempty
  obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ))
    (x₀ : FlatTorus 2) c
  obtain ⟨p, hp⟩ := Surface.map_surjective_of_compl_disc _ hD
    (⟨Subtype.val, continuous_subtype_val⟩ : C(holed, FlatTorus 2)) IsEmbedding.subtypeVal
    (by rw [himage]; exact Subtype.range_val) x₀ q.toMul
  exact ⟨Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul p),
    (Hurewicz.loopClass_map _ _ x₀ (Additive.ofMul p)).trans
      (congrArg (fun r => Hurewicz.loopClass _ (x₀ : FlatTorus 2) (Additive.ofMul r)) hp)⟩

/-- On the homology the mapping class is the quarter turn of the torus. -/
theorem inclHomology_quarterTurn (x) :
    inclHomology (Surface.HomeoMod.homologyAction orientation
        (Surface.Mod.toHomeoMod orientation ∅ (QuotientGroup.mk quarterTurn)) x) =
      smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember) (inclHomology x) := by
  let ι : C(holed, FlatTorus 2) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(holed, holed) := ⟨quarterHomeo, quarterHomeo.continuous⟩
  let r : C(FlatTorus 2, FlatTorus 2) :=
    ⟨matrixDiffeo quarterMatrix, (matrixDiffeo quarterMatrix).continuous⟩
  -- the collar is turned back along the way
  have h : (ι.comp f).Homotopic (r.comp ι) :=
    ⟨{ toFun := fun p => turn ((1 - p.1) * (-1 / 4)) (r p.2)
       continuous_toFun := continuous_turn.comp
         (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           continuous_const).prodMk ((r.comp ι).continuous.comp continuous_snd))
       map_zero_left := fun x => by simp [ι, f, r]; rfl
       map_one_left := fun x => by simp [ι, r, turn_zero] }⟩
  have e := singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
    (f := TopCat.ofHom f ≫ TopCat.ofHom ι) (g := TopCat.ofHom ι ≫ TopCat.ofHom r) h
  rw [Functor.map_comp, Functor.map_comp] at e
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x

/-- **A mapping class that acts as a quarter turn**: in some symplectic basis `a`, `b` of the first
homology of the holed torus a mapping class acts by `a ↦ b`, `b ↦ -a`. -/
theorem exists_quarterTurn :
    ∃ (b : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of holed)))
      (φ : Surface.Mod orientation (∅ : Set holed)), Surface.IsSymplecticBasis orientation b ∧
        Surface.HomeoMod.homologyAction orientation (Surface.Mod.toHomeoMod orientation ∅ φ)
          (b (.inl 0)) = b (.inr 0) ∧
        Surface.HomeoMod.homologyAction orientation (Surface.Mod.toHomeoMod orientation ∅ φ)
          (b (.inr 0)) = -b (.inl 0) := by
  have := isOfType_holed.pathConnectedSpace
  obtain ⟨b₀, Q, hQ, hb₀⟩ := isOfType_holed.exists_isSymplecticBasis orientation base_mem
  have := Module.Finite.of_basis b₀
  have hinj : Function.Injective inclHomology := by
    have h := OrzechProperty.injective_of_surjective_endomorphism
      ((b₀.equiv circleBasis (Equiv.refl _)).symm.toLinearMap ∘ₗ inclHomology)
      ((b₀.equiv circleBasis (Equiv.refl _)).symm.surjective.comp surjective_inclHomology)
    exact fun x y hxy => h (congrArg (b₀.equiv circleBasis (Equiv.refl _)).symm hxy)
  let e := LinearEquiv.ofBijective inclHomology ⟨hinj, surjective_inclHomology⟩
  let b₁ := circleBasis.map e.symm
  have he : ∀ i, inclHomology (b₁ i) = circleBasis i := fun i => e.apply_symm_apply _
  set A := Surface.HomeoMod.homologyAction orientation
    (Surface.Mod.toHomeoMod orientation ∅ (QuotientGroup.mk quarterTurn)) with hA
  have h1 : A (b₁ (.inl 0)) = b₁ (.inr 0) := hinj (by
    rw [hA, inclHomology_quarterTurn, he, he, smoothHomologyAction_quarterTurn.1])
  have h2 : A (b₁ (.inr 0)) = -b₁ (.inl 0) := hinj (by
    have h := congrArg (smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember))
      smoothHomologyAction_quarterTurn.2
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      map_neg] at h
    rw [hA, inclHomology_quarterTurn, map_neg, he, he, h, neg_neg])
  have halt : ∀ x, Q x x = 0 := fun x => by
    have := hQ.apply_comm x x
    simp at this
    linarith
  have hsum : ∀ x, ∃ m n : ℤ, x = m • b₁ (.inl 0) + n • b₁ (.inr 0) := fun x =>
    ⟨b₁.repr x (.inl 0), b₁.repr x (.inr 0), (b₁.sum_repr x).symm.trans (by
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      exact congrArg₂ (· + ·) (int_smul_eq_zsmul _ _ _) (int_smul_eq_zsmul _ _ _))⟩
  have hd : Q (b₁ (.inl 0)) (b₁ (.inr 0)) = 1 ∨ Q (b₁ (.inl 0)) (b₁ (.inr 0)) = -1 := by
    have h := hb₀ (.inl 0) (.inr 0)
    have hs := hQ.apply_comm (b₁ (.inr 0)) (b₁ (.inl 0))
    obtain ⟨m, n, h₁⟩ := hsum (b₀ (.inl 0))
    obtain ⟨p, q, h₂⟩ := hsum (b₀ (.inr 0))
    rw [h₁, h₂] at h
    simp [halt, Matrix.J] at h hs
    rw [hs] at h
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (m * q - n * p) (by linear_combination h))
  have hs := hQ.apply_comm (b₁ (.inr 0)) (b₁ (.inl 0))
  rcases hd with hd | hd
  · refine ⟨b₁, QuotientGroup.mk quarterTurn, ⟨Q, hQ, ?_⟩, h1, h2⟩
    rintro (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
      simp [halt, Matrix.J, hd, hs]
  · -- the basis is negative: the inverse turns the exchanged one
    have hinv : ∀ x, Surface.HomeoMod.homologyAction orientation
        (Surface.Mod.toHomeoMod orientation ∅ (QuotientGroup.mk quarterTurn)⁻¹) (A x) = x :=
      fun x => by
        rw [hA, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
          Module.End.one_apply]
    refine ⟨b₁.reindex (Equiv.sumComm _ _), (QuotientGroup.mk quarterTurn)⁻¹, ⟨Q, hQ, ?_⟩, ?_, ?_⟩
    · rintro (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
        simp [halt, Matrix.J, hd, hs]
    · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
      exact (congrArg _ h1.symm).trans (hinv _)
    · have h := hinv (b₁ (.inr 0))
      rw [h2, map_neg, neg_eq_iff_eq_neg] at h
      rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
      exact h

/-- Meyer's signature of two quarter turns is `-2`. -/
theorem homologySignature_quarterTurn
    {b : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of holed))}
    {φ : Surface.HomeoMod orientation (∅ : Set holed)}
    (h1 : Surface.HomeoMod.homologyAction orientation φ (b (.inl 0)) = b (.inr 0))
    (h2 : Surface.HomeoMod.homologyAction orientation φ (b (.inr 0)) = -b (.inl 0)) :
    Surface.HomeoMod.homologySignature orientation b (φ, φ) = -2 := by
  have e : realMatrix ModularGroup.S = Surface.realHomologyMatrix orientation b φ := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    change ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).submatrix _ _ i j =
      (LinearMap.toMatrix b b _).map (Int.cast : ℤ → ℝ) i j
    rcases i with i | i <;> rcases j with j | j <;>
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
        simp [LinearMap.toMatrix_apply, h1, h2, ModularGroup.coe_S, finSumFinEquiv, Fin.addCases]
  have h := core_coboundary ModularGroup.S ModularGroup.S
  rw [← meyerSignature_realMatrix _ _ (realMatrix_mem _) (realMatrix_mem _)] at h
  simp only [e] at h
  norm_num [core, Matrix.SpecialLinearGroup.rademacherPhi, ModularGroup.coe_S, Matrix.mul_apply,
    Fin.sum_univ_two, dedekindSum, Int.sign_eq_one_of_pos (two_pos : (0 : ℤ) < 2)] at h
  rw [Surface.HomeoMod.homologySignature, dif_pos ⟨e ▸ realMatrix_mem _, e ▸ realMatrix_mem _⟩]
  refine (Int.cast_inj (α := ℚ)).1 (Eq.trans ?_ (show (-2 : ℚ) = _ by norm_num))
  linarith

/-- A module with a basis of two elements has no triple wedges but zero. -/
theorem subsingleton_tripleWedge {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Fin 1 ⊕ Fin 1) R M) : Subsingleton (⋀[R]^3 M) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [← Module.finrank_eq_zero_iff_of_free R, exteriorPower.finrank_eq,
    Module.finrank_eq_card_basis b]
  rfl

end FurtherTheory.HoledTorus

end
