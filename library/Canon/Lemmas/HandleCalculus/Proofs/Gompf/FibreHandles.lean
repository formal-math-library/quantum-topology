/-
The handles of the surface over a triangle in one tube of its normal directions.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.Disc
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.EdgeStep
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleNormal
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleSystem
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.WedgeNeighbourhood
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Surface.TypeCompact

/-!
# The handles of a surface over a triangle in one tube

The Arf invariant of the surface over a triangle is given by disjoint handles with tubes about them.
The surface has one tube whose normal directions go to those of the triangle, and the handles may be
seen in it: up to an exchange of the two circles of some handles, the tubes about the circles given
by the tube of the surface have the same parities.

## Main results

* `HandleCalculus.Gompf.IsHandle.exists_fibreHandle`: one handle.
* `HandleCalculus.Gompf.HasArf.exists_fibreHandles`: all handles of the surface over a triangle.
-/

open Set Function Filter Topology Module Metric
open HandleCalculus.Wall (ClosedFour squash squash_zero norm_squash_lt squash_eq_zero_iff)
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open Manifold.SpunDomain (Plane)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- **A tube about a simplex** in a neighbourhood `V` of its interior. -/
theorem exists_isCellTube_simplex_subset {N : ClosedFour} {k l : ℕ} {T : TriangulationB N.carrier}
    (hT : T.IsOfClass (𝓡∂ 4) ∞) (s : T.Simplex k) (hkl : k + l = 4) {U V : Set N.carrier}
    (hU : IsOpen U) (hsU : ∀ x, carrier T x ⊂ s.1 → x ∈ U) (hV : IsOpen V)
    (hsV : ∀ x, carrier T x = s.1 → x ∈ V) :
    ∃ φ : CellModel k l → N.carrier, IsCellTube N φ ∧ range φ ⊆ V ∧
      (∀ p, φ p ∈ T.simplex s.1 ↔ p.2 = 0) ∧
      T.simplex s.1 ⊆ U ∪ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0} ∧
      φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0} ⊆ U := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_isCellTube_simplex hT s hkl hU hsU
  have hφ := h1.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ v : EuclideanSpace ℝ (Fin l), ‖v‖ < ε → ∀ x ∈ closedBall 0 2,
      φ (x, v) ∈ V := by
    have h6 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin l)), ∀ x ∈ closedBall 0 2, φ (x, v) ∈ V :=
      (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ =>
        (hV.preimage (hφ.comp continuous_swap)).mem_nhds (x := (0, x)) (hsV _
          ((mem_simplex_iff_carrier_subset.1 ((h3 (x, 0)).2 rfl)).antisymm (h2 _)))
    obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff.1 h6
    exact ⟨ε, hε, fun v hv => h7 (by rwa [dist_zero_right])⟩
  have h8 : ∀ x : EuclideanSpace ℝ (Fin k), 1 ≤ ‖x‖ → 1 ≤ ‖squash 2 x‖ := fun x hx => by
    simpa using div_le_norm_squash two_pos two_pos (x := x) (by nlinarith)
  refine ⟨φ ∘ Prod.map (squash 2) (squash ε), h1.thin two_pos hε, ?_,
    fun p => (h3 _).trans (squash_eq_zero_iff hε), fun q hq => (h4 hq).imp_right ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hεV _ (norm_squash_lt hε p.2) _
      (mem_closedBall_zero_iff.2 (norm_squash_lt two_pos p.1).le)
  · rintro ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
    obtain rfl : v = 0 := hv
    have hx' : ‖x‖ < 1 := hx
    obtain ⟨y, rfl⟩ := exists_squash_eq two_pos (hx'.trans one_lt_two)
    exact ⟨(y, 0), ⟨lt_of_not_ge fun h => (h8 y h).not_gt hx', rfl⟩, by simp [squash_zero]⟩
  · rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
    obtain rfl : v = 0 := hv
    exact h5 ⟨(squash 2 x, 0), ⟨h8 x hx, rfl⟩, by simp [squash_zero]⟩

variable {M N : ClosedFour} {f : C(M.carrier, N.carrier)} {D : Set N.carrier}
  {φ ψ : CellModel 2 2 → N.carrier}

/-- The normal coordinates of two tubes about a disc. -/
theorem IsCellTube.normal_coordinate (hφ : IsCellTube N φ) (hφD : ∀ p, φ p ∈ D ↔ p.2 = 0)
    (hψ : IsCellTube N ψ) (hψD : ∀ p, ψ p ∈ D ↔ p.2 = 0) {y : Plane} (hy : ψ (y, 0) ∈ range φ) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) (𝓡 2) 1 (fun p => (invFun φ (ψ p)).2) (y, 0) ∧
      (∀ᶠ z in 𝓝 y, (invFun φ (ψ (z, 0))).2 = 0) ∧ ∀ w : Plane,
        mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 2) (fun p => (invFun φ (ψ p)).2) (y, 0)
          ((0, w) : Plane × Plane) = 0 → w = 0 := by
  have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ (invFun φ ∘ ψ)
      (y, 0) := by
    refine (hψ.isLocalDiffeomorph _).comp _ _ ?_
    obtain ⟨p, hp⟩ := hy
    rw [← hp]
    exact hφ.isLocalDiffeomorphAt_invFun p
  have h2 : ∀ᶠ z in 𝓝 y, (invFun φ (ψ (z, 0))).2 = 0 := by
    have h3 : ContinuousAt (fun z : Plane => ψ (z, 0)) y :=
      (hψ.isLocalDiffeomorph _).contMDiffAt.continuousAt.comp
        (f := fun z : Plane => (z, (0 : Plane))) (by fun_prop)
    filter_upwards [h3 (hφ.isOpen_range.mem_nhds hy)] with z hz
    exact (hφD _).1 ((invFun_eq hz).symm ▸ (hψD _).2 rfl)
  refine ⟨contMDiffAt_snd.comp (y, (0 : Plane)) (h1.contMDiffAt.of_le (by simp)), h2,
    fun w hw => ?_⟩
  let G : Plane × Plane →L[ℝ] Plane × Plane :=
    mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (invFun φ ∘ ψ) (y, 0)
  have hG : ∀ v, G v = 0 → v = 0 := fun v hv =>
    (h1.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 hv
  have h4 : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) (𝓡 2) (fun p => (invFun φ (ψ p)).2) (y, 0)
      ((ContinuousLinearMap.snd ℝ Plane Plane).comp G) :=
    (hasMFDerivAt_snd _).comp ((y, 0) : CellModel 2 2)
      (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 : ∀ a, (G (a, 0)).2 = 0 := fun a => by
    have h6 := mfderiv_prodMk_zero h4.mdifferentiableAt h2 a
    rw [h4.mfderiv] at h6
    exact h6
  let A : Plane →ₗ[ℝ] Plane := ((ContinuousLinearMap.fst ℝ Plane Plane).comp
    (G.comp (ContinuousLinearMap.inl ℝ Plane Plane))).toLinearMap
  have hA : Injective A := (injective_iff_map_eq_zero A).2 fun a ha =>
    congrArg Prod.fst (hG (a, 0) (Prod.ext ha (h5 a)))
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hA (G (0, w)).1
  rw [h4.mfderiv] at hw
  have h7 : G ((0, w) - (a, 0)) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact Prod.ext ha.symm (Eq.trans hw (h5 a).symm)
  simpa using congrArg Prod.snd (hG _ h7)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {t : S × Plane → M.carrier}

/-- **A handle in a tube of the surface.** -/
theorem IsHandle.exists_fibreHandle {e : HandleModel → M.carrier} (he : IsHandle f D e)
    (hφ : IsCellTube N φ) (hφD : ∀ p, φ p ∈ D ↔ p.2 = 0) (hψ : IsCellTube N ψ)
    (hψD : ∀ p, ψ p ∈ D ↔ p.2 = 0)
    (hψe : ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel), ∃ x, f (e q) = ψ (x, q.2))
    (hf : ∀ p ∈ wedge, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) 1 f (e (p, 0))) {B R δ : ℝ}
    (hB : ∀ p ∈ wedge, ‖(invFun ψ (f (e (p, 0)))).1‖ ≤ B)
    (hψB : ∀ x, ‖x‖ ≤ B → ψ (x, 0) ∈ φ '' {p | ‖p.1‖ < R ∧ p.2 = 0})
    (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
    (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)
    (htr : range (fun z => t (z, 0)) = f ⁻¹' (φ '' {p | ‖p.1‖ < R ∧ p.2 = 0})) (hδ : 0 < δ)
    (htf : ∀ z v, ∃ x, f (t (z, v)) = φ (x, squash δ v)) :
    ∃ ε : Circle × Circle → S,
      (∀ p ∈ wedge, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ε p) ∧
      (∀ p ∈ wedge, (Surface.circleOrientation.prod Surface.circleOrientation).PreservesAt o ε p) ∧
      InjOn ε wedge ∧ (∀ p ∈ wedge, ∃ p' ∈ wedge, t (ε p, 0) = e (p', 0)) ∧
      tubeParity (firstTube fun q => t (ε q.1, q.2)) *
        tubeParity (secondTube fun q => t (ε q.1, q.2)) =
          tubeParity (firstTube e) * tubeParity (secondTube e) := by
  have hew : ∀ p ∈ wedge, e (p, 0) ∈ range fun z => t (z, 0) := fun p hp => by
    obtain ⟨x, hx⟩ := (hψe p hp).self_of_nhds
    rw [htr, mem_preimage, hx]
    refine hψB x ?_
    have h1 := hB p hp
    rwa [hx, leftInverse_invFun hψ.injective] at h1
  have : Nonempty (S × Plane) := ⟨((hew (1, 1) (.inl rfl)).choose, 0)⟩
  let g : HandleModel → S × Plane := invFun t ∘ e
  have hg : ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      g (p, 0) := fun p hp => by
    refine (he.isLocalDiffeomorphAt p hp).comp _ _ ?_
    obtain ⟨z, hz⟩ := hew p hp
    rw [← hz]
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ht (z, 0))
      ((Diffeomorph.refl ((𝓡 2).prod (𝓡 2)) (S × Plane) ∞).isLocalDiffeomorph (z, 0))
      (.of_forall (leftInverse_invFun hti))
  have hge : ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel), t (g q) = e q := fun p hp => by
    obtain ⟨z, hz⟩ := hew p hp
    filter_upwards [(he.isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt
      (ht.isOpen_range.mem_nhds ⟨(z, 0), hz⟩)] with q hq
    exact invFun_eq hq
  have hx : ∀ p ∈ wedge, ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 2) 1
      (fun q => (invFun ψ (f (e q))).1) (p, 0) := fun p hp => by
    obtain ⟨x, hx⟩ := (hψe p hp).self_of_nhds
    have h1 := (hψ.isLocalDiffeomorphAt_invFun (x, 0)).contMDiffAt.of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    rw [← hx] at h1
    exact contMDiffAt_fst.comp ((p, 0) : HandleModel) (h1.comp ((p, 0) : HandleModel)
      ((hf p hp).comp ((p, 0) : HandleModel)
        ((he.isLocalDiffeomorphAt p hp).contMDiffAt.of_le (by simp))))
  have hgx : ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel),
      squash δ (g q).2 = (invFun φ (ψ ((invFun ψ (f (e q))).1, q.2))).2 := fun p hp => by
    filter_upwards [hge p hp, hψe p hp] with q h1 ⟨x, h2⟩
    obtain ⟨x', h3⟩ := htf (g q).1 (g q).2
    rw [h2, leftInverse_invFun hψ.injective, ← h2, ← h1, h3, leftInverse_invFun hφ.injective]
  obtain ⟨h1, ρ, hρ, h2, h3, h4⟩ := exists_tubeParity_eq_of_normal he.isLocalDiffeomorphAt
    he.preservesAt he.injOn ht hg hge hx hB
    (fun y hy => hφ.normal_coordinate hφD hψ hψD (image_subset_range _ _ (hψB y hy))) hδ hgx
  let ε : Circle × Circle → S := fun p => (g (p, 0)).1
  have hε : ∀ p ∈ wedge, t (ε p, 0) = e (p, 0) := fun p hp => by
    obtain ⟨z, hz⟩ := hew p hp
    have h5 : g (p, 0) = (z, 0) := (congrArg (invFun t) hz.symm).trans (leftInverse_invFun hti _)
    exact (congrArg (fun q : S × Plane => t (q.1, 0)) h5).trans hz
  have hεi : InjOn ε wedge := fun p hp q hq h => he.injOn hp hq
    ((hε p hp).symm.trans ((congrArg (fun z => t (z, 0)) h).trans (hε q hq)))
  have hρd : ∀ v, MDifferentiableAt (𝓡 2) (𝓡 2) ρ v := fun v =>
    ρ.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
  have h5 : ∀ p ∈ wedge, handleOrientation.PreservesAt (o.prod (Manifold.Orientation.euclidean 2))
      (Prod.map ε ρ) (p, 0) := fun p hp =>
    Manifold.Orientation.PreservesAt.of_comp_left (hto _) (h2 p hp)
      ((ht _).mdifferentiableAt (by simp))
      (((h1 p hp).mdifferentiableAt (by simp)).prodMap (hρd 0))
  have h6 : ∀ p ∈ wedge, Bijective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) ε p) := fun p hp =>
    ((h1 p hp).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases hρ with rfl | rfl
  · refine ⟨ε, h1, fun p hp => ?_, hεi, fun p hp => ⟨p, hp, hε p hp⟩, ?_⟩
    · exact (h5 p hp).fst_of_prodMap ((Manifold.Orientation.euclidean 2).preservesAt_id 0) (h6 p hp)
        ((h1 p hp).mdifferentiableAt (by simp)) (hρd 0)
    · rw [h3, h4]
      rfl
  · have hw : ∀ p ∈ wedge, p.swap ∈ wedge := fun p hp => hp.symm
    have h7 : ∀ p ∈ wedge, (Surface.circleOrientation.prod Surface.circleOrientation).PreservesAt
        (-o) ε p := fun p hp => by
      have h8 := h5 p hp
      rw [← Manifold.Orientation.neg_prod_neg] at h8
      refine h8.fst_of_prodMap ?_ (h6 p hp) ((h1 p hp).mdifferentiableAt (by simp)) (hρd 0)
      refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_left fun h => ?_
      · exact ((flipY.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
          0).mfderivToContinuousLinearEquiv (by simp)).bijective
      · have h9 := Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.1 h
        exact h9.not_gt ((congrArg ContinuousLinearMap.det
          flipY.toContinuousLinearEquiv.hasFDerivAt.fderiv).trans_lt det_flipY_neg)
    refine ⟨ε ∘ Prod.swap, fun p hp => ?_, fun p hp => ?_, fun p hp q hq h => ?_,
      fun p hp => ⟨_, hw p hp, hε _ (hw p hp)⟩, ?_⟩
    · exact ((Diffeomorph.prodComm _ _ _ _ ∞).isLocalDiffeomorph p).comp _ _ (h1 _ (hw p hp))
    · have h8 := (h7 _ (hw p hp)).neg
      rw [Manifold.Orientation.neg_neg] at h8
      exact h8.comp (Manifold.Orientation.reverses_prod_swap_of_odd Surface.circleOrientation
        Surface.circleOrientation (by simp) p) ((h1 _ (hw p hp)).mdifferentiableAt (by simp))
          (((Diffeomorph.prodComm _ _ _ _ ∞).isLocalDiffeomorph p).mdifferentiableAt (by simp))
    · exact Prod.swap_injective (hεi (hw p hp) (hw q hq) h)
    · obtain ⟨h8, h9⟩ := tubeParity_swap (e := fun q => t (ε q.1, flipY q.2))
        (fun p hp => IsLocalDiffeomorphAt.comp (g := t) (f := Prod.map ε flipY) _ _
          ((h1 p hp).prodMap (flipY.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0))
            (ht _)) h2 fun p hp q hq h => hεi hp hq
              (Prod.ext_iff.1 (hti (a₁ := (ε p, flipY 0)) (a₂ := (ε q, flipY 0)) h)).1
      have h10 : (fun q : HandleModel => t (ε q.1.swap, flipY (flipY q.2))) =
          fun q => t ((ε ∘ Prod.swap) q.1, q.2) := by
        refine funext fun q => congrArg (fun v => t (ε q.1.swap, v)) ?_
        ext i
        fin_cases i <;> simp [flipY_apply]
      rw [h10] at h8 h9
      exact (congrArg₂ (· * ·) h8 h9).trans ((mul_comm _ _).trans (congrArg₂ (· * ·) h3 h4).symm)

/-- **The part over a disc is connected** if the part over a larger closed set is, and the map is
standard over the rim of the disc. -/
theorem IsCellTube.isConnected_preimage (hφ : IsCellTube N φ) (hφD : ∀ p, φ p ∈ D ↔ p.2 = 0)
    (hD : IsClosed D) (hc : IsConnected (f ⁻¹' D))
    (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0})) {R : ℝ} (hR : 1 < R) :
    IsConnected (f ⁻¹' (φ '' {p | ‖p.1‖ < R ∧ p.2 = 0})) := by
  have hφo : IsOpenMap φ := hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  have hφc := hφ.isLocalDiffeomorph.contMDiff.continuous
  let K : Set M.carrier := f ⁻¹' (D \ φ '' {p | ‖p.1‖ < R})
  let U : Set M.carrier := f ⁻¹' (φ '' {p | ‖p.1‖ ≤ 1 ∧ p.2 = 0})ᶜ
  have hK : IsClosed K := (hD.sdiff (hφo _ (isOpen_lt continuous_fst.norm
    continuous_const))).preimage f.continuous
  have hU : IsOpen U := by
    refine IsOpen.preimage f.continuous (isOpen_compl_iff.2 ?_)
    convert (((isCompact_closedBall (0 : Plane) 1).prod
      (isCompact_singleton (x := (0 : Plane)))).image hφc).isClosed
    ext p
    simp
  have h1 : f ⁻¹' D \ K = f ⁻¹' (φ '' {p | ‖p.1‖ < R ∧ p.2 = 0}) := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      obtain ⟨p, hp, hpy⟩ := not_not.1 fun h => hyK ⟨hy, h⟩
      exact ⟨p, ⟨hp, (hφD p).1 (hpy ▸ hy)⟩, hpy⟩
    · rintro ⟨p, hp, hpy⟩
      exact ⟨show f y ∈ D from hpy ▸ (hφD p).2 hp.2, fun h => h.2 ⟨p, hp.1, hpy⟩⟩
  have h2 : (f ⁻¹' D ∩ U) \ K = f ⁻¹' (φ '' ((fun x => (x, 0)) '' {x | 1 < ‖x‖ ∧ ‖x‖ < R})) := by
    ext y
    constructor
    · rintro ⟨⟨hy, hyU⟩, hyK⟩
      obtain ⟨p, hp, hpy⟩ := h1.subset ⟨hy, hyK⟩
      refine ⟨p, ⟨p.1, ⟨not_le.1 fun h => hyU ⟨p, ⟨h, hp.2⟩, hpy⟩, hp.1⟩, Prod.ext rfl hp.2.symm⟩,
        hpy⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hpy⟩
      obtain ⟨hy, hyK⟩ := h1.superset (show y ∈ _ from ⟨(x, 0), ⟨hx.2, rfl⟩, hpy⟩)
      refine ⟨⟨hy, ?_⟩, hyK⟩
      rintro ⟨p, hp, hpy'⟩
      obtain rfl := hφ.injective (hpy'.trans hpy.symm)
      exact hx.1.not_ge hp.1
  have hs' : IsStandardOver f (φ '' ((fun x => (x, 0)) '' {x | 1 < ‖x‖ ∧ ‖x‖ < R})) :=
    hs.mono (image_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx.1.le, rfl⟩))
  have h3 : IsPreconnected (f ⁻¹' (φ '' ((fun x => (x, 0)) '' {x | 1 < ‖x‖ ∧ ‖x‖ < R}))) :=
    hs'.isPreconnected_preimage (((isPreconnected_shell one_lt_two one_pos R).image _
      (Continuous.prodMk_left 0).continuousOn).image _ hφc.continuousOn)
  have hKU : K ⊆ U := fun y hy => by
    rintro ⟨p, hp, hpy⟩
    exact hy.2 ⟨p, hp.1.trans_lt hR, hpy⟩
  refine ⟨?_, h1 ▸ isPreconnected_diff_of_inter hc.isPreconnected hU hK hKU (h2 ▸ h3)⟩
  obtain ⟨r, hr1, hr2⟩ := exists_between hR
  have hr : ‖(EuclideanSpace.single 0 r : Plane)‖ = r := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  obtain ⟨y, hy⟩ := hs.subset_range ⟨(EuclideanSpace.single 0 r, 0), ⟨hr.symm ▸ hr1.le, rfl⟩, rfl⟩
  exact ⟨y, _, ⟨hr.symm ▸ hr2, rfl⟩, hy.symm⟩

/-- **The handles of the surface over a triangle in one tube.** -/
theorem HasArf.exists_fibreHandles {T : TriangulationB N.carrier} (hT : T.IsOfClass (𝓡∂ 4) ∞)
    {f : C(M.carrier, N.carrier)} {s : T.Simplex 2} (hb : ∀ q, carrier T q ⊂ s.1 → IsStandardAt f q)
    {V : Set N.carrier} (hV : IsOpen V) (hsV : ∀ q, carrier T q = s.1 → q ∈ V) {a : ZMod 2}
    (h : HasArf f (T.simplex s.1) a) {R : ℝ} (hR : 1 < R) :
    ∃ φ : CellModel 2 2 → N.carrier, IsCellTube N φ ∧ range φ ⊆ V ∧
      (∀ p, φ p ∈ T.simplex s.1 ↔ p.2 = 0) ∧
      T.simplex s.1 ⊆ {q | IsStandardAt f q} ∪ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0} ∧
      IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
        (_ : IsManifold (𝓡 2) ∞ S) (_ : ConnectedSpace S) (o : Manifold.Orientation (𝓡 2) S)
        (t : S × EuclideanSpace ℝ (Fin 2) → M.carrier),
        IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t ∧ Injective t ∧
        (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t ∧
        range (fun p => t (p, 0)) = f ⁻¹' (φ '' {p | ‖p.1‖ < R ∧ p.2 = 0}) ∧
        (∃ δ > 0, ∀ p v, ∃ x, f (t (p, v)) = φ (x, squash δ v)) ∧
        ∃ (g : ℕ) (ε : Fin g → Circle × Circle → S), IsHandleSystem o ε ∧
          Surface.IsOfType ↥(f ⁻¹' T.simplex s.1) g 1 0 ∧
          a = ∑ i, tubeParity (firstTube fun p => t (ε i p.1, p.2)) *
            tubeParity (secondTube fun p => t (ε i p.1, p.2)) := by
  obtain ⟨hr, g, e, hg, he, hd, rfl⟩ := h
  choose ψ hψ hψD hψe using fun i => (he i).exists_tube
  -- the discs about the circles of the handles
  have hB : ∀ i, ∃ B : ℝ, ∀ p ∈ wedge, ‖(invFun (ψ i) (f (e i (p, 0)))).1‖ ≤ B := fun i =>
    isCompact_wedge.exists_bound_of_continuousOn fun p hp => by
      obtain ⟨x, hx⟩ := (hψe i p hp).self_of_nhds
      have h1 := ((hψ i).isLocalDiffeomorphAt_invFun (x, 0)).contMDiffAt.continuousAt
      rw [← hx] at h1
      have h2 : ContinuousAt (fun p => f (e i (p, 0))) p :=
        f.continuous.continuousAt.comp (f := fun p => e i (p, 0))
          (((he i).isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt.comp (f := fun p => (p, 0))
            (by fun_prop))
      exact (continuousAt_fst.comp (ContinuousAt.comp (f := fun p => f (e i (p, 0))) h1
        h2)).continuousWithinAt
  choose B hB using hB
  have hK : IsClosed (⋃ i, (fun x => ψ i (x, 0)) '' closedBall 0 (B i)) :=
    isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image
      ((hψ i).isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_left 0))).isClosed
  -- the tube about the triangle contains them
  obtain ⟨φ, hφ, hφV, hφD, hφU, hφU'⟩ := exists_isCellTube_simplex_subset hT s (l := 2) rfl
    ((isOpen_setOf_isStandardAt f.continuous).inter hK.isOpen_compl) (fun q hq => ⟨hb q hq, by
      intro h
      obtain ⟨i, x, -, rfl⟩ := mem_iUnion.1 h
      exact hq.ne (carrier_eq_of_injective (c := fun x => ψ i (x, 0))
        ((hψ i).isLocalDiffeomorph.contMDiff.continuous.comp (.prodMk_left _))
        ((hψ i).injective.comp (Prod.mk_left_injective _)) (fun x => (hψD i _).2 rfl) x)⟩) hV hsV
  have hφs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}) := fun q hq => (hφU' hq).1
  have hreg := hφ.isRegularFibre hφD hr
  obtain ⟨S, _, _, _, o, t, ht, hti, hto, htr, δ, hδ, htf⟩ := hreg.exists_fibreTube hφ R
  have hψB : ∀ i x, ‖x‖ ≤ B i → ψ i (x, 0) ∈ φ '' {p | ‖p.1‖ < R ∧ p.2 = 0} := fun i x hx => by
    obtain ⟨p, hp, hpx⟩ := (hφU ((hψD i (x, 0)).2 rfl)).resolve_left fun h =>
      h.2 (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx, rfl⟩)
    exact ⟨p, ⟨hp.1.trans hR, hp.2⟩, hpx⟩
  have hf : ∀ i, ∀ p ∈ wedge, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) 1 f (e i (p, 0)) := fun i p hp => by
    obtain ⟨x, hx⟩ := (hψe i p hp).self_of_nhds
    have h1 := hB i p hp
    rw [hx, leftInverse_invFun (hψ i).injective] at h1
    obtain ⟨q, hq, hqx⟩ := hψB i x h1
    exact (hreg _ ⟨q, hq.2, hqx.trans hx.symm⟩).1.self_of_nhds.of_le (by simp)
  have hc := hφ.isConnected_preimage hφD (isClosed_simplex s.1)
    (isConnected_iff_connectedSpace.2 hg.connectedSpace) hφs hR
  have hS : ConnectedSpace S := by
    let j := ((ht.isLocalHomeomorph.isOpenEmbedding_of_injective hti).isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : Plane))).toHomeomorph
    have : ConnectedSpace ↥(range (t ∘ fun z => (z, 0))) :=
      isConnected_iff_connectedSpace.1 (htr.symm ▸ hc)
    exact j.symm.surjective.connectedSpace j.symm.continuous
  choose ε h1 h2 h3 h4 h5 using fun i => (he i).exists_fibreHandle hφ hφD (hψ i) (hψD i) (hψe i)
    (hf i) (hB i) (hψB i) ht hti hto htr hδ htf
  refine ⟨φ, hφ, hφV, hφD, hφU.trans (union_subset_union_left _ inter_subset_left), hφs, S, _, _, _,
    hS, o, t, ht, hti, hto, htr, ⟨δ, hδ, htf⟩, g, ε, ⟨h1, h2, h3, fun i j hij => ?_⟩, hg,
    Finset.sum_congr rfl fun i _ => (h5 i).symm⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
  obtain ⟨p', hp', h6⟩ := h4 i p hp
  obtain ⟨q', hq', h7⟩ := h4 j q hq
  exact disjoint_left.1 (hd hij) ⟨p', hp', rfl⟩
    ⟨q', hq', h7.symm.trans ((congrArg (fun z => t (z, 0)) hpq).trans h6)⟩

end HandleCalculus.Gompf
