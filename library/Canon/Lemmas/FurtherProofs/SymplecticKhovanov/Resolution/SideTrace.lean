import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.SphereBundle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ProperImage
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SideSpheres

/-!
# Bundles of spheres over resolutions

The spheres over a segment between two of three close points give a bundle over a submanifold of a
product with planes.  It has the shape of a resolution if the submanifold has.

## Main definitions

* `SymplecticKhovanov.sideMap ε η P Ψ`: the embedding of the bundle.

## Main results

* `SymplecticKhovanov.IsSideChart.isTrace`
* `SymplecticKhovanov.IsSideChart.isExactFor`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Matrix Metric
open FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

noncomputable section

namespace SymplecticKhovanov

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {N : ℕ}

/-- The matrix over a point of the bundle. -/
def sidePoint (ε : Bool) (η : ℝ) (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3)) : E₀ × Matrix (Fin 2) (Fin 2) ℂ :=
  (x.1.fst, sideMatrix ε η (P x.1.fst) x.2)

/-- The embedding of the bundle. -/
def sideMap (ε : Bool) (η : ℝ) (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E) (x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3)) :
    PlaneSpace E N :=
  WithLp.toLp 2 (Ψ (sidePoint ε η P x), x.1.snd)

/-- Coordinates in which the bundle over `V` is embedded. -/
structure IsSideChart (ε : Bool) (η : ℝ) (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E) (V : Set (PlaneSpace E₀ N)) : Prop where
  pos : 0 < η
  contDiff_projection : ContDiff ℝ ∞ P
  projection : ∀ p ∈ V, (P p.fst).trace = 1 ∧ (P p.fst).det = 0
  contDiff_chart : ContDiff ℝ ∞ Ψ
  injOn : InjOn Ψ (sidePoint ε η P '' V ×ˢ sphere 0 1)
  immersive : ∀ x ∈ V ×ˢ sphere 0 1, Injective (fderiv ℝ Ψ (sidePoint ε η P x))

namespace IsSideChart

variable {ε : Bool} {η : ℝ} {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ}
  {Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E} {V : Set (PlaneSpace E₀ N)} (h : IsSideChart ε η P Ψ V)
include h

/-- The matrix is a smooth function. -/
theorem contDiff_sidePoint : ContDiff ℝ ∞ (sidePoint ε η P :
    PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) → _) := by
  have h1 : ContDiff ℝ ∞ fun x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) => x.1.fst :=
    (WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).contDiff.comp contDiff_fst
  have h2 := (contDiff_sideMatrix (ε := ε) h.pos).comp
    ((h.contDiff_projection.comp h1).prodMk contDiff_snd)
  exact h1.prodMk h2

/-- The map is smooth. -/
theorem contDiff_sideMap : ContDiff ℝ ∞ (sideMap ε η P Ψ :
    PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) → _) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm.contDiff.comp
    ((h.contDiff_chart.comp h.contDiff_sidePoint).prodMk
      ((WithLp.sndL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).contDiff.comp contDiff_fst))

/-- Its derivative. -/
theorem fderiv_sideMap (x w : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (sideMap ε η P Ψ) x w = WithLp.toLp 2 (fderiv ℝ Ψ (sidePoint ε η P x)
      (fderiv ℝ (sidePoint ε η P) x w), w.1.snd) := by
  have h1 := (h.contDiff_chart.differentiable (by simp) (sidePoint ε η P x)).hasFDerivAt.comp x
    (h.contDiff_sidePoint.differentiable (by simp) x).hasFDerivAt
  have h2 := (WithLp.sndL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  exact DFunLike.congr_fun ((WithLp.prodContinuousLinearEquiv 2 ℝ E
    (EuclideanSpace ℂ (Fin N))).symm.toContinuousLinearMap.hasFDerivAt.comp x
      (h1.prodMk h2)).fderiv w

/-- The points of the bundle. -/
theorem mem_image_sideMap_iff {w : PlaneSpace E N} :
    w ∈ sideMap ε η P Ψ '' V ×ˢ sphere 0 1 ↔
      ∃ z ∈ V, ∃ m ∈ arcMatrices (P z.fst) (-η ^ 2) 0 (sideArc ε η),
        w = planePoint (Ψ (z.fst, m)) z.snd := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := h.projection _ hx.1
    exact ⟨x.1, hx.1, _, (image_sideMatrix h.pos h1 h2).le ⟨x.2, hx.2, rfl⟩, rfl⟩
  · rintro ⟨z, hz, m, hm, rfl⟩
    obtain ⟨h1, h2⟩ := h.projection _ hz
    obtain ⟨v, hv, rfl⟩ := (image_sideMatrix h.pos h1 h2).ge hm
    exact ⟨(z, v), ⟨hz, hv⟩, rfl⟩

/-- The points over a point of the planes. -/
theorem planePoint_mem_image_iff {K : Set E₀} {ζ : Fin N → ℂ}
    (hK : ∀ Q, planePoint Q ζ ∈ V ↔ Q ∈ K) (y : E) :
    planePoint y ζ ∈ sideMap ε η P Ψ '' V ×ˢ sphere 0 1 ↔
      y ∈ arcSet P Ψ (-η ^ 2) 0 (sideArc ε η) K := by
  rw [h.mem_image_sideMap_iff]
  constructor
  · rintro ⟨z, hz, m, hm, h1⟩
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (WithLp.toLp_injective 2 h1)
    refine ⟨z.fst, (hK _).1 ?_, m, hm, rfl⟩
    rwa [WithLp.toLp_injective 2 h2]
  · rintro ⟨Q, hQ, m, hm, rfl⟩
    exact ⟨planePoint Q ζ, (hK Q).2 hQ, m, hm, rfl⟩

/-- The map is injective. -/
theorem injOn_sideMap : InjOn (sideMap ε η P Ψ) (V ×ˢ sphere 0 1) := by
  intro x hx y hy hxy
  obtain ⟨F, -, hF⟩ := exists_leftInverse_sideMatrix (ε := ε) h.pos
  obtain ⟨h1, h2⟩ : Ψ (sidePoint ε η P x) = Ψ (sidePoint ε η P y) ∧ x.1.snd = y.1.snd :=
    Prod.mk.inj (WithLp.toLp_injective 2 hxy)
  obtain ⟨h3, h4⟩ := Prod.mk.inj (h.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h1)
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext h3 h2)) ?_
  obtain ⟨h5, h6⟩ := h.projection _ hx.1
  rw [← hF _ x.2 h5 h6, h4, h3]
  rw [h3] at h5 h6
  exact hF _ y.2 h5 h6

/-- The map is an immersion. -/
theorem eq_zero_of_fderiv_sideMap {x w : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ V ×ˢ sphere 0 1)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ (V ×ˢ sphere 0 1) x))
    (hxw : fderiv ℝ (sideMap ε η P Ψ) x w = 0) : w = 0 := by
  obtain ⟨F, hF, hF'⟩ := exists_leftInverse_sideMatrix (ε := ε) h.pos
  rw [h.fderiv_sideMap] at hxw
  obtain ⟨h1, h2⟩ := Prod.mk.inj (WithLp.toLp_injective 2
    (hxw.trans (WithLp.toLp_zero 2).symm))
  have hm := (h.contDiff_sidePoint.differentiable (by simp) x).hasFDerivAt
  replace h1 : fderiv ℝ (sidePoint ε η P) x w = 0 := h.immersive x hx (h1.trans (map_zero _).symm)
  have h3 : w.1.fst = 0 := by
    have h3 := DFunLike.congr_fun (hm.fst.unique
      ((WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp x
        (hasFDerivAt_fst (𝕜 := ℝ) (p := x)))) w
    exact h3.symm.trans (congrArg Prod.fst h1)
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext h3 h2)) ?_
  have h4 : ContDiff ℝ ∞ fun z : E₀ × Matrix (Fin 2) (Fin 2) ℂ => F (P z.1, z.2) :=
    hF.comp ((h.contDiff_projection.comp contDiff_fst).prodMk contDiff_snd)
  have h5 := (h4.differentiable (by simp) (sidePoint ε η P x)).hasFDerivAt.comp x hm
  have h6 := fderiv_apply_eq_of_eqOn_span hx hw h5.differentiableAt
    (hasFDerivAt_snd (𝕜 := ℝ)).differentiableAt fun y hy =>
      hF' _ y.2 (h.projection _ hy.1).1 (h.projection _ hy.1).2
  rw [h5.fderiv, (hasFDerivAt_snd (𝕜 := ℝ)).fderiv] at h6
  exact h6.symm.trans ((congrArg (fderiv ℝ _ _) h1).trans (map_zero _))

variable [FiniteDimensional ℂ E₀]

/-- The map is proper. -/
theorem isCompact_inter_preimage (hV : IsClosed V) (hb : Bornology.IsBounded (WithLp.fst '' V))
    (R : ℝ) : IsCompact (V ×ˢ sphere 0 1 ∩ sideMap ε η P Ψ ⁻¹' closedBall 0 R) := by
  have := FiniteDimensional.proper ℂ E₀
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall 0
  have h1 : IsCompact ((WithLp.toLp 2 '' (closedBall (0 : E₀) R₀ ×ˢ
      closedBall (0 : EuclideanSpace ℂ (Fin N)) R)) ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      (WithLp.prod_continuous_toLp 2 _ _)).prod (isCompact_sphere _ _)
  refine h1.of_isClosed_subset ((hV.prod isClosed_sphere).inter
    (isClosed_closedBall.preimage h.contDiff_sideMap.continuous)) ?_
  rintro x ⟨hx, hxR⟩
  refine ⟨⟨(x.1.fst, x.1.snd), ⟨hR₀ ⟨x.1, hx.1, rfl⟩, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩, hx.2⟩
  exact (WithLp.norm_snd_le (x := sideMap ε η P Ψ x)).trans (mem_closedBall_zero_iff.1 hxR)

/-- The bundle is bounded over the planes. -/
theorem isBounded_image (hb : Bornology.IsBounded (WithLp.fst '' V)) :
    Bornology.IsBounded (WithLp.fst '' (sideMap ε η P Ψ '' V ×ˢ sphere 0 1)) := by
  have := FiniteDimensional.proper ℂ E₀
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have h1 := (contDiff_sideMatrix (ε := ε) h.pos).continuous.comp
    ((h.contDiff_projection.continuous.comp continuous_fst).prodMk
      (continuous_snd (X := E₀) (Y := EuclideanSpace ℝ (Fin 3))))
  have h2 := h.contDiff_chart.continuous.comp (continuous_fst.prodMk h1)
  refine (((isCompact_closedBall (0 : E₀) R).prod (isCompact_sphere 0 1)).image
    h2).isBounded.subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨(x.1.fst, x.2), ⟨hR ⟨x.1, hx.1, rfl⟩, hx.2⟩, rfl⟩

variable [FiniteDimensional ℂ E] {m : ℕ} (hV : HigherBord.IsSubmanifold m V) (hc : IsClosed V)
  (hb : Bornology.IsBounded (WithLp.fst '' V))
include hV hc hb

/-- **The bundle is a closed submanifold**, with these tangent vectors. -/
theorem isSubmanifold_image :
    HigherBord.IsSubmanifold (m + 2) (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) ∧
    IsClosed (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) ∧
    (∀ x ∈ V ×ˢ sphere 0 1, tangent (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) (sideMap ε η P Ψ x) =
      (Submodule.span ℝ (tangentConeAt ℝ (V ×ˢ sphere 0 1) x)).map (fderiv ℝ (sideMap ε η P Ψ) x :
        PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] PlaneSpace E N)) ∧
    ∃ g : PlaneSpace E N → PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ g ∧ ∀ x ∈ V ×ˢ sphere 0 1, g (sideMap ε η P Ψ x) = x := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  exact isSubmanifold_image_of_isCompact_preimage (isSubmanifold_prod_sphere hV).1
    h.contDiff_sideMap h.injOn_sideMap (fun x hx w hw => h.eq_zero_of_fderiv_sideMap hx hw)
      (h.isCompact_inter_preimage hc hb)

/-- The bundle is simply connected. -/
theorem simplyConnectedSpace_image [SimplyConnectedSpace V] :
    SimplyConnectedSpace (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) := by
  obtain ⟨-, -, -, g, hg, hg'⟩ := h.isSubmanifold_image hV hc hb
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := SimplyConnectedSpace.prod (X := V) (Y := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have := (Homeomorph.Set.prod V
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toHomotopyEquiv.simplyConnectedSpace
  exact SymplecticKhovanov.simplyConnectedSpace_image h.contDiff_sideMap.continuous hg.continuous
    hg'

/-- The bundle has a stable frame. -/
theorem isStablyFramed_image (hf : IsStablyFramed m V) :
    IsStablyFramed (m + 2) (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  obtain ⟨-, -, ht, g, hg, hg'⟩ := h.isSubmanifold_image hV hc hb
  obtain ⟨f, hf, hfV⟩ := hf
  obtain ⟨f', hf', hfV'⟩ := exists_frame_prod_sphere hV hf hfV
  exact SymplecticKhovanov.isStablyFramed_image h.contDiff_sideMap hg hg' ht hf' hfV'

/-- The tangent spaces of the bundle split over the planes. -/
theorem exists_splitting_image {p : PlaneSpace E N} (hp : p ∈ sideMap ε η P Ψ '' V ×ˢ sphere 0 1)
    {k : Fin N} (hs : ∀ p ∈ V, ∃ U ∈ 𝓝 p, ∃ A : PlaneSpace E₀ N → PlaneSpace E₀ N →L[ℝ]
      PlaneSpace E₀ N, ContDiffOn ℝ ∞ A U ∧ ∀ q ∈ V ∩ U, ∀ v ∈ tangent V q,
        A q v ∈ tangent V q ∧ (A q v).snd = EuclideanSpace.single k (v.snd k)) :
    ∃ U ∈ 𝓝 p, ∃ A : PlaneSpace E N → PlaneSpace E N →L[ℝ] PlaneSpace E N,
      ContDiffOn ℝ ∞ A U ∧ ∀ q ∈ sideMap ε η P Ψ '' V ×ˢ sphere 0 1 ∩ U,
        ∀ v ∈ tangent (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) q,
          A q v ∈ tangent (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) q ∧
            (A q v).snd = EuclideanSpace.single k (v.snd k) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  obtain ⟨-, -, ht, g, hg, hg'⟩ := h.isSubmanifold_image hV hc hb
  obtain ⟨x₀, hx₀, rfl⟩ := hp
  obtain ⟨U, hU, A, hA, hAU⟩ := hs x₀.1 hx₀.1
  have hm := h.contDiff_sideMap
  refine ⟨(fun q => (g q).1) ⁻¹' U, hg.continuous.fst.continuousAt (by rwa [hg' x₀ hx₀]), fun q =>
    (fderiv ℝ (sideMap ε η P Ψ) (g q)).comp ((ContinuousLinearMap.inl ℝ _ _).comp
      ((A (g q).1).comp ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ g q)))), ?_, ?_⟩
  · exact ((hm.fderiv_right (m := ∞) (by simp)).comp hg).contDiffOn.clm_comp
      (contDiffOn_const.clm_comp ((hA.comp hg.fst.contDiffOn fun q hq => hq).clm_comp
        (contDiffOn_const.clm_comp (hg.fderiv_right (by simp)).contDiffOn)))
  · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩ v hv
    rw [ht x hx] at hv ⊢
    obtain ⟨w, hw, rfl⟩ := hv
    rw [mem_preimage, hg' x hx] at hxU
    have h1 : fderiv ℝ g (sideMap ε η P Ψ x) (fderiv ℝ (sideMap ε η P Ψ) x w) = w := by
      simpa using fderiv_comp_leftInverse_apply hm hg hg' differentiable_id hx hw
    have hw' := ((isSubmanifold_prod_sphere hV).2 x hx w).1 hw
    obtain ⟨h2, h3⟩ := hAU x.1 ⟨hx.1, hxU⟩ w.1 hw'.1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe, hg' x hx, h1]
    refine ⟨⟨(A x.1 w.1, 0), ((isSubmanifold_prod_sphere hV).2 x hx _).2
      ⟨h2, inner_zero_right _⟩, rfl⟩, ?_⟩
    rw [h.fderiv_sideMap, h.fderiv_sideMap]
    exact h3

omit hV hc hb in
/-- **The bundle over a resolution has the shape of a resolution.** -/
theorem isTrace {d : ℕ} {K : Set E₀} {L : (Fin N → Bool) → Set E₀} {r : ℝ}
    (hV : IsTrace d K L V r) : IsTrace (d + 2) (arcSet P Ψ (-η ^ 2) 0 (sideArc ε η) K)
      (fun S => arcSet P Ψ (-η ^ 2) 0 (sideArc ε η) (L S))
      (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) r := by
  have hdim : d + 2 + N = d + N + 2 := by omega
  have := hV.simplyConnected
  obtain ⟨h1, h2, -⟩ := h.isSubmanifold_image hV.isSubmanifold hV.isClosed hV.isBounded
  have hu : ∀ (x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3)) (ζ : Fin N → ℂ),
      planePoint x.1.fst ζ ∈ V → x.2 ∈ sphere 0 1 →
        planePoint (sideMap ε η P Ψ x).fst ζ ∈ sideMap ε η P Ψ '' V ×ˢ sphere 0 1 :=
    fun x ζ hx hx' => ⟨(planePoint x.1.fst ζ, x.2), ⟨hx, hx'⟩, rfl⟩
  exact {
    isSubmanifold := hdim ▸ h1
    isClosed := h2
    isBounded := h.isBounded_image hV.isBounded
    simplyConnected := h.simplyConnectedSpace_image hV.isSubmanifold hV.isClosed hV.isBounded
    isStablyFramed := hdim ▸ h.isStablyFramed_image hV.isSubmanifold hV.isClosed hV.isBounded
      hV.isStablyFramed
    mem_quadrants := by
      rintro _ ⟨x, hx, rfl⟩ k
      exact hV.mem_quadrants x.1 hx.1 k
    pos := hV.pos
    mem_axes := by
      rintro _ ⟨x, hx, rfl⟩ k hk
      exact hV.mem_axes x.1 hx.1 k hk
    update_mem := by
      rintro _ ⟨x, hx, rfl⟩ k hk c hc
      exact hu x _ (hV.update_mem x.1 hx.1 k hk c hc) hx.2
    exists_diagonal := by
      obtain ⟨ρ, hρ, h3⟩ := hV.exists_diagonal
      refine ⟨ρ, hρ, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ k hk
      obtain ⟨h4, h5⟩ := h3 x.1 hx.1 k hk
      exact ⟨h4, fun c hc => hu x _ (h5 c hc) hx.2⟩
    exists_splitting := fun p hp k => h.exists_splitting_image hV.isSubmanifold hV.isClosed
      hV.isBounded hp fun p hp => hV.exists_splitting p hp k
    mem_zero_iff := h.planePoint_mem_image_iff hV.mem_zero_iff
    mem_corner_iff := fun S => h.planePoint_mem_image_iff (hV.mem_corner_iff S) }

/-- **The bundle is exact for a potential** that is a multiple of that of the metrics, if `V` is
exact for the flat potential. -/
theorem isExactFor {F₀ : Set E₀} (hVF : V ⊆ overPlanes F₀ N)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) (he : IsExactFor (fun p => ‖p‖ ^ 2 / 4) V)
    (hP : ContDiff ℂ ω P) (hΨ : Differentiable ℂ Ψ) {Φ : E → ℝ} (hΦ : Differentiable ℝ Φ) {c : ℝ}
    (hΦc : ∀ x ∈ V ×ˢ sphere 0 1, ∀ w, potentialForm Φ (Ψ (sidePoint ε η P x))
      (fderiv ℂ Ψ (sidePoint ε η P x) w) =
        c * potentialForm (matrixPotential fun z => splitMetric 1 (P z.1)) (sidePoint ε η P x) w) :
    IsExactFor (fun q => Φ q.fst + c * (‖q.snd‖ ^ 2 / 4)) (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  obtain ⟨-, -, ht, g, hg, hg'⟩ := h.isSubmanifold_image hV hc hb
  obtain ⟨k, hk, hk'⟩ := he
  refine isExactFor_image h.contDiff_sideMap hg hg' ht (k := fun x => c * k x.1)
    (contDiff_const.mul (hk.comp contDiff_fst)) fun x hx w hw => ?_
  have hw' := ((isSubmanifold_prod_sphere hV).2 x hx w).1 hw
  have h1 : fderiv ℝ (fun x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) => c * k x.1) x w =
      c * fderiv ℝ k x.1 w.1 :=
    DFunLike.congr_fun (((hk.differentiable (by simp) x.1).hasFDerivAt.comp x
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).const_mul c).fderiv w
  have h2 : potentialForm (fun p : PlaneSpace E₀ N => ‖p‖ ^ 2 / 4) x.1 w.1 =
      liouvilleForm x.1 w.1 := by
    simpa using potentialForm_flat 1 x.1 w.1
  have h3 : fderiv ℝ Ψ (sidePoint ε η P x) = (fderiv ℂ Ψ (sidePoint ε η P x)).restrictScalars ℝ :=
    ((hΨ _).hasFDerivAt.restrictScalars ℝ).fderiv
  have h4 := (WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h5 := h.contDiff_sidePoint.differentiable (by simp) x
  have h6 := potentialForm_sideMatrix (ε := ε) h.pos hx hw hP hF h4.differentiableAt
    differentiableAt_snd (fun y hy => hVF hy.1) fun y hy => mem_sphere_zero_iff_norm.1 hy.2
  have h7 : fderiv ℝ (sidePoint ε η P) x w = (fderiv ℝ (fun y => (sidePoint ε η P y).1) x w,
      fderiv ℝ (fun y => (sidePoint ε η P y).2) x w) :=
    DFunLike.congr_fun (h5.fst.fderiv_prodMk h5.snd) w
  rw [h1, ← hk' x.1 hx.1 w.1 hw'.1, h2, liouvilleForm_withLp, h.fderiv_sideMap,
    potentialForm_planes (hΦ _), mul_add, h3]
  refine congrArg (· + _) ((hΦc x hx _).trans (congrArg (c * ·) ?_))
  rw [h7]
  refine h6.trans ?_
  rw [h4.fderiv]
  rfl

end IsSideChart

end SymplecticKhovanov
