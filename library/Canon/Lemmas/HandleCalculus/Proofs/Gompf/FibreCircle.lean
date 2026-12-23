/-
Circle tubes over a triangle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellRegular
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleTubes
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexInterior

/-!
# Circle tubes over a triangle

Let a four-manifold over the triangulated four-manifold `N` be regular over a triangle.  A circle of
its part over the triangle has a thin tube which lies over a tube about the triangle, such that the
normal coordinate consists of the first two coordinates of the circle tube.

## Main definitions

* `HandleCalculus.Gompf.planePart`: the first two coordinates.
* `HandleCalculus.Gompf.IsGoodCut`: good circles that cut the part over a triangle into a planar
  piece.
* `HandleCalculus.Gompf.IsFibreCircle`: a thin circle tube over a triangle.

## Main results

* `HandleCalculus.Gompf.IsGoodCut.exists_isFibreCircle`: the thin tubes.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour CircleModel IsCircleTube thinCircle squash squash_zero
  norm_squash_lt squash_eq_zero_iff injective_squash isLocalDiffeomorph_squash preserves_squash)
open EulerVect (carrier)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- The first two coordinates. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => !₂[a 0, a 1]
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun c a => by ext i; fin_cases i <;> rfl }

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- The part of `M` over the triangle `D` is a connected surface with one boundary circle, as many
disjoint good circles as it has handles cut it into a connected piece, and the first two coordinates
of their tubes are normal to it. -/
structure IsGoodCut (f : M.carrier → N.carrier) (D : Set N.carrier) {g : ℕ}
    (V : Fin g → CircleModel → M.carrier) : Prop where
  isRegularOver : ∀ y, f y ∈ D → IsStandardAt f (f y) ∨ IsRegularOver f D y
  isOfType : Surface.IsOfType ↥(f ⁻¹' D) g 1 0
  isCircleTube : ∀ i, IsCircleTube M (V i)
  tubeParity_eq_zero : ∀ i, tubeParity (V i) = 0
  disjoint : Pairwise fun i j =>
    Disjoint (range fun θ => V i (0, θ)) (range fun θ => V j (0, θ))
  isPreconnected : IsPreconnected (f ⁻¹' D \ ⋃ i, range fun θ => V i (0, θ))
  exists_tube : ∃ φ : CellModel 2 2 → N.carrier, IsCellTube N φ ∧ (∀ p, φ p ∈ D ↔ p.2 = 0) ∧
    ∃ δ > 0, ∀ i θ, ∀ᶠ q in 𝓝 ((0, θ) : CircleModel), ∃ x,
      f (V i q) = φ (x, squash δ (planePart q.1))

/-- A circle tube of `M` over the triangle `s`: it lies over the tube `ψ` about the triangle, and
the normal coordinate consists of the first two coordinates in the ball of radius `r`.  The
coordinate along the triangle is `x`; if it is multiplied by numbers between zero and one, the
points stay in a compact part of the open star of the triangle. -/
structure IsFibreCircle (f : M.carrier → N.carrier) (s : T.Simplex 2) (r : ℝ)
    (ψ : CellModel 2 2 → N.carrier) (x : CircleModel → EuclideanSpace ℝ (Fin 2))
    (U : CircleModel → M.carrier) : Prop where
  isCellTube : IsCellTube N ψ
  mem_iff : ∀ p, ψ p ∈ T.simplex s.1 ↔ p.2 = 0
  contMDiff : ContMDiff ((𝓡 3).prod (𝓡 1)) (𝓡 2) ∞ x
  apply_eq : ∀ p, f (U p) = ψ (x p, planePart (squash r p.1))
  exists_isCompact : ∃ C, IsCompact C ∧ (∀ q ∈ C, s.1 ⊆ carrier T q) ∧
    ∀ c ∈ unitInterval, ∀ p a, ψ (c • x p, planePart (squash r a)) ∈ C

/-- A tube made thinner. -/
theorem IsCellTube.thin_right {k l : ℕ} {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    {δ : ℝ} (hδ : 0 < δ) : IsCellTube N fun p => φ (p.1, squash δ p.2) := by
  have h : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) ((𝓡 k).prod (𝓡 l)) ∞
      (Prod.map id (squash δ) : CellModel k l → CellModel k l) := fun p =>
    ((Diffeomorph.refl (𝓡 k) _ ∞).isLocalDiffeomorph p.1).prodMap (isLocalDiffeomorph_squash hδ _)
  refine ⟨fun p => (h p).comp _ _ (hφ.isLocalDiffeomorph _),
    hφ.injective.comp (injective_id.prodMap (injective_squash hδ)), fun p => ?_⟩
  exact (hφ.preserves _).comp (.prodMap ((Manifold.Orientation.euclidean k).preservesAt_id p.1)
    (preserves_squash hδ p.2) mdifferentiableAt_id
      ((isLocalDiffeomorph_squash hδ).mdifferentiable (by simp) _))
    ((hφ.isLocalDiffeomorph _).mdifferentiableAt (by simp)) ((h p).mdifferentiableAt (by simp))

/-- **A circle tube over a triangle** may be made thin. -/
theorem exists_isFibreCircle {f : C(M.carrier, N.carrier)} {s : T.Simplex 2}
    (hf : ∀ y, f y ∈ T.simplex s.1 → IsStandardAt f (f y) ∨ IsRegularOver f (T.simplex s.1) y)
    {ψ : CellModel 2 2 → N.carrier} (hψ : IsCellTube N ψ)
    (hψD : ∀ p, ψ p ∈ T.simplex s.1 ↔ p.2 = 0) {V : CircleModel → M.carrier} (hV : IsCircleTube M V)
    (hVψ : ∀ θ, ∀ᶠ q in 𝓝 ((0, θ) : CircleModel), ∃ x, f (V q) = ψ (x, planePart q.1))
    {O : Set M.carrier} (hO : IsOpen O) (hVO : ∀ θ, V (0, θ) ∈ O) :
    ∃ (r : ℝ) (x : CircleModel → EuclideanSpace ℝ (Fin 2)), 0 < r ∧ r < 1 ∧
      range (thinCircle r V) ⊆ O ∧ IsFibreCircle f s r ψ x (thinCircle r V) := by
  have hVc := hV.isOpenEmbedding.continuous
  have hfV : ∀ θ, ∃ x, f (V (0, θ)) = ψ (x, 0) := fun θ => by
    simpa using (hVψ θ).self_of_nhds
  -- the coordinate along the triangle
  let x₀ : CircleModel → EuclideanSpace ℝ (Fin 2) := fun p => (invFun ψ (f (V p))).1
  have hx₀ : ∀ θ, ContinuousAt x₀ (0, θ) := fun θ => by
    obtain ⟨x, hx⟩ := hfV θ
    have h1 := (hψ.isLocalDiffeomorphAt_invFun (x, 0)).contMDiffAt.continuousAt
    rw [← hx] at h1
    exact continuousAt_fst.comp (ContinuousAt.comp (f := f ∘ V) h1
      (f.continuous.comp hVc).continuousAt)
  -- a compact part of the open star
  have hψc : Continuous ψ := hψ.isLocalDiffeomorph.contMDiff.continuous
  have hx₀' : Continuous fun θ : Circle => x₀ (0, θ) := continuous_iff_continuousAt.2 fun θ =>
    (hx₀ θ).comp (Continuous.prodMk_right (0 : EuclideanSpace ℝ (Fin 3))).continuousAt
  obtain ⟨C, hC, hCi, hCs⟩ := exists_compact_between
    (K := (fun y : ℝ × Circle => ψ (y.1 • x₀ (0, y.2), 0)) '' (Icc 0 1 ×ˢ univ))
    ((isCompact_Icc.prod isCompact_univ).image (hψc.comp
      ((continuous_fst.smul (hx₀'.comp continuous_snd)).prodMk continuous_const)))
    (EulerVect.isOpen_setOf_subset_carrier s.1) (by
      rintro _ ⟨y, _, rfl⟩
      exact (carrier_eq_of_injective (c := fun x => ψ (x, 0)) (by fun_prop)
        (fun x x' h => congrArg Prod.fst (hψ.injective h)) (fun x => (hψD _).2 rfl) _).ge)
  -- a small radius
  have hnear : ∀ᶠ a : EuclideanSpace ℝ (Fin 3) in 𝓝 0, ∀ θ ∈ (univ : Set Circle), (V (a, θ) ∈ O ∧
      ∀ᶠ y in 𝓝 (V (a, θ)), ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y) ∧
        ∃ x, f (V (a, θ)) = ψ (x, planePart a) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => ?_
    obtain ⟨x, hx⟩ := hfV θ
    have h2 : ∀ᶠ z in 𝓝 (V (0, θ)), ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z := by
      rcases hf _ (hx ▸ (hψD _).2 rfl) with h2 | ⟨_, _, _, _, h2, _⟩
      · exact IsStandardOver.eventually_contMDiffAt (B := {f (V (0, θ))})
          (fun q hq => hq ▸ h2) rfl
      · exact h2
    exact ((hVc.continuousAt.eventually (hO.eventually_mem (hVO θ))).and
      (hVc.continuousAt.eventually (eventually_eventually_nhds.2 h2))).and (hVψ θ)
  have hstar : ∀ᶠ a : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) in 𝓝 0,
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set Circle),
        ψ (y.1 • x₀ (a.1, y.2), planePart a.2) ∈ interior C := by
    refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually fun y hy => ?_
    have h1 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ×
        Circle => x₀ (z.1.1, z.2.2)) (0, y) :=
      ContinuousAt.comp (g := x₀) (hx₀ y.2) (by fun_prop)
    have h2 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ×
        Circle => ψ (z.2.1 • x₀ (z.1.1, z.2.2), planePart z.1.2)) (0, y) :=
      hψc.continuousAt.comp (ContinuousAt.prodMk
        (ContinuousAt.smul (continuous_fst.comp continuous_snd).continuousAt h1)
        (planePart.continuous.comp (continuous_snd.comp continuous_fst)).continuousAt)
    refine h2.eventually (isOpen_interior.eventually_mem (hCi ⟨y, hy, ?_⟩))
    simp
  obtain ⟨ε, hε, hεn⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hstar
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min one_pos (lt_min hε hδ))
  have hr1 := hr.trans_le (min_le_left _ _)
  have hrε := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp : ∀ p : CircleModel, (thinCircle r V p ∈ O ∧
      ∀ᶠ y in 𝓝 (thinCircle r V p), ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y) ∧
      ∃ x, f (thinCircle r V p) = ψ (x, planePart (squash r p.1)) := fun p =>
    hεn (by rw [dist_zero_right]; exact (norm_squash_lt hr0 _).trans hrε) p.2 trivial
  have hx : ∀ p, f (thinCircle r V p) = ψ (x₀ (squash r p.1, p.2), planePart (squash r p.1)) :=
    fun p => by
    obtain ⟨x, hx⟩ := (hp p).2
    have h1 : x₀ (squash r p.1, p.2) = x := by
      show (invFun ψ (f (thinCircle r V p))).1 = x
      rw [hx, leftInverse_invFun hψ.injective]
    rw [h1, hx]
  refine ⟨r, fun p => x₀ (squash r p.1, p.2), hr0, hr1, range_subset_iff.2 fun p => (hp p).1.1,
    hψ, hψD, fun p => ?_, hx, C, hC, hCs, fun c hc p a => interior_subset ?_⟩
  · have h1 := (hψ.isLocalDiffeomorphAt_invFun (x₀ (squash r p.1, p.2),
      planePart (squash r p.1))).contMDiffAt
    rw [← hx] at h1
    exact contMDiffAt_fst.comp p (h1.comp p ((hp p).1.2.self_of_nhds.comp p
      ((hV.thin hr0).isLocalDiffeomorph.contMDiff p)))
  · refine hδs (y := (squash r p.1, squash r a)) ?_ (c, p.2) ⟨hc, trivial⟩
    rw [dist_zero_right]
    exact max_lt ((norm_squash_lt hr0 _).trans hrδ) ((norm_squash_lt hr0 _).trans hrδ)

/-- **The circles that cut the part over a triangle** have thin good tubes. -/
theorem IsGoodCut.exists_isFibreCircle {f : C(M.carrier, N.carrier)} {s : T.Simplex 2} {g : ℕ}
    {V : Fin g → CircleModel → M.carrier} (h : IsGoodCut f (T.simplex s.1) V) (i : Fin g)
    {O : Set M.carrier} (hO : IsOpen O) (hVO : ∀ θ, V i (0, θ) ∈ O) :
    ∃ (r : ℝ) (ψ : CellModel 2 2 → N.carrier) (x : CircleModel → EuclideanSpace ℝ (Fin 2)),
      0 < r ∧ r < 1 ∧ (∃ h : IsCircleTube M (thinCircle r (V i)), h.IsGoodNull) ∧
      range (thinCircle r (V i)) ⊆ O ∧ IsFibreCircle f s r ψ x (thinCircle r (V i)) := by
  obtain ⟨φ, hφ, hφD, δ, hδ, hV⟩ := h.exists_tube
  obtain ⟨r, x, hr, hr1, hrO, hx⟩ := Gompf.exists_isFibreCircle h.isRegularOver (hφ.thin_right hδ)
    (fun p => (hφD _).trans (squash_eq_zero_iff hδ)) (h.isCircleTube i) (hV i) hO hVO
  have h1 := (h.isCircleTube i).thin hr
  exact ⟨r, _, x, hr, hr1, ⟨h1, (tubeParity_eq_zero_iff hr h1).1 (h.tubeParity_eq_zero i)⟩, hrO, hx⟩

end HandleCalculus.Gompf
