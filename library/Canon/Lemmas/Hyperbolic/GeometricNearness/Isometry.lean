/-
Isometry invariance of the thick part and of geometric nearness.
-/
import Canon.Hyperbolic.GeometricNearness
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Isometries and geometric nearness

A homeomorphism that pulls the charts of one hyperbolic manifold back to charts of another keeps
the distance, the lengths of paths, the thick parts and nearness; isometry of manifolds is an
equivalence relation, so the sets `U(M; ε₀, K)` depend only on classes.

## Main results

* `Hyperbolic.ManifoldStructure.image_thickPart`: isometries carry thick parts onto thick parts.
* `Hyperbolic.ManifoldStructure.IsNear.refl`: a manifold is `(ε, K)`-near itself for `K ≥ 1`.
* `Hyperbolic.CompleteFiniteVolumeManifold.ClassUpToIsometry.mk_eq_mk`: two manifolds have one
  class exactly when they are isometric.
* `FiniteVolumeHyperbolicManifold.mk_mem_geometricNhd`: membership of a class in `U(M; ε₀, K)`.
-/

open Set Topology Filter
open scoped ENNReal ContDiff

noncomputable section

namespace Hyperbolic

variable {n : ℕ}

/-- The coordinates of hyperbolic space form an open embedding in `ℝⁿ⁺¹`. -/
theorem Space.isOpenEmbedding_coord :
    IsOpenEmbedding (Space.coord : Space (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  HalfSpaceModel.isOpenEmbedding_val

/-- The length of a tangent vector is its Euclidean length divided by the height. -/
theorem Space.tangentNorm_eq (p : Space (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    Space.tangentNorm p v = ‖v‖ / Space.coord p (Fin.last n) := by
  have hp : 0 < (Space.toHalfSpaceModel p).height := (Space.toHalfSpaceModel p).2
  change √((((Space.toHalfSpaceModel p).height) ^ 2)⁻¹ • inner ℝ v v) = _
  rw [smul_eq_mul, real_inner_self_eq_norm_sq, inv_mul_eq_div, ← div_pow,
    Real.sqrt_sq (div_nonneg (norm_nonneg v) hp.le)]
  rfl

namespace ManifoldStructure

variable {M N L : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]

/-- A map read in charts at the coordinates of a point of hyperbolic space. -/
theorem readIn_coord (φ : OpenPartialHomeomorph M (Space (n + 1)))
    (ψ : OpenPartialHomeomorph N (Space (n + 1))) (f : M → N) (p : Space (n + 1)) :
    readIn φ ψ f (Space.coord p) = Space.coord (ψ (f (φ.symm p))) :=
  Space.isOpenEmbedding_coord.injective.extend_apply _ _ p

/-- A map read in charts depends on the map near the point only. -/
theorem readIn_eventuallyEq {φ : OpenPartialHomeomorph M (Space (n + 1))}
    {ψ : OpenPartialHomeomorph N (Space (n + 1))} {f : M → N}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {x : M}
    (h : ∀ᶠ p in 𝓝 (φ x), Space.coord (ψ (f (φ.symm p))) = F (Space.coord p)) :
    readIn φ ψ f =ᶠ[𝓝 (Space.coord (φ x))] F := by
  rw [← Space.isOpenEmbedding_coord.map_nhds_eq (φ x)]
  refine eventually_map.2 (h.mono fun p hp => ?_)
  rw [readIn_coord]
  exact hp

/-- The identity is bilipschitz at every point with every factor `K ≥ 1`. -/
theorem isBilipschitzAt_id (S : ManifoldStructure (n + 1) M) {K : ℝ} (hK : 1 ≤ K) (x : M) :
    IsBilipschitzAt S S K id x := by
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_atlas x
  have h : readIn φ φ id =ᶠ[𝓝 (Space.coord (φ x))] id := readIn_eventuallyEq <| by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with p hp
    exact congrArg Space.coord (φ.right_inv hp)
  refine ⟨φ, hφ, φ, hφ, hx, hx, contDiffAt_id.congr_of_eventuallyEq h, fun v => ?_⟩
  rw [h.fderiv_eq, fderiv_id]
  exact ⟨(mul_le_of_le_one_left (Real.sqrt_nonneg _) (inv_le_one_of_one_le₀ hK)).trans le_rfl,
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hK⟩

/-- The identity is smooth at every point. -/
theorem isSmoothAt_id (S : ManifoldStructure (n + 1) M) (x : M) : IsSmoothAt S S id x := by
  obtain ⟨φ, hφ, ψ, hψ, h1, h2, h3, -⟩ := S.isBilipschitzAt_id le_rfl x
  exact ⟨φ, hφ, ψ, hψ, h1, h2, h3⟩

/-- A manifold is `(ε, K)`-near itself for every `K ≥ 1`. -/
theorem IsNear.refl (S : ManifoldStructure (n + 1) M) (ε : ℝ) {K : ℝ} (hK : 1 ≤ K) :
    IsNear ε K S S :=
  ⟨OpenPartialHomeomorph.refl M, subset_univ _, image_id _, fun x _ => S.isSmoothAt_id x,
    fun x _ => S.isSmoothAt_id x, fun x _ => S.isBilipschitzAt_id hK x⟩

variable {S : ManifoldStructure (n + 1) M} {T : ManifoldStructure (n + 1) N}

/-- An isometry pulls the charts of the target back to charts of the source, and its inverse
does the same. -/
theorem transOpenPartialHomeomorph_symm_mem_atlas {h : M ≃ₜ N}
    (hh : ∀ ψ ∈ T.atlas, h.transOpenPartialHomeomorph ψ ∈ S.atlas)
    {φ : OpenPartialHomeomorph M (Space (n + 1))} (hφ : φ ∈ S.atlas) :
    h.symm.transOpenPartialHomeomorph φ ∈ T.atlas := by
  refine T.maximal _ fun ψ hψ y hy => ?_
  obtain ⟨g, hg⟩ := S.compatible (h.transOpenPartialHomeomorph ψ) (hh ψ hψ) φ hφ (h.symm y)
    ⟨by
      change h (h.symm y) ∈ ψ.source
      rw [h.apply_symm_apply]
      exact hy.2, hy.1⟩
  refine ⟨g, ?_⟩
  filter_upwards [h.symm.continuous.continuousAt.eventually hg] with z hz
  change φ (h.symm z) = g • ψ z
  rw [hz]
  change g • ψ (h (h.symm z)) = g • ψ z
  rw [h.apply_symm_apply]

/-- An isometry does not increase the distance along a path in a chart. -/
theorem chartEDist_map_le {h : M ≃ₜ N}
    (hh : ∀ ψ ∈ T.atlas, h.transOpenPartialHomeomorph ψ ∈ S.atlas) (x y : M) :
    T.chartEDist (h x) (h y) ≤ S.chartEDist x y := by
  refine le_iInf fun φ => le_iInf fun hφ => le_iInf fun γ => le_iInf fun hγ => ?_
  refine iInf_le_of_le (h.symm.transOpenPartialHomeomorph φ)
    (iInf_le_of_le (transOpenPartialHomeomorph_symm_mem_atlas hh hφ)
      (iInf_le_of_le (γ.map h.continuous) (iInf_le_of_le ?_ (le_of_eq ?_))))
  · rintro _ ⟨t, rfl⟩
    change h.symm (h (γ t)) ∈ φ.source
    rw [h.symm_apply_apply]
    exact hγ ⟨t, rfl⟩
  · congr 1
    funext t
    change φ (h.symm (h (γ t))) = φ (γ t)
    rw [h.symm_apply_apply]

/-- An isometry does not increase the distance. -/
theorem pathEDist_map_le {h : M ≃ₜ N}
    (hh : ∀ ψ ∈ T.atlas, h.transOpenPartialHomeomorph ψ ∈ S.atlas) (x y : M) :
    T.pathEDist (h x) (h y) ≤ S.pathEDist x y := by
  refine le_iInf fun l => iInf_le_of_le (l.map h) ?_
  rw [← List.map_cons, show (l.map h ++ [h y]) = (l ++ [y]).map h by simp]
  generalize (x :: l) = l₁
  generalize (l ++ [y]) = l₂
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      exact add_le_add (chartEDist_map_le hh a b) (ih l₂)

/-- An isometry keeps the distance. -/
theorem pathEDist_map {h : M ≃ₜ N}
    (hh : ∀ ψ ∈ T.atlas, h.transOpenPartialHomeomorph ψ ∈ S.atlas) (x y : M) :
    T.pathEDist (h x) (h y) = S.pathEDist x y := by
  refine le_antisymm (pathEDist_map_le hh x y) ?_
  have := pathEDist_map_le (h := h.symm) (S := T) (T := S)
    (fun ψ hψ => transOpenPartialHomeomorph_symm_mem_atlas hh hψ) (h x) (h y)
  rwa [h.symm_apply_apply, h.symm_apply_apply] at this

/-- An isometry keeps the lengths of paths. -/
theorem pathLength_map {h : M ≃ₜ N}
    (hh : ∀ ψ ∈ T.atlas, h.transOpenPartialHomeomorph ψ ∈ S.atlas) {x y : M} (γ : Path x y) :
    T.pathLength (γ.map h.continuous) = S.pathLength γ := by
  refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => ?_
  exact pathEDist_map hh _ _

/-- An isometry carries the thick part onto the thick part. -/
theorem image_thickPart {h : M ≃ₜ N}
    (hh : ∀ ψ ∈ T.atlas, h.transOpenPartialHomeomorph ψ ∈ S.atlas) (ε : ℝ) :
    h '' S.thickPart ε = T.thickPart ε := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ δ hδ
    let γ : Path x x := (δ.map h.symm.continuous).cast (h.symm_apply_apply x).symm
      (h.symm_apply_apply x).symm
    have hδeq : γ.map h.continuous = δ := by
      ext t
      exact h.apply_symm_apply (δ t)
    have hγ : ¬ γ.Homotopic (Path.refl x) := fun hγ => hδ (by
      have := hγ.map (h : C(M, N))
      rw [← hδeq]
      exact this.trans (Eq.subst (motive := fun c => Path.Homotopic _ c)
        (Path.ext rfl : (Path.refl x).map h.continuous = Path.refl (h x)) (.refl _)))
    rw [← hδeq, pathLength_map hh]
    exact hx γ hγ
  · intro hy
    refine ⟨h.symm y, fun γ hγ => ?_, h.apply_symm_apply y⟩
    have hγ' : ¬ ((γ.map h.continuous).cast (h.apply_symm_apply y).symm
        (h.apply_symm_apply y).symm).Homotopic (Path.refl y) := fun hc => hγ (by
      obtain ⟨F⟩ := hc
      refine ⟨(F.map (h.symm : C(N, M))).cast ?_ ?_⟩ <;> ext t <;> simp)
    refine (hy _ hγ').trans_eq ?_
    exact (pathLength_map hh γ)

/-- Nearness is kept when the first manifold is replaced by an isometric one. -/
theorem IsNear.comp_isometry {ε K : ℝ} {U : ManifoldStructure (n + 1) L} (H : IsNear ε K T U)
    {h : M ≃ₜ N} (hh : ∀ ψ ∈ T.atlas, h.transOpenPartialHomeomorph ψ ∈ S.atlas) :
    IsNear ε K S U := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := H
  have hmem : ∀ x, h x ∈ T.thickPart ε ↔ x ∈ S.thickPart ε := fun x => by
    rw [← image_thickPart hh, h.injective.mem_set_image]
  have hread : ∀ (φ : OpenPartialHomeomorph N (Space (n + 1)))
      (ψ : OpenPartialHomeomorph L (Space (n + 1))),
      readIn (h.transOpenPartialHomeomorph φ) ψ (e ∘ h) = readIn φ ψ e := by
    intro φ ψ
    refine congrArg (Function.extend Space.coord · 0) (funext fun p => ?_)
    change Space.coord (ψ (e (h (h.symm (φ.symm p))))) = _
    rw [h.apply_symm_apply]
  refine ⟨h.transOpenPartialHomeomorph e, fun x hx => h1 ((hmem x).2 hx), ?_, ?_, ?_, ?_⟩
  · change (e ∘ h) '' S.thickPart ε = _
    rw [image_comp, image_thickPart hh, h2]
  · intro x hx
    obtain ⟨φ, hφ, ψ, hψ, hxφ, hxψ, hd⟩ := h3 (h x) hx
    exact ⟨_, hh φ hφ, ψ, hψ, hxφ, hxψ, by rw [← hread] at hd; exact hd⟩
  · intro y hy
    obtain ⟨φ, hφ, ψ, hψ, hyφ, hyψ, hd⟩ := h4 y hy
    refine ⟨φ, hφ, _, hh ψ hψ, hyφ, ?_, ?_⟩
    · change h (h.symm (e.symm y)) ∈ ψ.source
      rw [h.apply_symm_apply]
      exact hyψ
    · have heq : readIn φ (h.transOpenPartialHomeomorph ψ)
          (h.transOpenPartialHomeomorph e).symm = readIn φ ψ e.symm := by
        refine congrArg (Function.extend Space.coord · 0) (funext fun p => ?_)
        change Space.coord (ψ (h (h.symm (e.symm (φ.symm p))))) = _
        rw [h.apply_symm_apply]
      rw [heq]
      exact hd
  · intro x hx
    obtain ⟨φ, hφ, ψ, hψ, hxφ, hxψ, hd, hv⟩ := h5 (h x) ((hmem x).2 hx)
    rw [← hread] at hd hv
    exact ⟨_, hh φ hφ, ψ, hψ, hxφ, hxψ, hd, hv⟩

/-- Nearness is kept when the second manifold is replaced by an isometric one. -/
theorem IsNear.isometry_comp {ε K : ℝ} {U : ManifoldStructure (n + 1) L} (H : IsNear ε K U S)
    {h : M ≃ₜ N} (hh : ∀ ψ ∈ T.atlas, h.transOpenPartialHomeomorph ψ ∈ S.atlas) :
    IsNear ε K U T := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := H
  have hsymm : ∀ φ ∈ S.atlas, h.symm.transOpenPartialHomeomorph φ ∈ T.atlas := fun φ hφ =>
    transOpenPartialHomeomorph_symm_mem_atlas hh hφ
  have hread : ∀ (φ : OpenPartialHomeomorph L (Space (n + 1)))
      (ψ : OpenPartialHomeomorph M (Space (n + 1))),
      readIn φ (h.symm.transOpenPartialHomeomorph ψ) (h ∘ e) = readIn φ ψ e := by
    intro φ ψ
    refine congrArg (Function.extend Space.coord · 0) (funext fun p => ?_)
    change Space.coord (ψ (h.symm (h (e (φ.symm p))))) = _
    rw [h.symm_apply_apply]
  refine ⟨e.transHomeomorph h, h1, ?_, ?_, ?_, ?_⟩
  · change (h ∘ e) '' U.thickPart ε = _
    rw [image_comp, h2, image_thickPart hh]
  · intro x hx
    obtain ⟨φ, hφ, ψ, hψ, hxφ, hxψ, hd⟩ := h3 x hx
    refine ⟨φ, hφ, _, hsymm ψ hψ, hxφ, ?_, by rw [← hread] at hd; exact hd⟩
    change h.symm (h (e x)) ∈ ψ.source
    rw [h.symm_apply_apply]
    exact hxψ
  · intro y hy
    obtain ⟨φ, hφ, ψ, hψ, hyφ, hyψ, hd⟩ := h4 (h.symm y) hy
    refine ⟨_, hsymm φ hφ, ψ, hψ, hyφ, hyψ, ?_⟩
    have heq : readIn (h.symm.transOpenPartialHomeomorph φ) ψ (e.transHomeomorph h).symm =
        readIn φ ψ e.symm := by
      refine congrArg (Function.extend Space.coord · 0) (funext fun p => ?_)
      change Space.coord (ψ (e.symm (h.symm (h (φ.symm p))))) = _
      rw [h.symm_apply_apply]
    rw [heq]
    exact hd
  · intro x hx
    obtain ⟨φ, hφ, ψ, hψ, hxφ, hxψ, hd, hv⟩ := h5 x hx
    refine ⟨φ, hφ, _, hsymm ψ hψ, hxφ, ?_, by rw [← hread] at hd; exact hd, fun v => ?_⟩
    · change h.symm (h (e x)) ∈ ψ.source
      rw [h.symm_apply_apply]
      exact hxψ
    · have hval : h.symm.transOpenPartialHomeomorph ψ ((h ∘ e) x) = ψ (e x) := by
        change ψ (h.symm (h (e x))) = _
        rw [h.symm_apply_apply]
      have := hv v
      rw [← hread, ← hval] at this
      exact this

end ManifoldStructure

namespace CompleteFiniteVolumeManifold

variable {n : ℕ}

/-- Isometry of hyperbolic manifolds is an equivalence relation. -/
theorem equivalence_isometric : Equivalence (Isometric (n := n)) where
  refl M := ⟨Homeomorph.refl _, fun ψ hψ => by
    have : (Homeomorph.refl M.Carrier).transOpenPartialHomeomorph ψ = ψ := by
      ext <;> simp
    rwa [this]⟩
  symm := fun ⟨h, hh⟩ =>
    ⟨h.symm, fun _ hφ => ManifoldStructure.transOpenPartialHomeomorph_symm_mem_atlas hh hφ⟩
  trans := fun ⟨h, hh⟩ ⟨g, hg⟩ => ⟨h.trans g, fun ψ hψ => by
    have := hh _ (hg ψ hψ)
    convert this using 1
    ext <;> simp⟩

/-- Two manifolds have one class exactly when they are isometric. -/
theorem ClassUpToIsometry.mk_eq_mk {M N : CompleteFiniteVolumeManifold n} :
    ClassUpToIsometry.mk M = ClassUpToIsometry.mk N ↔ Isometric M N :=
  ⟨fun h => (equivalence_isometric.eqvGen_iff).1 (Quot.eqvGen_exact h), Quot.sound⟩

end CompleteFiniteVolumeManifold

end Hyperbolic

open Hyperbolic Hyperbolic.CompleteFiniteVolumeManifold

namespace FiniteVolumeHyperbolicManifold

variable {n : ℕ}

/-- The class of `N` lies in `U(M; ε₀, K)` exactly when `N` is `(ε, K)`-near `M` for some
`0 < ε ≤ ε₀` with a non-empty thick part of `M`. -/
theorem mk_mem_geometricNhd {M N : CompleteFiniteVolumeManifold n} {ε₀ K : ℝ} :
    ClassUpToIsometry.mk N ∈ geometricNhd M ε₀ K ↔
      ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ (M.hyperbolicStructure.thickPart ε).Nonempty ∧
        ManifoldStructure.IsNear ε K N.hyperbolicStructure M.hyperbolicStructure := by
  refine ⟨?_, fun h => ⟨N, rfl, h⟩⟩
  rintro ⟨N', hN, ε, hε, hle, hne, H⟩
  obtain ⟨h, hh⟩ := ClassUpToIsometry.mk_eq_mk.1 hN.symm
  exact ⟨ε, hε, hle, hne, H.comp_isometry hh⟩

/-- Isometric manifolds have the same sets `U(M; ε₀, K)`. -/
theorem geometricNhd_congr {M M' : CompleteFiniteVolumeManifold n} (h : Isometric M M')
    (ε₀ K : ℝ) : geometricNhd M ε₀ K = geometricNhd M' ε₀ K := by
  have key : ∀ {M M' : CompleteFiniteVolumeManifold n}, Isometric M M' →
      geometricNhd M ε₀ K ⊆ geometricNhd M' ε₀ K := by
    rintro M M' ⟨f, hf⟩ x ⟨N, hN, ε, hε, hle, hne, H⟩
    refine ⟨N, hN, ε, hε, hle, ?_, H.isometry_comp hf⟩
    rw [← ManifoldStructure.image_thickPart hf]
    exact hne.image f
  exact (key h).antisymm (key (equivalence_isometric.symm h))

end FiniteVolumeHyperbolicManifold
