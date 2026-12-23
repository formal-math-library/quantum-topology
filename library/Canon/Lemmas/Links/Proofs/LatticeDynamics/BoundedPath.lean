import Canon.Lemmas.Links.Proofs.LatticeDynamics.SummableWeight
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Published.Lattice.UniformlyBoundedPath

/-!
# Time-dependent interactions of finite `F`-norm in two versions

A path of interactions on a quantum lattice system is bounded uniformly in time if, for all sites
`x` and `y`, the largest norms of the terms on the sets through both sites add up to at most
`K * F (dist x y)`. The definition `Published.Lattice.IsUniformlyBoundedPath F Φ` is about operators
of the finite volumes at the times in `[0, 1]`. The definition
`LatticeDynamics.IsDominatedPath P G b Ψ` is about elements of subalgebras `P X` of any algebra at
all real times, with given bounds `b X` of their norms and a weight `G x y` in place of
`F (dist x y)`.

For the algebras of the finite volumes and an `F`-function of the distance each version determines
the other one. Other subalgebras `P X` leave only the bounds to compare. A weight `G` that is
positive, bounded below on the diagonal and has uniformly bounded sums comes from an `F`-function of
some distance; the weights without these properties occur in the second version only.

## Main results

* `Published.Links.BoundedPath.isDominatedPath_iff`: the dominated paths with given bounds, at all
  times, in terms of uniformly bounded paths.
* `Published.Links.BoundedPath.exists_isDominatedPath_iff`: the uniformly bounded paths in terms of
  dominated ones.
* `Published.Links.BoundedPath.isDominatedPath_iff_of_subalgebras`: the case of any subalgebras.
* `Published.Links.BoundedPath.exists_isDecayFunction_forall_isDominatedPath_iff`: the case of
  weights that are not given as functions of a distance.
-/

open Set
open scoped ENNReal

namespace Published.Links.BoundedPath

open LatticeDynamics FurtherTheorems.AutomorphicEquivalence Published.Lattice Quantum.Lattice
open StandardForms.SpectralFlow

section Distance

variable {V : Type*} [MetricSpace V] [DecidableEq V] {d : V → ℕ} {F : ℝ → ℝ} {C : ℝ}

/-- A bound for sums over the sets through two sites in terms of finite sums. -/
theorem iSup_tsum_div_le_iff (hF : IsDecayFunction V F C) (g : Finset V → ℝ≥0∞) {K : ℝ}
    (hK : 0 ≤ K) : ⨆ (x : V) (y : V), (∑' Z : {Z : Finset V // x ∈ Z ∧ y ∈ Z}, g Z) /
      ENNReal.ofReal (F (dist x y)) ≤ ENNReal.ofReal K ↔
        ∀ (x y : V) (S : Finset (Finset V)), (∀ X ∈ S, x ∈ X ∧ y ∈ X) →
          ∑ X ∈ S, g X ≤ ENNReal.ofReal (K * F (dist x y)) := by
  simp only [iSup_le_iff, ENNReal.ofReal_mul hK]
  refine forall₂_congr fun x y => ?_
  rw [ENNReal.div_le_iff (by simpa using hF.pos _ dist_nonneg) ENNReal.ofReal_ne_top,
    ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
  refine ⟨fun h S hS => ?_, fun h s => ?_⟩
  · have := h (S.subtype fun X => x ∈ X ∧ y ∈ X)
    rwa [Finset.sum_subtype_of_mem g hS] at this
  · have := h (s.map (.subtype _)) fun X hX => ?_
    · rwa [Finset.sum_map] at this
    · obtain ⟨Z, -, rfl⟩ := Finset.mem_map.1 hX
      exact Z.2

/-- A path of interactions is uniformly bounded exactly when its terms are self-adjoint and
continuous and their norms have bounds with dominated sums over the sets through two sites. -/
theorem isUniformlyBoundedPath_iff (hF : IsDecayFunction V F C)
    {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} :
    IsUniformlyBoundedPath F Φ ↔ (∀ t ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ t X)) ∧
      (∀ X, ContinuousOn (fun t => Φ t X) (Icc 0 1)) ∧ ∃ b : Finset V → ℝ,
        (∀ X, ∀ t ∈ Icc (0 : ℝ) 1, ‖Φ t X‖ ≤ b X) ∧ ∃ K, 0 ≤ K ∧ ∀ (x y : V)
          (S : Finset (Finset V)), (∀ X ∈ S, x ∈ X ∧ y ∈ X) → ∑ X ∈ S, b X ≤ K * F (dist x y) := by
  constructor
  · intro h
    let g (X : Finset V) : ℝ≥0∞ := ⨆ t ∈ Icc (0 : ℝ) 1, ‖Φ t X‖₊
    have hg (X : Finset V) : g X ≠ ⊤ := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuousOn X)
      exact ((iSup₂_le fun t ht => (ofReal_norm (Φ t X)).ge.trans
        (ENNReal.ofReal_le_ofReal (hC t ht))).trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨h.isSelfAdjoint, h.continuousOn, fun X => (g X).toReal, fun X t ht =>
      ENNReal.toReal_mono (hg X) (le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) 1) =>
        (‖Φ t X‖₊ : ℝ≥0∞)) t ht), (interactionNorm F (Icc 0 1) Φ).toReal, ENNReal.toReal_nonneg,
      fun x y S hS => ?_⟩
    rw [← ENNReal.toReal_sum fun X _ => hg X]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ENNReal.toReal_nonneg
      (hF.pos _ dist_nonneg).le) ((iSup_tsum_div_le_iff hF g ENNReal.toReal_nonneg).1
        (ENNReal.ofReal_toReal h.interactionNorm_Icc_lt_top.ne).ge x y S hS)
  · rintro ⟨hsa, hc, b, hb, K, hK0, hK⟩
    have hb' (X : Finset V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (‖Φ t X‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (b X) :=
      (ofReal_norm (Φ t X)).ge.trans (ENNReal.ofReal_le_ofReal (hb X t ht))
    have key {g : Finset V → ℝ≥0∞} (hg : ∀ X, g X ≤ ENNReal.ofReal (b X)) :
        ⨆ (x : V) (y : V), (∑' Z : {Z : Finset V // x ∈ Z ∧ y ∈ Z}, g Z) /
          ENNReal.ofReal (F (dist x y)) ≤ ENNReal.ofReal K :=
      (iSup_tsum_div_le_iff hF g hK0).2 fun x y S hS => by
        refine (Finset.sum_le_sum fun X _ => hg X).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun X _ => (norm_nonneg _).trans (hb X 0 (by simp))]
        exact ENNReal.ofReal_le_ofReal (hK x y S hS)
    have h : interactionNorm F (Icc 0 1) Φ ≤ ENNReal.ofReal K := key fun X => iSup₂_le (hb' X)
    have h' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        interactionNorm F {t} Φ ≤ interactionNorm F (Icc 0 1) Φ := by
      refine iSup₂_mono fun x y => ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun X => ?_) _
      exact biSup_mono (singleton_subset_iff.2 ht)
    exact ⟨⟨⟨C, hF⟩, hsa, hc, (iSup₂_le fun t ht => (h' t ht).trans h).trans_lt
      ENNReal.ofReal_lt_top⟩, h.trans_lt ENNReal.ofReal_lt_top⟩

variable {A : Type*} [CStarAlgebra A]

/-- **Dominated paths in any subalgebras.** For an `F`-function `F` and any subalgebras `P X` of any
algebra the path `Ψ` is dominated with the bounds `b` exactly when the multiples `b X` of the
identity are a uniformly bounded path and the terms `Ψ X` are continuous, with self-adjoint values
in `P X` whose norms are at most `b X`. -/
theorem isDominatedPath_iff_of_subalgebras [∀ X : Finset V, Nontrivial (VolumeOp d X)]
    (hF : IsDecayFunction V F C) {P : Finset V → StarSubalgebra ℂ A} {b : Finset V → ℝ}
    {Ψ : Finset V → ℝ → A} : IsDominatedPath P (fun x y => F (dist x y)) b Ψ ↔
      IsUniformlyBoundedPath (d := d) F (fun _ X => (b X : ℂ) • 1) ∧
        ∀ X, Continuous (Ψ X) ∧ ∀ t, Ψ X t ∈ P X ∧ IsSelfAdjoint (Ψ X t) ∧ ‖Ψ X t‖ ≤ b X := by
  have hn {X : Finset V} (hX : 0 ≤ b X) : ‖(b X : ℂ) • (1 : VolumeOp d X)‖ = b X := by
    rw [norm_smul, norm_one, mul_one, Complex.norm_of_nonneg hX]
  rw [isUniformlyBoundedPath_iff hF]
  constructor
  · intro h
    exact ⟨⟨fun _ _ X => IsSelfAdjoint.smul (Complex.conj_ofReal _) (IsSelfAdjoint.one _),
      fun _ => continuousOn_const, b, fun X _ _ => (hn (h.bound_nonneg X)).le, h.pair⟩,
      fun X => ⟨h.continuous X, fun t => ⟨h.mem X t, h.isSelfAdjoint X t, h.norm_le X t⟩⟩⟩
  · rintro ⟨⟨-, -, b', hb', K, hK0, hK⟩, h⟩
    refine ⟨fun X t => ((h X).2 t).1, fun X t => ((h X).2 t).2.1, fun X => (h X).1,
      fun X t => ((h X).2 t).2.2, K, hK0, fun x y S hS => (Finset.sum_le_sum fun X _ => ?_).trans
        (hK x y S hS)⟩
    exact (hn ((norm_nonneg _).trans ((h X).2 0).2.2)).ge.trans (hb' X 0 (by simp))

variable {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : ∀ X, Function.Injective (ι X))
  (hF : IsDecayFunction V F C)
include hι hF

/-- **Dominated paths in terms of uniformly bounded paths.** Let the operators of the finite volumes
be embedded in an algebra, for example in the quasi-local algebra, and let `F` be an `F`-function.
A path `Ψ` of elements of the algebra is a path `LatticeDynamics.IsDominatedPath` with the bounds
`b` exactly when it is the image of a family `Φ` of operators of the volumes, at all times, such
that the norms of the terms are at most `b X`, every part of length one in time is a path
`Published.Lattice.IsUniformlyBoundedPath`, and so are the multiples `b X` of the identity. -/
theorem isDominatedPath_iff {b : Finset V → ℝ} {Ψ : Finset V → ℝ → A} :
    IsDominatedPath (localRange ι) (fun x y => F (dist x y)) b Ψ ↔
      IsUniformlyBoundedPath (d := d) F (fun _ X => (b X : ℂ) • 1) ∧
        ∃ Φ : ℝ → ∀ X : Finset V, VolumeOp d X, (∀ X t, Ψ X t = ι X (Φ t X) ∧ ‖Φ t X‖ ≤ b X) ∧
          ∀ s, IsUniformlyBoundedPath F fun t => Φ (s + t) := by
  have hnorm (X : Finset V) (a : VolumeOp d X) : ‖ι X a‖ = ‖a‖ :=
    NonUnitalStarAlgHom.norm_map (ι X) (hι X) a
  have hiso (X : Finset V) := AddMonoidHomClass.isometry_of_norm (ι X) (hnorm X)
  have := (hι ∅).nontrivial
  have (X : Finset V) := (ι X : VolumeOp d X →+* A).domain_nontrivial
  rw [isDominatedPath_iff_of_subalgebras (d := d) hF]
  refine and_congr_right fun hb => ⟨fun h => ?_, ?_⟩
  · choose Φ hΦ using fun X t => ((h X).2 t).1
    have hΦ' (X : Finset V) (t : ℝ) : ι X (Φ X t) = Ψ X t := hΦ X t
    have hle (X : Finset V) (t : ℝ) : ‖Φ X t‖ ≤ b X := by
      rw [← hnorm, hΦ']
      exact ((h X).2 t).2.2
    obtain ⟨-, -, b', hb', hK⟩ := (isUniformlyBoundedPath_iff hF).1 hb
    refine ⟨fun t X => Φ X t, fun X t => ⟨(hΦ' X t).symm, hle X t⟩, fun s =>
      (isUniformlyBoundedPath_iff hF).2 ⟨fun t _ X => hι X ?_, fun X => Continuous.continuousOn ?_,
        b', fun X t ht => (hle X _).trans ((le_abs_self _).trans (le_trans ?_ (hb' X t ht))), hK⟩⟩
    · rw [map_star, hΦ']
      exact ((h X).2 _).2.1
    · exact (hiso X).isEmbedding.continuous_iff.2
        (((h X).1.comp (continuous_const_add s)).congr fun t => (hΦ' X _).symm)
    · rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rintro ⟨Φ, hΦ, hs⟩ X
    refine ⟨((hiso X).continuous.comp (continuous_iff_continuousAt.2 fun t => ?_)).congr
      fun t => (hΦ X t).1.symm, fun t => ⟨(hΦ X t).1 ▸ apply_mem_localRange X _, ?_, ?_⟩⟩
    · have := ((hs (t - 1 / 2)).continuousOn X).continuousAt (x := 1 / 2)
        (Icc_mem_nhds (by norm_num) (by norm_num))
      refine (ContinuousAt.comp (f := fun r : ℝ => r - (t - 1 / 2)) (x := t)
        (by rwa [sub_sub_cancel]) (by fun_prop)).congr (.of_forall fun r => ?_)
      exact congrArg (Φ · X) (add_sub_cancel _ r)
    · have := (hs t).isSelfAdjoint 0 (by simp) X
      rw [add_zero] at this
      exact (hΦ X t).1 ▸ this.map (ι X)
    · rw [(hΦ X t).1, hnorm]
      exact (hΦ X t).2

/-- **Uniformly bounded paths in terms of dominated paths.** A path of interactions on `[0, 1]`,
continued by constants, gives a path `LatticeDynamics.IsDominatedPath` of elements of the algebra,
for some bounds of the norms of its terms, exactly when it is a path
`Published.Lattice.IsUniformlyBoundedPath`. -/
theorem exists_isDominatedPath_iff {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} :
    (∃ b, IsDominatedPath (localRange ι) (fun x y => F (dist x y)) b
      fun X t => ι X (Φ (projIcc 0 1 zero_le_one t) X)) ↔ IsUniformlyBoundedPath F Φ := by
  have hnorm (X : Finset V) (a : VolumeOp d X) : ‖ι X a‖ = ‖a‖ :=
    NonUnitalStarAlgHom.norm_map (ι X) (hι X) a
  have hiso (X : Finset V) := AddMonoidHomClass.isometry_of_norm (ι X) (hnorm X)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Φ (projIcc 0 1 zero_le_one t) = Φ t := by
    rw [projIcc_of_mem zero_le_one ht]
  rw [isUniformlyBoundedPath_iff hF]
  constructor
  · rintro ⟨b, h⟩
    refine ⟨fun t ht X => hι X ?_, fun X => ?_, b, fun X t ht => ?_, h.pair⟩
    · rw [map_star, ← hp t ht]
      exact h.isSelfAdjoint X t
    · exact ((hiso X).isEmbedding.continuous_iff.2 (h.continuous X)).continuousOn.congr
        fun t ht => (congrFun (hp t ht) X).symm
    · rw [← hnorm, ← hp t ht]
      exact h.norm_le X t
  · rintro ⟨hsa, hc, b, hb, hK⟩
    refine ⟨b, fun X t => apply_mem_localRange X _, fun X t => (hsa _ (projIcc ..).2 X).map (ι X),
      fun X => ?_, fun X t => (hnorm X _).trans_le (hb X _ (projIcc ..).2), hK⟩
    exact (hiso X).continuous.comp ((hc X).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc ..).2)

end Distance

/-- **Dominated paths for weights on the pairs of sites.** Let `G` be a summable weight that is
positive, bounded below on the diagonal and has uniformly bounded sums over the second site. Then
there are a distance of the sites and an `F`-function for it such that the paths dominated by `G`
are those dominated by `F (dist x y)`, with the same bounds and in any subalgebras. -/
theorem exists_isDecayFunction_forall_isDominatedPath_iff {V A : Type*} [CStarAlgebra A]
    {G : V → V → ℝ} (hG : IsSummableWeight G) (hpos : ∀ x y, 0 < G x y) {c C : ℝ} (hc : 0 < c)
    (hdiag : ∀ x, c ≤ G x x) (hsum : ∀ (x : V) (S : Finset V), ∑ y ∈ S, G x y ≤ C) :
    ∃ (_ : MetricSpace V) (F : ℝ → ℝ), (∃ C, IsDecayFunction V F C) ∧
      ∀ (P : Finset V → StarSubalgebra ℂ A) (b : Finset V → ℝ) (Ψ : Finset V → ℝ → A),
        IsDominatedPath P G b Ψ ↔ IsDominatedPath P (fun x y => F (dist x y)) b Ψ := by
  obtain ⟨m, F, hF, K, hK, h⟩ := SummableWeight.exists_isDecayFunction_dist hG hpos hc hdiag hsum
  refine ⟨m, F, hF, fun P b Ψ => ⟨fun hΨ => ?_, fun hΨ => ?_⟩⟩ <;> obtain ⟨L, hL, hb⟩ := hΨ.pair
  · refine { hΨ with pair := ⟨L, hL, fun x y S hS => ?_⟩ }
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x y).1 hL)
    rw [mul_min_of_nonneg _ _ hL]
    exact le_min (hb x y S hS) (hb y x S fun X hX => (hS X hX).symm)
  · refine { hΨ with pair := ⟨L * K, mul_nonneg hL hK, fun x y S hS => (hb x y S hS).trans ?_⟩ }
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((h x y).2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK)) hL

end Published.Links.BoundedPath
