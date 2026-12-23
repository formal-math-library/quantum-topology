/-
The monodromy of roots on a Heegaard surface from degrees along the circles of the diagram.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.FieldRoots
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.LabelMonodromyAlgebra
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.SplittingMonodromy

/-!
# Monodromy from degrees

On a Heegaard diagram of a rational homology sphere let two maps without zeros have the
transition maps `c`, `c'` on the surface.  Let a class `xA` have degree zero along the lower
circles, and a class `f` as well and `p` times the degrees of `c - c' - xA` along the upper ones.
Then the monodromy of the `p`-th roots of the difference along a loop of the surface is the
degree of `f` there.

## Main results

* `FarFloer.Cosmetic.eq_degree_of_isRootMonodromy`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Bruschlinsky AlgebraicTopology SingularSimplex
  FurtherProofs.RationalSurgery.SpinorCocycle FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass HeegaardFloer.IsGeneratorSpinClass
  PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [CompactSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A circle of the boundary of a disc in a piece is null-homotopic in the piece. -/
theorem nullhomotopic_of_disc {H A : Set M} (hAH : A ⊆ H) {a : C(Circle, A)}
    (h : ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = (a u : M)) :
    ((ContinuousMap.inclusion hAH).comp a).Nullhomotopic := by
  obtain ⟨F, hFc, hFs, hFb⟩ := h
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let D : C(Metric.closedBall (0 : ℂ) 1, H) :=
    ⟨fun z => ⟨F z, hFs (mem_range_self z)⟩, hFc.subtype_mk _⟩
  let bd : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  obtain ⟨z₀, hz₀⟩ := id_nullhomotopic (Metric.closedBall (0 : ℂ) 1)
  refine ⟨D z₀, ?_⟩
  rw [show (ContinuousMap.inclusion hAH).comp a = D.comp bd from
    ContinuousMap.ext fun u => Subtype.ext (hFb (bd u) u rfl).symm]
  exact (((ContinuousMap.Homotopic.refl D).comp hz₀).comp
    (ContinuousMap.Homotopic.refl bd))

/-- **The monodromy is the degree.** -/
theorem eq_degree_of_isRootMonodromy (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : Manifold3.IsHeegaardDiagram g H₁ H₂ α β) {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsCompatibleField H₁ H₂ α β w)
    {a b : Fin g → C(Circle, ↥(H₁ ∩ H₂))} (ha : ∀ i, Injective (a i)) (hb : ∀ j, Injective (b j))
    (har : ∀ i z, (a i z : M) = α i z) (hbr : ∀ j z, (b j z : M) = β j z) {z : M}
    (hz : z ∈ H₁ ∩ H₂) (hza : ∀ i, z ∉ range (α i)) (hzb : ∀ j, z ∉ range (β j))
    {G G' : C(M, ℝ × ℂ)} {s₁ s₂ t₁ t₂ : M → ℂ × ℂ} (hs₁ : IsLift G s₁ H₁) (hs₂ : IsLift G s₂ H₂)
    (ht₁ : IsLift G' t₁ H₁) (ht₂ : IsLift G' t₂ H₂) {c c' : C(↥(H₁ ∩ H₂), Circle)}
    (hc : ∀ x : ↥(H₁ ∩ H₂), (c x : ℂ) = spinorFactor (s₁ x) (s₂ x))
    (hc' : ∀ x : ↥(H₁ ∩ H₂), (c' x : ℂ) = spinorFactor (t₁ x) (t₂ x))
    {p : ℕ} {xA f : H1 ↥(H₁ ∩ H₂)} (hxA : xA ∈ degreeKer a) (hf : f ∈ degreeKer a)
    (hdeg : (p : ℤ) • (cls c - cls c' - xA) - f ∈ degreeKer b)
    (l : C(Circle, ↥(H₁ ∩ H₂))) {γ : Path (l 1) (l 1)}
    (hγ : ∀ t : unitInterval, γ t = l (Circle.exp (2 * π * t))) {k : ZMod p}
    (hk : IsRootMonodromy p G G' (γ.map continuous_subtype_val) k) :
    k = Bruschlinsky.degree l f := by
  obtain ⟨η, hη, rfl⟩ := hk
  have hh := h.isHeegaardSplitting
  obtain ⟨f₁, -⟩ := hh.exists_homeomorph_fst
  obtain ⟨f₂, -⟩ := hh.exists_homeomorph_snd
  have hS := hh.isOfType_inter
  have := hS.pathConnectedSpace
  have : LocallyPathConnectedSpace ↥(H₁ ∩ H₂) := hS.locallyPathConnectedSpace
  obtain ⟨b₁, b₂, hd, hloop⟩ :=
    exists_circleMaps_of_primitive f₁ f₂ hs₁ hs₂ ht₁ ht₂ hc hc' hη (l 1)
  have hx₁ : pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁)))
      (cls b₁) ∈ degreeKer a := by
    refine LinearMap.mem_ker.2 (funext fun i => ?_)
    rw [LinearMap.pi_apply, Pi.zero_apply]
    refine degree_pullback_eq_zero _ (nullhomotopic_of_disc _ ?_) _
    obtain ⟨F, hF, hFs, -, hFb⟩ := h.lower_bounds i
    exact ⟨F, hF.continuous, hFs, fun z u e => (hFb z u e).trans (har i u).symm⟩
  have hx₂ : pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁)))
      (cls b₂) ∈ degreeKer b := by
    refine LinearMap.mem_ker.2 (funext fun j => ?_)
    rw [LinearMap.pi_apply, Pi.zero_apply]
    refine degree_pullback_eq_zero _ (nullhomotopic_of_disc _ ?_) _
    obtain ⟨F, hF, hFs, -, hFb⟩ := h.upper_bounds j
    exact ⟨F, hF.continuous, hFs, fun z u e => (hFb z u e).trans (hbr j u).symm⟩
  have hx := part_eq_of_degrees hM hw hh.union_eq_univ ha hb har hbr hz hza hzb hx₁ hx₂ hd hxA hf
    hdeg
  have h1 := hloop γ
  rw [hx, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have hl : ∀ y : H1 ↥(H₁ ∩ H₂), loopPairing (l 1) y (loopAb γ) = Bruschlinsky.degree l y :=
    fun y => by
      obtain ⟨u, rfl⟩ := cls_surjective y
      rw [loopPairing_circleLoop u l γ hγ, degree_cls]
  rw [hl, map_neg, map_add, map_smul, smul_eq_mul] at h1
  push_cast at h1
  rw [ZMod.natCast_self, zero_mul, zero_add, ← sub_eq_add_neg, sub_eq_zero] at h1
  exact h1

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
