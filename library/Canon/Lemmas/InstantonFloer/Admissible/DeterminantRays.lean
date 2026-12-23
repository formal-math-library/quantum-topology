/-
The orientations of the operators over the cylinder on a closed bifold are those of their
determinant lines.
-/
import Canon.Lemmas.Supplements.DeterminantLine.ExteriorPower
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.EndOperators
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.TrajectoryOperators

/-!
# Orientations and determinant lines over the cylinder

The orientations `InstantonFloer.Admissible.DetOrientation` of an operator over the cylinder are
classes of framings that serve for all small weights `ε`.  For each small weight the operator is a
linear map `T` from `exp (-ε t) L²₁` to `exp (-ε t) L²`, and its orientations are those of the line
`⋀^p (ker T) ⊗ (⋀^q (coker T))^*`, where `p` and `q` are the dimensions of the kernel and of the
cokernel.

## Main results

* `InstantonFloer.Admissible.DetOrientation.exists_equiv_framings`: the orientations are the classes
  of framings for one small weight.
* `InstantonFloer.Admissible.DetOrientation.exists_equiv_detLine`: the orientations are those of the
  determinant line.
-/

open scoped Topology TensorProduct Manifold ContDiff
open Set Filter InstantonWeb Module Matrix GaugeAnalysis
open exteriorPower (ιMulti)
open SingularInstanton (Border IsLinearOn relSign)
open FloerAnalysis.Orientation (relSign_trans)
open FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot.Official (sobolevSubmodule switchedOperator_top_zero
  switchedOperator_zero_zero)

noncomputable section

namespace InstantonFloer.Admissible.DetOrientation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {D : FramePairPath A → FramePairPath A}

/-- **Framings for one small weight.**  The orientations are the classes of framings for each small
weight, if the relative signs of framings do not depend on the weight. -/
theorem exists_equiv_framings [CompactSpace M] (hf : ∃ f, IsFraming P D f)
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0))
    {s : Border (FramePairPath A) (FramePairPath A) →
      Border (FramePairPath A) (FramePairPath A) → ℤ}
    (hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b c, IsTestBorder P b → IsTestBorder P c →
      relSign (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A)
        (classBorder b) (classBorder c) = s b c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ e : DetOrientation P D ≃
        Quot fun f g : {f : Border (SectionClass A) (SectionClass A) // f.IsFraming (extend P ε D)
            (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)} =>
          relSign (extend P ε D) (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)
            f.1 g.1 = 1,
      ∀ o b, o.IsGivenBy b → ∃ h, e o = Quot.mk _ ⟨classBorder b, h⟩ := by
  obtain ⟨b₀, hb₀⟩ := hf
  obtain ⟨b₁, hb₁, h₁⟩ := hb₀.exists_hasRelSign_neg hD
  have key {b c} (hb : IsTestBorder P b) (hc : IsTestBorder P c) {r : ℤ} :
      HasRelSign P D b c r ↔ s b c = r := by
    refine ⟨fun h => ?_, fun h => hs.mono fun ε h1 => (h1 b c hb hc).trans h⟩
    obtain ⟨ε, h1, h2⟩ := (h.and hs).exists
    exact (h2 b c hb hc).symm.trans h1
  filter_upwards [hD, hs] with ε ⟨⟨E, hE, hl⟩, _⟩ hs'
  obtain rfl : E = sobolevSubmodule P ε 1 := SetLike.coe_injective hE
  have hmem (b : {b // IsFraming P D b}) : (classBorder b.1).IsFraming (extend P ε D)
      (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A) :=
    (SingularInstanton.isFraming_of_relSign_ne_zero (((hs' _ _ b.2.1 b.2.1).trans
      ((key b.2.1 b.2.1).1 (b.2.hasRelSign_self hD))).trans_ne one_ne_zero)).1
  let R (f g : {f : Border (SectionClass A) (SectionClass A) // f.IsFraming (extend P ε D)
      (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)}) : Prop :=
    relSign (extend P ε D) (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)
      f.1 g.1 = 1
  have hR : Equivalence R := ⟨fun f => SingularInstanton.relSign_self f.2 (zero_mem _) (zero_mem _)
      hl.map_zero, fun h => (SingularInstanton.relSign_comm hl).trans h, fun {f g k} h h' =>
    (relSign_trans hl f.2 g.2 k.2).symm.trans (by rw [h, h', one_mul])⟩
  let F : DetOrientation P D → Quot R := Quot.map (fun b => ⟨classBorder b.1, hmem b⟩)
    fun b c h => (hs' _ _ b.2.1 c.2.1).trans ((key b.2.1 c.2.1).1 h)
  have hinj : Function.Injective F := by
    rintro ⟨b⟩ ⟨c⟩ h
    exact Quot.sound ((key b.2.1 c.2.1).2 ((hs' _ _ b.2.1 c.2.1).symm.trans
      ((hR.quot_mk_eq_iff _ _).1 h)))
  have hsurj : Function.Surjective F := by
    rintro ⟨f⟩
    obtain h | h := Int.isUnit_iff.1 (SingularInstanton.isUnit_relSign hl f.2 (hmem ⟨b₀, hb₀⟩))
    · exact ⟨Quot.mk _ ⟨b₀, hb₀⟩, (Quot.sound (show R f ⟨_, hmem ⟨b₀, hb₀⟩⟩ from h)).symm⟩
    · have h2 : relSign (extend P ε D) (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0)
          (classForms A) (classBorder b₁) (classBorder b₀) = -1 :=
        (hs' _ _ hb₁.1 hb₀.1).trans ((key hb₁.1 hb₀.1).1 h₁)
      refine ⟨Quot.mk _ ⟨b₁, hb₁⟩, (Quot.sound (show R f ⟨_, hmem ⟨b₁, hb₁⟩⟩ from ?_)).symm⟩
      refine (relSign_trans hl f.2 (hmem ⟨b₀, hb₀⟩) (hmem ⟨b₁, hb₁⟩)).symm.trans ?_
      rw [h, SingularInstanton.relSign_comm hl, h2]
      rfl
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, ?_⟩
  rintro _ b ⟨hb, rfl⟩
  exact ⟨hmem ⟨b, hb⟩, rfl⟩

/-- The operators that are oriented belong to families that slide along the cylinder. -/
private theorem exists_isSlidingFamily_eq [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
    [T2Space M] {g : BifoldMetric A} (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (ξ : UnitField g) {w : Set M} (π : InstantonWeb.Perturbation A univ w)
    (L : SpinLift P (univ \ (S ∪ w))) {α : FrameOneForm A} (hα : P.IsConnection α)
    (hD : D = endOperator ξ π L α ∨ ∃ β B, P.IsConnection β ∧ IsFlowLine g π L α β B ∧
      D = pathOperator ξ π L B fun _ => 0) :
    ∃ K D' p q, IsSlidingFamily g ho hA hα K D' ∧ D' p q = D := by
  rcases hD with rfl | ⟨β, B, hβ, hB, rfl⟩
  · exact ⟨_, _, 0, 0, (exists_isSlidingFamily ho hA ξ π L hα).choose_spec,
      switchedOperator_zero_zero ..⟩
  · obtain ⟨K, hK⟩ := exists_isSlidingFamily_of_isFlowLine ho hA ξ hα hβ hB
    exact ⟨K, _, ⊤, 0, hK, switchedOperator_top_zero ..⟩

/-- The sections up to null sets are a real vector space.  A name for its structure keeps the terms
short. -/
local instance : AddCommMonoid (SectionClass A) := inferInstance

local instance : Module ℝ (SectionClass A) := inferInstance

/-- **The orientations of the determinant line**, for the operator of a connection `α` (critical in
the source) and for that along a trajectory: for each small weight `ε > 0` they are those of the
line `⋀^p (ker T) ⊗ (⋀^q (coker T))^*` of the linear map `T` from `exp (-ε t) L²₁` to
`exp (-ε t) L²` that `D` gives.  A framing with the vectors `ψ`, the equations `Q` and the matrix
`N` gives the orientation that it induces: the solutions `(u, x)` of `T u + ∑ xⱼ ψⱼ = 0` are a space
`W` with the exact sequence `0 → ker T → W → ℝᵐ → coker T → 0`, and `(u, x) ↦ Q u + N x` is an
isomorphism from `W` to `ℝⁿ`. -/
theorem exists_equiv_detLine [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
    [Nonempty M] {g : BifoldMetric A} (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (ξ : UnitField g) {w : Set M} (π : InstantonWeb.Perturbation A univ w)
    (L : SpinLift P (univ \ (S ∪ w))) {α : FrameOneForm A} (hα : P.IsConnection α)
    (hD : D = endOperator ξ π L α ∨ ∃ β B, P.IsConnection β ∧ IsFlowLine g π L α β B ∧
      D = pathOperator ξ π L B fun _ => 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (E F : Submodule ℝ (SectionClass A)) (T : E →ₗ[ℝ] F) (p q : ℕ)
      (_ : Basis (Fin p) ℝ T.ker) (_ : Basis (Fin q) ℝ (F ⧸ T.range))
      (e : DetOrientation P D ≃ Ray ℝ (⋀[ℝ]^p T.ker ⊗[ℝ] Dual ℝ (⋀[ℝ]^q (F ⧸ T.range)))),
      E = sobolevSpace P ε 1 ∧ F = sobolevSpace P ε 0 ∧ (∀ u, T u = extend P ε D u) ∧
      ∀ o b k φ (h : ιMulti ℝ p k ⊗ₜ φ ≠ 0), o.IsGivenBy b → (e o = rayOfNeZero ℝ _ h ↔
        ∃ (r : ℕ) (ψ : Fin (q + r) → F) (Q : SectionClass A → Fin (p + r) → ℝ) (N X : Matrix _ _ ℝ)
          (u : Fin r → E), classBorder b = ⟨q + r, p + r, fun j => ψ j, Q, N⟩ ∧
          (∀ i, T (u i) + ∑ j, X (i.natAdd q) j • ψ j = 0) ∧
          0 < X.det * (of (Fin.append (fun i => Q (k i)) fun i =>
            Q (u i) + N *ᵥ X (i.natAdd q))).det *
              φ (ιMulti ℝ q fun i => Submodule.Quotient.mk (∑ j, X (i.castAdd r) j • ψ j))) := by
  have h := exists_isSlidingFamily_eq ho hA ξ π L hα hD
  obtain ⟨K, D', p₀, q₀, hK, rfl⟩ := h
  have hf := hK.exists_isFraming p₀ q₀
  have hs := exists_equiv_framings hf (hK.eventually_isLinearOn p₀ q₀)
    (hK.eventually_relSign_eq.mono fun _ h b c hb hc => h p₀ q₀ hb hc)
  obtain ⟨f, hf⟩ := hf
  filter_upwards [hf.2, hs, hK.eventually_realises] with ε hf he hr
  obtain ⟨e, he⟩ := he
  have hT := (hr p₀ q₀).2
  let T := (IsLinearMap.mk' _ hT.isLinearMap).codRestrict (sobolevSubmodule P ε 0) hT.mapsTo
  have h1 := Supplements.DeterminantLine.exists_equiv_ray_exteriorPower
    (T := T) (fun _ => rfl) (fun _ => neg_mem_classForms) zero_mem_classForms hf
  obtain ⟨p, q, k, c, e', h1⟩ := h1
  refine ⟨_, _, T, p, q, k, c, e.trans e', rfl, rfl, fun _ => rfl, fun o b k φ h ho => ?_⟩
  exact (he o b ho).elim fun h' h2 => (Eq.congr_left (congrArg e' h2)).trans (h1 _ k φ h)

end InstantonFloer.Admissible.DetOrientation
