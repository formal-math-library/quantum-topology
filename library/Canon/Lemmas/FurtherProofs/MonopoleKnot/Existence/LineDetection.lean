/-
Families of perturbations which detect the obstructions along a trajectory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Restriction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Derivative

/-!
# Perturbations which detect the obstructions

Along a trajectory of monopoles the linearised equations need not be onto; what is missing are the
obstructions.  If a family of perturbations detects the obstructions along the trajectory, then the
linearised equations are onto when the perturbation may vary in the family, too.

## Main results

* `FurtherProofs.InstantonKnot.IsRegularRestriction.exists_orthogonal`: operators which are not
  onto.
* `FurtherProofs.MonopoleKnot.TameFamily.Detects.surjective`: the linearised equations are onto.
* `FurtherProofs.MonopoleKnot.TameFamily.VanishesOn.isMonopole_add`: non-degenerate monopoles stay
  what they are.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Function Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

/-- **What is missing is orthogonal to everything.**  If the values of a regular restriction and of
another operator do not span the smaller space, then a vector of the larger space is orthogonal to
all of them. -/
theorem IsRegularRestriction.exists_orthogonal {X X' Y Y' E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup E] [NormedSpace ℝ E] {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y} {L : X →L[ℝ] Y}
    {L' : X' →L[ℝ] Y'} (h : IsRegularRestriction i j L L') (hL : L.IsFredholm) (A : E →L[ℝ] Y')
    (hA : ¬ Surjective fun w : E × X' => A w.1 + L' w.2) :
    ∃ f : Y, f ≠ 0 ∧ (∀ x, ⟪f, j (L' x)⟫ = 0) ∧ ∀ ε, ⟪f, j (A ε)⟫ = 0 := by
  have hc := hL.isClosed_range
  have : FiniteDimensional ℝ (Y ⧸ L.range) := hL.finite_coker
  set S : Submodule ℝ Y := L.range ⊔ (j ∘L A).range
  have hS : IsClosed (S : Set Y) := by
    have h1 : S = (S.map L.range.mkQ).comap L.range.mkQ := by
      rw [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem]
    rw [h1]
    exact (S.map L.range.mkQ).closed_of_finiteDimensional.preimage L.range.mkQL.continuous
  have hne : Sᗮ ≠ ⊥ := fun h0 => hA fun y => by
    have h1 : j y ∈ S := by
      rw [← hS.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff.2 h0]
      trivial
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨ε, rfl⟩, hx⟩ := Submodule.mem_sup.1 h1
    have h2 : L x = j (y - A ε) := by
      rw [map_sub]
      exact eq_sub_of_add_eq hx
    obtain ⟨x', rfl⟩ := h.exists_eq h2
    exact ⟨(ε, x'), add_eq_of_eq_sub' (h.injective_right ((h.apply_eq x').trans h2))⟩
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h3 := (S.mem_orthogonal' f).1 hf
  exact ⟨f, hf0, fun x => h3 _ (Submodule.mem_sup_left ⟨i x, (h.apply_eq x).symm⟩),
    fun ε => h3 _ (Submodule.mem_sup_right ⟨ε, rfl⟩)⟩

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- The derivative of a family of sections of class `L²_1` which is affine along a line. -/
theorem jetValue_fderiv_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ψ : X → F.jets}
    {x y : X} (hψ : DifferentiableAt ℝ ψ x) {f : X → M → V}
    (hf : ∀ x, F.jetValue (ψ x) =ᵐ[T.volume] f x) {g : M → V}
    (hg : ∀ r : ℝ, f (x + r • y) = f x + r • g) :
    F.jetValue (fderiv ℝ ψ x y) =ᵐ[T.volume] g := by
  have h1 : F.jetValue (ψ (x + y) - ψ x) =ᵐ[T.volume] g := by
    have h2 := hg 1
    rw [one_smul, one_smul] at h2
    rw [map_sub, ← sub_eq_of_eq_add' h2]
    exact (Lp.coeFn_sub _ _).trans ((hf _).sub (hf _))
  have h2 (r : ℝ) : ψ (x + r • y) = ψ x + r • (ψ (x + y) - ψ x) := by
    refine F.injective_jetValue (Lp.ext ((hf _).trans ?_))
    rw [map_add, map_smul, hg]
    exact ((Lp.coeFn_add _ _).trans
      ((hf x).add ((Lp.coeFn_smul _ _).trans (h1.const_smul r)))).symm
  have h3 : HasDerivAt (fun r : ℝ => ψ (x + r • y)) (fderiv ℝ ψ x y) 0 :=
    hψ.hasFDerivAt.hasLineDerivAt y
  have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (ψ (x + y) - ψ x)).const_add (ψ x)
  simp only [h2] at h3
  rw [one_smul] at h4
  rwa [h3.unique h4]

end MetricBundle

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

variable {D : SliceDatum} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : TameFamily D.isLocalFrameOn D.field E}

/-- The equations depend on the perturbation in an affine way. -/
theorem SliceDatum.equation_add_smul
    (p q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) (r : ℝ)
    (u : ℝ × D.Slice → PairSpace) : D.equation (p + r • q) u =
      D.equation p u + r • D.pathEquiv (0, fun t => q ((D.pathEquiv.symm u).2 t)) := by
  funext x
  have h1 := toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 0
    (fun t => p ((D.pathEquiv.symm u).2 t)) (fun t => r • q ((D.pathEquiv.symm u).2 t)) x
  have h2 := toPath_smul D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0
    (fun t => q ((D.pathEquiv.symm u).2 t)) x fun _ => r
  have h3 : (fun _ : ℝ => r • (0 : D.Slice → ℝ)) = 0 := funext fun _ => smul_zero r
  rw [add_zero] at h1
  rw [equation, Pi.add_apply, equation, add_assoc]
  refine congrArg _ (h1.trans (congrArg _ (Eq.trans ?_ h2)))
  exact congrArg (fun c => toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero c
    (fun t => r • q ((D.pathEquiv.symm u).2 t)) x) h3.symm

/-- **With all perturbations the linearised equations are onto** where these detect the
obstructions.  By hypothesis the cokernel of the linearised equations consists of obstructions. -/
theorem TameFamily.Detects.surjective {b z : ℝ → MonopoleFloer.Field D.Slice} {ε : E}
    (hd : Q.Detects (q + Q.map ε) z) {v : ℝ × D.Slice → PairSpace} {J : D.spinc.pairs.secondJets}
    (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    {Ψ : E × D.spinc.pairs.secondJets → D.spinc.targets.jets} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨ' : ∀ ε, D.IsEquationMap b (q + Q.map ε) fun J => Ψ (ε, J))
    {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}
    {L : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume} (hL : L.IsFredholm)
    (hL' : IsRegularRestriction D.spinc.pairs.toJet D.spinc.targets.jetValue L
      (fderiv ℝ (fun J => Ψ (ε, J)) J + B))
    (ho : ∀ f, (∀ J', ⟪f, D.spinc.targets.jetValue ((fderiv ℝ (fun J => Ψ (ε, J)) J + B) J')⟫ = 0) →
      ∃ k, IsObstruction D.isLocalFrameOn D.field (q + Q.map ε) z k ∧ (k = 0 → f = 0) ∧
        ∀ r, IsTame D.isLocalFrameOn D.field r → ∀ g : Lp PairSpace 2 D.metric.cylinder.volume,
          (g =ᵐ[D.metric.cylinder.volume]
            D.pathEquiv (0, fun t => r ((D.pathEquiv.symm (D.pathEquiv (0, b) + v)).2 t))) →
            ⟪f, g⟫ = ∫ t, fieldInner D.frame (r (z t)) (k t)) :
    Surjective fun w : E × D.spinc.pairs.secondJets =>
      fderiv ℝ (fun ε => Ψ (ε, J)) ε w.1 + (fderiv ℝ (fun J => Ψ (ε, J)) J + B) w.2 := by
  by_contra hne
  obtain ⟨f, hf0, hf, hfA⟩ := hL'.exists_orthogonal hL _ hne
  obtain ⟨k, hk, hkf, hr⟩ := ho f hf
  refine hf0 (hkf (hd k hk fun ε' => (hr _ (Q.isTame ε') _ ?_).symm.trans (hfA ε')))
  refine MetricBundle.jetValue_fderiv_eq
    ((hΨ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) ε)
    (fun ε => hΨ' ε J v hJ) fun r => ?_
  rw [map_add, map_smul, ← add_assoc]
  exact SliceDatum.equation_add_smul _ _ r _

/-- **Non-degenerate monopoles stay what they are** where the perturbations of a family vanish to
second order. -/
theorem TameFamily.VanishesOn.isMonopole_add {C : Set (MonopoleFloer.Field D.Slice)}
    (hC : Q.VanishesOn C) (hq : IsTame D.isLocalFrameOn D.field q)
    (hqC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field q x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field q (blowUp D.frame x)) (ε : E) :
    ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field (q + Q.map ε) x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (q + Q.map ε) (blowUp D.frame x) := by
  intro x hxC
  obtain ⟨hx, hN⟩ := hqC x hxC
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hq' := isTame_add D.contMDiff_field D.field_ne_zero hq (Q.isTame ε)
  obtain ⟨h1, h2⟩ := hC x hxC ε
  have hx' : IsMonopole D.isLocalFrameOn D.field (q + Q.map ε) x := by
    refine ⟨⟨hx.smooth, ?_⟩, hx.spinor_ne_zero⟩
    rw [gradient_eq_add, Pi.add_apply, h1, add_zero, ← gradient_eq_add]
    exact hx.gradient_eq_zero
  have hr := (isConfiguration_blowUp D.isLocalFrameOn hx.smooth hx.spinor_ne_zero).2.ne'
  refine ⟨hx', (isNondegenerate_iff hn hq'.smooth hx'.isCriticalPoint hr).2 fun h hh => ?_⟩
  have h3 := (isNondegenerate_iff hn hq.smooth hx.isCriticalPoint hr).1 hN h hh
  rw [blowDown_blowUp D.isLocalFrameOn hx.smooth hx.spinor_ne_zero] at h3 ⊢
  rwa [fieldDerivative_gradient_eq_add hn hq'.smooth hx.smooth hh,
    fieldDerivative_add hq.smooth (Q.isTame ε).smooth hx.smooth hh, h2 h hh, add_zero,
    ← fieldDerivative_gradient_eq_add hn hq.smooth hx.smooth hh]

end MonopoleKnot

end FurtherProofs
