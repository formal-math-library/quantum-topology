import Canon.Bridge.Proofs.Spin.BoundaryFrames
import Canon.Lemmas.Links2.Proofs.Frames.Differential
import Canon.Lemmas.Links2.Proofs.Frames.PlaneTurn
import Canon.Published2.SpinStructure.Pullback

/-!
# Spin structures of manifolds and their pull-backs

`Canon.ManifoldSpinStructure` gives a spin structure of an oriented manifold by the values of a
class modulo two on the closed curves of positive frames.  On a connected manifold of positive
dimension these are the official spin structures, given by signs of loops of frames, and the
pull-backs of the two parts of the library agree.

## Main definitions

* `Published2.Links.ManifoldSpin.spinEquiv`: the bijection of spin structures.

## Main results

* `Published2.Links.ManifoldSpin.monodromy_spinEquiv`: it preserves the values on closed curves of
  frames.
* `Published2.Links.ManifoldSpin.spinEquiv_pullback`: it commutes with pull-backs.
-/

open scoped Manifold
open Manifold Module OrientedFrameBundle Published2.OrientedFrames

noncomputable section

namespace Published2.Links.ManifoldSpin

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation I M} {n : ℕ} [NeZero n]

omit [FiniteDimensional ℝ E] [ConnectedSpace M] in
/-- A homomorphism to the signs takes on the turn of the plane of two vectors of a frame the same
value as on the turn of the first two vectors of some frame. -/
theorem exists_apply_rotationLoop_eq {p₀ : OrientedFrameBundle o}
    (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ) (p : OrientedFrameBundle o)
    {i j : Fin (finrank ℝ E)} (hij : i ≠ j) {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g (rotationLoop p i j hij)) (h2 : 2 ≤ finrank ℝ E) :
    ∃ (q : OrientedFrameBundle o) (g' : FundamentalGroup (OrientedFrameBundle o) p₀),
      FundamentalGroup.RepresentsLoop g' (rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
        (by simp [Fin.ext_iff])) ∧ ξ g = ξ g' := by
  by_cases hn : 3 ≤ finrank ℝ E
  · obtain ⟨q, hq⟩ := rotationLoop_homotopic hn p hij
    exact ⟨q, g, hg.of_homotopic hq, rfl⟩
  have hi := i.2
  have hj := j.2
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  by_cases h0 : (i : ℕ) = 0
  · have e : i = ⟨0, by omega⟩ := Fin.ext h0
    have e' : j = ⟨1, by omega⟩ := Fin.ext (show (j : ℕ) = 1 by omega)
    exact ⟨p, g, by simpa only [← e, ← e'] using hg, rfl⟩
  have e : i = ⟨1, by omega⟩ := Fin.ext (show (i : ℕ) = 1 by omega)
  have e' : j = ⟨0, by omega⟩ := Fin.ext (show (j : ℕ) = 0 by omega)
  refine ⟨p, g⁻¹, ?_, by rw [map_inv, Int.units_inv_eq_self]⟩
  simp only [← e, ← e']
  refine hg.inv fun z => eq_of_forall_vec_eq _ _ rfl fun k => ?_
  change (rotatedVec p j i z k : E) = rotatedVec p i j z⁻¹ k
  have hk : k = i ∨ k = j := by
    have := k.2
    simp only [Fin.ext_iff]
    omega
  rcases hk with rfl | rfl <;> simp [rotatedVec, hij, hij.symm] <;>
    exact add_comm _ _

omit [ConnectedSpace M] in
/-- In dimension one no closed curve of frames is a full turn in a plane. -/
theorem not_isPlaneTurn (h : finrank ℝ E = n) (hn : n < 2)
    (γ : C(Circle, Canon.PositiveFrames o.toOther n)) : ¬ Canon.IsPlaneTurn γ := by
  rintro ⟨e, he⟩
  obtain rfl : n = 1 := by
    have := NeZero.ne n
    omega
  obtain ⟨x, _, hx, f, hf, hfo, hpos⟩ := e.2
  obtain ⟨y, _, hy, hneg⟩ := (γ (Circle.exp Real.pi)).2
  obtain rfl : x = y := (hx 0).symm.trans ((he Real.pi 0).1.symm.trans (hy 0))
  rw [← hfo] at hneg
  let u : Fin 1 → E := fun i => (e.1 i).2
  let v : Fin (finrank ℝ E) → E := fun i => u (Fin.cast h i)
  let w : Fin (finrank ℝ E) → E := fun i => ((γ (Circle.exp Real.pi)).1 (Fin.cast h i)).2
  have hw : w = fun i => (-1 : ℝ) • v i := funext fun i => by
    refine (he Real.pi (Fin.cast h i)).2.trans ?_
    rw [Real.cos_pi, Real.sin_pi, if_pos (Subsingleton.elim _ _)]
    change (-1 : ℝ) • u 0 + (0 : ℝ) • u 1 = (-1 : ℝ) • u (Fin.cast h i)
    rw [zero_smul, add_zero, Subsingleton.elim (Fin.cast h i) 0]
  have h1 : 0 < f v := hpos
  have h2 : 0 < f w := (Canon.isPositiveFrame_rayOfNeZero hf).1 hneg
  rw [hw, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ] at h2
  simp [h] at h2
  linarith

/-- **Spin structures agree.**  On a connected oriented manifold of positive dimension the official
spin structures are the spin structures `Canon.ManifoldSpinStructure`. -/
def spinEquiv (p₀ : OrientedFrameBundle o) (h : finrank ℝ E = n) :
    SpinStructureB o p₀ ≃ Canon.ManifoldSpinStructure o.toOther n :=
  letI := SpinStructureB.pathConnectedSpace_frames p₀
  { toFun := fun σ =>
      { finrank_eq := h
        monodromy := SpinStructureB.monodromy p₀ h σ.1
        monodromy_planeTurn := fun γ hγ => by
          have hn : 2 ≤ n := not_lt.1 fun hn => not_isPlaneTurn h hn γ hγ
          obtain ⟨γ, rfl⟩ : ∃ γ' : C(Circle, OrientedFrameBundle o), γ = ContinuousMap.comp
              (otherHomeomorph (o := o) h : C(_, _)) γ' :=
            ⟨ContinuousMap.comp ((otherHomeomorph (o := o) h).symm : C(_, _)) γ,
              ContinuousMap.ext fun z => ((otherHomeomorph h).apply_symm_apply _).symm⟩
          obtain ⟨q, rfl⟩ := (Frames.isPlaneTurn_iff h hn γ).1 hγ
          obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀
            (rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]))
          rw [SpinStructureB.monodromy_closedCurveClass h σ.1 hg, σ.2 q _ _ _ g hg,
            Canon.signEquiv_neg_one] }
    invFun := fun τ =>
      ⟨Canon.signHom p₀ (τ.monodromy.comp (Canon.singularHomologyMap 1
        (otherHomeomorph (o := o) h : C(_, _)))), fun p i j hij g hg => by
          have h2 : 2 ≤ finrank ℝ E := by
            have := i.2
            have := j.2
            have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
            omega
          obtain ⟨q, g', hg', e⟩ := exists_apply_rotationLoop_eq _ p hij hg h2
          rw [e, Canon.signHom_apply, AddMonoidHom.comp_apply,
            ← Canon.closedCurveClass_eq_loopClassHom hg',
            Canon.singularHomologyMap_closedCurveClass,
            τ.monodromy_planeTurn _ ((Frames.isPlaneTurn_iff h (h ▸ h2) _).2 ⟨q, rfl⟩),
            Canon.signEquiv_symm_one]
          rfl⟩
    left_inv := fun σ => Subtype.ext (by
      refine Eq.trans (congrArg (Canon.signHom p₀) ?_)
        ((Canon.signHomEquiv p₀).symm_apply_apply σ.1)
      refine AddMonoidHom.ext fun c => congrArg (Canon.parityHom p₀ σ.1) ?_
      rw [← Canon.singularHomologyMap_comp, Homeomorph.symm_comp_toContinuousMap,
        Canon.singularHomologyMap_id])
    right_inv := fun τ => by
      refine Canon.ManifoldSpinStructure.ext (AddMonoidHom.ext fun c => ?_)
      refine (DFunLike.congr_fun ((Canon.signHomEquiv p₀).apply_symm_apply _) _).trans ?_
      rw [AddMonoidHom.comp_apply, ← Canon.singularHomologyMap_comp,
        Homeomorph.toContinuousMap_comp_symm, Canon.singularHomologyMap_id] }

/-- In dimension at least three this is the bijection `Manifold.SpinStructureB.otherEquiv`. -/
theorem spinEquiv_eq_otherEquiv (p₀ : OrientedFrameBundle o) (h : finrank ℝ E = n) (hn : 3 ≤ n) :
    spinEquiv p₀ h = SpinStructureB.otherEquiv p₀ h hn :=
  Equiv.ext fun _ => rfl

/-- The bijection preserves the values on closed curves of frames. -/
theorem monodromy_spinEquiv (p₀ : OrientedFrameBundle o) (h : finrank ℝ E = n)
    (σ : SpinStructureB o p₀) {γ : C(Circle, OrientedFrameBundle o)}
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} (hg : FundamentalGroup.RepresentsLoop g γ) :
    (spinEquiv p₀ h σ).monodromy (Canon.closedCurveClass
      (ContinuousMap.comp (otherHomeomorph (o := o) h : C(_, _)) γ)) =
      Canon.signEquiv (Additive.ofMul (σ.1 g)) :=
  SpinStructureB.monodromy_closedCurveClass h σ.1 hg

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] [ConnectedSpace M']
  {o' : Manifold.Orientation I' M'} {f : M → M'}

/-- **Pull-backs of spin structures agree.**  Let `f` be a continuously differentiable map that
preserves the orientation, between connected oriented manifolds of dimension `n > 0`.  Under the
bijection of spin structures, `Canon.ManifoldSpinStructure.pullback` along `f` is the official
pull-back along `f`. -/
theorem spinEquiv_pullback (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f) (h : finrank ℝ E = n)
    (h' : finrank ℝ E' = n) (p₀ : OrientedFrameBundle o)
    (σ : SpinStructureB o' (differential hf hc (h.trans h'.symm) p₀)) :
    spinEquiv p₀ h (SpinStructure.pullback hf hc (h.trans h'.symm) σ) =
      (spinEquiv _ h' σ).pullback h ((o.preserves_toOther_iff o' f).2 hf) hc := by
  let := SpinStructureB.pathConnectedSpace_frames p₀
  let := SpinStructureB.pathConnectedSpace_frames (differential hf hc (h.trans h'.symm) p₀)
  have key : ContinuousMap.comp ((otherHomeomorph (o := o') h').symm : C(_, _))
      (Canon.PositiveFrames.push ((o.preserves_toOther_iff o' f).2 hf) hc) =
        (differential hf hc (h.trans h'.symm)).comp ((otherHomeomorph (o := o) h).symm :
          C(Canon.PositiveFrames o.toOther n, OrientedFrameBundle o)) := by
    refine ContinuousMap.ext fun x => (otherHomeomorph h').symm_apply_eq.2 ?_
    exact (congrArg _ ((otherHomeomorph h).apply_symm_apply x).symm).trans
      (Frames.differential_eq_push hf hc h h' _).symm
  exact Canon.ManifoldSpinStructure.ext (Canon.parityHom_comp_of_homotopic
    (ContinuousMap.Homotopic.refl (differential hf hc (h.trans h'.symm))) p₀ key σ.1).symm

end Published2.Links.ManifoldSpin
