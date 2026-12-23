/-
The covering of a double torus on which the two maps to the circle have square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.TorusLabels
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# The covering of a double torus

The two maps of a double torus to the circle which belong to the lower torus have square roots on a
covering.  It is connected: over the lower torus the turns change the signs of the roots, and every
point over the upper torus is joined there to a point over the lower one.

## Main definition

* `FurtherProofs.PropertyP.circleRoots α`: the two maps.

## Main result

* `FurtherProofs.PropertyP.IsDoubleTorus.pathConnectedSpace_circleRoots`
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- Maps to the circle as functions without zeros. -/
def circleRoots {R : Type*} [TopologicalSpace R] (α : Fin 2 → C(R, Circle)) :
    RootData (Fin 2) R where
  toFun i x := α i x
  continuous_toFun i := continuous_subtype_val.comp (α i).continuous
  ne_zero _ _ := Circle.coe_ne_zero _

/-- The plane without squares about the Gaussian integers is connected. -/
theorem isPreconnected_holed {c : ℝ} (hc : c < 1 / 2) :
    IsPreconnected {z : ℂ | ∀ m n : ℤ, c < |z.re - m| ∨ c < |z.im - n|} := by
  have h0 : ∀ m : ℤ, c < |(1 / 2 : ℝ) - m| := lt_abs_sub_intCast_of_lt hc (by linarith)
  have h1 : ∀ r : ℝ, IsPreconnected {z : ℂ | z.re = r} := fun r =>
    ((convex_singleton r).linear_preimage Complex.reLm).isPreconnected
  have h2 : ∀ r : ℝ, IsPreconnected {z : ℂ | z.im = r} := fun r =>
    ((convex_singleton r).linear_preimage Complex.imLm).isPreconnected
  refine isPreconnected_of_forall ⟨1 / 2, 1 / 2⟩ fun z hz => ?_
  by_cases h : ∀ m : ℤ, c < |z.re - m|
  · refine ⟨{w | w.re = z.re} ∪ {w | w.im = 1 / 2}, ?_, Or.inr rfl, Or.inl rfl,
      IsPreconnected.union ⟨z.re, 1 / 2⟩ rfl rfl (h1 _) (h2 _)⟩
    rintro w (hw | hw) m n
    · exact Or.inl ((h m).trans_eq (congrArg (fun r : ℝ => |r - m|) hw.symm))
    · exact Or.inr ((h0 n).trans_eq (congrArg (fun r : ℝ => |r - n|) hw.symm))
  · obtain ⟨m₀, hm₀⟩ := not_forall.1 h
    refine ⟨{w | w.im = z.im} ∪ {w | w.re = 1 / 2}, ?_, Or.inr rfl, Or.inl rfl,
      IsPreconnected.union ⟨1 / 2, z.im⟩ rfl rfl (h2 _) (h1 _)⟩
    rintro w (hw | hw) m n
    · exact Or.inr (((hz m₀ n).resolve_left hm₀).trans_eq
        (congrArg (fun r : ℝ => |r - n|) hw.symm))
    · exact Or.inl ((h0 m).trans_eq (congrArg (fun r : ℝ => |r - m|) hw.symm))

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] {up low : ℂ → R}
  {α : Fin 2 → C(R, Circle)}

/-- **The covering of a double torus is path connected.** -/
theorem IsDoubleTorus.pathConnectedSpace_circleRoots (h : IsDoubleTorus 𝓘(ℝ, ℂ) up low)
    (hα : IsTorusLabel 𝓘(ℝ, ℂ) up low fun i => α i) : PathConnectedSpace (circleRoots α).Cover := by
  have hl : ∀ z : ℂ, z ∈ holedPlane → ∀ i, ((Circle.exp (π * turns (![z.re, z.im] i)) : Circle) :
      ℂ) ^ 2 = α i (low z) := fun z hz i => by
    rw [hα.apply_low i z hz, ← Circle.coe_pow, ← Circle.exp_nsmul]
    congr 2
    rw [nsmul_eq_mul]
    push_cast
    ring
  -- the part over the lower torus
  let Ψ : holedPlane → (circleRoots α).Cover := fun z =>
    ⟨(low z, fun i => (Circle.exp (π * turns (![z.1.re, z.1.im] i)) : Circle)), hl z z.2⟩
  have hΨ : Continuous Ψ := by
    have h1 : ContinuousOn low holedPlane := fun z hz =>
      (h.isHoledTorus_low.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt.continuousWithinAt
    refine RootData.isClosedEmbedding_val.isInducing.continuous_iff.2
      ((continuousOn_iff_continuous_domRestrict.1 h1).prodMk (continuous_pi fun i =>
        continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul
          (contDiff_turns.continuous.comp ?_)))))
    fin_cases i
    exacts [Complex.continuous_re.comp continuous_subtype_val,
      Complex.continuous_im.comp continuous_subtype_val]
  have hS : ∀ x : (circleRoots α).Cover, (circleRoots α).proj x ∈ low '' holedPlane →
      x ∈ range Ψ := by
    rintro x ⟨z, hz, hx⟩
    have h1 : ∀ i, ∃ m : ℤ, (circleRoots α).root i x =
        (Circle.exp (π * turns (![z.re, z.im] i + m)) : Circle) := fun i => by
      have h2 : (circleRoots α).root i x ^ 2 =
          ((Circle.exp (π * turns (![z.re, z.im] i)) : Circle) : ℂ) ^ 2 := by
        rw [hl z hz, hx, RootData.root_sq]
        rfl
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact ⟨0, by simpa using h3⟩
      · refine ⟨1, ?_⟩
        rw [h3, turns_add_int, mul_add, Circle.exp_add]
        simp
    choose m hm using h1
    refine ⟨⟨_, add_mem_holedPlane hz (m 0) (m 1)⟩, RootData.Cover.ext
      ((h.isHoledTorus_low.add_eq hz (m 0) (m 1)).trans hx) fun i => ?_⟩
    rw [hm]
    fin_cases i <;> rfl
  -- the points over the upper torus
  have hT : ∀ x : (circleRoots α).Cover, (circleRoots α).proj x ∈ up '' widePlane →
      ∃ T, IsPreconnected T ∧ x ∈ T ∧ ∃ y ∈ T, y ∈ range Ψ := by
    rintro x ⟨z, hz, hx⟩
    have h1 : ContinuousOn up widePlane := fun z hz => (h.isHoledTorus_up.isLocalDiffeomorphAt z
      (widePlane_subset hz)).contMDiffAt.continuousAt.continuousWithinAt
    let Ψ' : widePlane → (circleRoots α).Cover := fun z' =>
      ⟨(up z', fun i => (circleRoots α).root i x), fun i => by
        show (circleRoots α).root i x ^ 2 = (α i (up z') : Circle)
        rw [hα.apply_up i z' z'.2, ← hα.apply_up i z hz, hx, RootData.root_sq]
        rfl⟩
    have hΨ' : Continuous Ψ' := RootData.isClosedEmbedding_val.isInducing.continuous_iff.2
      ((continuousOn_iff_continuous_domRestrict.1 h1).prodMk continuous_const)
    have : PreconnectedSpace widePlane :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_holed (by norm_num))
    have h2 : (⟨1 / 4, 0⟩ : ℂ) ∈ widePlane := fun m _ =>
      Or.inl (lt_abs_sub_intCast_of_lt (by norm_num) (by norm_num) m)
    have h3 : (⟨1 / 4, 0⟩ : ℂ) ∈ gluingRing := by
      norm_num [gluingRing, Complex.normSq_apply]
    exact ⟨range Ψ', isPreconnected_range hΨ', ⟨⟨z, hz⟩, RootData.Cover.ext hx fun i => rfl⟩,
      Ψ' ⟨_, h2⟩, ⟨_, rfl⟩, hS _ ⟨_, gluingRing_subset_holedPlane (ringInversion_mem h3),
        (h.up_eq h3).symm⟩⟩
  have : PreconnectedSpace holedPlane :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_holed (by norm_num))
  have hc : IsPreconnected (range Ψ) := isPreconnected_range hΨ
  have hne : (⟨1 / 2, 0⟩ : ℂ) ∈ holedPlane := fun m _ =>
    Or.inl (lt_abs_sub_intCast_of_lt (by norm_num) (by norm_num) m)
  have : ConnectedSpace (circleRoots α).Cover := by
    refine { isPreconnected_univ := ?_, toNonempty := ⟨Ψ ⟨_, hne⟩⟩ }
    refine isPreconnected_of_forall (Ψ ⟨_, hne⟩) fun x _ => ?_
    rcases h.exists_eq_or ((circleRoots α).proj x) with hx | hx
    · obtain ⟨T, hT, hxT, y, hy, hy'⟩ := hT x hx
      exact ⟨range Ψ ∪ T, subset_univ _, Or.inl ⟨_, rfl⟩, Or.inr hxT,
        IsPreconnected.union y hy' hy hc hT⟩
    · exact ⟨range Ψ, subset_univ _, ⟨_, rfl⟩, hS x hx, hc⟩
  have := ChartedSpace.locallyPathConnectedSpace ℂ (circleRoots α).Cover
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

end FurtherProofs.PropertyP
