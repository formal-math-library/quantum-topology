/-
Two of infinitely many solutions on bundles over a four-orbifold are isomorphic.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FiniteClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FinitelyMany
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicProblems

/-!
# Isomorphic solutions

The solutions of dimension zero of a regular datum may live on different bundles over a
four-orbifold with cylindrical ends, which are the same on the ends.  Up to isomorphisms of the
bundles which are gauge transformations far out there are finitely many of them.

## Main result

* `FurtherProofs.Orbifold.Family.IsRegularBelow.exists_isBundleMap`
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Carries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T₁ T₂ T₃ : MetricFrame I M 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃} {C : Set M}
  {A₁ A₂ A₃ : M → FormSpace}

variable (F C F₁ F₂ A₁ A₂) in
/-- An isomorphism carries the connections to each other, and near `C` it is a gauge
transformation. -/
private def Carries : Prop :=
  ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace) (g : M → ℍ[ℝ]),
    F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b ∧
      (∀ᶠ x in 𝓝ˢ C, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x) ∧
        ∀ x, formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A₂ x) + b x = A₁ x

private theorem Carries.trans (h : Carries F F₁ F₂ C A₁ A₂) (h' : Carries F F₂ F₃ C A₂ A₃) :
    Carries F F₁ F₃ C A₁ A₃ := by
  obtain ⟨U, b, g, hU, hg, hA⟩ := h
  obtain ⟨U', b', g', hU', hg', hA'⟩ := h'
  have h1 := hU.trans hU'
  simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
  refine ⟨_, _, g * g', h1, ?_, fun x => ?_⟩
  · filter_upwards [hg, hg'] with x ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩
    refine ⟨⟨QuaternionBundle.isSmoothAt_mul h1 h4, by simp [h2, h5]⟩, fun q => ?_⟩
    simp [h3, h6, mul_assoc]
  · have h2 (p q r : ℍ[ℝ]) : p + (q + r) = p + r + q := by abel
    rw [← hA, ← hA', map_add]
    refine PiLp.ext fun i => ?_
    simp only [PiLp.add_apply, formMap_one_apply]
    exact h2 _ _ _

variable [I.Boundaryless]

private theorem Carries.symm (h : Carries F F₁ F₂ C A₁ A₂) : Carries F F₂ F₁ C A₂ A₁ := by
  obtain ⟨U, b, g, hU, hg, hA⟩ := h
  have h1 := hU.symm hU.isPositive
  simp only [inv_one] at h1
  refine ⟨_, _, fun x => (g x)⁻¹, h1, ?_, fun x => ?_⟩
  · filter_upwards [hg] with x ⟨⟨h1, h2⟩, h3⟩
    have h0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
    refine ⟨⟨QuaternionBundle.isSmoothAt_inv h1 h0, by simp [h2]⟩, fun q => ?_⟩
    refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    show q = U x _
    simp [h3, mul_assoc, h0]
  · rw [← hA, map_add]
    refine PiLp.ext fun i => ?_
    simp only [PiLp.add_apply, PiLp.neg_apply, formMap_one_apply]
    exact (add_neg_cancel_right _ _).trans ((U x).apply_symm_apply _)

/-- Gauge transforms on one bundle. -/
private theorem carries_of_isGaugeEquivalent (h : F₁.IsRelative F C)
    (hA : F₁.IsGaugeEquivalent A₁ A₂) : Carries F F₁ F₁ C A₂ A₁ := by
  obtain ⟨u, hu, rfl⟩ := hA
  obtain ⟨K, hK, -, hKC, e⟩ := h.exists_isIdentification
  have h0 (x : M) : u x ≠ 0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x
  choose V hV using fun y => exists_forall_eq_mul_mul_inv (hu.2 y)
  have h1 (x : M) (q : ℍ[ℝ]) : (V x).symm q = (u x)⁻¹ * q * u x := by
    rw [LinearIsometryEquiv.symm_apply_eq, hV]
    simp [mul_assoc, h0]
  refine ⟨V, _, fun x => (u x)⁻¹, QuaternionBundle.isBundleMap_of_mem_gaugeGroup hu h1, ?_,
    fun x => PiLp.ext fun i => ?_⟩
  · filter_upwards [hK.isOpen_compl.mem_nhdsSet.2 fun x hx => disjoint_right.1 hKC hx] with x hx
    exact ⟨⟨QuaternionBundle.isSmoothAt_inv ((e.isSmoothAt_comp_iff hx).1 (hu.1.isSmoothAt x))
      (h0 x), by simp [hu.2]⟩, fun q => by simp [hV]⟩
  · rw [PiLp.add_apply, formMap_one_apply, QuaternionBundle.gaugeTransform_apply,
      QuaternionBundle.gaugeTransform_apply]
    simp [h1]

end Carries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends N ε} {C C₀ : Set M} {ν : ℕ} {β : Type} {T₁ : β → MetricFrame I M 4}
  {F₁ : ∀ n, QuaternionBundle (T₁ n)}

/-- **Two of infinitely many solutions** of dimension zero are isomorphic, by a gauge transformation
far out. -/
theorem Family.IsRegularBelow.exists_isBundleMap [Infinite β] {P : Family F Unit}
    (hC₀ : IsClosed C₀) (hWC₀ : ∀ x, 0 < W.time x → x ∈ C₀) (hC : C₀ ⊆ C) {hPC₀ : P.IsWithin C₀}
    {hF : ∀ n, (F₁ n).IsRelative F C₀}
    (h : ∀ n, ((hF n).carryFamily hC₀ hPC₀).IsRegularBelow ((hF n).ends W hWC₀) C univ 0)
    (hP : P.IsCylindrical W) (hν : HasIndexStep ν I M) (hν' : 0 < ν) (hM : IsSharp I M)
    (hM' : ∀ x : M, HasSignChart 4 I x) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).IsMorse) {r : ℝ} (hr : 0 < r) (hPr : P.IsWithin {x | r ≤ W.time x})
    {x : β → ∀ k, (N k).CriticalClass} {z : β → Unit × (M → FormSpace)}
    (hz : ∀ n, z n ∈ (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ()).solutions
      (((hF n).ends W hWC₀).ofDimension (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ())
        (x n) 0)) :
    ∃ m n, m ≠ n ∧ ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace) (g : M → ℍ[ℝ]),
      (F₁ m).IsBundleMap (F₁ n) (.refl M) U (fun _ => 1) b ∧
        (∀ᶠ x in 𝓝ˢ {x | r ≤ W.time x},
          (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x) ∧
          ∀ x, formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ((z n).2 x) + b x = (z m).2 x := by
  have (k : κ) := (hN k).connectedSpace
  have (k : κ) := (hN k).finite
  have hrC : {x | r ≤ W.time x} ⊆ C₀ := fun y hy => hWC₀ y (hr.trans_le hy)
  set f := Infinite.natEmbedding β
  -- almost all bundles are isomorphic to one of them
  obtain ⟨m, hm⟩ := (Family.HasRegluedDimensions.eventually_areIsomorphicAlong
    (F' := fun n => F₁ (f n)) (x := x ∘ f) (z := z ∘ f) (l := hyperfilter ℕ) (ρ := fun n => n)
    hC₀ hWC₀ hC hWC hM hI hM'
    (fun n => ((h (f n)).hasDimensionsBelow (by norm_num)).hasRegluedDimensions) hν hP hW hr hPr
    hN (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) (mem_univ ())
    tendsto_const_nhds (d := fun _ => 0) (fun _ => by simpa) fun n => hz (f n)).exists
  obtain ⟨s, hs⟩ : ∃ s, ∀ᶠ n in hyperfilter ℕ, x (f n) = s :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨_, rfl⟩)
  let S := {n | F.AreIsomorphicAlong {x | r ≤ W.time x} (F₁ (f m)) (F₁ (f n)) ∧ x (f n) = s}
  have : Infinite S := Set.Infinite.to_subtype fun h1 =>
    notMem_hyperfilter_of_finite h1 (hm.and hs)
  -- the solutions on this bundle
  set Q := ((hF (f m)).carryFamily hC₀ hPC₀).problem fun _ _ => ()
  have h1 (n : S) : ∃ B, ((), B) ∈ Q.solutions (((hF (f m)).ends W hWC₀).ofDimension Q s 0) ∧
      Carries F (F₁ (f n)) (F₁ (f m)) {x | r ≤ W.time x} (z (f n)).2 B := by
    obtain ⟨n, hn, rfl⟩ := n
    obtain ⟨hz, hx, hd⟩ := hz (f n)
    obtain ⟨U, b, g, e, hU, hg, he, B, hB, hBA⟩ := hn.symm.exists_isomorphism hr (hF (f n))
      (hF (f m)) hC₀ hWC₀ hPC₀ hPr hz.isField hx
    have h1 : e.pairs ((), B) = z (f n) := Prod.ext rfl hBA
    have h2 : Q.IsSolution ((), B) := (e.isSolution_iff () B).1 (by rwa [← h1] at hz)
    exact ⟨B, ⟨h2, hB, (e.hasDimension_iff h2).1 (h1 ▸ hd)⟩, U, b, g, hU, hg,
      congrFun ((he B).symm.trans hBA)⟩
  choose B hB hBz using h1
  have := (h (f m)).finite_quotient (hP.carry_of_isRelative (hF (f m)) hC₀ hPC₀ hWC₀) hν hν' hM hM'
    hI hW hWC hN s
  obtain ⟨n, n', hne, h2⟩ := Finite.exists_ne_map_eq_of_infinite fun n =>
    (⟦⟨_, hB n⟩⟧ : Quotient (Q.setoid (((hF (f m)).ends W hWC₀).ofDimension Q s 0)))
  have h3 := carries_of_isGaugeEquivalent ((hF (f m)).mono hrC) (Quotient.exact h2).2
  exact ⟨f n, f n', fun h => hne (Subtype.ext (f.injective h)),
    (hBz n).trans (h3.symm.trans (hBz n').symm)⟩

end FurtherProofs.Orbifold
