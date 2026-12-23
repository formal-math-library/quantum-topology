/-
Signs of operators on two copies while the complex structures change.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StrongPaths
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Squares of complex structures

Signs of operators over a line which agree with complex ones, and do not jump along paths, are
unique up to one common sign.  So if the complex structures on two copies are changed between both
ends of a path, then the signs at both ends are still compared in the same way.

## Main results

* `FurtherProofs.InstantonKnot.AreLinearSignsOver.exists_eq_mul`: the signs are **unique** up to
  one sign.
* `FurtherProofs.InstantonKnot.AreCopiesSigns.agreeAlong_of_square`: **the complex structures may
  be changed** between both ends.
-/

open MeasureTheory Set Topology
open private isInvertible_greenOperator_zero operatorEquiv_refl from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns
open private IsLinearPath.of_congr from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StrongPaths
open private IsComplexFamily IsComplexFamily.mk IsComplexFamily.exists_isOperatorFamily
  IsOperatorFamily IsOperatorFamily.eventually_isRegular IsOperatorFamily.isLinearPath IsRegular
  IsOperatorFamily.continuous_limit IsOperatorFamily.continuous_operator IsOperatorFamily.corner_mem
  IsRegular.isInvertible from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ClosedWays

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Single

variable [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1} {R : PathOperator H} {J C r : H →L[ℝ] H}

/-- Signs which agree with complex ones are unique up to one sign. -/
private theorem AreLinearSigns.mul_eq_mul
    {f f' : (unitInterval → H →L[ℝ] H) → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hf : AreLinearSigns hσ R J C r f) (hf' : AreLinearSigns hσ R J C r f') (hG : IsGreen R)
    (hJC : IsComplexFor R J C) (hr : (greenOperator R (.const ℝ r)).IsInvertible)
    {p p' : unitInterval → H →L[ℝ] H} (hp : IsLinearPath R J C p) (hp' : IsLinearPath R J C p')
    {m n m' n' : ℕ} {T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    {T' : SquarePaths H × (Fin m' → ℝ) →L[ℝ] SquarePaths H × (Fin n' → ℝ)}
    (hT : corner T ∈ greenHull σ R r (p 0)) (hTi : T.IsInvertible)
    (hT' : corner T' ∈ greenHull σ R r (p' 0)) (hTi' : T'.IsInvertible) :
    f p T * f' p T = f p' T' * f' p' T' := by
  let q (s : Bool) := cond s p' p
  have hq : ∀ s, IsLinearPath R J C (q s) := Bool.forall_bool.2 ⟨hp, hp'⟩
  obtain ⟨τ, hτ⟩ := hG.exists_isGreenLine_of_isInvertible
    (β := fun o : Option Bool => o.elim r fun s => q s 0) hσ
    (Option.forall.2 ⟨hr, fun s => (hq s).isInvertible 0⟩)
  obtain ⟨ρ, -, hρ⟩ := IsGreenLine.exists_isPathRatio (p := q) (hτ.comp some) hJC
    (fun s => (hq s).continuous) (fun s => (hq s).isInvertible) fun s => (hq s).conjugateTerm_one
  have h1 := hf.mul_eq hτ (k := none) (i := some false) (j := some true) rfl hp hp' rfl rfl hT hTi
    hT' hTi' (hρ false true)
  have h2 := hf'.mul_eq hτ (k := none) (i := some false) (j := some true) rfl hp hp' rfl rfl hT hTi
    hT' hTi' (hρ false true)
  have h3 := (hτ.isSignedLine.orients none (some false)).mul_self hT hTi
  have h4 := (hτ.isSignedLine.orients none (some true)).mul_self hT' hTi'
  have h5 := (hf'.orients hp).mul_self hT hTi
  have h6 := (hf.orients hp').mul_self hT' hTi'
  generalize τ none (some false) T = a at *
  generalize τ none (some true) T' = b at *
  generalize f p T = u at *
  generalize f' p T = u' at *
  generalize f p' T' = v at *
  generalize f' p' T' = v' at *
  linear_combination u' * v * a * b * (h1 - h2) - u' * v * (u * v - u' * v') * (a * a * h4 + h3) -
    u * u' * h6 + v * v' * h5

end Single

section Family

variable [CompleteSpace H] {W : Type*} [TopologicalSpace W] {S : W → Type*}
  [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)]
  {A : ∀ w, S w ≃L[ℝ] H} {σ : ℝ} {hσ : σ * σ = 1} {R : ∀ w, PathOperator (S w)}
  {J C r : ∀ w, S w →L[ℝ] S w}
  {f f' : ∀ w, (unitInterval → S w →L[ℝ] S w) →
    BorderFunction (SquarePaths (S w)) (SquarePaths (S w))}

/-- **Signs which agree with complex ones and do not jump** are unique up to one sign. -/
theorem AreLinearSignsOver.exists_eq_mul [ConnectedSpace W] [LocallyPathConnectedSpace W]
    (hf : AreLinearSignsOver A hσ R J C r f) (hf' : AreLinearSignsOver A hσ R J C r f')
    (hR : Continuous fun w => operatorEquiv (A w) (R w)) (hG : ∀ w, IsGreen (R w))
    (hJ : Continuous fun w => (A w).arrowCongr (A w) (J w))
    (hC : Continuous fun w => (A w).arrowCongr (A w) (C w))
    (hr : Continuous fun w => (A w).arrowCongr (A w) (r w))
    (hJC : ∀ w, IsComplexFor (R w) (J w) (C w))
    (hri : ∀ w, (greenOperator (R w) (.const ℝ (r w))).IsInvertible)
    (hq : ∀ w, ∃ γ, conjugateTerm (J w) (C w) γ = γ ∧
      (greenOperator (R w) (.const ℝ γ)).IsInvertible) :
    ∃ c : ℤ, c * c = 1 ∧ ∀ (w : W) ⦃p : unitInterval → S w →L[ℝ] S w⦄ ⦃m n : ℕ⦄
      ⦃T : SquarePaths (S w) × (Fin m → ℝ) →L[ℝ] SquarePaths (S w) × (Fin n → ℝ)⦄,
      IsLinearPath (R w) (J w) (C w) p → corner T ∈ greenHull σ (R w) (r w) (p 0) →
        T.IsInvertible → f w p T = c * f' w p T := by
  have hd : IsComplexFamily (fun w => operatorEquiv (A w) (R w))
      (fun w => (A w).arrowCongr (A w) (J w)) (fun w => (A w).arrowCongr (A w) (C w))
      fun w => (A w).arrowCongr (A w) (r w) :=
    IsComplexFamily.mk hR hJ hC hr (fun w => (hG w).congr (A w)) (fun w => (hJC w).congr (A w))
      fun w => isInvertible_greenOperator_congr (A w) (hri w)
  -- operators near each point
  have h1 (w₀ : W) : ∃ (x : ∀ w, unitInterval → S w →L[ℝ] S w) (m n : ℕ)
      (T : ∀ w, SquarePaths (S w) × (Fin m → ℝ) →L[ℝ] SquarePaths (S w) × (Fin n → ℝ)),
      (Continuous fun y : W × unitInterval => (A y.1).arrowCongr (A y.1) (x y.1 y.2)) ∧
      (Continuous fun w => carried (pathEquiv (A w)) (pathEquiv (A w)) (T w)) ∧
      (∀ w, corner (T w) ∈ greenHull σ (R w) (r w) (x w 0)) ∧
      ∀ᶠ w in 𝓝 w₀, IsLinearPath (R w) (J w) (C w) (x w) ∧ (T w).IsInvertible := by
    obtain ⟨γ, hγ, hi⟩ := hq w₀
    have h1 := IsLinearPath.congr (A w₀) (p := fun _ => γ) ⟨continuous_const, fun _ => hi, hγ⟩
    obtain ⟨x, m, n, T, hT, h2⟩ :=
      IsComplexFamily.exists_isOperatorFamily hσ hd h1.conjugateTerm_one (h1.isInvertible 0)
    have h3 := IsOperatorFamily.eventually_isRegular hT hR h2
    have h4 (w) (L : H →L[ℝ] H) : (A w).arrowCongr (A w) ((A w).symm.arrowCongr (A w).symm L) = L :=
      ((A w).arrowCongr (A w)).apply_symm_apply L
    have h5 (w) : carried (pathEquiv (A w)) (pathEquiv (A w))
        (carried (pathEquiv (A w)).symm (pathEquiv (A w)).symm (T w)) = T w :=
      ContinuousLinearMap.ext fun u => by simp [carried, Prod.map_map]
    refine ⟨fun w z => (A w).symm.arrowCongr (A w).symm (x w z), m, n, fun w =>
      carried (pathEquiv (A w)).symm (pathEquiv (A w)).symm (T w), ?_, ?_, fun w => ?_,
        h3.mono fun w h3 => ⟨?_, ?_⟩⟩
    · simp only [h4]
      exact IsOperatorFamily.continuous_limit hT
    · simp only [h5]
      exact IsOperatorFamily.continuous_operator hT
    · have h6 := IsOperatorFamily.corner_mem hT w
      rw [← h4 w (x w 0), ← carriedClass_greenHull] at h6
      rw [corner_carried]
      exact h6
    · exact IsLinearPath.of_congr (A w) (IsOperatorFamily.isLinearPath hT h3) fun _ => rfl
    · exact isInvertible_carried (IsRegular.isInvertible h3)
  choose x m n T hx hT hc hp using h1
  let c (w : W) : ℤ := f w (x w w) (T w w) * f' w (x w w) (T w w)
  have h2 (w) {p : unitInterval → S w →L[ℝ] S w} {m n : ℕ}
      {T' : SquarePaths (S w) × (Fin m → ℝ) →L[ℝ] SquarePaths (S w) × (Fin n → ℝ)}
      (hp' : IsLinearPath (R w) (J w) (C w) p) (hT' : corner T' ∈ greenHull σ (R w) (r w) (p 0))
      (hi : T'.IsInvertible) : f w p T' * f' w p T' = c w :=
    AreLinearSigns.mul_eq_mul (hf.areLinearSigns w) (hf'.areLinearSigns w) (hG w) (hJC w) (hri w)
      hp' (hp w).self_of_nhds.1 hT' hi (hc w w) (hp w).self_of_nhds.2
  have h3 (w) : c w * c w = 1 := by
    have h3 := ((hf.areLinearSigns w).orients (hp w).self_of_nhds.1).mul_self (hc w w)
      (hp w).self_of_nhds.2
    have h4 := ((hf'.areLinearSigns w).orients (hp w).self_of_nhds.1).mul_self (hc w w)
      (hp w).self_of_nhds.2
    rw [mul_mul_mul_comm, h3, h4, one_mul]
  have h4 : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).2 fun w₀ => by
    obtain ⟨V, ⟨hV, hVc⟩, hV'⟩ := (path_connected_basis w₀).mem_iff.1 (hp w₀)
    filter_upwards [hV] with w hw
    obtain ⟨γ, hγ⟩ := hVc.joinedIn w₀ (mem_of_mem_nhds hV) w hw
    have h4 := (hx w₀).comp (f := fun y : unitInterval × unitInterval => (γ y.1, y.2)) (by fun_prop)
    have h5 : f (γ 0) (x w₀ (γ 0)) (T w₀ (γ 0)) = f (γ 1) (x w₀ (γ 1)) (T w₀ (γ 1)) :=
      hf.eq_of_continuous γ.continuous (x := fun u => x w₀ (γ u)) (T := fun u => T w₀ (γ u)) h4
        ((hT w₀).comp γ.continuous) (fun u => (hV' (hγ u)).1) (fun u => hc w₀ (γ u))
          fun u => (hV' (hγ u)).2
    have h6 : f' (γ 0) (x w₀ (γ 0)) (T w₀ (γ 0)) = f' (γ 1) (x w₀ (γ 1)) (T w₀ (γ 1)) :=
      hf'.eq_of_continuous γ.continuous (x := fun u => x w₀ (γ u)) (T := fun u => T w₀ (γ u)) h4
        ((hT w₀).comp γ.continuous) (fun u => (hV' (hγ u)).1) (fun u => hc w₀ (γ u))
          fun u => (hV' (hγ u)).2
    rw [γ.source, γ.target] at h5 h6
    rw [← h2 w (hV' hw).1 (hc w₀ w) (hV' hw).2, ← h5, ← h6]
  by_contra hclaim
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  refine hclaim ⟨c w₀, h3 w₀, fun w p m n T' hp' hT' hi => ?_⟩
  have h5 := h2 w hp' hT' hi
  have h6 := ((hf'.areLinearSigns w).orients hp').mul_self hT' hi
  rw [h4.apply_eq_of_preconnectedSpace w₀ w, ← h5, mul_assoc, h6, mul_one]

end Family

private theorem AreLinearSignsOver.comp {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    {S : W → Type*} [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)]
    {A : ∀ w, S w ≃L[ℝ] H} {σ : ℝ} {hσ : σ * σ = 1} {R : ∀ w, PathOperator (S w)}
    {J C r : ∀ w, S w →L[ℝ] S w}
    {f : ∀ w, (unitInterval → S w →L[ℝ] S w) →
      BorderFunction (SquarePaths (S w)) (SquarePaths (S w))}
    (hf : AreLinearSignsOver A hσ R J C r f) {ℓ : V → W} (hℓ : Continuous ℓ) :
    AreLinearSignsOver (fun v => A (ℓ v)) hσ (fun v => R (ℓ v)) (fun v => J (ℓ v))
      (fun v => C (ℓ v)) (fun v => r (ℓ v)) fun v => f (ℓ v) where
  areLinearSigns v := hf.areLinearSigns (ℓ v)
  eq_of_continuous hγ hx hT hp hT' hTi := hf.eq_of_continuous (hℓ.comp hγ) hx hT hp hT' hTi

section Copies

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K']
  [CompleteSpace K'] {W : Type*} [TopologicalSpace W] {S S' : W → Type*}
  [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)]
  [∀ w, NormedAddCommGroup (S' w)] [∀ w, InnerProductSpace ℝ (S' w)] [∀ w, CompleteSpace (S' w)]

variable {A : ∀ w, S w ≃L[ℝ] K} {A' : ∀ w, S' w ≃L[ℝ] K'} {σ : ℝ} {hσ : σ * σ = 1}
  {R : PathOperator H} {G : ∀ w, PathOperator (S w)} {R' : PathOperator H'}
  {G' : ∀ w, PathOperator (S' w)}
  {J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)}
  {f f' : ∀ w, (unitInterval → Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)) →
    BorderFunction (SquarePaths (Copies H (S w) H' (S' w)))
      (SquarePaths (Copies H (S w) H' (S' w)))} {a b : ℝ}

omit [CompleteSpace H] [CompleteSpace H'] [CompleteSpace K] [CompleteSpace K']
  [∀ w, CompleteSpace (S w)] [∀ w, CompleteSpace (S' w)] in
private theorem continuous_copiesGreen (R : PathOperator H) (R' : PathOperator H')
    (hG : Continuous fun w => operatorEquiv (A w) (G w))
    (hG' : Continuous fun w => operatorEquiv (A' w) (G' w)) :
    Continuous fun w => operatorEquiv (copiesEquiv H H' (A w) (A' w))
      (copiesGreen R (G w) R' (G' w)) := by
  refine (continuous_greenSum (continuous_greenSum (continuous_const (y := R)) hG)
    (continuous_greenSum (continuous_const (y := R')) hG')).congr fun w => ?_
  rw [operatorEquiv_greenSum, operatorEquiv_greenSum, operatorEquiv_greenSum, operatorEquiv_refl,
    operatorEquiv_refl]

/-- **Signs for two copies** are unique up to one sign. -/
private theorem AreCopiesSigns.exists_eq_mul [ConnectedSpace W] [LocallyPathConnectedSpace W]
    (hf : AreCopiesSigns A A' hσ R G R' G' J C f) (hf' : AreCopiesSigns A A' hσ R G R' G' J C f')
    (hJ : AreCopiesStructures A A' R G R' G' J C) (ha : a ≠ 0) (hb : b ≠ 0) (hR : IsStatic a R)
    (hG : ∀ w, IsStatic b (G w)) (hR' : IsStatic a R') (hG' : ∀ w, IsStatic b (G' w))
    (hGc : Continuous fun w => operatorEquiv (A w) (G w))
    (hGc' : Continuous fun w => operatorEquiv (A' w) (G' w)) :
    ∃ c : ℤ, c * c = 1 ∧ ∀ (w : W)
      ⦃p : unitInterval → Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)⦄ ⦃m n : ℕ⦄
      ⦃T : SquarePaths (Copies H (S w) H' (S' w)) × (Fin m → ℝ) →L[ℝ]
        SquarePaths (Copies H (S w) H' (S' w)) × (Fin n → ℝ)⦄,
      IsLinearPath (copiesGreen R (G w) R' (G' w)) (J w) (C w) p →
        corner T ∈ greenHull σ (copiesGreen R (G w) R' (G' w)) 0 (p 0) → T.IsInvertible →
          f w p T = c * f' w p T := by
  have h2 (w) := hJ.isCopiesStructure w
  exact AreLinearSignsOver.exists_eq_mul hf hf' (continuous_copiesGreen R R' hGc hGc')
    (fun w => (hR.isGreen.sum (hG w).isGreen).sum (hR'.isGreen.sum (hG' w).isGreen))
    hJ.continuous_structure hJ.continuous_term (continuous_const.congr fun w => (map_zero _).symm)
    (fun w => (h2 w).isComplexFor ha hb hR (hG w) hR' (hG' w))
    (fun w => isInvertible_greenOperator_zero _)
    fun w => exists_isInvertible_linear_sum ha hb hR (hG w) hR' (hG' w) (h2 w).comp_self
      (h2 w).adjoint_eq (h2 w).commute (h2 w).hasCommutator

omit [CompleteSpace K] [CompleteSpace K'] in
private theorem AreCopiesStructures.comp (hJ : AreCopiesStructures A A' R G R' G' J C) {V : Type*}
    [TopologicalSpace V] {ℓ : V → W} (hℓ : Continuous ℓ) :
    AreCopiesStructures (fun v => A (ℓ v)) (fun v => A' (ℓ v)) R (fun v => G (ℓ v)) R'
      (fun v => G' (ℓ v)) (fun v => J (ℓ v)) fun v => C (ℓ v) :=
  ⟨fun v => hJ.isCopiesStructure (ℓ v), hJ.continuous_structure.comp hℓ,
    hJ.continuous_term.comp hℓ⟩

/-- The term of a complex structure on two copies is unique. -/
private theorem IsCopiesStructure.eq {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [CompleteSpace S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [CompleteSpace S']
    {G : PathOperator S} {G' : PathOperator S'}
    {J J' C C' : Copies H S H' S' →L[ℝ] Copies H S H' S'}
    (h : IsCopiesStructure R G R' G' J C) (h' : IsCopiesStructure R G R' G' J' C') (hJ : J = J')
    (ha : a ≠ 0) (hb : b ≠ 0) (hR : IsStatic a R) (hG : IsStatic b G) (hR' : IsStatic a R')
    (hG' : IsStatic b G') : C = C' :=
  h.hasCommutator.eq
    (denseRange_greenSum (denseRange_greenSum (hR.denseRange ha) (hG.denseRange hb))
      (denseRange_greenSum (hR'.denseRange ha) (hG'.denseRange hb)))
    (injective_greenSum (injective_greenSum (hR.injective ha) (hG.injective hb))
      (injective_greenSum (hR'.injective ha) (hG'.injective hb))) (hJ ▸ h'.hasCommutator)

/-- **Signs for two copies** agree along a path if the complex structures change on the way. -/
theorem AreCopiesSigns.agreeAlong_of_square (hf : AreCopiesSigns A A' hσ R G R' G' J C f)
    (hJ : AreCopiesStructures A A' R G R' G' J C) (ha : a ≠ 0) (hb : b ≠ 0) (hR : IsStatic a R)
    (hG : ∀ w, IsStatic b (G w)) (hR' : IsStatic a R') (hG' : ∀ w, IsStatic b (G' w))
    (hGc : Continuous fun w => operatorEquiv (A w) (G w))
    (hGc' : Continuous fun w => operatorEquiv (A' w) (G' w)) {ℓ : unitInterval → W}
    (hℓ : Continuous ℓ)
    {J₁ C₁ : ∀ y : unitInterval × unitInterval, Copies H (S (ℓ y.1)) H' (S' (ℓ y.1)) →L[ℝ]
      Copies H (S (ℓ y.1)) H' (S' (ℓ y.1))}
    (h₁ : AreCopiesStructures (fun y => A (ℓ y.1)) (fun y => A' (ℓ y.1)) R (fun y => G (ℓ y.1)) R'
      (fun y => G' (ℓ y.1)) J₁ C₁)
    (hJ₁ : ∀ v, J₁ (v, 0) = J (ℓ v)) (h₁₀ : ∀ s, J₁ (0, s) = J (ℓ 0))
    (h₁₁ : ∀ s, J₁ (1, s) = J (ℓ 1))
    {x : ∀ v, unitInterval → Copies H (S (ℓ v)) H' (S' (ℓ v)) →L[ℝ]
      Copies H (S (ℓ v)) H' (S' (ℓ v))}
    (hx : ∀ k, Continuous fun y : unitInterval × unitInterval =>
      (copiesEquiv H H' (A (ℓ y.1)) (A' (ℓ y.1))).arrowCongr
        (copiesEquiv H H' (A (ℓ y.1)) (A' (ℓ y.1))) (x y.1 y.2) k)
    (hx₀ : Continuous fun v => (copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))).arrowCongr
      (copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))) (x v 0))
    (hp : ∀ v, IsLinearPath (copiesGreen R (G (ℓ v)) R' (G' (ℓ v))) (J₁ (v, 1)) (C₁ (v, 1)) (x v)) :
    AgreeAlong (fun v => copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))) σ
      (fun v => copiesGreen R (G (ℓ v)) R' (G' (ℓ v))) (fun v => x v 0) (f (ℓ 0) (x 0))
        (f (ℓ 1) (x 1)) := by
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  by_contra hgoal
  obtain ⟨f₁, hf₁⟩ := h₁.exists_areCopiesSigns hσ ha hb hR (fun y => hG _) hR' (fun y => hG' _)
    (hGc.comp (hℓ.comp continuous_fst)) (hGc'.comp (hℓ.comp continuous_fst))
  have hC₁ (v s) (h : J₁ (v, s) = J (ℓ v)) : C₁ (v, s) = C (ℓ v) :=
    (h₁.isCopiesStructure (v, s)).eq (hJ.isCopiesStructure (ℓ v)) h ha hb hR (hG _) hR' (hG' _)
  -- both signs agree on one side of the square, up to one sign
  have h4 : AreCopiesSigns (fun v => A (ℓ v)) (fun v => A' (ℓ v)) hσ R (fun v => G (ℓ v)) R'
      (fun v => G' (ℓ v)) (fun v => J (ℓ v)) (fun v => C (ℓ v)) fun v => f₁ (v, 0) := by
    have h4 := AreLinearSignsOver.comp hf₁ (ℓ := fun v => (v, 0)) (by fun_prop)
    simp only [hJ₁, hC₁ _ _ (hJ₁ _)] at h4
    exact h4
  obtain ⟨c, hc, h5⟩ := AreCopiesSigns.exists_eq_mul (AreLinearSignsOver.comp hf hℓ) h4
    (hJ.comp hℓ) ha hb hR (fun v => hG _) hR' (fun v => hG' _) (hGc.comp hℓ) (hGc'.comp hℓ)
  refine hgoal ?_
  intro p q T hT hT' hTi
  have h6 := AreCopiesSigns.agreeAlong_of_strong hf₁ h₁ ha hb hR (fun y => hG _) hR'
    (fun y => hG' _) (hGc.comp (hℓ.comp continuous_fst)) (hGc'.comp (hℓ.comp continuous_fst))
      (ℓ := fun v => (v, 1)) (by fun_prop) hx hx₀ hp hT hT' hTi
  -- the signs are constant on two more sides
  have h7 (v) (h : ∀ s, J₁ (v, s) = J (ℓ v)) :
      f (ℓ v) (x v) (T v) = c * f₁ (v, 1) (x v) (T v) := by
    have h7 := hp v
    rw [h, hC₁ v 1 (h 1)] at h7
    have h8 := AreLinearSignsOver.eq_of_continuous hf₁ (ℓ := fun s => (v, s)) (by fun_prop)
      (x := fun _ => x v) (T := fun _ => T v) ?_ ?_ (fun s => ?_) (fun _ => hT' v) fun _ => hTi v
    · rw [h5 v h7 (hT' v) (hTi v)]
      exact congrArg (c * ·) h8
    · exact ((copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))).arrowCongr
        (copiesEquiv H H' (A (ℓ v)) (A' (ℓ v)))).continuous.comp (h7.continuous.comp continuous_snd)
    · change Continuous fun _ : unitInterval => carried (pathEquiv (copiesEquiv H H' (A (ℓ v))
        (A' (ℓ v)))) (pathEquiv (copiesEquiv H H' (A (ℓ v)) (A' (ℓ v)))) (T v)
      exact continuous_const
    · rw [h, hC₁ v s (h s)]
      exact h7
  rw [h7 0 h₁₀, h7 1 h₁₁, mul_mul_mul_comm, hc, one_mul]
  exact h6

end Copies

end FurtherProofs.InstantonKnot
