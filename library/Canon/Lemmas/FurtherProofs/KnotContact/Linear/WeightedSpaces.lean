/-
The linear problem of a disc in weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Framings
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderIndex
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedMap
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Framing
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator

/-!
# Linear problems in weighted spaces

The linear problem of a disc is posed for smooth sections that decay at the ends, and solved in
weighted Sobolev spaces.  When the two have the same solutions, the operator of the weighted spaces
with added equations is injective, or onto, if the problem with these equations is.

## Main definitions

* `KnotContact.DiscProblem.weightedSections`, `KnotContact.DiscProblem.weightedOperator`: the
  problem in the weighted spaces.
* `KnotContact.DiscProblem.IsSolvedBy P X w m`: the weight `w` solves the problem, of index `m`.

## Main results

* `KnotContact.DiscProblem.IsSolvedBy.exists_map`: the operator with added equations.
* `KnotContact.DiscProblem.IsSolvedBy.exists_isInvertible`: equations for regular problems.
-/

open MeasureTheory Set
open scoped ContDiff
open ScaledHalfPlane (IsWeight area scale jet openTests)

noncomputable section

namespace KnotContact.DiscProblem

/-- The sections for the weight `w`. -/
abbrev weightedSections (P : DiscProblem) (X : Finset ℂ) (w : ℂ → ℝ) :=
  ScaledHalfPlane.sections X w fun s => (P.frame s).range

/-- The operator of the problem on the sections for the weight `w`. -/
abbrev weightedOperator (P : DiscProblem) (X : Finset ℂ) (w : ℂ → ℝ) :
    P.weightedSections X w →L[ℝ] Lp Vec 4 (area X w) :=
  ScaledHalfPlane.operator X w (fun s => (P.frame s).range) P.potential

/-- There are marked points whose real ones are the punctures. -/
theorem exists_isMarkedBy (P : DiscProblem) : ∃ X, P.IsMarkedBy X := by
  classical
  refine ⟨insert (-Complex.I) (Finset.univ.image fun i => (P.puncture i : ℂ)),
    ⟨Finset.insert_nonempty _ _, fun a ha => ?_⟩, fun a => ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact (Complex.ofReal_im _).le
  · have h : (a : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
    simp [h, eq_comm]

variable {P : DiscProblem} {X : Finset ℂ} {w : ℂ → ℝ} {m : ℤ}

/-- The problem can be solved in the spaces for the weight `w`: its operator is Fredholm there, with
the index `m` when the added unknowns are counted, the admitted sections with right-hand sides there
lie there, and the solutions there with admitted right-hand sides are admitted. -/
structure IsSolvedBy (P : DiscProblem) (X : Finset ℂ) (w : ℂ → ℝ) (m : ℤ) : Prop where
  isWeight : ∃ C, IsWeight X C w
  isFredholm : (P.weightedOperator X w).IsFredholm
  index_add : (P.weightedOperator X w).toLinearMap.index + P.unknowns = m
  continuousOn_potential : ContinuousOn P.potential (upperHalf \ X)
  exists_norm_potential_le : ∃ C, ∀ z ∈ upperHalf \ X, scale X z * ‖P.potential z‖ ≤ C
  memLp_image : ∀ j, MemLp (fun z => scale X z • P.image j z) 4 (area X w)
  exists_section : ∀ v ∈ P.sections, MemLp (fun z => scale X z • P.operator v z) 4 (area X w) →
    ∃ ξ : P.weightedSections X w, ξ.1 =ᵐ[area X w] jet X v
  exists_solution : ∀ f ∈ discTargets P.puncture, ∀ ξ : P.weightedSections X w,
    (P.weightedOperator X w ξ =ᵐ[area X w] fun z => scale X z • f z) →
      ∃ v ∈ P.sections, P.operator v = f ∧ ξ.1 =ᵐ[area X w] jet X v

/-- An admitted section whose jet vanishes is zero. -/
theorem eq_zero_of_jet (hX : P.IsMarkedBy X) {C : ℝ} (hw : IsWeight X C w) {v : ℂ → Vec}
    (hv : v ∈ P.sections) (h0 : (0 : P.weightedSections X w).1 =ᵐ[area X w] jet X v) : v = 0 := by
  have h1 : v =ᵐ[area X w] 0 := by
    filter_upwards [h0, Lp.coeFn_zero (Vec × Vec × Vec) 4 (area X w)] with z e₁ e₂
    exact congrArg Prod.fst (e₁.symm.trans e₂)
  have h2 := ScaledHalfPlane.eqOn_of_ae_eq hX.1 hw (hX.sdiff_eq ▸ hv.2.1.continuousOn)
    continuousOn_const h1
  ext1 z
  by_cases hz : z ∈ puncturedHalf P.puncture
  · exact h2 (hX.sdiff_eq ▸ hz)
  · exact hv.1 z hz

theorem zero_ae_eq_jet : (0 : P.weightedSections X w).1 =ᵐ[area X w] jet X (0 : ℂ → Vec) := by
  filter_upwards [Lp.coeFn_zero (Vec × Vec × Vec) 4 (area X w)] with z e
  exact e.trans (by simp [jet, Prod.zero_eq_mk])

namespace IsSolvedBy

variable (S : P.IsSolvedBy X w m) (hX : P.IsMarkedBy X)
include S hX

/-- The operator of the spaces is the official one. -/
theorem operator_ae_eq {v : ℂ → Vec} {ξ : P.weightedSections X w} (hξ : ξ.1 =ᵐ[area X w] jet X v) :
    P.weightedOperator X w ξ =ᵐ[area X w] fun z => scale X z • P.operator v z := by
  obtain ⟨C, hC⟩ := S.exists_norm_potential_le
  filter_upwards [ScaledHalfPlane.coeFn_operator (ScaledHalfPlane.isBoundedField_symbol hX.1
    S.continuousOn_potential hC) ξ, hξ, ScaledHalfPlane.ae_mem_area X w] with z h₁ h₂ hz
  rw [h₁, h₂, ScaledHalfPlane.symbol_apply, operator, dbarOperator, if_pos (hX.sdiff_eq ▸ hz)]
  simp only [jet, smul_add, smul_comm Complex.I]
  abel

/-- Up to images every right-hand side is smooth with compact support. -/
theorem exists_openTests (f : Lp Vec 4 (area X w)) : ∃ ξ : P.weightedSections X w,
    ∃ g ∈ openTests Vec, f =ᵐ[area X w] fun z => P.weightedOperator X w ξ z + scale X z • g z := by
  obtain ⟨C, hw⟩ := S.isWeight
  have := S.isFredholm.finite_coker
  obtain ⟨_, ⟨ξ, rfl⟩, h⟩ := ScaledHalfPlane.exists_eq_add_openTests hX.1 hw
    S.isFredholm.isClosed_range f
  exact ⟨ξ, h⟩

omit S in
theorem memLp_openTests {C : ℝ} (hw : IsWeight X C w) {g : ℂ → Vec} (hg : g ∈ openTests Vec) :
    MemLp (fun z => scale X z • g z) 4 (area X w) :=
  ScaledHalfPlane.memLp_of_openTests hX.1 hw (ScaledHalfPlane.smul_mem_openTests hg
    (ScaledHalfPlane.contDiffOn_scale hX.1))

/-- Admitted solutions for right-hand sides with compact support lie in the space. -/
theorem exists_section_of_openTests {v : ℂ → Vec} (hv : v ∈ P.sections) {p : Fin P.unknowns → ℝ}
    {g : ℂ → Vec} (hg : g ∈ openTests Vec) (hvg : P.operator v + ∑ j, p j • P.image j = g) :
    ∃ ξ : P.weightedSections X w, ξ.1 =ᵐ[area X w] jet X v := by
  obtain ⟨C, hw⟩ := S.isWeight
  refine S.exists_section v hv ?_
  have h1 : (fun z => scale X z • P.operator v z) =
      fun z => scale X z • g z - ∑ j, p j • scale X z • P.image j z := by
    ext1 z
    rw [← hvg, Pi.add_apply, smul_add, Finset.sum_apply, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_comm (p _), add_sub_cancel_right]
  rw [h1]
  exact (memLp_openTests hX hw hg).sub
    (memLp_finsetSum _ fun j _ => (S.memLp_image j).const_smul (p j))

section Border

variable {Ψ : (Fin P.unknowns → ℝ) →L[ℝ] Lp Vec 4 (area X w)}
  (hΨ : ∀ y, Ψ y =ᵐ[area X w] fun z => scale X z • ∑ j, y j • P.image j z)
include hΨ

/-- The operator with added unknowns is the official one. -/
theorem add_ae_eq {v : ℂ → Vec} {ξ : P.weightedSections X w} (hξ : ξ.1 =ᵐ[area X w] jet X v)
    (p : Fin P.unknowns → ℝ) : P.weightedOperator X w ξ + Ψ p =ᵐ[area X w]
      fun z => scale X z • (P.operator v + ∑ j, p j • P.image j) z := by
  filter_upwards [Lp.coeFn_add (P.weightedOperator X w ξ) (Ψ p), S.operator_ae_eq hX hξ, hΨ p]
    with z e₁ e₂ e₃
  rw [e₁, Pi.add_apply, e₂, e₃, Pi.add_apply, smul_add, Finset.sum_apply]
  rfl

omit hX in
/-- Solutions with added unknowns are admitted. -/
theorem exists_solution_add (himg : ∀ j, P.image j ∈ discTargets P.puncture)
    (x : P.weightedSections X w × (Fin P.unknowns → ℝ)) {g : ℂ → Vec}
    (hg : g ∈ discTargets P.puncture)
    (hx : P.weightedOperator X w x.1 + Ψ x.2 =ᵐ[area X w] fun z => scale X z • g z) :
    ∃ v ∈ P.sections, P.operator v + ∑ j, x.2 j • P.image j = g ∧ x.1.1 =ᵐ[area X w] jet X v := by
  have hg' : g - ∑ j, x.2 j • P.image j ∈ discTargetSpace P.puncture :=
    sub_mem hg (sum_mem fun j _ => Submodule.smul_mem _ _ (himg j))
  obtain ⟨v, hv, hvg, hξ⟩ := S.exists_solution _ hg' x.1 (by
    filter_upwards [Lp.coeFn_add (P.weightedOperator X w x.1) (Ψ x.2), hx, hΨ x.2] with z e₁ e₂ e₃
    rw [e₁, Pi.add_apply, e₃, ← eq_sub_iff_add_eq, ← smul_sub] at e₂
    rw [e₂, Pi.sub_apply, Finset.sum_apply]
    rfl)
  exact ⟨v, hv, by rw [hvg, sub_add_cancel], hξ⟩

variable {n : ℕ} {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)} {E : P.weightedSections X w →L[ℝ] (Fin n → ℝ)}
  (hE : ∀ ξ : P.weightedSections X w, ∀ v ∈ P.sections, ξ.1 =ᵐ[area X w] jet X v →
    ∀ i, E ξ i = (f i).sum fun z ℓ => ℓ (v z))
include hE

/-- The kernel of the operator with its border. -/
theorem injective_iff (himg : ∀ j, P.image j ∈ discTargets P.puncture) :
    Function.Injective (((P.weightedOperator X w).coprod Ψ).prod (E.comp (.fst ℝ _ _))) ↔
      ∀ v ∈ P.sections, ∀ p : Fin P.unknowns → ℝ, P.operator v + ∑ j, p j • P.image j = 0 →
        (∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = 0) → v = 0 ∧ p = 0 := by
  obtain ⟨C, hw⟩ := S.isWeight
  refine ⟨fun hi v hv p hp hf0 => ?_, fun hu => ?_⟩
  · obtain ⟨ξ, hξ⟩ := S.exists_section_of_openTests hX hv (zero_mem _) hp
    have h1 := (injective_iff_map_eq_zero _).1 hi (ξ, p) (Prod.ext (Lp.ext (by
      filter_upwards [S.add_ae_eq hX hΨ hξ p, Lp.coeFn_zero Vec 4 (area X w)] with z e₁ e₂
      rw [hp] at e₁
      exact e₁.trans ((smul_zero _).trans e₂.symm))) (funext fun i =>
        (hE ξ v hv hξ i).trans (hf0 i)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨eq_zero_of_jet hX hw hv hξ, rfl⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 : P.weightedOperator X w x.1 + Ψ x.2 = 0 := congrArg Prod.fst hx
    obtain ⟨v, hv, hvx, hξ⟩ := S.exists_solution_add hΨ himg x (g := 0)
      (discTargetSpace P.puncture).zero_mem (by
        rw [h1]
        filter_upwards [Lp.coeFn_zero Vec 4 (area X w)] with z e
        exact e.trans (smul_zero _).symm)
    obtain ⟨rfl, hx2⟩ := hu v hv x.2 hvx fun i =>
      (hE x.1 v hv hξ i).symm.trans (congrFun (congrArg Prod.snd hx) i)
    exact Prod.ext (Subtype.ext (Lp.ext (hξ.trans zero_ae_eq_jet.symm))) hx2

/-- The image of the operator with its border. -/
theorem surjective_iff (himg : ∀ j, P.image j ∈ discTargets P.puncture) :
    Function.Surjective (((P.weightedOperator X w).coprod Ψ).prod (E.comp (.fst ℝ _ _))) ↔
      ∀ g ∈ openTests Vec, ∀ y : Fin n → ℝ, ∃ v ∈ P.sections, ∃ p : Fin P.unknowns → ℝ,
        P.operator v + ∑ j, p j • P.image j = g ∧ ∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i := by
  obtain ⟨C, hw⟩ := S.isWeight
  refine ⟨fun hs g hg y => ?_, fun ho y => ?_⟩
  · have hgm := memLp_openTests hX hw hg
    obtain ⟨x, hx⟩ := hs (hgm.toLp, y)
    have h1 : P.weightedOperator X w x.1 + Ψ x.2 = hgm.toLp := congrArg Prod.fst hx
    obtain ⟨v, hv, hvx, hξ⟩ := S.exists_solution_add hΨ himg x
      (openTests_le_discTargetSpace P.puncture hg) (h1 ▸ hgm.coeFn_toLp)
    exact ⟨v, hv, x.2, hvx, fun i =>
      (hE x.1 v hv hξ i).symm.trans (congrFun (congrArg Prod.snd hx) i)⟩
  · obtain ⟨ξ₀, g, hg, hy⟩ := S.exists_openTests hX y.1
    obtain ⟨v, hv, p, hp, hvy⟩ := ho g hg (y.2 - E ξ₀)
    obtain ⟨ξ, hξ⟩ := S.exists_section_of_openTests hX hv hg hp
    refine ⟨(ξ₀ + ξ, p), Prod.ext ?_ (funext fun i => ?_)⟩
    · show P.weightedOperator X w (ξ₀ + ξ) + Ψ p = y.1
      rw [map_add, add_assoc]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (P.weightedOperator X w ξ₀) (P.weightedOperator X w ξ + Ψ p),
        S.add_ae_eq hX hΨ hξ p, hy] with z e₁ e₂ e₃
      rw [e₁, Pi.add_apply, e₂, hp, e₃]
    · show E (ξ₀ + ξ) i = y.2 i
      rw [map_add, Pi.add_apply, hE ξ v hv hξ, hvy, Pi.sub_apply, add_sub_cancel]

end Border

/-- **The operator with its border**, and its kernel and image in terms of admitted sections. -/
theorem exists_map (himg : ∀ j, P.image j ∈ discTargets P.puncture) {n : ℕ}
    {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) :
    ∃ T : P.weightedSections X w × (Fin P.unknowns → ℝ) →L[ℝ] Lp Vec 4 (area X w) × (Fin n → ℝ),
      ((∃ M, (P.bordered X w f).IsInvertible M) ↔ Function.Bijective T) ∧ T.IsFredholm ∧
      T.toLinearMap.index = m - n ∧
      (Function.Injective T ↔ ∀ v ∈ P.sections, ∀ p : Fin P.unknowns → ℝ,
        P.operator v + ∑ j, p j • P.image j = 0 →
          (∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = 0) → v = 0 ∧ p = 0) ∧
      (Function.Surjective T ↔ ∀ g ∈ openTests Vec, ∀ y : Fin n → ℝ, ∃ v ∈ P.sections,
        ∃ p : Fin P.unknowns → ℝ, P.operator v + ∑ j, p j • P.image j = g ∧
          ∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i) := by
  obtain ⟨C, hw⟩ := S.isWeight
  obtain ⟨Ψ, E, hΨ, hE, hinv⟩ : ∃ (Ψ : (Fin P.unknowns → ℝ) →L[ℝ] Lp Vec 4 (area X w))
      (E : P.weightedSections X w →L[ℝ] (Fin n → ℝ)),
      (∀ y, Ψ y =ᵐ[area X w] fun z => scale X z • ∑ j, y j • P.image j z) ∧
      (∀ (ξ : P.weightedSections X w) (v : ℂ → Vec), ContinuousOn v (upperHalf \ X) →
        (fun z => (ξ.1 z).1) =ᵐ[area X w] v → ∀ i, E ξ i = (f i).sum fun z ℓ => ℓ (v z)) ∧
      ((∃ M, (P.bordered X w f).IsInvertible M) ↔
        Function.Bijective (((P.weightedOperator X w).coprod Ψ).prod (E.comp (.fst ℝ _ _)))) :=
    (P.bordered X w f).exists_border hX.1 hw S.memLp_image fun i z hz => hX.sdiff_eq ▸ hf i z hz
  have hE' (ξ : P.weightedSections X w) (v : ℂ → Vec) (hv : v ∈ P.sections)
      (hξ : ξ.1 =ᵐ[area X w] jet X v) (i : Fin n) : E ξ i = (f i).sum fun z ℓ => ℓ (v z) :=
    hE ξ v (hX.sdiff_eq ▸ hv.2.1.continuousOn) (hξ.mono fun z hz => congrArg Prod.fst hz) i
  obtain ⟨hT, hind⟩ := ScaledHalfPlane.isFredholm_border S.isFredholm Ψ E
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun, S.index_add] at hind
  exact ⟨_, hinv, hT, hind, S.injective_iff hX hΨ hE' himg, S.surjective_iff hX hΨ hE' himg⟩

/-- If the problem is regular, the operator with its added unknowns becomes bijective by values in a
set where no solution vanishes. -/
theorem exists_isInvertible (himg : ∀ j, P.image j ∈ discTargets P.puncture) (hreg : P.IsRegular)
    {O : Set ℂ} (hO : O ⊆ puncturedHalf P.puncture)
    (hsep : ∀ ξ ∈ P.sections, ∀ v : Fin P.unknowns → ℝ, P.operator ξ + ∑ j, v j • P.image j = 0 →
      (∀ z ∈ O, ξ z = 0) → ξ = 0 ∧ v = 0) :
    ∃ (n : ℕ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)) (M : ℝ), (∀ i, ∀ z ∈ (f i).support, z ∈ O) ∧
      (P.bordered X w f).IsInvertible M := by
  obtain ⟨C, hw⟩ := S.isWeight
  obtain ⟨C', hC'⟩ := S.exists_norm_potential_le
  let f₀ : Fin 0 → ℂ →₀ (Vec →L[ℝ] ℝ) := Fin.elim0
  obtain ⟨Ψ, E, hΨ, hE, -⟩ : ∃ (Ψ : (Fin P.unknowns → ℝ) →L[ℝ] Lp Vec 4 (area X w))
      (E : P.weightedSections X w →L[ℝ] (Fin 0 → ℝ)),
      (∀ y, Ψ y =ᵐ[area X w] fun z => scale X z • ∑ j, y j • P.image j z) ∧
      (∀ (ξ : P.weightedSections X w) (v : ℂ → Vec), ContinuousOn v (upperHalf \ X) →
        (fun z => (ξ.1 z).1) =ᵐ[area X w] v → ∀ i, E ξ i = (f₀ i).sum fun z ℓ => ℓ (v z)) ∧
      ((∃ M, (P.bordered X w f₀).IsInvertible M) ↔
        Function.Bijective (((P.weightedOperator X w).coprod Ψ).prod (E.comp (.fst ℝ _ _)))) :=
    (P.bordered X w f₀).exists_border hX.1 hw S.memLp_image fun i => i.elim0
  have hs := (S.surjective_iff hX hΨ (f := f₀) (E := E) (fun _ _ _ _ i => i.elim0) himg).2
    fun g hg _ => by
      obtain ⟨v, hv, p, hp⟩ := hreg g (openTests_le_discTargetSpace P.puncture hg)
      exact ⟨v, hv, p, hp, fun i => i.elim0⟩
  let T := (P.weightedOperator X w).coprod Ψ
  have hK : FiniteDimensional ℝ T.ker := by
    have h1 : T.ker = (T.prod (E.comp (.fst ℝ _ _))).ker := by
      ext x
      exact ⟨fun hx => Prod.ext hx (Subsingleton.elim _ _), fun hx => congrArg Prod.fst hx⟩
    rw [h1]
    exact (ScaledHalfPlane.isFredholm_border S.isFredholm Ψ E).1.finite_ker
  let K : ℝ := |C| + |C'| +
    ∑ j, (eLpNorm (fun z => scale X z • P.image j z) 4 (area X w)).toReal
  have hK0 : 0 ≤ ∑ j, (eLpNorm (fun z => scale X z • P.image j z) 4 (area X w)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  let B : ScaledHalfPlane.BorderedOperator 3 (Fin P.unknowns) (Fin 0) :=
    ⟨X, w, fun s => (P.frame s).range, P.potential, P.image, f₀⟩
  have hB : B.IsAdmissible X.card K := by
    refine ⟨hX.1, le_rfl, ⟨hw.contDiffOn, hw.pos, fun z hz => (hw.slope z hz).trans
      (mul_le_mul_of_nonneg_right ?_ (hw.pos z hz).le)⟩, S.continuousOn_potential, fun z hz =>
        (hC' z hz).trans ?_, fun j => hX.sdiff_eq ▸ (himg j).2.1.continuousOn, fun j => ?_,
          fun i => i.elim0, fun i => i.elim0⟩
    · linarith [le_abs_self C, abs_nonneg C']
    · linarith [le_abs_self C', abs_nonneg C]
    · refine (ENNReal.le_ofReal_iff_toReal_le (S.memLp_image j).2.ne (by positivity)).2
        ((Finset.single_le_sum (f := fun j => (eLpNorm (fun z => scale X z • P.image j z) 4
          (area X w)).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans ?_)
      linarith [abs_nonneg C, abs_nonneg C']
  have hT (x) : T x =ᵐ[area X w] fun z => P.weightedOperator X w x.1 z +
      scale X z • ∑ j, x.2 j • P.image j z := by
    filter_upwards [Lp.coeFn_add (P.weightedOperator X w x.1) (Ψ x.2), hΨ x.2] with z e₁ e₂
    exact e₁.trans (by rw [Pi.add_apply, e₂])
  obtain ⟨f, M, hf, hM⟩ := B.exists_isInvertible_of_surjective hB (T := T) hT (fun y => by
    obtain ⟨x, hx⟩ := hs (y, 0)
    exact ⟨x, congrArg Prod.fst hx⟩) (O := O) (hX.sdiff_eq ▸ hO) fun x hx v hv hxv hvO => by
      have h1 : P.weightedOperator X w x.1 + Ψ x.2 = 0 := hx
      obtain ⟨v', hv', hvx, hξ⟩ := S.exists_solution_add hΨ himg x (g := 0)
        (discTargetSpace P.puncture).zero_mem (by
          rw [h1]
          filter_upwards [Lp.coeFn_zero Vec 4 (area X w)] with z e
          exact e.trans (smul_zero _).symm)
      have h2 := ScaledHalfPlane.eqOn_of_ae_eq hX.1 hw (hX.sdiff_eq ▸ hv'.2.1.continuousOn) hv (by
        filter_upwards [hξ, hxv] with z e₁ e₂
        exact (congrArg Prod.fst e₁).symm.trans e₂)
      obtain ⟨rfl, h3⟩ := hsep v' hv' x.2 hvx fun z hz =>
        (h2 (hX.sdiff_eq ▸ hO hz)).trans (hvO z hz)
      exact Prod.ext (Subtype.ext (Lp.ext (hξ.trans zero_ae_eq_jet.symm))) h3
  exact ⟨_, f, M, hf, hM⟩

/-- An admitted right-hand side that lies in the space is the image of an admitted section up to one
with compact support. -/
theorem exists_add_openTests {g : ℂ → Vec} (hg : g ∈ discTargets P.puncture)
    (hgm : MemLp (fun z => scale X z • g z) 4 (area X w)) :
    ∃ v ∈ P.sections, ∃ g' ∈ openTests Vec, P.operator v + g' = g := by
  obtain ⟨ξ, g', hg', h⟩ := S.exists_openTests hX hgm.toLp
  obtain ⟨v, hv, hvg, -⟩ := S.exists_solution (g - g') ((discTargetSpace P.puncture).sub_mem hg
    (openTests_le_discTargetSpace P.puncture hg')) ξ (by
      filter_upwards [h, hgm.coeFn_toLp] with z e₁ e₂
      rw [Pi.sub_apply, smul_sub, eq_sub_iff_add_eq, ← e₁, e₂])
  exact ⟨v, hv, g', hg', by rw [hvg, sub_add_cancel]⟩

end IsSolvedBy

end KnotContact.DiscProblem

end
