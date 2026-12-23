/-
The Hodge decomposition of a smooth family of equivariant one-forms is smooth.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormTrivialisation
import Canon.Lemmas.FurtherTheory.Faithful.Charts.JointSmooth

/-!
# The Hodge decomposition with parameters

For a smooth family of cocompact groups of Moebius transformations with unitary representations
without invariant vectors, the decomposition `b = ∂x + a` of a smooth family of equivariant
one-forms is smooth in the parameter and the point together.

## Main results

* `FurtherTheory.Faithful.exists_hodgeFamily`: forms of type `(1, 0)`.
* `FurtherTheory.Faithful.exists_hodgeFamily_bar`: forms of type `(0, 1)`, with values in an
  invariant subspace.
-/

open Complex Set Filter Topology Function LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

universe u

variable {Γ : Type*} [Group Γ] {P V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {U : Set P}
  {ι : P → Γ →* SL(2, ℝ)} {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)}

/-- **The Hodge decomposition of a smooth family of equivariant one-forms.** -/
theorem exists_hodgeFamily (hU : IsOpen U) (h : ∀ q ∈ U, IsProperCocompact (ι q))
    (hι : ∀ q ∈ U, ∀ γ i j, ContDiffAt ℝ ∞ (fun p => (ι p γ).1 i j) q)
    (hR : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun p => (R p γ : V →L[ℂ] V)) q)
    (h0 : ∀ q ∈ U, ∀ v, (∀ γ, R q γ v = v) → v = 0) {b : P → ℂ → V}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ upperHalfPlaneSet))
    (hbγ : ∀ q ∈ U, IsEquivariantForm (ι q) (R q) (b q)) :
    ∃ x : P → ℂ → V, ContDiffOn ℝ ∞ (uncurry x) (U ×ˢ upperHalfPlaneSet) ∧
      ∀ q ∈ U, x q ∈ equivariantMaps (ι q) (R q) ∧
        DifferentiableOn ℂ (fun z => b q z - dz (x q) z) upperHalfPlaneSet := by
  have hbq : ∀ q ∈ U, ContDiffOn ℝ ∞ (b q) upperHalfPlaneSet := fun q hq =>
    hb.comp (f := fun z => (q, z)) (by fun_prop) fun z hz => ⟨hq, hz⟩
  have hex : ∀ q, ∃ x : ℂ → V, q ∈ U → x ∈ equivariantMaps (ι q) (R q) ∧
      DifferentiableOn ℂ (fun z => b q z - dz x z) upperHalfPlaneSet := fun q => by
    by_cases hq : q ∈ U
    · obtain ⟨x, a, hx, ha, e⟩ := exists_eq_dz_add (h q hq) (hbq q hq) (hbγ q hq)
      exact ⟨x, fun _ => ⟨hx, ha.congr fun z hz => sub_eq_of_eq_add' (e z hz)⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose x hx using hex
  refine ⟨x, fun p hp => ?_, hx⟩
  obtain ⟨U', hU', w, A, T⟩ := exists_isFormTrivialisation hU hp.1 (h _ hp.1) hι hR
  exact (T.contDiffAt (h _ hp.1) (h0 _ hp.1) (hb.mono (prod_mono_left hU'))
    (fun q hq => hbγ q (hU' hq)) (fun q hq => (hx q (hU' hq)).1) (fun q hq => (hx q (hU' hq)).2)
    hp.2).contDiffWithinAt

/-- A representation on an invariant subspace. -/
def restrictRep (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (W : Submodule ℂ V) (hW : ∀ γ, ∀ v ∈ W, R γ v ∈ W) :
    Γ →* (W ≃ₗᵢ[ℂ] W) where
  toFun γ :=
    { toFun := fun v => ⟨R γ v, hW γ v v.2⟩
      map_add' := fun v w => Subtype.ext (map_add (R γ) _ _)
      map_smul' := fun c v => Subtype.ext (map_smul (R γ) _ _)
      invFun := fun v => ⟨R γ⁻¹ v, hW γ⁻¹ v v.2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      norm_map' := fun v => (R γ).norm_map v }
  map_one' := by ext; simp
  map_mul' γ δ := by ext; simp

omit [FiniteDimensional ℂ V] in
/-- A smooth family of operators between two fixed ones is smooth. -/
theorem contDiffAt_comp_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T : P → V →L[ℂ] V} {q : P} (hT : ContDiffAt ℝ ∞ T q) (p : V →L[ℂ] W) (i : W →L[ℂ] V) :
    ContDiffAt ℝ ∞ (fun q => p ∘L T q ∘L i) q :=
  (((ContinuousLinearMap.compL ℂ W V W p) ∘L
    (ContinuousLinearMap.compL ℂ W V V).flip i).restrictScalars ℝ).contDiff.contDiffAt.comp q hT

omit [FiniteDimensional ℂ V] in
/-- An antilinear map exchanges the derivatives `∂` and `∂̄`. -/
theorem dz_antilinear {σ : V →L[ℝ] V} (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v) {f : ℂ → V}
    {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun y => σ (f y)) z = σ (dzbar f z) ∧ dzbar (fun y => σ (f y)) z = σ (dz f z) := by
  refine dz_eq_of_hasFDerivAt (σ.hasFDerivAt.comp z hf.hasFDerivAt) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_apply_eq_dz, map_add, hσ, hσ, conj_conj, add_comm]

/-- **The Hodge decomposition of a smooth family of forms of type `(0, 1)`**, for representations on
an invariant subspace `W` without invariant vectors that commute with an antilinear involution. -/
theorem exists_hodgeFamily_bar (hU : IsOpen U) (h : ∀ q ∈ U, IsProperCocompact (ι q))
    (hι : ∀ q ∈ U, ∀ γ i j, ContDiffAt ℝ ∞ (fun p => (ι p γ).1 i j) q)
    (hR : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun p => (R p γ : V →L[ℂ] V)) q) (W : Submodule ℂ V)
    (hW : ∀ q γ, ∀ v ∈ W, R q γ v ∈ W) (h0 : ∀ q ∈ U, ∀ v ∈ W, (∀ γ, R q γ v = v) → v = 0)
    (σ : V →L[ℝ] V) (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v) (hσσ : ∀ v, σ (σ v) = v)
    (hσW : ∀ v ∈ W, σ v ∈ W) (hσR : ∀ q ∈ U, ∀ γ v, σ (R q γ v) = R q γ (σ v)) {b : P → ℂ → V}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ upperHalfPlaneSet))
    (hbW : ∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet, b q z ∈ W)
    (hbγ : ∀ q ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      conj (deriv (moebius (ι q γ)) z) • b q (moebius (ι q γ) z) = R q γ (b q z)) :
    ∃ x : P → ℂ → V, ContDiffOn ℝ ∞ (uncurry x) (U ×ˢ upperHalfPlaneSet) ∧
      ∀ q ∈ U, x q ∈ equivariantMaps (ι q) (R q) ∧ ∀ z ∈ upperHalfPlaneSet, x q z ∈ W ∧
        dz (fun y => b q y - dzbar (x q) y) z = 0 := by
  have := FiniteDimensional.complete ℂ V
  let p : V →L[ℂ] W := W.orthogonalProjectionOnto
  have hp : ∀ v ∈ W, (p v : V) = v := fun v hv =>
    congrArg Subtype.val (W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩)
  set R' : P → Γ →* (W ≃ₗᵢ[ℂ] W) := fun q => restrictRep (R q) W (hW q) with hR'
  have hR's : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun p => (R' p γ : W →L[ℂ] W)) q := fun q hq γ => by
    have e : (fun q => (R' q γ : W →L[ℂ] W)) = fun q => p ∘L (R q γ : V →L[ℂ] V) ∘L W.subtypeL := by
      funext q
      ext v
      exact (hp _ (hW q γ v v.2)).symm
    rw [e]
    exact contDiffAt_comp_comp (hR q hq γ) p W.subtypeL
  obtain ⟨x, hx, hxe⟩ := exists_hodgeFamily (R := R') hU h hι hR's
    (fun q hq v hv => Subtype.ext (h0 q hq v v.2 fun γ => congrArg Subtype.val (hv γ)))
    (b := fun q z => p (σ (b q z)))
    (((p.restrictScalars ℝ) ∘L σ).contDiff.comp_contDiffOn hb) fun q hq γ z hz => Subtype.ext (by
      change deriv (moebius (ι q γ)) z • (p (σ (b q (moebius (ι q γ) z))) : V) =
        R q γ (p (σ (b q z)) : V)
      rw [hp _ (hσW _ (hbW q hq _ (moebius_mem _ hz))), hp _ (hσW _ (hbW q hq z hz)), ← hσR q hq,
        ← hbγ q hq γ z hz, hσ, conj_conj])
  have hU' := isOpen_upperHalfPlaneSet
  have hxs : ∀ q ∈ U, ContDiffOn ℝ ∞ (fun z => (x q z : V)) upperHalfPlaneSet := fun q hq =>
    (W.subtypeL.restrictScalars ℝ).contDiff.comp_contDiffOn (hxe q hq).1.2
  refine ⟨fun q z => σ (x q z), ?_, fun q hq => ⟨⟨fun γ z hz => ?_, ?_⟩, fun z hz => ⟨?_, ?_⟩⟩⟩
  · exact (σ ∘L (W.subtypeL.restrictScalars ℝ)).contDiff.comp_contDiffOn hx
  · have e : (x q (moebius (ι q γ) z) : V) = R q γ (x q z) := by
      rw [(hxe q hq).1.1 γ z hz, Pi.zero_apply, zero_add]
      rfl
    simp only [e, hσR q hq, Pi.zero_apply, zero_add]
  · exact σ.contDiff.comp_contDiffOn (hxs q hq)
  · exact hσW _ (x q z).2
  · have e : (fun y => b q y - dzbar (fun y => σ (x q y)) y) =ᶠ[𝓝 z]
        fun y => σ ((p (σ (b q y)) - dz (x q) y : W) : V) := by
      filter_upwards [hU'.mem_nhds hz] with y hy
      have hd := (((hxe q hq).1.2.differentiableOn (by simp)).differentiableAt (hU'.mem_nhds hy))
      have e1 : dz (fun z => (x q z : V)) y = dz (x q) y := (dz_clm W.subtypeL hd).1
      rw [(dz_antilinear hσ (((hxs q hq).differentiableOn (by simp)).differentiableAt
        (hU'.mem_nhds hy))).2, e1, Submodule.coe_sub, map_sub, hp _ (hσW _ (hbW q hq y hy)), hσσ]
    have ha := ((hxe q hq).2.differentiableAt (hU'.mem_nhds hz))
    have ha' : DifferentiableAt ℂ (fun y => ((p (σ (b q y)) - dz (x q) y : W) : V)) z :=
      W.subtypeL.differentiableAt.comp z ha
    have h1 := (dz_eq_of_hasFDerivAt (ha'.hasFDerivAt.restrictScalars ℝ) (a := deriv _ z) (b := 0)
      fun v => by rw [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_zero,
        add_zero]).2
    rw [(dz_congr e).1, (dz_antilinear hσ (ha'.restrictScalars ℝ)).1, h1, map_zero]

end FurtherTheory.Faithful
