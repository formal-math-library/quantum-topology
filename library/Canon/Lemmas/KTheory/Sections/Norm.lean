/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Action
import Canon.Lemmas.KTheory.TwistingFibre
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The Banach algebra of sections of a twisting

The sections vanishing at infinity of a bundle of algebras of compact operators are bounded; with
the supremum of the norm over the frames they are a Banach algebra, and a group that is compact
acts continuously on it by translation.  The equivariant `K_0` of this algebra is the twisted
`K`-group of the bundle.

## Main results

* `KTheory.CompactOperatorBundle.Sections`: the sections with the norm of the supremum.
* `KTheory.CompactOperatorBundle.sectionsAction`: the action of a compact group.
* `KTheory.CompactOperatorBundle.twistedKEquiv`: the comparison with the twisted `K`-group.
-/

open scoped Topology BoundedContinuousFunction

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]

variable (τ : CompactOperatorBundle G X H P)

/-- The projection of the frames is an open quotient map. -/
theorem isOpenQuotientMap_proj : IsOpenQuotientMap τ.proj :=
  ⟨τ.surjective_proj, τ.continuous_proj, τ.isOpenMap_proj⟩

/-- A section of a twisting vanishing at infinity, in the algebra with the norm of the supremum
over the frames. -/
def Sections : Type _ :=
  τ.sectionAlgebra

instance : NonUnitalRing τ.Sections :=
  inferInstanceAs (NonUnitalRing τ.sectionAlgebra)

instance : Module ℂ τ.Sections :=
  inferInstanceAs (Module ℂ τ.sectionAlgebra)

instance : IsScalarTower ℂ τ.Sections τ.Sections :=
  inferInstanceAs (IsScalarTower ℂ τ.sectionAlgebra τ.sectionAlgebra)

instance : SMulCommClass ℂ τ.Sections τ.Sections :=
  inferInstanceAs (SMulCommClass ℂ τ.sectionAlgebra τ.sectionAlgebra)

instance : FunLike τ.Sections P (H →L[ℂ] H) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

variable {τ}

/-- Two sections with the same values are equal. -/
@[ext]
theorem Sections.ext {f g : τ.Sections} (h : ∀ p, f p = g p) : f = g :=
  DFunLike.ext f g h

/-- A section is a continuous function. -/
theorem Sections.isSection (f : τ.Sections) : τ.IsSection (f : P → H →L[ℂ] H) :=
  Subtype.prop (p := fun g => τ.IsSection g) f

/-- The section with the given values. -/
def Sections.mk (f : P → H →L[ℂ] H) (hf : τ.IsSection f) : τ.Sections :=
  (⟨f, hf⟩ : τ.sectionAlgebra)

/-- The values of the section with given values. -/
@[simp]
theorem Sections.mk_apply (f : P → H →L[ℂ] H) (hf : τ.IsSection f) (p : P) :
    Sections.mk f hf p = f p := rfl

/-- The values of a sum of sections. -/
@[simp]
theorem Sections.add_apply (f g : τ.Sections) (p : P) : (f + g) p = f p + g p := rfl

/-- The values of the zero section. -/
@[simp]
theorem Sections.zero_apply (p : P) : (0 : τ.Sections) p = 0 := rfl

/-- The values of the opposite section. -/
@[simp]
theorem Sections.neg_apply (f : τ.Sections) (p : P) : (-f) p = -f p := rfl

/-- The values of a difference of sections. -/
@[simp]
theorem Sections.sub_apply (f g : τ.Sections) (p : P) : (f - g) p = f p - g p := rfl

/-- The values of a product of sections. -/
@[simp]
theorem Sections.mul_apply (f g : τ.Sections) (p : P) : (f * g) p = f p * g p := rfl

/-- The values of a multiple of a section. -/
@[simp]
theorem Sections.smul_apply (c : ℂ) (f : τ.Sections) (p : P) : (c • f) p = c • f p := rfl

/-- The norm of a value of an equivariant function depends on the point of the base alone. -/
theorem norm_eq_of_proj_eq {f : P → H →L[ℂ] H}
    (he : ∀ p (u : unitary (H →L[ℂ] H)), f (τ.act p u) = star (u : H →L[ℂ] H) * f p * u)
    {p q : P} (h : τ.proj p = τ.proj q) : ‖f q‖ = ‖f p‖ := by
  obtain ⟨u, rfl⟩ := τ.exists_act_eq p q h
  rw [he, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]

/-- The norm of an equivariant continuous function as a function on the base. -/
theorem exists_continuous_norm_eq {f : P → H →L[ℂ] H} (hf : Continuous f)
    (he : ∀ p (u : unitary (H →L[ℂ] H)), f (τ.act p u) = star (u : H →L[ℂ] H) * f p * u) :
    ∃ N : X → ℝ, Continuous N ∧ ∀ p, N (τ.proj p) = ‖f p‖ := by
  let N : X → ℝ := fun x => ‖f (Function.surjInv τ.surjective_proj x)‖
  have hN : ∀ p, N (τ.proj p) = ‖f p‖ := fun p =>
    norm_eq_of_proj_eq he (Function.surjInv_eq τ.surjective_proj (τ.proj p)).symm
  refine ⟨N, τ.isOpenQuotientMap_proj.continuous_comp_iff.mp ?_, hN⟩
  exact hf.norm.congr fun p => (hN p).symm

/-- A section is bounded. -/
theorem IsSection.exists_bound {f : P → H →L[ℂ] H} (hf : τ.IsSection f) :
    ∃ C, ∀ p, ‖f p‖ ≤ C := by
  obtain ⟨N, hN, hNp⟩ := exists_continuous_norm_eq hf.1 hf.2.2.1
  obtain ⟨K, hK, hout⟩ := hf.2.2.2 1 one_pos
  obtain ⟨C, hC⟩ := hK.bddAbove_image hN.continuousOn
  refine ⟨max C 1, fun p => ?_⟩
  by_cases hp : τ.proj p ∈ K
  · exact le_max_of_le_left (hNp p ▸ hC ⟨_, hp, rfl⟩)
  · exact le_max_of_le_right (hout p hp).le

variable (τ)

/-- A section as a bounded continuous function on the frames. -/
def toBounded : τ.Sections →ₙ+* (P →ᵇ (H →L[ℂ] H)) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroup f f.isSection.1
    f.isSection.exists_bound.choose f.isSection.exists_bound.choose_spec
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- A section is determined by its bounded continuous function. -/
theorem toBounded_injective : Function.Injective τ.toBounded := fun _ _ h =>
  Sections.ext fun p => DFunLike.congr_fun h p

instance : NonUnitalNormedRing τ.Sections :=
  NonUnitalNormedRing.induced τ.Sections (P →ᵇ (H →L[ℂ] H)) τ.toBounded τ.toBounded_injective

instance : NormedSpace ℂ τ.Sections where
  norm_smul_le c f := by
    refine (BoundedContinuousFunction.norm_le (f := τ.toBounded (c • f))
      (mul_nonneg (norm_nonneg c) (norm_nonneg (τ.toBounded f)))).2 fun p => ?_
    exact (norm_smul_le c (f p)).trans
      (mul_le_mul_of_nonneg_left ((τ.toBounded f).norm_coe_le_norm p) (norm_nonneg c))

variable {τ}

/-- The norm of a section is the norm of its bounded continuous function. -/
theorem Sections.norm_def (f : τ.Sections) : ‖f‖ = ‖τ.toBounded f‖ := rfl

/-- A value of a section is bounded by the norm. -/
theorem Sections.norm_apply_le (f : τ.Sections) (p : P) : ‖f p‖ ≤ ‖f‖ :=
  (τ.toBounded f).norm_coe_le_norm p

/-- The norm of a section is the least bound of its values. -/
theorem Sections.norm_le {f : τ.Sections} {C : ℝ} (hC : 0 ≤ C) : ‖f‖ ≤ C ↔ ∀ p, ‖f p‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := τ.toBounded f) hC)

/-- The equivariant functions with compact values that vanish at infinity form a closed set of
bounded continuous functions. -/
theorem isClosed_setOf_isSection :
    IsClosed {b : P →ᵇ (H →L[ℂ] H) | τ.IsSection b} := by
  refine isClosed_of_closure_subset fun b hb => ⟨b.continuous, fun p => ?_, fun p u => ?_,
    fun ε hε => ?_⟩
  · exact closure_minimal (fun a ha => ha.2.1 p)
      (isClosed_setOfPred_isCompactOperator.preimage
        (continuous_eval_const p)) hb
  · have h1 : IsClosed {a : P →ᵇ (H →L[ℂ] H) |
        a (τ.act p u) = star (u : H →L[ℂ] H) * a p * u} :=
      isClosed_eq (continuous_eval_const _)
        ((continuous_const.mul (continuous_eval_const p)).mul continuous_const)
    exact closure_minimal (fun a ha => ha.2.2.1 p u) h1 hb
  · obtain ⟨a, ha, hab⟩ := Metric.mem_closure_iff.mp hb (ε / 2) (half_pos hε)
    obtain ⟨K, hK, hout⟩ := ha.2.2.2 (ε / 2) (half_pos hε)
    refine ⟨K, hK, fun p hp => ?_⟩
    calc ‖b p‖ = ‖(b p - a p) + a p‖ := by rw [sub_add_cancel]
      _ ≤ ‖b p - a p‖ + ‖a p‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
          ((dist_eq_norm (b p) (a p)).ge.trans ((b.dist_coe_le_dist p).trans hab.le)) (hout p hp)
      _ = ε := add_halves ε

instance : CompleteSpace τ.Sections := by
  have hiso : Isometry τ.toBounded :=
    AddMonoidHomClass.isometry_of_norm τ.toBounded fun _ => rfl
  refine (completeSpace_iff_isComplete_range hiso.isUniformInducing).2 (IsClosed.isComplete ?_)
  convert isClosed_setOf_isSection (τ := τ) using 1
  ext b
  refine ⟨?_, fun hb => ⟨Sections.mk b hb, BoundedContinuousFunction.ext fun _ => rfl⟩⟩
  rintro ⟨f, rfl⟩
  exact f.isSection

/-- Two compact sets of the base outside which a section is small and inside which all group
translates of the frames of an estimate lie: the translation of a section is uniformly
continuous in the group element. -/
theorem Sections.eventually_norm_translate_sub_lt [IsTopologicalGroup G] [CompactSpace G]
    (f : τ.Sections) (g₀ : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 g₀, ∀ p : P, ‖f (g⁻¹ • p) - f (g₀⁻¹ • p)‖ < ε := by
  let F : G × P → H →L[ℂ] H := fun q => f (q.1⁻¹ • q.2) - f (g₀⁻¹ • q.2)
  have hsmul : ∀ a : G × P → G, Continuous a → Continuous fun q => a q • q.2 := fun a ha =>
    τ.continuous_smul.comp (ha.prodMk continuous_snd)
  have hF : Continuous F :=
    (f.isSection.1.comp (hsmul _ continuous_fst.inv)).sub
      (f.isSection.1.comp (hsmul _ continuous_const))
  have he : ∀ g p (u : unitary (H →L[ℂ] H)),
      F (g, τ.act p u) = star (u : H →L[ℂ] H) * F (g, p) * u := fun g p u => by
    simp only [F, τ.smul_act, f.isSection.2.2.1, mul_sub, sub_mul]
  let D : G × X → ℝ := fun q => ‖F (q.1, Function.surjInv τ.surjective_proj q.2)‖
  have hDp : ∀ g p, D (g, τ.proj p) = ‖F (g, p)‖ := fun g p =>
    norm_eq_of_proj_eq (τ := τ) (f := fun p => F (g, p)) (he g)
      (Function.surjInv_eq τ.surjective_proj (τ.proj p)).symm
  have hD : Continuous D :=
    (IsOpenQuotientMap.id.prodMap τ.isOpenQuotientMap_proj).continuous_comp_iff.mp
      (hF.norm.congr fun q => (hDp q.1 q.2).symm)
  obtain ⟨K, hK, hout⟩ := f.isSection.2.2.2 (ε / 2) (half_pos hε)
  have hK' : IsCompact ((fun q : G × X => q.1 • q.2) '' (Set.univ ×ˢ K)) :=
    (isCompact_univ.prod hK).image ContinuousSMul.continuous_smul
  have htube := hK'.eventually_forall_of_forall_eventually (x₀ := g₀)
    (P := fun g x => D (g, x) < ε) fun x _ => by
    have h0 : D (g₀, x) = 0 := by simp [D, F]
    exact hD.continuousAt.eventually (gt_mem_nhds (h0 ▸ hε))
  filter_upwards [htube] with g hg p
  by_cases hp : τ.proj p ∈ (fun q : G × X => q.1 • q.2) '' (Set.univ ×ˢ K)
  · exact hDp g p ▸ hg _ hp
  · have hsmall : ∀ a : G, ‖f (a⁻¹ • p)‖ < ε / 2 := fun a => hout _ fun ha => hp
      ⟨(a, τ.proj (a⁻¹ • p)), ⟨Set.mem_univ _, ha⟩, by simp only [τ.proj_smul, smul_inv_smul]⟩
    exact lt_of_le_of_lt (norm_sub_le _ _) ((add_lt_add (hsmall g) (hsmall g₀)).trans_eq
      (add_halves ε))

variable (τ)

/-- The translation of sections, on the algebra with the norm. -/
def sectionsTranslate (g : G) : τ.Sections →ₙₐ[ℂ] τ.Sections :=
  τ.translate g

variable {τ}

/-- The values of a translate. -/
@[simp]
theorem sectionsTranslate_apply (g : G) (f : τ.Sections) (p : P) :
    τ.sectionsTranslate g f p = f (g⁻¹ • p) := rfl

/-- Translation preserves the norm of a section. -/
theorem norm_sectionsTranslate (g : G) (f : τ.Sections) : ‖τ.sectionsTranslate g f‖ = ‖f‖ :=
  le_antisymm ((Sections.norm_le (norm_nonneg f)).2 fun _ => f.norm_apply_le _)
    ((Sections.norm_le (norm_nonneg _)).2 fun p => by
      simpa using (τ.sectionsTranslate g f).norm_apply_le (g • p))

variable (τ) [IsTopologicalGroup G] [CompactSpace G]

/-- The continuous action of a compact group on the Banach algebra of sections. -/
def sectionsAction : AlgAction G τ.Sections where
  toFun := τ.sectionsTranslate
  map_one f := Sections.ext fun p => by simp
  map_mul g h f := Sections.ext fun p => by simp [mul_smul]
  continuous := by
    refine continuous_iff_continuousAt.2 fun ⟨g₀, f₀⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [prod_mem_nhds (f₀.eventually_norm_translate_sub_lt g₀ (half_pos hε))
      (Metric.ball_mem_nhds f₀ (half_pos hε))] with q hq
    refine lt_of_le_of_lt (dist_triangle _ (τ.sectionsTranslate q.1 f₀) _) ?_
    have h1 : dist (τ.sectionsTranslate q.1 q.2) (τ.sectionsTranslate q.1 f₀) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub, norm_sectionsTranslate, ← dist_eq_norm]
      exact hq.2
    have h2 : dist (τ.sectionsTranslate q.1 f₀) (τ.sectionsTranslate g₀ f₀) ≤ ε / 2 := by
      rw [dist_eq_norm]
      exact (Sections.norm_le (half_pos hε).le).2 fun p => (hq.1 p).le
    exact (add_lt_add_of_lt_of_le h1 h2).trans_eq (add_halves ε)

/-- The equivariant `K_0` of the Banach algebra of sections is the twisted `K`-group. -/
def twistedKEquiv : τ.sectionsAction.k0 ≃+ τ.twistedK :=
  AddEquiv.refl _

/-- The comparison does not change a class. -/
@[simp]
theorem coe_twistedKEquiv (x : τ.sectionsAction.k0) :
    ((τ.twistedKEquiv x : equivariantK0 τ.action)) = (x : equivariantK0 τ.sectionsAction.unitAction) :=
  rfl

end KTheory.CompactOperatorBundle
