/-
The boundary maps between the hyperbolic structures of one component keep the cyclic order.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Reflection
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.ShortTuple

/-!
# Boundary maps within a component

The boundary homeomorphism between two cocompact discrete faithful representations of a group in
`PSL(2, ℝ)` keeps or reverses the cyclic order.  Attracting points depend continuously on the
representation, so that it keeps the order when the classes of the two representations lie in one
connected component.

## Main results

* `GarsideBaxter.HigherTeichmuller.of_mem_connectedComponent`: a clopen property of homomorphisms
  is constant on the components of the space of classes.
* `GarsideBaxter.HigherTeichmuller.exists_orderedBoundaryHomeomorphism`: the boundary map.
-/

open Matrix Projectivization FockGoncharov GarsideBaxter.Anosov Filter Topology
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

/-- A property of homomorphisms that is clopen and stable under conjugation is constant on the
connected components of the space of classes. -/
theorem of_mem_connectedComponent {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    {P R : (Γ →* G) → Prop} (hR : IsClopen {f : RepSubspace P | ∃ ρ, R ρ ∧ ⇑ρ = f.1})
    (hconj : ∀ (ρ σ : Γ →* G) (g : G), (∀ γ, σ γ = g * ρ γ * g⁻¹) → R ρ → R σ)
    {ρ σ : Γ →* G} (hρ : P ρ) (hσ : P σ)
    (h : conjClass σ hσ ∈ connectedComponent (conjClass ρ hρ)) (hRρ : R ρ) : R σ := by
  have hpre : ∀ τ (hτ : P τ), conjClass τ hτ ∈ Quotient.mk (conjSetoid P) ''
      {f : RepSubspace P | ∃ ρ, R ρ ∧ ⇑ρ = f.1} ↔ R τ := by
    refine fun τ hτ => ⟨?_, fun h => ⟨⟨τ, τ, hτ, rfl⟩, ⟨τ, h, rfl⟩, rfl⟩⟩
    rintro ⟨f, ⟨τ', hτ', hf⟩, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    exact hconj τ' τ g (fun γ => by rw [hf]; exact hg γ) hτ'
  have hclopen : IsClopen (Quotient.mk (conjSetoid P) ''
      {f : RepSubspace P | ∃ ρ, R ρ ∧ ⇑ρ = f.1}) := by
    refine isQuotientMap_quotient_mk'.isClopen_preimage.1 ?_
    convert hR using 1
    ext ⟨f, τ, hτ, rfl⟩
    refine (hpre τ hτ).trans ⟨fun h => ⟨τ, h, rfl⟩, ?_⟩
    rintro ⟨τ', h, he⟩
    rwa [← DFunLike.coe_injective he]
  exact (hpre σ hσ).1 (hclopen.connectedComponent_subset ((hpre ρ hρ).2 hRρ) h)

/-- A vector and its image combine to an eigenvector for a root of the characteristic polynomial. -/
theorem mulVec_sub_smul_eq {M : SL(2, ℝ)} {μ : ℝ}
    (h : μ ^ 2 + 1 = (M : Matrix (Fin 2) (Fin 2) ℝ).trace * μ) (v : Fin 2 → ℝ) :
    (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v -
        ((M : Matrix (Fin 2) (Fin 2) ℝ).trace - μ) • v) =
      μ • ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v -
        ((M : Matrix (Fin 2) (Fin 2) ℝ).trace - μ) • v) := by
  have hdet := M.2
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at h ⊢
  funext i
  fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
  · linear_combination - v 0 * h - v 0 * hdet
  · linear_combination - v 1 * h - v 1 * hdet

/-- An eigenvector of a hyperbolic matrix for the larger eigenvalue extends to a continuous family
of such eigenvectors. -/
theorem exists_continuousAt_eigenvector {M₀ : SL(2, ℝ)} {lam : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hlam : 1 < |lam|) (h : (M₀ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v) :
    ∃ w : SL(2, ℝ) → Fin 2 → ℝ, ContinuousAt w M₀ ∧ w M₀ = v ∧ ∀ᶠ M : SL(2, ℝ) in 𝓝 M₀,
      ∃ μ : ℝ, 1 < |μ| ∧ (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w M = μ • w M := by
  have hlam0 : lam ≠ 0 := fun h0 => by rw [h0, abs_zero] at hlam; linarith
  have ht : (M₀ : Matrix (Fin 2) (Fin 2) ℝ).trace = lam + lam⁻¹ := by
    have := eigenvalue_sq_add_one hv h
    field_simp
    linarith
  have hne : lam - lam⁻¹ ≠ 0 := by
    intro h0
    have h1 : lam ^ 2 = 1 := by field_simp at h0; linarith
    rw [← sq_abs] at h1
    nlinarith
  obtain ⟨s, hs, hsl⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ |lam - lam⁻¹| = s * (lam - lam⁻¹) := by
    rcases abs_choice (lam - lam⁻¹) with h | h
    · exact ⟨1, one_pow 2, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h, neg_one_mul]⟩
  let t : SL(2, ℝ) → ℝ := fun M => (M : Matrix (Fin 2) (Fin 2) ℝ).trace
  have htc : Continuous t := Continuous.matrix_trace continuous_subtype_val
  let μ : SL(2, ℝ) → ℝ := fun M => (t M + s * √(t M ^ 2 - 4)) / 2
  have hμc : Continuous μ := by fun_prop
  have e : t M₀ ^ 2 - 4 = (lam - lam⁻¹) ^ 2 := by
    show (M₀ : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 = _
    rw [ht]
    field_simp
    ring
  have hμ₀ : μ M₀ = lam := by
    show (t M₀ + s * √(t M₀ ^ 2 - 4)) / 2 = lam
    rw [e, Real.sqrt_sq_eq_abs, hsl, show t M₀ = _ from ht]
    linear_combination (lam - lam⁻¹) / 2 * hs
  refine ⟨fun M => (lam - lam⁻¹)⁻¹ • ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v - (t M - μ M) • v),
    ?_, ?_, ?_⟩
  · have h1 : Continuous fun M : SL(2, ℝ) => (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v :=
      continuous_subtype_val.matrix_mulVec continuous_const
    exact Continuous.continuousAt (by fun_prop)
  · show (lam - lam⁻¹)⁻¹ • (_ - ((M₀ : Matrix (Fin 2) (Fin 2) ℝ).trace - μ M₀) • v) = v
    rw [hμ₀, ht, h, add_sub_cancel_left, ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · have h1 : ∀ᶠ M in 𝓝 M₀, 1 < |μ M| :=
      hμc.abs.continuousAt.eventually_const_lt (by simpa only [hμ₀] using hlam)
    have h2 : ∀ᶠ M in 𝓝 M₀, 0 < t M ^ 2 - 4 :=
      ((htc.pow 2).sub continuous_const).continuousAt.eventually_const_lt
        (lt_of_lt_of_eq (by positivity) e.symm)
    filter_upwards [h1, h2] with M hM hM'
    refine ⟨μ M, hM, ?_⟩
    rw [mulVec_smul, smul_comm (μ M)]
    refine congrArg _ (mulVec_sub_smul_eq ?_ v)
    show ((t M + s * √(t M ^ 2 - 4)) / 2) ^ 2 + 1 = t M * ((t M + s * √(t M ^ 2 - 4)) / 2)
    linear_combination (√(t M ^ 2 - 4)) ^ 2 / 4 * hs + Real.sq_sqrt hM'.le / 4

variable {Γ : Type*} [Group Γ]

/-- The homomorphisms for which the attracting points of given elements are in positive order form
an open set. -/
theorem isOpen_setOf_isAttracting {P : (Γ →* PSL(2, ℝ)) → Prop} {n : ℕ} (γ : Fin n → Γ) :
    IsOpen {f : RepSubspace P | ∃ ρ : Γ →* PSL(2, ℝ), (∃ x : Fin n → ℙ ℝ (Fin 2 → ℝ),
      IsInPositiveOrder x ∧ ∀ i, IsAttracting ρ (γ i) (x i)) ∧ ⇑ρ = f.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨f, σ, hσ, rfl⟩ ⟨ρ, ⟨x, hx, hρ⟩, he⟩
  obtain rfl := DFunLike.coe_injective he
  obtain ⟨w, hw, hcross⟩ := (isInPositiveOrder_iff x).1 hx
  choose hw0 hxw using hw
  have key : ∀ i, ∃ (M : SL(2, ℝ)) (lam : ℝ), (M : PSL(2, ℝ)) = ρ (γ i) ∧ 1 < |lam| ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w i = lam • w i := by
    intro i
    obtain ⟨M, lam, v, hv, hM, hlam, hMv, hxv⟩ := hρ i
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 ((hxw i).symm.trans hxv.symm)
    exact ⟨M, lam, hM, hlam, by rw [← hc, mulVec_smul, hMv, smul_comm]⟩
  choose M lam hM hlam hMw using key
  choose W hWc hW hWev using fun i => exists_continuousAt_eigenvector (hw0 i) (hlam i) (hMw i)
  have hgood : ∀ᶠ N : Fin n → SL(2, ℝ) in 𝓝 M, (∀ i, W i (N i) ≠ 0 ∧ ∃ μ : ℝ, 1 < |μ| ∧
      (N i : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ W i (N i) = μ • W i (N i)) ∧
      ∀ i j, i < j → crossValue (W i (N i)) (W j (N j)) < 0 := by
    have hc : ∀ i, ContinuousAt (fun N : Fin n → SL(2, ℝ) => W i (N i)) M := fun i =>
      ContinuousAt.comp (f := fun N : Fin n → SL(2, ℝ) => N i) (hWc i) (continuousAt_apply i M)
    have hcc : ∀ i k, ContinuousAt (fun N : Fin n → SL(2, ℝ) => W i (N i) k) M := fun i k =>
      (continuousAt_pi.1 (hc i)) k
    refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij => ?_)
    · refine ((hc i).eventually_ne ?_).and ((continuousAt_apply i M).eventually (hWev i))
      rw [hW]
      exact hw0 i
    · refine (((hcc i 0).mul (hcc j 1)).sub ((hcc i 1).mul (hcc j 0))).eventually_lt_const ?_
      show crossValue (W i (M i)) (W j (M j)) < 0
      rw [hW, hW]
      exact hcross i j hij
  have hopen : IsOpenMap fun (N : Fin n → SL(2, ℝ)) i => (N i : PSL(2, ℝ)) :=
    IsOpenMap.piMap (fun _ => QuotientGroup.isOpenMap_coe)
      (.of_forall fun _ => QuotientGroup.mk_surjective)
  have hcont : Continuous fun (f : RepSubspace P) i => f.1 (γ i) :=
    continuous_pi fun i => (continuous_apply (γ i)).comp continuous_subtype_val
  have himage := hopen.image_mem_nhds hgood
  rw [funext hM] at himage
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (x := ⟨ρ, ρ, hσ, rfl⟩) himage]
  rintro ⟨f, σ, hσ, rfl⟩ ⟨N, ⟨hN, hNc⟩, he⟩
  refine ⟨σ, ⟨fun i => mk ℝ (W i (N i)) (hN i).1, (isInPositiveOrder_iff _).2
    ⟨fun i => W i (N i), fun i => ⟨(hN i).1, rfl⟩, hNc⟩, fun i => ?_⟩, rfl⟩
  obtain ⟨hne, μ, hμ, hNμ⟩ := hN i
  exact ⟨N i, μ, _, hne, congrFun he i, hμ, hNμ, rfl⟩

/-- Attracting points are carried along by a conjugation. -/
theorem IsAttracting.of_conj {ρ σ : Γ →* PSL(2, ℝ)} {N : SL(2, ℝ)}
    (h : ∀ γ, σ γ = (N : PSL(2, ℝ)) * ρ γ * (N : PSL(2, ℝ))⁻¹) {γ : Γ} {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsAttracting ρ γ x) : IsAttracting σ γ (N • x) := by
  have : IsAttracting (MonoidHom.id PSL(2, ℝ)) (σ γ) (N • x) := by
    rw [h]
    exact IsAttracting.conj (ρ₀ := MonoidHom.id PSL(2, ℝ)) hx rfl
  exact this

/-- **The boundary homeomorphism within a component.**  Let every discrete faithful representation
of a group in `PSL(2, ℝ)` be cocompact.  Between two of them whose classes lie in one connected
component there is a boundary homeomorphism that keeps the cyclic order. -/
theorem exists_orderedBoundaryHomeomorphism
    (hΓ : ∀ ρ : Γ →* PSL(2, ℝ), IsDiscreteFaithful ρ → IsCocompactRep ρ)
    {ρ₀ ρ₁ : Γ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) (h₁ : IsDiscreteFaithful ρ₁)
    (h : conjClass ρ₁ h₁ ∈ connectedComponent (conjClass ρ₀ h₀)) :
    ∃ h : ℙ ℝ (Fin 2 → ℝ) ≃ ℙ ℝ (Fin 2 → ℝ),
      (∀ θ, ContinuousAt (fun t => lineDirection (h (circlePoint t))) θ) ∧
      (∀ θ, ContinuousAt (fun t => lineDirection (h.symm (circlePoint t))) θ) ∧
      (∀ (γ : Γ) (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ → (N : PSL(2, ℝ)) = ρ₁ γ →
        ∀ x, h (M • x) = N • h x) ∧
      (∀ γ x, IsAttracting ρ₀ γ x → IsAttracting ρ₁ γ (h x)) ∧
      h '' geodesicEndpoints ρ₀ = geodesicEndpoints ρ₁ ∧
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsInPositiveOrder x →
        IsInPositiveOrder fun i => h (x i) := by
  obtain ⟨x, hx, hxE⟩ : ∃ x : Fin 3 → ℙ ℝ (Fin 2 → ℝ), IsInPositiveOrder x ∧
      ∀ i, x i ∈ geodesicEndpoints ρ₀ := by
    obtain ⟨y, hy, hyE, -⟩ := exists_injective_extension
      (infinite_geodesicEndpoints (hΓ ρ₀ h₀)) (Nat.zero_le 3) (x := Fin.elim0)
      (fun i => i.elim0) fun i => i.elim0
    rcases isInPositiveOrder_three (hy.ne (by decide : (0 : Fin 3) ≠ 1))
      (hy.ne (by decide : (0 : Fin 3) ≠ 2)) (hy.ne (by decide : (1 : Fin 3) ≠ 2)) with h | h
    · exact ⟨_, h, fun i => by fin_cases i <;> exact hyE _⟩
    · exact ⟨_, h, fun i => by fin_cases i <;> exact hyE _⟩
  choose γ hγ using fun i => (mem_geodesicEndpoints_iff.1 (hxE i)).imp fun _ => And.right
  have hord : ∀ ρ : Γ →* PSL(2, ℝ), IsDiscreteFaithful ρ →
      (∃ y : Fin 3 → ℙ ℝ (Fin 2 → ℝ), IsInPositiveOrder y ∧ ∀ i, IsAttracting ρ (γ i) (y i)) ∨
      ∃ y : Fin 3 → ℙ ℝ (Fin 2 → ℝ), IsInPositiveOrder y ∧
        ∀ i, IsAttracting ρ (γ i.rev) (y i) := by
    intro ρ hρ
    obtain ⟨f, -, -, -, hf, -, h | h⟩ :=
      exists_boundaryHomeomorphism h₀ (hΓ ρ₀ h₀) hρ (hΓ ρ hρ)
    · exact .inl ⟨_, h 3 x hx, fun i => hf _ _ (hγ i)⟩
    · exact .inr ⟨_, h 3 x hx, fun i => hf _ _ (hγ i.rev)⟩
  have hnot : ∀ ρ : Γ →* PSL(2, ℝ), (∃ y : Fin 3 → ℙ ℝ (Fin 2 → ℝ), IsInPositiveOrder y ∧
      ∀ i, IsAttracting ρ (γ i) (y i)) → ¬ ∃ y : Fin 3 → ℙ ℝ (Fin 2 → ℝ), IsInPositiveOrder y ∧
        ∀ i, IsAttracting ρ (γ i.rev) (y i) := by
    rintro ρ ⟨y, hy, hyγ⟩ ⟨z, hz, hzγ⟩
    refine not_isInPositiveOrder_comp_rev hy ?_
    convert hz using 2 with i
    exact (hyγ i.rev).unique (hzγ i)
  have hclopen : IsClopen {f : RepSubspace (IsDiscreteFaithful (Γ := Γ) (G := PSL(2, ℝ))) |
      ∃ ρ : Γ →* PSL(2, ℝ), (∃ y : Fin 3 → ℙ ℝ (Fin 2 → ℝ), IsInPositiveOrder y ∧
        ∀ i, IsAttracting ρ (γ i) (y i)) ∧ ⇑ρ = f.1} := by
    refine ⟨⟨?_⟩, isOpen_setOf_isAttracting γ⟩
    convert isOpen_setOf_isAttracting (P := IsDiscreteFaithful) fun i => γ i.rev using 1
    ext ⟨f, ρ, hρ, rfl⟩
    refine ⟨fun hn => ⟨ρ, (hord ρ hρ).resolve_left fun hy => hn ⟨ρ, hy, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨σ, hσ, hσρ⟩ ⟨τ, hτ, hτρ⟩
    obtain rfl := DFunLike.coe_injective (hσρ.trans hτρ.symm)
    exact hnot σ hτ hσ
  have hy := of_mem_connectedComponent hclopen (fun ρ σ g hg ⟨y, hy, hyγ⟩ => by
    obtain ⟨N, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨_, IsInPositiveOrder.smul hy N, fun i => (hyγ i).of_conj hg⟩) h₀ h₁ h ⟨x, hx, hγ⟩
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄, hf₅, hf | hf⟩ :=
    exists_boundaryHomeomorphism h₀ (hΓ ρ₀ h₀) h₁ (hΓ ρ₁ h₁)
  · exact ⟨f, hf₁, hf₂, hf₃, hf₄, hf₅, hf⟩
  · exact absurd ⟨_, hf 3 x hx, fun i => hf₄ _ _ (hγ i.rev)⟩ (hnot ρ₁ hy)

end GarsideBaxter.HigherTeichmuller
