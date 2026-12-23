/-
Discrete faithful representations of surface groups in `PGL(2, ℝ)` preserve the orientation.
-/
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Reflection
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Transfer

/-!
# Orientation of discrete faithful representations in `PGL(2, ℝ)`

Let `G` be torsion-free with a two-cycle of non-zero value and a discrete faithful representation
`ρ₁` in `PSL(2, ℝ)`.  A discrete faithful `ρ : G → PGL(2, ℝ)` has a subgroup of index at most two
that goes to `PSL(2, ℝ)`, on which both are cocompact; if some element of `G` reversed the
orientation by `ρ`, the equivariant map of the boundary of the two actions of the subgroup would
carry a matrix of negative determinant to one of determinant one, though it keeps, or reverses,
the cyclic order of the endpoints.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_finiteIndex_lift`: the orientation subgroup.
* `GarsideBaxter.HigherTeichmuller.exists_pslToPGL_comp_eq`
* `GarsideBaxter.HigherTeichmuller.exists_pslToPGL_comp_eq_of_mulEquiv`: for surface groups.
-/

open Matrix FockGoncharov Projectivization groupHomology GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

/-- Lines of increasing slope are positively ordered. -/
theorem isInPositiveOrder_of_slope {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    {v : Fin n → Fin 2 → ℝ} (hx : ∀ i, ∃ h, x i = mk ℝ (v i) h) (h1 : ∀ i, v i 1 ≠ 0)
    (hmono : StrictMono fun i => v i 0 / v i 1) : IsInPositiveOrder x := by
  refine (isInPositiveOrder_iff x).2 ⟨fun i => ![v i 0 / v i 1, 1], fun i => ?_,
    fun i j hij => ?_⟩
  · obtain ⟨hv, h⟩ := hx i
    exact ⟨fun h0 => one_ne_zero (congrFun h0 1), h.trans (mk_eq_of_eq_smul hv _ (v i 1)
      (funext fun k => by fin_cases k <;> simp [mul_div_cancel₀ _ (h1 i)]))⟩
  · have := hmono hij
    simp [crossValue]
    linarith

/-- The inclusion of `PSL(2, ℝ)` in `PGL(2, ℝ)` is continuous and injective. -/
theorem pslToPGL_continuous_injective :
    Continuous pslToPGL ∧ Function.Injective pslToPGL := by
  refine ⟨?_, Matrix.ProjectiveSpecialLinearGroup.toPGL_injective⟩
  have h : Continuous fun M : SL(2, ℝ) =>
      ((Matrix.SpecialLinearGroup.toGL M : GL (Fin 2) ℝ) : RealPGL 2) :=
    continuous_quot_mk.comp (by fun_prop)
  exact (QuotientGroup.isQuotientMap_mk (Subgroup.center SL(2, ℝ))).continuous_iff.2 h

variable {G : Type} [Group G]

/-- The elements that preserve the orientation make a subgroup of finite index, on which a
representation in `PGL(2, ℝ)` comes from one in `PSL(2, ℝ)`, discrete and faithful with it. -/
theorem exists_finiteIndex_lift (ρ : G →* RealPGL 2) (h₀ : IsDiscreteFaithful ρ) :
    ∃ (H : Subgroup G) (_ : Fintype (G ⧸ H)) (ρ' : H →* PSL(2, ℝ)), H.Normal ∧
      (∀ γ, γ ∈ H ↔ pglDetSign (ρ γ) = 1) ∧ (∀ δ, pslToPGL (ρ' δ) = ρ δ) ∧
      IsDiscreteFaithful ρ' := by
  classical
  set φ := pglDetSign.comp ρ
  have hmem : ∀ δ : φ.ker, ρ δ ∈ pslToPGL.range := fun δ =>
    (mem_range_pslToPGL_iff _).2 (MonoidHom.mem_ker.1 δ.2)
  obtain ⟨hcont, hinj⟩ := pslToPGL_continuous_injective
  let ρ' : φ.ker →* PSL(2, ℝ) :=
    (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp ((ρ.comp φ.ker.subtype).codRestrict _ hmem)
  have hρ' : ∀ δ, pslToPGL (ρ' δ) = ρ δ := fun δ =>
    congrArg Subtype.val ((MonoidHom.ofInjective hinj).apply_symm_apply ⟨ρ δ, hmem δ⟩)
  refine ⟨φ.ker, Fintype.ofInjective _ (QuotientGroup.kerLift_injective φ), ρ',
    inferInstance, fun γ => MonoidHom.mem_ker, hρ',
    fun a b hab => Subtype.ext (h₀.1 (by rw [← hρ', ← hρ', hab])), ?_⟩
  have := h₀.2
  refine DiscreteTopology.of_continuous_injective
    (f := fun x : ρ'.range => (⟨pslToPGL x.1, by
      obtain ⟨δ, hδ⟩ := x.2
      exact ⟨δ, by rw [← hρ', hδ]⟩⟩ : ρ.range)) ?_ ?_
  · exact (hcont.comp continuous_subtype_val).subtype_mk _
  · exact fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))

/-- The restriction of a discrete faithful representation to a subgroup is one. -/
theorem isDiscreteFaithful_comp_subtype {P : Type*} [Group P] [TopologicalSpace P] {ρ : G →* P}
    (h : IsDiscreteFaithful ρ) (H : Subgroup G) : IsDiscreteFaithful (ρ.comp H.subtype) := by
  refine ⟨h.1.comp H.subtype_injective, ?_⟩
  have := h.2
  have hle : ∀ x : (ρ.comp H.subtype).range, (x : P) ∈ ρ.range := fun x => by
    obtain ⟨δ, hδ⟩ := x.2
    exact ⟨δ, hδ⟩
  exact DiscreteTopology.of_continuous_injective
    (f := fun x : (ρ.comp H.subtype).range => (⟨x, hle x⟩ : ρ.range))
    (continuous_subtype_val.subtype_mk _) fun a b hab =>
      Subtype.ext (congrArg (fun t : ρ.range => (t : P)) hab)

/-- **Discrete faithful representations in `PGL(2, ℝ)` preserve the orientation**, for a
torsion-free group with a two-cycle of non-zero value and one discrete faithful representation in
`PSL(2, ℝ)`. -/
theorem exists_pslToPGL_comp_eq [IsMulTorsionFree G]
    {A B : G →* Multiplicative ℤ} (z : cycles₂ (Rep.trivial ℤ G ℤ))
    (hz : homPairing A B z.1 ≠ 0)
    (ρ : G →* RealPGL 2) (h₀ : IsDiscreteFaithful ρ) (ρ₁ : G →* PSL(2, ℝ))
    (h₁ : IsDiscreteFaithful ρ₁) :
    ∃ ρ' : G →* PSL(2, ℝ), pslToPGL.comp ρ' = ρ ∧ IsDiscreteFaithful ρ' := by
  obtain ⟨H, hfin, σ, hN, hH, hσ, hσd⟩ := exists_finiteIndex_lift ρ h₀
  by_cases hall : ∀ γ, γ ∈ H
  · let ι : G →* H := (MonoidHom.id G).codRestrict H hall
    have hr : (σ.comp ι).range = σ.range := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 fun δ => ⟨δ.1, Subtype.ext rfl⟩,
        ← MonoidHom.range_eq_map]
    exact ⟨σ.comp ι, MonoidHom.ext fun γ => hσ (ι γ),
      fun a b hab => congrArg Subtype.val (hσd.1 hab), hr ▸ hσd.2⟩
  obtain ⟨γ, hγ⟩ := not_forall.1 hall
  exfalso
  -- both representations of the subgroup are cocompact
  obtain ⟨z', hz'⟩ := exists_cycle_homPairing_ne_zero H z hz
  have hτd := isDiscreteFaithful_comp_subtype h₁ H
  have cover : ∀ θ : H →* PSL(2, ℝ), IsDiscreteFaithful θ →
      ∃ C : Set SL(2, ℝ), IsCompact C ∧ ∀ e : SL(2, ℝ), ∃ (δ : H) (M : SL(2, ℝ)),
        (M : PSL(2, ℝ)) = θ δ ∧ M⁻¹ * e ∈ C := fun θ hθ => by
    obtain ⟨C, hC, hcov⟩ := Fuchsian.exists_isCompact_cover_of_cycle θ hθ.1 hθ.2 z' _ _ hz'
    refine ⟨C, hC, fun e => ?_⟩
    obtain ⟨δ, M, c, hc, hM, rfl⟩ := hcov e
    exact ⟨δ, M, hM, by rwa [inv_mul_cancel_left]⟩
  obtain ⟨C, hC, hcov⟩ := cover σ hσd
  obtain ⟨h, -, -, -, hattr, -, horder⟩ :=
    exists_boundaryHomeomorphism hσd ⟨C, hC, hcov⟩ hτd (cover _ hτd)
  -- three positively ordered endpoints
  obtain ⟨v₀, hv₀, hm₀, hd₀, hs₀⟩ :=
    exists_endpoint_slope hC hcov 1 (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨v₁, hv₁, hm₁, hd₁, hs₁⟩ :=
    exists_endpoint_slope hC hcov 1 (show (2 : ℝ) < 3 by norm_num)
  obtain ⟨v₂, hv₂, hm₂, hd₂, hs₂⟩ :=
    exists_endpoint_slope hC hcov 1 (show (4 : ℝ) < 5 by norm_num)
  simp only [inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Set.mem_Ioo]
    at hd₀ hs₀ hd₁ hs₁ hd₂ hs₂
  let x : Fin 3 → ℙ ℝ (Fin 2 → ℝ) := ![mk ℝ v₀ hv₀, mk ℝ v₁ hv₁, mk ℝ v₂ hv₂]
  have hxE : ∀ i, x i ∈ geodesicEndpoints σ := fun i => by fin_cases i <;> assumption
  have hx : IsInPositiveOrder x :=
    isInPositiveOrder_of_slope (v := ![v₀, v₁, v₂])
      (fun i => by fin_cases i <;> exact ⟨_, rfl⟩)
      (fun i => by fin_cases i <;> assumption)
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> simp <;> linarith [hs₀.1, hs₀.2, hs₁.1, hs₁.2, hs₂.1, hs₂.2])
  -- the reversing element
  obtain ⟨A₀, hA₀⟩ := QuotientGroup.mk_surjective (ρ γ)
  obtain ⟨M₀, hM₀⟩ := QuotientGroup.mk_surjective (ρ₁ γ)
  have hdet : (A₀ : Matrix (Fin 2) (Fin 2) ℝ).det < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun hpos => hγ ((hH γ).2 ?_)) A₀.det_ne_zero
    rw [← hA₀, pglDetSign_mk, if_pos hpos]
  have step : ∀ y ∈ geodesicEndpoints σ,
      A₀ • y ∈ geodesicEndpoints σ ∧ h (A₀ • y) = M₀ • h y := by
    rintro _ ⟨δ, hδ, M, a, v, hv, hM, ha, hMv, rfl⟩
    let δ' : H := ⟨γ * δ * γ⁻¹, hN.conj_mem _ δ.2 γ⟩
    have hδ' : δ' ≠ 1 := fun h1 => hδ (Subtype.ext (conj_eq_one_iff.1 (congrArg Subtype.val h1)))
    let M' : SL(2, ℝ) := ⟨(A₀ * Matrix.SpecialLinearGroup.toGL M * A₀⁻¹ : GL (Fin 2) ℝ), by
      simp [Matrix.det_mul, mul_comm ((A₀ : Matrix (Fin 2) (Fin 2) ℝ).det), hdet.ne]⟩
    have hM' : (M' : PSL(2, ℝ)) = σ δ' := pslToPGL_continuous_injective.2 (by
      rw [hσ, map_mul, map_mul, map_inv, ← hA₀, ← hσ δ, ← hM]
      show ((Matrix.SpecialLinearGroup.toGL M' : GL (Fin 2) ℝ) : RealPGL 2) =
        ((A₀ * Matrix.SpecialLinearGroup.toGL M * A₀⁻¹ : GL (Fin 2) ℝ) : RealPGL 2)
      exact congrArg _ (Units.ext rfl))
    have hAv : (A₀ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ 0 := fun h0 =>
      hv (Matrix.eq_zero_of_mulVec_eq_zero hdet.ne h0)
    have hM'v : (M' : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((A₀ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
        a • ((A₀ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
      show ((A₀ * Matrix.SpecialLinearGroup.toGL M * A₀⁻¹ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ _ = _
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul,
        ← Matrix.mulVec_mulVec]
      show (A₀ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = _
      rw [hMv, Matrix.mulVec_smul]
    refine ⟨⟨δ', hδ', M', a, _, hAv, hM', ha, hM'v, rfl⟩, ?_⟩
    have h₂ : IsAttracting ρ₁ (δ : G) (h (mk ℝ v hv)) :=
      hattr δ _ ⟨M, a, v, hv, hM, ha, hMv, rfl⟩
    have h₃ : IsAttracting ρ₁ (δ' : G) (h (A₀ • mk ℝ v hv)) :=
      hattr δ' _ ⟨M', a, _, hAv, hM', ha, hM'v, rfl⟩
    exact h₃.unique (h₂.conj hM₀)
  exact false_of_reversing (E := geodesicEndpoints σ) (h := h)
    (horder.imp (fun ho y _ => ho 3 y) fun ho y _ => ho 3 y) hxE hx hdet (fun y hy => (step y hy).1)
    (fun y hy => (step y hy).2)

/-- A discrete faithful representation stays one after an isomorphism of the source. -/
theorem isDiscreteFaithful_comp_mulEquiv {Γ Γ' P : Type*} [Group Γ] [Group Γ'] [Group P]
    [TopologicalSpace P] {ρ : Γ →* P} (h : IsDiscreteFaithful ρ) (e : Γ' ≃* Γ) :
    IsDiscreteFaithful (ρ.comp e.toMonoidHom) := by
  have hr : (ρ.comp e.toMonoidHom).range = ρ.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map]
  exact ⟨h.1.comp e.injective, hr ▸ h.2⟩

/-- **Closed surface groups.**  A discrete faithful representation in `PGL(2, ℝ)` of a torsion-free
copy of a surface group of positive genus lies in `PSL(2, ℝ)`, given one discrete faithful
representation in `PSL(2, ℝ)`. -/
theorem exists_pslToPGL_comp_eq_of_mulEquiv {Γ : Type*} [Group Γ] {g : ℕ} (hg : 1 ≤ g)
    [IsMulTorsionFree Γ] (e : Γ ≃* PresentedGroup {Surface.surfaceRelator g})
    (ρ : Γ →* RealPGL 2) (h₀ : IsDiscreteFaithful ρ) (ρ₁ : Γ →* PSL(2, ℝ))
    (h₁ : IsDiscreteFaithful ρ₁) :
    ∃ ρ' : Γ →* PSL(2, ℝ), pslToPGL.comp ρ' = ρ ∧ IsDiscreteFaithful ρ' := by
  obtain ⟨z, A, B, -, hz, -⟩ := Surface.exists_cycle_homPairing_eq_one hg
  have : IsMulTorsionFree (PresentedGroup {Surface.surfaceRelator g}) :=
    e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
  obtain ⟨ρ', hρ', hd⟩ := exists_pslToPGL_comp_eq z (hz ▸ one_ne_zero) _
    (isDiscreteFaithful_comp_mulEquiv h₀ e.symm) _ (isDiscreteFaithful_comp_mulEquiv h₁ e.symm)
  refine ⟨ρ'.comp e.toMonoidHom, MonoidHom.ext fun γ => ?_, isDiscreteFaithful_comp_mulEquiv hd e⟩
  simpa using DFunLike.congr_fun hρ' (e γ)

end GarsideBaxter.HigherTeichmuller
