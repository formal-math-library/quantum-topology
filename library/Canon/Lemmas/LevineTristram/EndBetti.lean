/-
The first Betti number of a space made of three open pieces in a row.
-/
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.MayerVietoris
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.Surface.FirstHomology

/-!
# The first Betti number of three pieces in a row

Let a space be covered by open sets `U₀`, `U`, `U₁` with `U₀` and `U₁` disjoint, such that the
two overlaps with `U` are path-connected or empty.  Then the first rational Betti number is at
most the sum of those of models of the three pieces, and a compact surface of type `(g, n)` with
`n > 0` has first Betti number `2 g + n - 1`.

## Main results

* `AlgebraicTopology.finite_and_finrank_le_of_threePieces`: the bound.
* `Surface.IsOfType.finite_and_finrank_singularCohomologyB_one`: the number of a surface.
-/

open Set Topology Module

noncomputable section

namespace AlgebraicTopology

variable {V : Type} [TopologicalSpace V] {U₀ U U₁ : Set V}

/-- **Three pieces in a row.**  A class of degree one which restricts to zero on the three pieces
is zero, when the two overlaps are path-connected. -/
theorem eq_zero_of_threePieces (h₀ : IsOpen U₀) (h : IsOpen U) (h₁ : IsOpen U₁)
    (hdisj : Disjoint U₀ U₁) (hcover : (U₀ ∪ U₁) ∪ U = univ)
    (hjoin₀ : ∀ x ∈ U₀ ∩ U, ∀ y ∈ U₀ ∩ U, JoinedIn (U₀ ∩ U) x y)
    (hjoin₁ : ∀ x ∈ U₁ ∩ U, ∀ y ∈ U₁ ∩ U, JoinedIn (U₁ ∩ U) x y)
    (γ : singularCohomologyB ℚ V ℚ 1)
    (hγ₀ : singularCohomologyB.map ℚ ℚ 1 (subsetInclusion U₀) γ = 0)
    (hγ : singularCohomologyB.map ℚ ℚ 1 (subsetInclusion U) γ = 0)
    (hγ₁ : singularCohomologyB.map ℚ ℚ 1 (subsetInclusion U₁) γ = 0) : γ = 0 := by
  classical
  -- the restriction to the two end pieces
  have hW : singularCohomologyB.map ℚ ℚ 1 (subsetInclusion (U₀ ∪ U₁)) γ = 0 := by
    let A : Set ↥(U₀ ∪ U₁) := Subtype.val ⁻¹' U₀
    let B : Set ↥(U₀ ∪ U₁) := Subtype.val ⁻¹' U₁
    have hAB : IsEmpty ↥(A ∩ B) := ⟨fun x => hdisj.le_bot ⟨x.2.1, x.2.2⟩⟩
    refine singularCohomologyB.eq_zero_of_openCover (U := A) (V := B)
      (h₀.preimage continuous_subtype_val) (h₁.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => x.2) (fun g => ⟨0, 0, ?_⟩) _ ?_ ?_
    · have : IsEmpty (ZerothHomotopy ↥(A ∩ B)) := ⟨fun c => Quotient.inductionOn c hAB.false⟩
      exact (singularCohomologyZeroEquiv ℚ ↥(A ∩ B) ℚ).injective (Subsingleton.elim _ _)
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (subsetInclusion (U₀ ∪ U₁)).comp (subsetInclusion A) = (subsetInclusion U₀).comp
          ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩ from rfl,
        singularCohomologyB.map_comp, LinearMap.comp_apply, hγ₀, map_zero]
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (subsetInclusion (U₀ ∪ U₁)).comp (subsetInclusion B) = (subsetInclusion U₁).comp
          ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩ from rfl,
        singularCohomologyB.map_comp, LinearMap.comp_apply, hγ₁, map_zero]
  refine singularCohomologyB.eq_zero_of_openCover (h₀.union h₁) h hcover (fun g => ?_) γ hW hγ
  -- a class of degree zero of the overlaps comes from the end pieces
  obtain ⟨f, hf⟩ : ∃ f : ↥((U₀ ∪ U₁) ∩ U) → ℚ,
      f = fun x => singularCohomologyZeroEquiv ℚ _ ℚ g (ZerothHomotopy.mk x) := ⟨_, rfl⟩
  let W₀ : Set V := U₀ ∩ U
  let W₁ : Set V := U₁ ∩ U
  let a₀ : ℚ := if hne : W₀.Nonempty then f ⟨hne.some, Or.inl hne.some_mem.1, hne.some_mem.2⟩
    else 0
  let a₁ : ℚ := if hne : W₁.Nonempty then f ⟨hne.some, Or.inr hne.some_mem.1, hne.some_mem.2⟩
    else 0
  have hfJ : ∀ x y : ↥((U₀ ∪ U₁) ∩ U), JoinedIn ((U₀ ∪ U₁) ∩ U) x.1 y.1 → f x = f y :=
    fun x y hxy => by
      rw [hf]
      exact congrArg (singularCohomologyZeroEquiv ℚ _ ℚ g) (Quotient.sound hxy.joined_subtype)
  have hfa : ∀ x : ↥((U₀ ∪ U₁) ∩ U), f x = if x.1 ∈ U₀ then a₀ else a₁ := fun x => by
    by_cases hx : x.1 ∈ U₀
    · have hne : W₀.Nonempty := ⟨x.1, hx, x.2.2⟩
      rw [if_pos hx]
      simp only [a₀, dif_pos hne]
      exact hfJ _ _ ((hjoin₀ _ ⟨hx, x.2.2⟩ _ hne.some_mem).mono
        (inter_subset_inter_left U subset_union_left))
    · have hx' : x.1 ∈ U₁ := x.2.1.resolve_left hx
      have hne : W₁.Nonempty := ⟨x.1, hx', x.2.2⟩
      rw [if_neg hx]
      simp only [a₁, dif_pos hne]
      exact hfJ _ _ ((hjoin₁ _ ⟨hx', x.2.2⟩ _ hne.some_mem).mono
        (inter_subset_inter_left U subset_union_right))
  let q : ↥(U₀ ∪ U₁) → ℚ := fun x => if x.1 ∈ U₀ then a₀ else a₁
  have hq : ∀ x y : ↥(U₀ ∪ U₁), Joined x y → q x = q y := fun x y ⟨p⟩ => by
    have hcl : IsClopen {z : ↥(U₀ ∪ U₁) | z.1 ∈ U₀} := ⟨⟨by
      rw [show {z : ↥(U₀ ∪ U₁) | z.1 ∈ U₀}ᶜ = Subtype.val ⁻¹' U₁ from Set.ext fun z =>
        ⟨fun hz => z.2.resolve_left hz, fun hz hz' => hdisj.le_bot ⟨hz', hz⟩⟩]
      exact h₁.preimage continuous_subtype_val⟩, h₀.preimage continuous_subtype_val⟩
    have hmem : ∀ z w : ↥(U₀ ∪ U₁), w ∈ range p → z ∈ range p → z.1 ∈ U₀ → w.1 ∈ U₀ :=
      fun z w hw hz hz0 => (isPreconnected_range p.continuous).subset_isClopen hcl ⟨z, hz, hz0⟩ hw
    exact if_congr ⟨hmem x y ⟨1, p.target⟩ ⟨0, p.source⟩,
      hmem y x ⟨0, p.source⟩ ⟨1, p.target⟩⟩ rfl rfl
  refine ⟨(singularCohomologyZeroEquiv ℚ _ ℚ).symm (ZerothHomotopy.lift q fun x y p => hq x y ⟨p⟩),
    0, (singularCohomologyZeroEquiv ℚ _ ℚ).injective ?_⟩
  funext c
  induction c with
  | mk x =>
    obtain ⟨α, hα⟩ := singularCohomologyB.exists_mk_eq
      ((singularCohomologyZeroEquiv ℚ ↥(U₀ ∪ U₁) ℚ).symm
        (ZerothHomotopy.lift q fun x y p => hq x y ⟨p⟩))
    have hv := congrArg (fun a => singularCohomologyZeroEquiv ℚ _ ℚ a
      (ZerothHomotopy.mk (⟨x.1, x.2.1⟩ : ↥(U₀ ∪ U₁)))) hα
    simp only [LinearEquiv.apply_symm_apply, singularCohomologyZeroEquiv_mk] at hv
    rw [map_zero, add_zero, ← hα, singularCohomologyB.map_mk, singularCohomologyZeroEquiv_mk]
    refine (?_ : _ = q ⟨x.1, x.2.1⟩).trans ((hfa x).symm.trans (congrFun hf x))
    exact hv

/-- **The bound.**  The first Betti number of three pieces in a row is at most the sum of those of
models of the pieces, spaces into which they retract up to homotopy. -/
theorem finite_and_finrank_le_of_threePieces (h₀ : IsOpen U₀) (h : IsOpen U) (h₁ : IsOpen U₁)
    (hdisj : Disjoint U₀ U₁) (hcover : (U₀ ∪ U₁) ∪ U = univ)
    (hjoin₀ : ∀ x ∈ U₀ ∩ U, ∀ y ∈ U₀ ∩ U, JoinedIn (U₀ ∩ U) x y)
    (hjoin₁ : ∀ x ∈ U₁ ∩ U, ∀ y ∈ U₁ ∩ U, JoinedIn (U₁ ∩ U) x y)
    {P₀ P P₁ : Type} [TopologicalSpace P₀] [TopologicalSpace P] [TopologicalSpace P₁]
    [FiniteDimensional ℚ (singularCohomologyB ℚ P₀ ℚ 1)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ P ℚ 1)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ P₁ ℚ 1)]
    (r₀ : C(U₀, P₀)) (i₀ : C(P₀, U₀)) (hr₀ : (i₀.comp r₀).Homotopic (ContinuousMap.id _))
    (r : C(U, P)) (i : C(P, U)) (hr : (i.comp r).Homotopic (ContinuousMap.id _))
    (r₁ : C(U₁, P₁)) (i₁ : C(P₁, U₁)) (hr₁ : (i₁.comp r₁).Homotopic (ContinuousMap.id _)) :
    FiniteDimensional ℚ (singularCohomologyB ℚ V ℚ 1) ∧
      finrank ℚ (singularCohomologyB ℚ V ℚ 1) ≤ finrank ℚ (singularCohomologyB ℚ P₀ ℚ 1) +
        finrank ℚ (singularCohomologyB ℚ P ℚ 1) + finrank ℚ (singularCohomologyB ℚ P₁ ℚ 1) := by
  let L : singularCohomologyB ℚ V ℚ 1 →ₗ[ℚ] (singularCohomologyB ℚ P₀ ℚ 1 ×
      singularCohomologyB ℚ P ℚ 1) × singularCohomologyB ℚ P₁ ℚ 1 :=
    ((singularCohomologyB.map ℚ ℚ 1 ((subsetInclusion U₀).comp i₀)).prod
      (singularCohomologyB.map ℚ ℚ 1 ((subsetInclusion U).comp i))).prod
      (singularCohomologyB.map ℚ ℚ 1 ((subsetInclusion U₁).comp i₁))
  have hkey : ∀ {S : Set V} {P' : Type} [TopologicalSpace P'] (r' : C(S, P')) (i' : C(P', S)),
      (i'.comp r').Homotopic (ContinuousMap.id _) → ∀ γ : singularCohomologyB ℚ V ℚ 1,
      singularCohomologyB.map ℚ ℚ 1 ((subsetInclusion S).comp i') γ = 0 →
        singularCohomologyB.map ℚ ℚ 1 (subsetInclusion S) γ = 0 := by
    intro S P' _ r' i' hri γ hγ
    have := congrArg (singularCohomologyB.map ℚ ℚ 1 r') hγ
    rw [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ContinuousMap.comp_assoc] at this
    rwa [singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1
      ((ContinuousMap.Homotopic.refl (subsetInclusion S)).comp hri), ContinuousMap.comp_id] at this
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun γ hγ => by
    simp only [L, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hγ
    exact eq_zero_of_threePieces h₀ h h₁ hdisj hcover hjoin₀ hjoin₁ γ (hkey r₀ i₀ hr₀ γ hγ.1.1)
      (hkey r i hr γ hγ.1.2) (hkey r₁ i₁ hr₁ γ hγ.2)
  refine ⟨FiniteDimensional.of_injective L hL, ?_⟩
  refine (LinearMap.finrank_le_finrank_of_injective hL).trans_eq ?_
  rw [finrank_prod, finrank_prod]

end AlgebraicTopology

namespace Surface

open AlgebraicTopology

/-- **The first rational Betti number of a surface with boundary.** -/
theorem IsOfType.finite_and_finrank_singularCohomologyB_one {S : Type} [TopologicalSpace S]
    {g m : ℕ} (hS : IsOfType S g (m + 1) 0) :
    FiniteDimensional ℚ (singularCohomologyB ℚ S ℚ 1) ∧
      finrank ℚ (singularCohomologyB ℚ S ℚ 1) = 2 * g + m := by
  have := hS.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty S := inferInstance
  obtain ⟨e⟩ := hS.nonempty_addEquiv_abelianization x
  let b := Pi.basisFun ℤ (Fin (2 * g + m))
  let q : Additive (FundamentalGroup S x) →+ (Fin (2 * g + m) → ℤ) :=
    e.toAddMonoidHom.comp (MonoidHom.toAdditive Abelianization.of)
  have hq : Function.Surjective q := fun y => by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (Additive.toMul (e.symm y))
    refine ⟨Additive.ofMul z, ?_⟩
    show e (Additive.ofMul (Abelianization.of z)) = y
    rw [show Abelianization.of z = Additive.toMul (e.symm y) from hz, ofMul_toMul,
      AddEquiv.apply_symm_apply]
  let T : ((Fin (2 * g + m) → ℤ) →ₗ[ℤ] ℚ) →ₗ[ℚ] (Additive (FundamentalGroup S x) →+ ℚ) :=
    { toFun := fun f => f.toAddMonoidHom.comp q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : Function.Bijective T := by
    refine ⟨fun f f' h => LinearMap.ext fun y => ?_, fun f => ?_⟩
    · obtain ⟨z, rfl⟩ := hq y
      exact DFunLike.congr_fun h z
    · refine ⟨((MonoidHom.toAdditiveLeft (Abelianization.lift
        (AddMonoidHom.toMultiplicativeRight f))).comp e.symm.toAddMonoidHom).toIntLinearMap,
        AddMonoidHom.ext fun z => ?_⟩
      simp [T, q]
  let e' : singularCohomologyB ℚ S ℚ 1 ≃ₗ[ℚ] (Fin (2 * g + m) → ℚ) :=
    ((singularCohomologyOneEquivHom ℚ S ℚ x).trans
      (LinearEquiv.ofBijective T hT).symm).trans (b.constr ℚ).symm
  exact ⟨Module.Finite.equiv e'.symm, e'.finrank_eq.trans (by simp)⟩

end Surface
