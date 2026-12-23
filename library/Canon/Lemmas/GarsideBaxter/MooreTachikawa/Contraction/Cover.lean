/-
Contractions of tame algebras.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Stages
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tensor
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Contraction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product.Symmetry

/-!
# Tame covers

An algebra has a tame cover when it is a contraction of a tame holonomic algebra that is reduced
and of finite type.  Products and contractions of such algebras have tame covers, and by reduction
in
stages their zero loci of pairs are coisotropic.

## Main results

* `GarsideBaxter.MooreTachikawa.IsTame.prod`: products of tame algebras are tame.
* `GarsideBaxter.MooreTachikawa.HasTameCover.prod`, `HasTameCover.contract`: closure.
* `GarsideBaxter.MooreTachikawa.HasTameCover.bracket_mem_radical`: coisotropy.
* `GarsideBaxter.MooreTachikawa.HasTameCover.isHolonomic`: holonomicity.
-/

noncomputable section

open TensorProduct RightComodule

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α α' β γ κ : Type}

/-- The product of tame algebras is tame. -/
theorem IsTame.prod {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Y : HamiltonianAlgebra fun _ : β ↦ G} (hX : IsTame X) (hY : IsTame Y) :
    IsTame (prod X Y) := by
  intro χ v hv hμ f hf
  let inl : X.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier := Algebra.TensorProduct.includeLeft
  let inr : Y.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier := Algebra.TensorProduct.includeRight
  let χ₀ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] ℂ := χ
  let v₀ : X.carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] ℂ := v
  let f₀ : X.carrier ⊗[ℂ] Y.carrier := f
  have hv₀ : ∀ a b, v₀ (a * b) = χ₀ a * v₀ b + v₀ a * χ₀ b := hv
  let χ₁ := χ₀.comp inl
  let χ₂ := χ₀.comp inr
  let p₁ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] X.carrier :=
    Algebra.TensorProduct.productMap (AlgHom.id ℂ X.carrier) ((Algebra.ofId ℂ X.carrier).comp χ₂)
  let p₂ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] Y.carrier :=
    Algebra.TensorProduct.productMap ((Algebra.ofId ℂ Y.carrier).comp χ₁) (AlgHom.id ℂ Y.carrier)
  have hsplit : ∀ z, v₀ z = v₀ (inl (p₁ z)) + v₀ (inr (p₂ z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul a b =>
      have h1 : p₁ (a ⊗ₜ b) = χ₂ b • a := by
        simp [p₁, Algebra.smul_def, Algebra.ofId_apply, mul_comm]
      have h2 : p₂ (a ⊗ₜ b) = χ₁ a • b := by
        simp [p₂, Algebra.smul_def, Algebra.ofId_apply]
      rw [h1, h2, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        show a ⊗ₜ[ℂ] b = inl a * inr b by simp [inl, inr], hv₀]
      show χ₁ a * _ + _ * χ₂ b = _
      ring
  have h₁ : v₀ (inl (p₁ f₀)) = 0 :=
    hX χ₁ (v₀ ∘ₗ inl.toLinearMap) (fun a b ↦ by simp [χ₁, hv₀]) (fun a ξ ↦ by
      simpa [inl, prod_comoment_inl] using (congrArg v₀ (prod_comoment_inl (Y := Y) a ξ)).symm.trans
        (hμ (.inl a) ξ)) (p₁ f₀) fun χ' hχ' ↦ by
      let ψ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] ℂ := Algebra.TensorProduct.productMap χ' χ₂
      have hψ : χ'.comp p₁ = ψ := Algebra.TensorProduct.ext' fun a b ↦ by simp [p₁, ψ]
      refine (DFunLike.congr_fun hψ f₀).trans (hf ψ ?_)
      rintro (a | b) ξ
      · refine (congrArg ψ (prod_comoment_inl a ξ)).trans ?_
        refine Eq.trans ?_ (congrArg χ₀ (prod_comoment_inl (Y := Y) a ξ)).symm
        simpa [ψ, χ₁, inl] using hχ' a ξ
      · refine (congrArg ψ (prod_comoment_inr b ξ)).trans ?_
        refine Eq.trans ?_ (congrArg χ₀ (prod_comoment_inr (X := X) b ξ)).symm
        simp [ψ, χ₂, inr]
  have h₂ : v₀ (inr (p₂ f₀)) = 0 :=
    hY χ₂ (v₀ ∘ₗ inr.toLinearMap) (fun a b ↦ by simp [χ₂, hv₀]) (fun b ξ ↦ by
      simpa [inr, prod_comoment_inr] using (congrArg v₀ (prod_comoment_inr (X := X) b ξ)).symm.trans
        (hμ (.inr b) ξ)) (p₂ f₀) fun χ' hχ' ↦ by
      let ψ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] ℂ := Algebra.TensorProduct.productMap χ₁ χ'
      have hψ : χ'.comp p₂ = ψ := Algebra.TensorProduct.ext' fun a b ↦ by simp [p₂, ψ]
      refine (DFunLike.congr_fun hψ f₀).trans (hf ψ ?_)
      rintro (a | b) ξ
      · refine (congrArg ψ (prod_comoment_inl a ξ)).trans ?_
        refine Eq.trans ?_ (congrArg χ₀ (prod_comoment_inl (Y := Y) a ξ)).symm
        simp [ψ, χ₁, inl]
      · refine (congrArg ψ (prod_comoment_inr b ξ)).trans ?_
        refine Eq.trans ?_ (congrArg χ₀ (prod_comoment_inr (X := X) b ξ)).symm
        simpa [ψ, χ₂, inr] using hχ' b ξ
  exact (hsplit f₀).trans (by rw [h₁, h₂, add_zero])

/-- All the pairs of a contraction in stages and the factors left are distinct. -/
theorem injective_stages {ν : Type} {i j : κ → α} {e : β → α} {i' j' : ν → β} {e' : γ → β}
    (he : Function.Injective (Sum.elim e (Sum.elim i j)))
    (he' : Function.Injective (Sum.elim e' (Sum.elim i' j'))) :
    Function.Injective
      (Sum.elim (e ∘ e') (Sum.elim (Sum.elim i (e ∘ i')) (Sum.elim j (e ∘ j')))) := by
  let r : γ ⊕ ((κ ⊕ ν) ⊕ (κ ⊕ ν)) → (γ ⊕ (ν ⊕ ν)) ⊕ (κ ⊕ κ) :=
    Sum.elim (Sum.inl ∘ Sum.inl)
      (Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inl))
        (Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr ∘ Sum.inr)))
  have hr : Function.Injective r := by
    rintro (a | (a | a) | (a | a)) (b | (b | b) | (b | b)) h <;> simp [r] at h <;>
      simp [h]
  convert (he.comp (he'.sumMap Function.injective_id)).comp hr using 1
  funext x
  rcases x with x | (x | x) | (x | x) <;> rfl

/-- The pairs of the first factor of a product and the factors left are distinct. -/
theorem injective_prod_left {i j : κ → α} {e : γ → α}
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) :
    Function.Injective (Sum.elim (Sum.map e (id : β → β))
      (Sum.elim (Sum.inl ∘ i) (Sum.inl ∘ j))) := by
  let r : (γ ⊕ β) ⊕ (κ ⊕ κ) → (γ ⊕ (κ ⊕ κ)) ⊕ β :=
    Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr)
  have hr : Function.Injective r := by
    rintro ((a | a) | a) ((b | b) | b) h <;> simp [r] at h <;> simp [h]
  convert (he.sumMap Function.injective_id).comp hr using 1
  funext x
  rcases x with (x | x) | (x | x) <;> rfl

/-- The pairs of the second factor of a product and the factors left are distinct. -/
theorem injective_prod_right {i j : κ → α} {e : γ → α}
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) :
    Function.Injective (Sum.elim (Sum.map (id : β → β) e)
      (Sum.elim (Sum.inr ∘ i) (Sum.inr ∘ j))) := by
  convert ((Equiv.sumComm α β).injective.comp (injective_prod_left he)).comp
    ((Equiv.sumComm β γ).injective.sumMap Function.injective_id) using 1
  funext x
  rcases x with (x | x) | (x | x) <;> rfl

/-- The algebra is a contraction of a tame holonomic algebra that is reduced and of finite
type. -/
def HasTameCover (X : HamiltonianAlgebra fun _ : α ↦ G) : Prop :=
  ∃ (δ ν : Type) (_ : Finite δ) (_ : Finite ν) (P : HamiltonianAlgebra fun _ : δ ↦ G)
    (i j : ν → δ) (e : α → δ),
    (IsTame P ∧ IsHolonomic P.poisson) ∧ Algebra.FiniteType ℂ P.carrier ∧ IsReduced P.carrier ∧
      Function.Injective (Sum.elim e (Sum.elim i j)) ∧ IsContraction P i j e X

variable {X : HamiltonianAlgebra fun _ : α ↦ G}

/-- A reduced tame holonomic algebra of finite type is its own cover. -/
theorem IsTame.hasTameCover [Finite α] [Algebra.FiniteType ℂ X.carrier] [IsReduced X.carrier]
    (hX : IsTame X) (hol : IsHolonomic X.poisson) : HasTameCover X := by
  have hS : pairInvariants X (Empty.elim : Empty → α) Empty.elim = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ mem_pairInvariants.mpr fun k ↦ k.elim
  refine ⟨α, Empty, ‹_›, inferInstance, X, Empty.elim, Empty.elim, id, ⟨hX, hol⟩, ‹_›, ‹_›, ?_,
    (pairInvariants X (Empty.elim : Empty → α) Empty.elim).val, ⟨fun x ↦ ?_, fun x ↦ ?_⟩,
    fun x y ↦ ?_, fun b g x ↦ ?_, fun b ξ ↦ ?_⟩
  · rintro (a | k | k) (b | l | l) h
    · exact congrArg _ h
    all_goals first | exact k.elim | exact l.elim
  · exact ⟨⟨x, hS.ge Algebra.mem_top⟩, rfl⟩
  · have hI : pairIdeal X (Empty.elim : Empty → α) Empty.elim = ⊥ := by
      simp [pairIdeal, Set.range_eq_empty]
    rw [hI, show (⊥ : Ideal X.carrier).radical = ⊥ from nilradical_eq_zero X.carrier,
      Ideal.mem_bot]
    exact Iff.rfl
  · exact ⟨⟨_, hS.ge Algebra.mem_top⟩, rfl, rfl⟩
  · exact ⟨⟨_, hS.ge Algebra.mem_top⟩, rfl, rfl⟩
  · exact ⟨⟨_, hS.ge Algebra.mem_top⟩, rfl, rfl⟩

/-- A tame cover of an isomorphic algebra. -/
theorem HasTameCover.of_isomorphic {X' : HamiltonianAlgebra fun _ : α ↦ G}
    (hX : HasTameCover X) (h : X.Isomorphic X') : HasTameCover X' :=
  let ⟨δ, ν, hδ, hν, P, i, j, e, h₁, h₂, h₃, h₄, h₅⟩ := hX
  ⟨δ, ν, hδ, hν, P, i, j, e, h₁, h₂, h₃, h₄, h₅.of_isomorphic h⟩

/-- A tame cover of a relabelled algebra. -/
theorem HasTameCover.reindex (hX : HasTameCover X) (τ : α' ≃ α) :
    HasTameCover (X.reindex τ) :=
  let ⟨δ, ν, hδ, hν, P, i, j, e, h₁, h₂, h₃, h₄, h₅⟩ := hX
  ⟨δ, ν, hδ, hν, P, i, j, e ∘ τ, h₁, h₂, h₃, by
    rw [show Sum.elim (e ∘ τ) (Sum.elim i j) = Sum.elim e (Sum.elim i j) ∘ Sum.map τ id from
      funext fun x ↦ by cases x <;> rfl]
    exact h₄.comp (τ.injective.sumMap Function.injective_id), h₅.reindex τ⟩

section

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

/-- A contraction of an algebra with a tame cover has one. -/
theorem HasTameCover.contract [Finite κ] (hμ : IsNormalizedIntegral μ) (hX : HasTameCover X)
    {i j : κ → α} {e : γ → α} (he : Function.Injective (Sum.elim e (Sum.elim i j)))
    {Z : HamiltonianAlgebra fun _ : γ ↦ G} (hZ : IsContraction X i j e Z) : HasTameCover Z := by
  obtain ⟨δ, ν, hδ, hν, P, i₀, j₀, e₀, h₁, h₂, h₃, h₄, h₅⟩ := hX
  exact ⟨δ, ν ⊕ κ, hδ, inferInstance, P, _, _, _, h₁, h₂, h₃, injective_stages h₄ he,
    h₅.stages hμ h₄ he hZ⟩

/-- The product of algebras with tame covers has one. -/
theorem HasTameCover.prod (hμ : IsNormalizedIntegral μ) {Y : HamiltonianAlgebra fun _ : β ↦ G}
    (hX : HasTameCover X) (hY : HasTameCover Y) : HasTameCover (prod X Y) := by
  obtain ⟨δ, ν, hδ, hν, P, i, j, e, h₁, h₂, h₃, h₄, h₅⟩ := hX
  obtain ⟨δ', ν', hδ', hν', Q, i', j', e', h₁', h₂', h₃', h₄', h₅'⟩ := hY
  have hXred : IsReduced X.carrier := h₅.isReduced
  have hXfin : Algebra.FiniteType ℂ X.carrier := h₅.finiteType hμ (injective_pairs h₄)
  have hPQf : Algebra.FiniteType ℂ (GarsideBaxter.MooreTachikawa.prod P Q).carrier :=
    finiteType_prod
  have hPQr : IsReduced (GarsideBaxter.MooreTachikawa.prod P Q).carrier :=
    isReduced_tensorProduct
  have hPQ : HasTameCover (GarsideBaxter.MooreTachikawa.prod X Q) :=
    ⟨_, ν, inferInstance, hν, _, _, _, _, ⟨h₁.1.prod h₁'.1, h₁.2.tensorProduct h₁'.2⟩, hPQf,
      hPQr,
      injective_prod_left h₄, h₅.prod_left Q⟩
  -- the same for the second factor, through the braiding
  have hc : IsContraction (GarsideBaxter.MooreTachikawa.prod X Q) (Sum.inr ∘ i') (Sum.inr ∘ j')
      (Sum.map id e') (GarsideBaxter.MooreTachikawa.prod X Y) := by
    have h := (h₅'.prod_left X).reindex (Equiv.sumComm α β)
    have h' := (isContraction_reindex_iff (Equiv.sumComm α δ')
      (i := Sum.inr ∘ i') (j := Sum.inr ∘ j') (e := Sum.map id e')).mpr (by
        convert h using 1 <;> funext x
        all_goals first | rfl | (cases x <;> rfl))
    exact (h'.of_isomorphic_source (prod_comm X Q)).of_isomorphic
      (isomorphic_symm (prod_comm X Y))
  exact hPQ.contract hμ (injective_prod_right h₄') hc

/-- An algebra with a tame cover is holonomic. -/
theorem HasTameCover.isHolonomic (hμ : IsNormalizedIntegral μ) (hX : HasTameCover X) :
    IsHolonomic X.poisson := by
  obtain ⟨δ, ν, hδ, hν, P, i, j, e, h₁, h₂, h₃, h₄, h₅⟩ := hX
  exact h₅.isHolonomic hμ h₁.2 h₄

/-- In an algebra with a tame cover the zero locus of any pairs is coisotropic. -/
theorem HasTameCover.bracket_mem_radical (hμ : IsNormalizedIntegral μ)
    (hX : HasTameCover X) {i j : κ → α} (hij : Function.Injective (Sum.elim i j))
    {x y : X.carrier} (hx : x ∈ (pairIdeal X i j).radical)
    (hy : y ∈ (pairIdeal X i j).radical) :
    X.poisson.bracket x y ∈ (pairIdeal X i j).radical := by
  obtain ⟨δ, ν, hδ, hν, P, i₀, j₀, e₀, h₁, h₂, h₃, h₄, π, hπ⟩ := hX
  obtain ⟨a, rfl⟩ := hπ.isInvariantQuotient.1 x
  obtain ⟨b, rfl⟩ := hπ.isInvariantQuotient.1 y
  have hall : Function.Injective (Sum.elim (Sum.elim i₀ (e₀ ∘ i)) (Sum.elim j₀ (e₀ ∘ j))) :=
    injective_pairs (injective_stages (γ := Empty) (e' := Empty.elim) h₄ fun u v h ↦ by
      rcases u with u | u
      · exact u.elim
      · rcases v with v | v
        · exact v.elim
        · exact congrArg Sum.inr (hij h))
  obtain ⟨r, hr, hr'⟩ := hπ.bracket a b
  rw [← hr']
  refine (hπ.mem_radical_iff hμ h₄ i j r).mp ?_
  rw [hr]
  exact h₁.1.bracket_mem_radical hall ((hπ.mem_radical_iff hμ h₄ i j a).mpr hx)
    ((hπ.mem_radical_iff hμ h₄ i j b).mpr hy)

end

end GarsideBaxter.MooreTachikawa
