/-
Families of Hamiltonian algebras closed under scheme-theoretic gluing.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Twisted
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.FamilyOfTrinion

/-!
# From spheres to surfaces

A sphere family is an involution of the group and a Hamiltonian algebra for every finite set of
legs, symmetric in the legs, such that gluing two members along one leg through the involution gives
a member.  Contracting `g` pairs of legs of its members gives the members of genus `g`, and gluing
commutes with contracting.  So a sphere family extends to all genera.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.SphereFamily G`: a family in genus zero.
* `FurtherTheory.GinzburgKazhdan.SurfaceFamily G`: a family in all genera.
* `FurtherTheory.GinzburgKazhdan.SphereFamily.surfaceFamily`: the extension.
-/

noncomputable section

open RightComodule GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α β γ κ : Type}

/-- An involution of the group and a Hamiltonian algebra for every finite set of legs, compatible
with relabelling and with gluing two members along one leg of each through the involution. -/
structure SphereFamily (G : ComplexAlgebraicGroup) where
  /-- The involution through which glued legs are read. -/
  involution : GroupInvolution G
  /-- The member for the legs `α`. -/
  value : ∀ (α : Type) [Finite α], HamiltonianAlgebra fun _ : α ↦ G
  /-- The members are symmetric in their legs. -/
  relabel : ∀ {α β : Type} [Finite α] [Finite β] (σ : α ≃ β),
    (value α).Isomorphic ((value β).reindex σ)
  /-- Gluing two members along one leg gives a member. -/
  glue : ∀ {α β γ : Type} [Finite α] [Finite β] [Finite γ] (a : α) (b : β) (e : γ → α ⊕ β),
    IsPairing (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e →
    IsTwistedReduction involution (GarsideBaxter.MooreTachikawa.prod (value α) (value β))
      (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e (value γ)

/-- An involution of the group and a Hamiltonian algebra for every finite set of legs and every
genus, compatible with relabelling and with gluing along one pair of legs through the involution. -/
structure SurfaceFamily (G : ComplexAlgebraicGroup) where
  /-- The involution through which glued legs are read. -/
  involution : GroupInvolution G
  /-- The member for the legs `α` and the genus `g`. -/
  value : ∀ (α : Type) [Finite α], ℕ → HamiltonianAlgebra fun _ : α ↦ G
  /-- The members are symmetric in their legs. -/
  relabel : ∀ {α β : Type} [Finite α] [Finite β] (σ : α ≃ β) (g : ℕ),
    (value α g).Isomorphic ((value β g).reindex σ)
  /-- Gluing two members along one leg adds the genera. -/
  glue : ∀ {α β γ : Type} [Finite α] [Finite β] [Finite γ] (a : α) (b : β) (e : γ → α ⊕ β)
    (g h : ℕ), IsPairing (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e →
    IsTwistedReduction involution (GarsideBaxter.MooreTachikawa.prod (value α g) (value β h))
      (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e (value γ (g + h))
  /-- Gluing a member to itself raises the genus by one. -/
  selfGlue : ∀ {α γ : Type} [Finite α] [Finite γ] (a b : α) (e : γ → α) (g : ℕ),
    IsPairing (fun _ : Unit ↦ a) (fun _ ↦ b) e →
    IsTwistedReduction involution (value α g) (fun _ : Unit ↦ a) (fun _ ↦ b) e (value γ (g + 1))

namespace SphereFamily

variable (D : SphereFamily G)

/-- The algebra `X` is a member with `g` pairs of legs contracted. -/
def IsHandled (g : ℕ) (X : HamiltonianAlgebra fun _ : α ↦ G) : Prop :=
  ∃ (δ κ : Type) (_ : Finite δ) (_ : Finite κ) (i j : κ → δ) (e : α → δ), Nat.card κ = g ∧
    IsPairing i j e ∧ IsTwistedReduction D.involution (D.value δ) i j e X

variable {D} {g h : ℕ} {X : HamiltonianAlgebra fun _ : α ↦ G}
  {Y : HamiltonianAlgebra fun _ : β ↦ G}

/-- Handled members with the same legs and genus are isomorphic. -/
theorem IsHandled.unique {X' : HamiltonianAlgebra fun _ : α ↦ G} (hX : D.IsHandled g X)
    (hX' : D.IsHandled g X') : X.Isomorphic X' := by
  obtain ⟨δ, κ, _, _, i, j, e, hκ, hp, hc⟩ := hX
  obtain ⟨δ', κ', _, _, i', j', e', hκ', hp', hc'⟩ := hX'
  let ρ : κ' ≃ κ := (Finite.equivFinOfCardEq hκ').trans (Finite.equivFinOfCardEq hκ).symm
  let σ : δ' ≃ δ := ((Equiv.ofBijective _ hp').symm.trans
    ((Equiv.refl α).sumCongr (ρ.sumCongr ρ))).trans (Equiv.ofBijective _ hp)
  have hσ : ∀ y, σ (Sum.elim e' (Sum.elim i' j') y) =
      Sum.elim e (Sum.elim i j) (Sum.map id (Sum.map ρ ρ) y) := fun y ↦ by
    show Equiv.ofBijective _ hp (((Equiv.refl α).sumCongr (ρ.sumCongr ρ))
      ((Equiv.ofBijective _ hp').symm (Equiv.ofBijective _ hp' y))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have h₁ := IsTwistedReduction.of_isomorphic_source hc' (isomorphic_symm (D.relabel σ))
  rw [isTwistedReduction_reindex_iff] at h₁
  have h₂ := hc.comp_equiv ρ
  rw [show σ ∘ i' = i ∘ ρ from funext fun k ↦ hσ (.inr (.inl k)),
    show σ ∘ j' = j ∘ ρ from funext fun k ↦ hσ (.inr (.inr k)),
    show σ ∘ e' = e from funext fun k ↦ hσ (.inl k)] at h₁
  exact h₂.isomorphic h₁

/-- An algebra isomorphic to a handled member is one. -/
theorem IsHandled.of_isomorphic {X' : HamiltonianAlgebra fun _ : α ↦ G} (hX : D.IsHandled g X)
    (h : X.Isomorphic X') : D.IsHandled g X' :=
  let ⟨δ, κ, hδ, hκ, i, j, e, h₁, h₂, h₃⟩ := hX
  ⟨δ, κ, hδ, hκ, i, j, e, h₁, h₂, h₃.of_isomorphic h⟩

/-- A relabelled handled member is one. -/
theorem IsHandled.reindex (hX : D.IsHandled g X) (τ : γ ≃ α) : D.IsHandled g (X.reindex τ) := by
  obtain ⟨δ, κ, hδ, hκ, i, j, e, h₁, h₂, h₃⟩ := hX
  refine ⟨δ, κ, hδ, hκ, i, j, e ∘ τ, h₁, ?_, h₃.reindex τ⟩
  have := h₂.comp (τ.bijective.sumMap (Function.bijective_id (α := κ ⊕ κ)))
  rwa [Sum.elim_comp_map, Function.comp_id] at this

/-- A member is a handled member without handles. -/
theorem isHandled_value (α : Type) [Finite α] : D.IsHandled 0 (D.value α) := by
  have hp : IsPairing (Empty.elim : Empty → α) Empty.elim id := by
    refine IsPairing.of_injective ?_ (by simp)
    rintro (a | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) (a' | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) h
    exact congrArg Sum.inl h
  exact ⟨α, Empty, ‹_›, inferInstance, Empty.elim, Empty.elim, id, by simp, hp,
    (isTwistedReduction_isEmpty _ Empty.elim Empty.elim (Equiv.refl α)).of_isomorphic
      (isomorphic_symm (reindex_refl _))⟩

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

/-- Handled members exist. -/
theorem exists_isHandled (α : Type) [Finite α] (g : ℕ) :
    ∃ X : HamiltonianAlgebra fun _ : α ↦ G, D.IsHandled g X := by
  have hp : IsPairing (fun k : Fin g ↦ (Sum.inr (Sum.inl k) : α ⊕ (Fin g ⊕ Fin g)))
      (fun k ↦ Sum.inr (Sum.inr k)) Sum.inl := by
    refine IsPairing.of_injective ?_ (by simp [Nat.card_sum])
    exact Sum.inl_injective.sumElim ((Sum.inr_injective.comp Sum.inl_injective).sumElim
      (Sum.inr_injective.comp Sum.inr_injective) fun _ _ ↦ by simp) fun _ x ↦ by cases x <;> simp
  obtain ⟨X, hX⟩ := exists_isTwistedReduction D.involution (X := D.value _) hp.injective
  exact ⟨X, _, Fin g, inferInstance, inferInstance, _, _, _, by simp, hp, hX⟩

/-- Contracting two legs of a handled member adds a handle. -/
theorem IsHandled.selfGlue [Finite γ] (hμ : IsNormalizedIntegral μ) (hX : D.IsHandled g X)
    {a b : α} {e : γ → α} (he : IsPairing (fun _ : Unit ↦ a) (fun _ ↦ b) e)
    {Z : HamiltonianAlgebra fun _ : γ ↦ G}
    (hZ : IsTwistedReduction D.involution X (fun _ : Unit ↦ a) (fun _ ↦ b) e Z) :
    D.IsHandled (g + 1) Z := by
  obtain ⟨δ, κ, hδ, hκ, i, j, e₀, hg, hp, hc⟩ := hX
  have := he.finite
  refine ⟨δ, κ ⊕ Unit, hδ, inferInstance, _, _, _, by simp [Nat.card_sum, hg], ?_,
    hc.stages hμ hp.injective he.injective hZ⟩
  refine IsPairing.of_injective (injective_stages hp.injective he.injective) ?_
  have h₁ := hp.card_eq
  have h₂ := he.card_eq
  simp only [Nat.card_sum, Nat.card_unique] at *
  omega

/-- Gluing two handled members gives a handled member. -/
theorem IsHandled.glue [Finite α] [Finite β] [Finite γ] (hμ : IsNormalizedIntegral μ)
    (hX : D.IsHandled g X) (hY : D.IsHandled h Y) {a : α} {b : β} {f : γ → α ⊕ β}
    (hf : IsJoinPairing a b f) {Z : HamiltonianAlgebra fun _ : γ ↦ G}
    (hZ : IsTwistedReduction D.involution (GarsideBaxter.MooreTachikawa.prod X Y)
      (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) f Z) : D.IsHandled (g + h) Z := by
  obtain ⟨δ, κ, hδ, hκ, i, j, e, hg, hp, hc⟩ := hX
  obtain ⟨ε, ν, hε, hν, i', j', e', hh, hp', hc'⟩ := hY
  -- contract both handles, then glue
  have hS := (hc.prod_left (D.value ε)).stages hμ (injective_prod_left hp.injective)
    (injective_prod_right hp'.injective) (hc'.prod_right X)
  have hS' := hS.stages hμ (injective_stages (injective_prod_left hp.injective)
    (injective_prod_right hp'.injective)) hf.injective hZ
  -- glue first, then contract both handles
  let eU : γ ⊕ ((κ ⊕ ν) ⊕ (κ ⊕ ν)) → δ ⊕ ε :=
    Sum.elim (fun c ↦ (f c).map e e') (Sum.elim (Sum.map i i') (Sum.map j j'))
  have hpU : IsJoinPairing (e a) (e' b) eU := by
    have hbig := injective_stages (injective_stages (injective_prod_left (β := ε) hp.injective)
      (injective_prod_right (β := α) hp'.injective)) hf.injective
    let r : (γ ⊕ ((κ ⊕ ν) ⊕ (κ ⊕ ν))) ⊕ (Unit ⊕ Unit) →
        γ ⊕ (((κ ⊕ ν) ⊕ Unit) ⊕ ((κ ⊕ ν) ⊕ Unit)) :=
      Sum.elim (Sum.map id (Sum.map Sum.inl Sum.inl)) (Sum.inr ∘ Sum.map Sum.inr Sum.inr)
    have hr : Function.Injective r := by
      rintro ((c | (k | k)) | (u | u)) ((c' | (k' | k')) | (u' | u')) <;> simp [r]
    have hrel : Sum.elim eU (Sum.elim (fun _ : Unit ↦ Sum.inl (e a)) fun _ ↦ Sum.inr (e' b)) =
        Sum.elim ((Sum.map e id ∘ Sum.map id e') ∘ f)
          (Sum.elim (Sum.elim (Sum.elim (Sum.inl ∘ i) (Sum.map e id ∘ Sum.inr ∘ i'))
              ((Sum.map e id ∘ Sum.map id e') ∘ fun _ : Unit ↦ Sum.inl a))
            (Sum.elim (Sum.elim (Sum.inl ∘ j) (Sum.map e id ∘ Sum.inr ∘ j'))
              ((Sum.map e id ∘ Sum.map id e') ∘ fun _ : Unit ↦ Sum.inr b))) ∘ r := by
      funext x
      rcases x with (c | (k | k) | (k | k)) | (u | u) <;> try rfl
      show (f c).map e e' = ((f c).map id e').map e id
      rw [Sum.map_map]
      rfl
    refine IsPairing.of_injective (hrel ▸ hbig.comp hr) ?_
    have h₁ := hp.card_eq
    have h₂ := hp'.card_eq
    have h₃ := IsPairing.card_eq hf
    simp only [Nat.card_sum, Nat.card_unique] at *
    omega
  have hp₂ : IsPairing (fun k : κ ⊕ ν ↦ (Sum.inr (Sum.inl k) : γ ⊕ ((κ ⊕ ν) ⊕ (κ ⊕ ν))))
      (fun k ↦ Sum.inr (Sum.inr k)) Sum.inl := by
    refine IsPairing.of_injective ?_ (by simp [Nat.card_sum])
    exact Sum.inl_injective.sumElim ((Sum.inr_injective.comp Sum.inl_injective).sumElim
      (Sum.inr_injective.comp Sum.inr_injective) fun _ _ ↦ by simp) fun _ x ↦ by cases x <;> simp
  obtain ⟨Z', hZ'⟩ := exists_isTwistedReduction D.involution
    (X := D.value (γ ⊕ ((κ ⊕ ν) ⊕ (κ ⊕ ν)))) hp₂.injective
  have hT := (IsTwistedReduction.stages hμ hpU.injective hp₂.injective (D.glue _ _ _ hpU)
    hZ').comp_equiv (Equiv.sumComm (κ ⊕ ν) Unit)
  refine IsHandled.of_isomorphic ⟨_, κ ⊕ ν, inferInstance, inferInstance, _, _, _,
    by simp [Nat.card_sum, hg, hh], hp₂, hZ'⟩ (hT.isomorphic ?_)
  convert hS' using 1
  · funext k; rcases k with (k | k) | u <;> rfl
  · funext k; rcases k with (k | k) | u <;> rfl
  · funext c
    show (f c).map e e' = ((f c).map id e').map e id
    rw [Sum.map_map]
    rfl

variable (D)

/-- The extension of a sphere family to all genera. -/
def surfaceFamily (hμ : IsNormalizedIntegral μ) : SurfaceFamily G where
  involution := D.involution
  value α _ g := (exists_isHandled (D := D) α g).choose
  relabel σ g :=
    (exists_isHandled (D := D) _ g).choose_spec.unique
      ((exists_isHandled (D := D) _ g).choose_spec.reindex σ)
  glue {α β γ _ _ _} a b e g h he := by
    obtain ⟨Z, hZ⟩ := exists_isTwistedReduction D.involution
      (X := GarsideBaxter.MooreTachikawa.prod (exists_isHandled (D := D) α g).choose
        (exists_isHandled (D := D) β h).choose) he.injective
    refine hZ.of_isomorphic
      (IsHandled.unique ?_ (exists_isHandled (D := D) γ (g + h)).choose_spec)
    exact (exists_isHandled (D := D) α g).choose_spec.glue hμ
      (exists_isHandled (D := D) β h).choose_spec he hZ
  selfGlue {α γ _ _} a b e g he := by
    obtain ⟨Z, hZ⟩ :=
      exists_isTwistedReduction D.involution (X := (exists_isHandled (D := D) α g).choose)
        he.injective
    exact hZ.of_isomorphic (((exists_isHandled (D := D) α g).choose_spec.selfGlue hμ he hZ).unique
      (exists_isHandled (D := D) γ (g + 1)).choose_spec)

variable {D}

/-- The members of the extension are handled members. -/
theorem isHandled_surfaceFamily (hμ : IsNormalizedIntegral μ) (α : Type) [Finite α] (g : ℕ) :
    D.IsHandled g ((D.surfaceFamily hμ).value α g) := by
  rw [surfaceFamily]
  exact (exists_isHandled (D := D) α g).choose_spec

/-- The extension keeps the members of genus zero. -/
theorem surfaceFamily_value_zero (hμ : IsNormalizedIntegral μ) (α : Type) [Finite α] :
    ((D.surfaceFamily hμ).value α 0).Isomorphic (D.value α) :=
  (isHandled_surfaceFamily hμ α 0).unique (isHandled_value α)

/-- The extension is of finite type when the members of genus zero are. -/
theorem finiteType_surfaceFamily (hμ : IsNormalizedIntegral μ)
    (hD : ∀ (α : Type) [Finite α], Algebra.FiniteType ℂ (D.value α).carrier) (α : Type) [Finite α]
    (g : ℕ) : Algebra.FiniteType ℂ ((D.surfaceFamily hμ).value α g).carrier := by
  obtain ⟨δ, κ, hδ, hκ, i, j, e, -, hp, hc⟩ := isHandled_surfaceFamily hμ α g (D := D)
  have := hD δ
  exact hc.finiteType hμ (injective_pairs hp.injective)

end SphereFamily

end FurtherTheory.GinzburgKazhdan
