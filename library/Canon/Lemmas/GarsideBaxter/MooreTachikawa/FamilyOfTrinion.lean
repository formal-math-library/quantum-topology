/-
The gluing family of a trinion.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.ChainJoin
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Family

/-!
# The gluing family of a trinion

The member for the legs `α` and the genus `g` is a chain with `card α + 2 g` legs, `g` pairs of
which are contracted.  Gluing commutes with contracting, so gluing members gives members.

## Main definitions

* `GarsideBaxter.MooreTachikawa.Trinion.IsHandled D g X`: `X` is a chain with `g` handles.
* `GarsideBaxter.MooreTachikawa.Trinion.family`: the gluing family of a trinion.

## Main results

* `GarsideBaxter.MooreTachikawa.Trinion.family_value_cap`: the disc gives the cap.
* `GarsideBaxter.MooreTachikawa.Trinion.family_value_cotangent`: the cylinder gives `T*G`.
-/

noncomputable section

open RightComodule

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α β γ κ : Type}

/-- Pairs and legs without repetition that are numerous enough form a pairing. -/
theorem IsPairing.of_injective [Finite α] [Finite γ] [Finite κ] {i j : κ → α} {e : γ → α}
    (h : Function.Injective (Sum.elim e (Sum.elim i j)))
    (hcard : Nat.card α = Nat.card γ + (Nat.card κ + Nat.card κ)) : IsPairing i j e := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite κ
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨h, by simpa [Nat.card_eq_fintype_card] using hcard.symm⟩

/-- The cardinality of the factors of a pairing. -/
theorem IsPairing.card_eq [Finite γ] [Finite κ] {i j : κ → α} {e : γ → α} (h : IsPairing i j e) :
    Nat.card α = Nat.card γ + (Nat.card κ + Nat.card κ) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_sum, Nat.card_sum]

/-- The factors of a finite pairing are finite. -/
theorem IsPairing.finite [Finite γ] [Finite κ] {i j : κ → α} {e : γ → α} (h : IsPairing i j e) :
    Finite α :=
  Finite.of_equiv _ (Equiv.ofBijective _ h)

namespace Trinion

variable [Algebra.Smooth ℂ G.functions] (D : Trinion G) {μ : G.functions →ₗ[ℂ] ℂ}

/-- The algebra `X` is a chain with `g` pairs of legs contracted. -/
def IsHandled (g : ℕ) (X : HamiltonianAlgebra fun _ : α ↦ G) : Prop :=
  ∃ (δ κ : Type) (_ : Finite δ) (_ : Finite κ) (P : HamiltonianAlgebra fun _ : δ ↦ G)
    (i j : κ → δ) (e : α → δ), D.IsChain (Nat.card δ) P ∧ Nat.card κ = g ∧ IsPairing i j e ∧
      IsTwistedContraction D.involution P i j e X

/-- A chain has a tame cover. -/
theorem tameCover_chain (hμ : IsNormalizedIntegral μ) : ∀ n, HasTameCover (D.chain n)
  | 0 => (D.tameCover_cap.prod hμ D.tameCover_cap).twistedContract hμ isJoinPairing_caps.injective
      D.isJoin_chain_zero
  | 1 => by rw [chain]; exact D.tameCover_cap.reindex _
  | 2 => (D.tameCover_pants.prod hμ D.tameCover_cap).twistedContract hμ
      isJoinPairing_cappedLegs.injective D.isJoin_chain_two
  | 3 => by rw [chain]; exact D.tameCover_pants
  | n + 4 => ((tameCover_chain hμ (n + 3)).prod hμ D.tameCover_pants).twistedContract hμ
      (isJoinPairing_chainLegs (n + 2)).injective (D.isJoin_chain_succ n)

variable {D} {g h : ℕ} {X : HamiltonianAlgebra fun _ : α ↦ G}
  {Y : HamiltonianAlgebra fun _ : β ↦ G}

/-- Handled chains exist. -/
theorem exists_isHandled (α : Type) [Finite α] (g : ℕ) :
    ∃ X : HamiltonianAlgebra fun _ : α ↦ G, D.IsHandled g X := by
  let σ : α ⊕ (Fin g ⊕ Fin g) ≃ Fin (Nat.card (α ⊕ (Fin g ⊕ Fin g))) := Finite.equivFin _
  have hp : IsPairing (fun k : Fin g ↦ (Sum.inr (Sum.inl k) : α ⊕ (Fin g ⊕ Fin g)))
      (fun k ↦ Sum.inr (Sum.inr k)) Sum.inl := by
    refine IsPairing.of_injective ?_ (by simp [Nat.card_sum])
    exact Sum.inl_injective.sumElim ((Sum.inr_injective.comp Sum.inl_injective).sumElim
      (Sum.inr_injective.comp Sum.inr_injective) fun _ _ ↦ by simp) fun _ x ↦ by cases x <;> simp
  obtain ⟨X, hX⟩ :=
    exists_isTwistedContraction D.involution (X := (D.chain _).reindex σ) hp.injective
  exact ⟨X, _, Fin g, inferInstance, inferInstance, _, _, _, _,
    (isChain_chain _).reindex σ, by simp, hp, hX⟩

/-- Handled chains with the same legs and genus are isomorphic. -/
theorem IsHandled.unique (hμ : IsNormalizedIntegral μ)
    {X' : HamiltonianAlgebra fun _ : α ↦ G} (hX : D.IsHandled g X) (hX' : D.IsHandled g X') :
    X.Isomorphic X' := by
  obtain ⟨δ, κ, _, _, P, i, j, e, hP, hκ, hp, hc⟩ := hX
  obtain ⟨δ', κ', _, _, P', i', j', e', hP', hκ', hp', hc'⟩ := hX'
  let ρ : κ' ≃ κ := (Finite.equivFinOfCardEq hκ').trans (Finite.equivFinOfCardEq hκ).symm
  let σ : δ' ≃ δ := ((Equiv.ofBijective _ hp').symm.trans
    ((Equiv.refl α).sumCongr (ρ.sumCongr ρ))).trans (Equiv.ofBijective _ hp)
  have hσ : ∀ y, σ (Sum.elim e' (Sum.elim i' j') y) =
      Sum.elim e (Sum.elim i j) (Sum.map id (Sum.map ρ ρ) y) := fun y ↦ by
    show Equiv.ofBijective _ hp (((Equiv.refl α).sumCongr (ρ.sumCongr ρ))
      ((Equiv.ofBijective _ hp').symm (Equiv.ofBijective _ hp' y))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hPP : P'.Isomorphic (P.reindex σ) := by
    refine hP'.unique hμ ((hP.reindex σ).cast ?_)
    exact Nat.card_congr σ.symm
  have h₁ := IsTwistedContraction.of_isomorphic_source hc' (isomorphic_symm hPP)
  rw [isTwistedContraction_reindex_iff] at h₁
  have h₂ := (hc.comp_equiv ρ)
  rw [show σ ∘ i' = i ∘ ρ from funext fun k ↦ hσ (.inr (.inl k)),
    show σ ∘ j' = j ∘ ρ from funext fun k ↦ hσ (.inr (.inr k)),
    show σ ∘ e' = e from funext fun k ↦ hσ (.inl k)] at h₁
  exact h₂.isomorphic h₁

/-- An algebra isomorphic to a handled chain is one. -/
theorem IsHandled.of_isomorphic {X' : HamiltonianAlgebra fun _ : α ↦ G} (hX : D.IsHandled g X)
    (h : X.Isomorphic X') : D.IsHandled g X' :=
  let ⟨δ, κ, hδ, hκ, P, i, j, e, h₁, h₂, h₃, h₄⟩ := hX
  ⟨δ, κ, hδ, hκ, P, i, j, e, h₁, h₂, h₃, h₄.of_isomorphic h⟩

/-- A relabelled handled chain is one. -/
theorem IsHandled.reindex (hX : D.IsHandled g X) (τ : γ ≃ α) : D.IsHandled g (X.reindex τ) := by
  obtain ⟨δ, κ, hδ, hκ, P, i, j, e, h₁, h₂, h₃, h₄⟩ := hX
  refine ⟨δ, κ, hδ, hκ, P, i, j, e ∘ τ, h₁, h₂, ?_, h₄.reindex τ⟩
  have := h₃.comp (τ.bijective.sumMap (Function.bijective_id (α := κ ⊕ κ)))
  rwa [Sum.elim_comp_map, Function.comp_id] at this

/-- A handled chain has a tame cover. -/
theorem IsHandled.tameCover (hμ : IsNormalizedIntegral μ) (hX : D.IsHandled g X) :
    HasTameCover X := by
  obtain ⟨δ, κ, hδ, hκ, P, i, j, e, ⟨σ, hσ⟩, -, hp, hc⟩ := hX
  exact (((D.tameCover_chain hμ _).reindex σ).of_isomorphic (isomorphic_symm hσ)).twistedContract hμ
    hp.injective hc

/-- A handled chain is of finite type. -/
theorem IsHandled.finiteType (hμ : IsNormalizedIntegral μ) (hX : D.IsHandled g X) :
    Algebra.FiniteType ℂ X.carrier := by
  obtain ⟨δ, κ, hδ, hκ, P, i, j, e, hP, -, hp, hc⟩ := hX
  have := hP.finiteType hμ
  exact hc.finiteType hμ (injective_pairs hp.injective)

/-- A handled chain is reduced. -/
theorem IsHandled.isReduced (hX : D.IsHandled g X) : IsReduced X.carrier :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hc⟩ := hX
  hc.isReduced

/-- Contracting two legs of a handled chain adds a handle. -/
theorem IsHandled.selfGlue [Finite γ] (hμ : IsNormalizedIntegral μ) (hX : D.IsHandled g X)
    {a b : α} {e : γ → α} (he : IsPairing (fun _ : Unit ↦ a) (fun _ ↦ b) e)
    {Z : HamiltonianAlgebra fun _ : γ ↦ G}
    (hZ : IsTwistedContraction D.involution X (fun _ : Unit ↦ a) (fun _ ↦ b) e Z) :
    D.IsHandled (g + 1) Z := by
  obtain ⟨δ, κ, hδ, hκ, P, i, j, e₀, hP, hg, hp, hc⟩ := hX
  have := he.finite
  refine ⟨δ, κ ⊕ Unit, hδ, inferInstance, P, _, _, _, hP, by simp [Nat.card_sum, hg], ?_,
    hc.stages hμ hp.injective he.injective hZ⟩
  refine IsPairing.of_injective (injective_stages hp.injective he.injective) ?_
  have h₁ := hp.card_eq
  have h₂ := he.card_eq
  simp only [Nat.card_sum, Nat.card_unique] at *
  omega

/-- Joins of handled chains are handled chains. -/
theorem IsHandled.join [Finite α] [Finite β] [Finite γ] (hμ : IsNormalizedIntegral μ)
    (hX : D.IsHandled g X) (hY : D.IsHandled h Y) {a : α} {b : β} {f : γ → α ⊕ β}
    (hf : IsJoinPairing a b f) {Z : HamiltonianAlgebra fun _ : γ ↦ G}
    (hZ : IsJoin D.involution X Y a b f Z) : D.IsHandled (g + h) Z := by
  obtain ⟨δ, κ, hδ, hκ, P, i, j, e, hP, hg, hp, hc⟩ := hX
  obtain ⟨ε, ν, hε, hν, Q, i', j', e', hQ, hh, hp', hc'⟩ := hY
  have := hP.finiteType hμ
  have := hP.isReduced
  have := hQ.finiteType hμ
  have := hQ.isReduced
  have := hc.isReduced
  have := hc.finiteType hμ (injective_pairs hp.injective)
  -- contract both handles, then join
  have hS := (hc.prod_left Q).stages hμ (injective_prod_left hp.injective)
    (injective_prod_right hp'.injective) (hc'.prod_right X)
  have hS' := hS.stages hμ (injective_stages (injective_prod_left hp.injective)
    (injective_prod_right hp'.injective)) hf.injective hZ
  -- join first, then contract both handles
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
  obtain ⟨U, hU⟩ := exists_isJoin D.involution P Q hpU.injective
  have hpos : 0 < Nat.card δ := by
    have := Nonempty.intro (e a)
    exact Nat.card_pos
  have hpos' : 0 < Nat.card ε := by
    have := Nonempty.intro (e' b)
    exact Nat.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hpos'
  have hUc : D.IsChain (Nat.card (γ ⊕ ((κ ⊕ ν) ⊕ (κ ⊕ ν)))) U := by
    refine ((hP.cast hm).join hμ (hQ.cast hn) hpU hU).cast ?_
    have := hpU.card_add_two
    simp only [Nat.card_sum] at *
    omega
  have hp₂ : IsPairing (fun k : κ ⊕ ν ↦ (Sum.inr (Sum.inl k) : γ ⊕ ((κ ⊕ ν) ⊕ (κ ⊕ ν))))
      (fun k ↦ Sum.inr (Sum.inr k)) Sum.inl := by
    refine IsPairing.of_injective ?_ (by simp [Nat.card_sum])
    exact Sum.inl_injective.sumElim ((Sum.inr_injective.comp Sum.inl_injective).sumElim
      (Sum.inr_injective.comp Sum.inr_injective) fun _ _ ↦ by simp) fun _ x ↦ by cases x <;> simp
  obtain ⟨Z', hZ'⟩ := exists_isTwistedContraction D.involution (X := U) hp₂.injective
  have hT := (IsTwistedContraction.stages hμ hpU.injective hp₂.injective hU hZ').comp_equiv
    (Equiv.sumComm (κ ⊕ ν) Unit)
  refine IsHandled.of_isomorphic ⟨_, κ ⊕ ν, inferInstance, inferInstance, U, _, _, _, hUc,
    by simp [Nat.card_sum, hg, hh], hp₂, hZ'⟩ (hT.isomorphic (X := prod P Q) ?_)
  convert hS' using 1
  · funext k; rcases k with (k | k) | u <;> rfl
  · funext k; rcases k with (k | k) | u <;> rfl
  · funext c
    show (f c).map e e' = ((f c).map id e').map e id
    rw [Sum.map_map]
    rfl

variable (D)

/-- The gluing family of a trinion. -/
def family (hμ : IsNormalizedIntegral μ) : GluingFamily G where
  involution := D.involution
  value α _ g := (exists_isHandled (D := D) α g).choose
  finiteType α _ g := (exists_isHandled (D := D) α g).choose_spec.finiteType hμ
  isReduced α _ g := (exists_isHandled (D := D) α g).choose_spec.isReduced
  tameCover α _ g := (exists_isHandled (D := D) α g).choose_spec.tameCover hμ
  relabel σ g :=
    (exists_isHandled (D := D) _ g).choose_spec.unique hμ
      ((exists_isHandled (D := D) _ g).choose_spec.reindex σ)
  glue {α β γ _ _ _} a b e g h he := by
    obtain ⟨Z, hZ⟩ := exists_isJoin D.involution (exists_isHandled (D := D) α g).choose
      (exists_isHandled (D := D) β h).choose he.injective
    refine hZ.of_isomorphic
      (IsHandled.unique hμ ?_ (exists_isHandled (D := D) γ (g + h)).choose_spec)
    exact (exists_isHandled (D := D) α g).choose_spec.join hμ
      (exists_isHandled (D := D) β h).choose_spec he hZ
  selfGlue {α γ _ _} a b e g he := by
    obtain ⟨Z, hZ⟩ :=
      exists_isTwistedContraction D.involution (X := (exists_isHandled (D := D) α g).choose)
        he.injective
    exact hZ.of_isomorphic (((exists_isHandled (D := D) α g).choose_spec.selfGlue hμ he hZ).unique
      hμ (exists_isHandled (D := D) γ (g + 1)).choose_spec)

variable {D}

/-- The members of the family are handled chains. -/
theorem isHandled_family (hμ : IsNormalizedIntegral μ) (α : Type) [Finite α] (g : ℕ) :
    D.IsHandled g ((D.family hμ).value α g) := by
  rw [family]
  exact (exists_isHandled (D := D) α g).choose_spec

/-- A chain is a handled chain without handles. -/
theorem IsChain.isHandled [Finite α] {n : ℕ} (hX : D.IsChain n X) : D.IsHandled 0 X := by
  have := hX.isReduced
  have hp : IsPairing (Empty.elim : Empty → α) Empty.elim id := by
    refine IsPairing.of_injective ?_ (by simp)
    rintro (a | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) (a' | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) h
    exact congrArg Sum.inl h
  exact ⟨α, Empty, ‹_›, inferInstance, X, Empty.elim, Empty.elim, id,
    hX.cast hX.card_eq.symm, by simp, hp,
    (isTwistedContraction_isEmpty X Empty.elim Empty.elim (Equiv.refl α)).of_isomorphic
      (isomorphic_symm (reindex_refl X))⟩

variable (D)

/-- The member for one leg and genus zero is the cap. -/
theorem family_value_cap (hμ : IsNormalizedIntegral μ) :
    ((D.family hμ).value Unit 0).Isomorphic D.cap := by
  refine (isHandled_family hμ Unit 0).unique hμ (IsChain.isHandled ?_ (n := 1))
  refine ⟨finOneEquiv.symm, ?_⟩
  rw [chain]
  refine isomorphic_symm (isomorphic_trans (reindex_reindex _ _ _) ?_)
  rw [Equiv.symm_trans_self]
  exact isomorphic_symm (reindex_refl _)

/-- The member for two legs and genus zero is the cotangent bundle, its right leg read through the
involution. -/
theorem family_value_cotangent (hμ : IsNormalizedIntegral μ) :
    (twist D.involution ((D.family hμ).value (Unit ⊕ Unit) 0)
      Sum.isRight).split.IsCotangent := by
  let τ : Unit ⊕ Unit ≃ Fin 2 :=
    (finOneEquiv.symm.sumCongr finOneEquiv.symm).trans finSumFinEquiv
  have h := D.isJoin_chain_two.reindex τ
  rw [show cappedLegs ∘ τ = Sum.elim (fun _ ↦ Sum.inl 0) (fun _ ↦ Sum.inl 1) from
    funext fun x ↦ by rcases x with u | u <;> rfl] at h
  refine D.pants_cap _ (h.of_isomorphic ?_)
  exact ((isChain_chain (D := D) 2).reindex τ).isHandled.unique hμ
    (isHandled_family hμ _ 0)

end Trinion

end GarsideBaxter.MooreTachikawa
