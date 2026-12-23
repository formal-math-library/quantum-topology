/-
The value of a two-dimensional bordism in a surface family.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Composite
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Contract
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Bordism

/-!
# Values of bordisms in a surface family

The value of a two-dimensional bordism is the product over its components of the members of the
family for the circles of the ends in the component and the genus of the component, with the
circles of the outgoing end read through the involution of the family.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.SurfaceFamily.IsBordismValue F W Z`: `Z` is the value of `W`.

## Main results

* `FurtherTheory.GinzburgKazhdan.SurfaceFamily.IsBordismValue.isComposite`: gluing goes to
  composition through the scheme-theoretic zero fibre.
* `FurtherTheory.GinzburgKazhdan.SurfaceFamily.IsBordismValue.relabelIn`: relabelling an end.
-/

noncomputable section

open scoped Classical Manifold ContDiff
open BordismB GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} (F : SurfaceFamily G) {M N L M' N' : ClosedOrientedManifold 1}

namespace SurfaceFamily

/-- The Hamiltonian algebra `Z` is the value of the bordism `W`: with the outgoing circles read
through the involution, the product over the components of the members of `F` for the circles of
the ends in the component and its genus. -/
def IsBordismValue (W : BordismB M N)
    (Z : HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
      G) : Prop :=
  F.IsSurfaceValue (Sum.elim W.compIn W.compOut) (genus W)
    (twist F.involution Z Sum.isRight)

variable {F} {W : BordismB M N}
  {Z Z' : HamiltonianAlgebra fun _ :
    ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}

/-- Equivalent bordisms have the same values. -/
theorem IsBordismValue.of_equiv {W' : BordismB M N} (hZ : F.IsBordismValue W Z)
    (h : W.Equiv W') : F.IsBordismValue W' Z := by
  obtain ⟨ψ, hin, hout⟩ := h.exists_homeomorph
  refine hZ.reindex (_root_.Equiv.refl _) ψ.connectedComponentsEquiv.symm (fun a ↦ ?_) fun c ↦ ?_
  · refine (ψ.connectedComponentsEquiv.eq_symm_apply).2 ?_
    rcases a with a | a <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    · exact congrArg ConnectedComponents.mk (hin x)
    · exact congrArg ConnectedComponents.mk (hout x)
  · rw [← genus_homeomorph ψ hin hout, Equiv.apply_symm_apply]

/-- Gluing goes to composition. -/
theorem IsBordismValue.isComposite [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    {W₂ : BordismB N L} {X : BordismB M L} {j₁ : W.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W W₂ X j₁ j₂)
    {Z₂ : HamiltonianAlgebra fun _ :
      ConnectedComponents N.carrier ⊕ ConnectedComponents L.carrier ↦ G}
    {Z₃ : HamiltonianAlgebra fun _ :
      ConnectedComponents M.carrier ⊕ ConnectedComponents L.carrier ↦ G}
    (hZ : F.IsBordismValue W Z) (hZ₂ : F.IsBordismValue W₂ Z₂) (hZ₃ : F.IsBordismValue X Z₃) :
    HamiltonianAlgebra.IsComposite Z.split Z₂.split Z₃.split := by
  have hT := IsSurfaceValue.prod hZ hZ₂
  let e : ConnectedComponents M.carrier ⊕ ConnectedComponents L.carrier →
      (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) ⊕
        (ConnectedComponents N.carrier ⊕ ConnectedComponents L.carrier) :=
    Sum.map Sum.inl Sum.inr
  have he : IsPairing (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) e := by
    refine ⟨?_, ?_⟩
    · rintro ((a | a) | a | a) ((b | b) | b | b) hab <;> simp_all [e]
    · rintro ((a | a) | (a | a))
      exacts [⟨.inl (.inl a), rfl⟩, ⟨.inr (.inl a), rfl⟩, ⟨.inr (.inr a), rfl⟩,
        ⟨.inl (.inr a), rfl⟩]
  obtain ⟨V', _, π, g', Z', hq, hc, hval⟩ := hT.exists_reduction hμ he
  have hX : IsGenusQuotient
      (fun k ↦ (Sum.inl (W.compOut k) :
        ConnectedComponents W.carrier ⊕ ConnectedComponents W₂.carrier))
      (fun k ↦ Sum.inr (W₂.compIn k)) (Sum.elim (genus W) (genus W₂)) h.compMap (genus X) := by
    refine ⟨h.compMap_surjective, h.compMap_edge, h.eqvGen_of_compMap_eq, fun C ↦ ?_⟩
    have key := genus_glue h (hasGenus _) (hasGenus _) C
    rw [Fintype.card_subtype, Fintype.card_subtype] at key
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, ← Nat.cast_sum]
    omega
  obtain ⟨τ, hτ, hg⟩ := hq.exists_equiv hX
  have hZ' : F.IsSurfaceValue (Sum.elim X.compIn X.compOut) (genus X) Z' := by
    refine hval.reindex (_root_.Equiv.refl _) τ.symm (fun a ↦ τ.eq_symm_apply.2 ?_) fun C ↦ ?_
    · refine (hτ _).trans ?_
      rcases a with a | a
      exacts [h.compMap_compIn a, h.compMap_compOut a]
    · rw [← hg, Equiv.apply_symm_apply]
  refine IsReduction.isComposite hμ ?_
  have hc' : IsReduction (twist F.involution _ _) _ _ e _ :=
    hc.of_isomorphic (IsSurfaceValue.isomorphic hZ' hZ₃)
  have h₁ := hc'.of_isomorphic_source (isomorphic_trans
    (isomorphic_symm (twist_twist F.involution _ (Sum.elim Sum.isRight Sum.isRight) _))
    (isomorphic_twist F.involution
      (twist_prod F.involution Z Z₂ (Sum.elim Sum.isRight Sum.isRight)) _))
  have h₂ := IsReduction.twist_congr F.involution h₁ (t' := fun _ ↦ false)
    (s := Sum.isRight) (fun k ↦ ?_) fun x ↦ ?_
  · exact (h₂.of_isomorphic (twist_twist_self F.involution Z₃ _)).of_isomorphic_source
      (isomorphic_symm (twist_of_eq_false F.involution _ fun _ ↦ rfl))
  · simp [mark]
  · rcases x with x | x <;> simp [mark, e]

/-- The value of a bordism with the incoming end relabelled. -/
theorem IsBordismValue.relabelIn (hZ : F.IsBordismValue W Z)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) :
    F.IsBordismValue (W.relabelIn f hf)
      (Z.reindex ((componentsCongr f).sumCongr (_root_.Equiv.refl _))) := by
  have hr : ((Sum.isRight : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier → Bool) ∘
      (componentsCongr f).sumCongr (_root_.Equiv.refl _)) = Sum.isRight :=
    funext fun a ↦ by cases a <;> rfl
  show F.IsSurfaceValue _ _ (twist F.involution _ Sum.isRight)
  rw [← hr, ← twist_reindex]
  refine hZ.reindex _ (_root_.Equiv.refl _) (fun a ↦ ?_) fun c ↦ genus_relabelIn W f hf c
  rcases a with a | a
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    rfl
  · rfl

/-- A disjoint union goes to the product. -/
theorem IsBordismValue.sum (hZ : F.IsBordismValue W Z) {W' : BordismB M' N'}
    {Z₂ : HamiltonianAlgebra fun _ :
      ConnectedComponents M'.carrier ⊕ ConnectedComponents N'.carrier ↦ G}
    (hZ₂ : F.IsBordismValue W' Z₂) :
    F.IsBordismValue (W.sum W')
      ((GarsideBaxter.MooreTachikawa.prod Z Z₂).reindex (sumEndEquiv M N M' N').symm) := by
  show F.IsSurfaceValue _ _ (twist F.involution _ Sum.isRight)
  rw [twist_reindex_symm, show Sum.isRight ∘ sumEndEquiv M N M' N' =
    Sum.elim Sum.isRight Sum.isRight from funext fun a ↦ by rcases a with (a | a) | (a | a) <;> rfl]
  have hprod := twist_prod F.involution Z Z₂ (Sum.elim Sum.isRight Sum.isRight)
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at hprod
  refine ((IsSurfaceValue.prod hZ hZ₂).of_isomorphic (isomorphic_symm hprod)).reindex _
    (sumCompEquiv W W').symm (fun a ↦ ?_) fun c ↦ ?_
  · obtain ⟨i, rfl⟩ := (sumEndEquiv M N M' N').surjective a
    rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply]
    rcases i with (a | a) | (a | a) <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a <;>
      rfl
  · obtain ⟨v, rfl⟩ := (sumCompEquiv W W').surjective c
    rw [Equiv.symm_apply_apply]
    rcases v with v | v <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    exacts [genus_sum_inl W W' x, genus_sum_inr W W' x]

/-- A bordism with one component has the member of the family, with the outgoing circles read
through the involution, as its value. -/
theorem isBordismValue_of_unique [Unique (ConnectedComponents W.carrier)] {g : ℕ}
    (hg : genus W default = g) {α : Type} [Finite α]
    (σ : α ≃ ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) :
    F.IsBordismValue W
      ((twist F.involution (F.value α g) (Sum.isRight ∘ σ)).reindex σ.symm) := by
  show F.IsSurfaceValue _ _ (twist F.involution _ Sum.isRight)
  rw [← twist_reindex_symm]
  refine IsSurfaceValue.of_isomorphic ?_ (isomorphic_symm (twist_twist_self F.involution _ _))
  exact (isSurfaceValue_value (v := fun _ : α ↦ ()) (g := fun _ : Unit ↦ g)).reindex σ.symm
    (_root_.Equiv.ofUnique _ _) (fun _ ↦ rfl) fun c ↦ by rw [← hg, Subsingleton.elim c default]

end SurfaceFamily

end FurtherTheory.GinzburgKazhdan
