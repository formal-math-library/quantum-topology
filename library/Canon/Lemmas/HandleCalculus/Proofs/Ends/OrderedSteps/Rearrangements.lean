/-
The ordered rearrangements of one tame Morse function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.SameFunction
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Segment

/-!
# Ordered rearrangements of one function

An ordered rearrangement of a tame Morse function is an ordered function which shares with it a
standard pseudo-gradient with a node.  It exists, a flow map carries one to another joined to it
by a path of ordered functions, and, as ordered pairs of fields share an ordered function, any two
of them are joined by ordered steps.

## Main definitions

* `HandleCalculus.Ends.IsRearrangement E f h`: an ordered rearrangement.

## Main results

* `HandleCalculus.Ends.IsMorse.exists_isRearrangement`: existence;
* `HandleCalculus.Ends.IsRearrangement.exists_comp_symm`: flow maps carry rearrangements along;
* `HandleCalculus.Ends.IsMorse.areRearrangementsJoined_self`: any two of one function are joined.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {E : Ends 4 M} {f h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}

variable (E) in
/-- The ordered function `h` shares a standard pseudo-gradient with a node with `f`. -/
def IsRearrangement (f h : M → ℝ) : Prop :=
  ∃ X φ, ∃ N : Node M, E.IsGradient f X ∧ IsFieldNode X φ N ∧ E.IsStdCut N.cut ∧
    E.IsOrdered h ∧ E.IsGradient h X

variable [T2Space M]

/-- A flow map carries an ordered function to one joined to it by a path of ordered ones. -/
theorem IsOrdered.isOrderedStep_comp_symm (hh : E.IsOrdered h) (hX : E.IsGradient h X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (hψ : IsFlowMap ψ) :
    E.IsOrdered (h ∘ ψ.symm) ∧ E.IsGradient (h ∘ ψ.symm) (Canon.fieldImage ψ X) ∧
      E.IsOrderedStep h (h ∘ ψ.symm) := by
  obtain ⟨Φ, -, hΦ', hΦ0, hΦ1, K, hK, -, hfix⟩ := id hψ
  have hcomp : ∀ φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, (h ∘ φ.symm) ∘ φ = h := fun φ => funext fun x => by simp
  have hsm : ∀ φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (h ∘ φ.symm) := fun φ =>
    hh.isMorse.isMorse.1.comp φ.symm.contMDiff
  have hord : ∀ φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, (∀ x ∉ K, φ x = x) → E.IsOrdered (h ∘ φ.symm) :=
    fun φ hφ => by
      have hps := isPseudoGradient_fieldImage φ (hsm φ) ((hcomp φ).symm ▸ hX.pseudo)
      refine isOrdered_of_values ⟨⟨hsm φ, fun y hy => (hh.isMorse.isMorse.2 _
          ((isCriticalPoint_comp_diffeomorph_iff φ.symm).1 hy)).comp_isLocalDiffeomorphAt
          (φ.symm.isLocalDiffeomorph y)⟩, hh.isMorse.isTame.congr ?_⟩ hps (fun q hq => ?_)
        fun q i hq => ?_
      · filter_upwards [hK.compl_mem_cocompact] with y hy
        exact congrArg h (φ.injective ((φ.apply_symm_apply y).trans (hφ y hy).symm))
      · obtain ⟨i, hi⟩ := hlin _ ((fieldImage_eq_zero_iff φ).1 hq)
        exact ⟨i, (isLinearZero_fieldImage_iff φ).2 hi⟩
      · exact hh.values hX.pseudo ((isLinearZero_fieldImage_iff φ).1 hq)
  have hψK : ∀ x ∉ K, ψ x = x := fun x hx => (congrFun hΦ1 x).symm.trans (hfix 1 x hx)
  have heq : ∀ x, (Φ 1).symm x = ψ.symm x := fun x => ψ.injective <| by
    show ψ ((Φ 1).symm x) = ψ (ψ.symm x)
    rw [ψ.apply_symm_apply, ← congrFun hΦ1, (Φ 1).apply_symm_apply]
  have hH : E.IsTameFamily fun t => h ∘ (Φ t).symm :=
    (IsTameFamily.const hh.isMorse.isMorse.1 hh.isMorse.isTame).congr
      (hh.isMorse.isMorse.1.comp hΦ') hK fun t x hx =>
        congrArg h ((Φ t).injective (((Φ t).apply_symm_apply x).trans (hfix t x hx).symm))
  refine ⟨hord ψ hψK, IsGradient.fieldImage ψ hψ (hsm ψ)
    ((hcomp ψ).symm ▸ hX), .inl ⟨_, hH, fun t _ => hord (Φ t) (hfix t), ?_, ?_⟩⟩
  · exact funext fun x => congrArg h ((Φ 0).injective (((Φ 0).apply_symm_apply x).trans
      (hΦ0 x).symm))
  · exact funext fun x => congrArg h (heq x)

variable [SigmaCompactSpace M]

/-- A tame Morse function has an ordered rearrangement. -/
theorem IsMorse.exists_isRearrangement (hf : E.IsMorse f) : ∃ h, E.IsRearrangement f h := by
  obtain ⟨X, φ, N, hX, -, hN, hs⟩ := hf.exists_adapted_fieldNode
  obtain ⟨h, hh, hhX⟩ := hX.exists_isOrdered hf hN
  exact ⟨h, X, φ, N, hX, hN, hs, hh, hhX⟩

/-- **One function.**  Any two ordered rearrangements of one tame Morse function are joined by
ordered steps. -/
theorem IsMorse.areRearrangementsJoined_self (hf : E.IsMorse f) :
    AreChainJoined E.IsRearrangement E.IsOrderedStep f f := by
  rintro h h' ⟨X, φ, N, hX, hN, hs, hh, hhX⟩ ⟨Y, ψ, N', hY, hN', hs', hh', hhY⟩
  let B : (M → EuclideanSpace ℝ (Fin 4)) × Node M → Prop := fun a =>
    (∀ p, a.1 p = 0 → ∃ i, IsLinearZero a.1 p i) ∧ ∃ k, E.IsOrdered k ∧ E.IsGradient k a.1
  let R : (M → EuclideanSpace ℝ (Fin 4)) × Node M → (M → EuclideanSpace ℝ (Fin 4)) × Node M →
      Prop := fun a b => (B a ↔ B b) ∧ (B a → ∀ k k', E.IsOrdered k → E.IsGradient k a.1 →
        E.IsOrdered k' → E.IsGradient k' b.1 → Relation.EqvGen E.IsOrderedStep k k')
  have key : ∀ a b, Relation.EqvGen R a b → R a b := fun a b hab => by
    induction hab with
    | rel a b hab => exact hab
    | refl a => exact ⟨Iff.rfl, fun ha k k' hk hka hk' hkb =>
        hka.eqvGen_isOrderedStep hkb hk hk' ha.1⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb k k' hk hkb hk' hka =>
        (ih.2 (ih.1.2 hb) k' k hk' hka hk hkb).symm⟩
    | trans a b c _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun ha k k' hk hka hk' hkc => ?_⟩
      obtain ⟨-, m, hm, hmb⟩ := ih.1.1 ha
      exact .trans _ _ _ (ih.2 ha k m hk hka hm hmb) (ih'.2 (ih.1.1 ha) m k' hm hmb hk' hkc)
  refine (key _ _ (Rechart.eqvGen_of_orderedPairs_of_ends (R := R) ?_ ?_ hf hX hN hs hY hN'
    hs')).2 ⟨hN.isLinearZero, h, hh, hhX⟩ h h' hh hhX hh' hhY
  · intro g hg V ρ P hV hP _ χ hχ
    have hi := (hP.map χ).isLinearZero
    obtain ⟨k₀, hk₀, hk₀V⟩ := hV.exists_isOrdered hg hP
    obtain ⟨hk₁, hk₁V, -⟩ := hk₀.isOrderedStep_comp_symm hk₀V hP.isLinearZero χ hχ
    refine .rel _ _ ⟨⟨fun _ => ⟨hi, _, hk₁, hk₁V⟩, fun _ => ⟨hP.isLinearZero, _, hk₀, hk₀V⟩⟩,
      fun _ k k' hk hkV hk' hk'V => ?_⟩
    obtain ⟨hko, hkg, hkstep⟩ := hk.isOrderedStep_comp_symm hkV hP.isLinearZero χ hχ
    exact .trans _ _ _ (.rel _ _ hkstep) (hkg.eqvGen_isOrderedStep hk'V hko hk' hi)
  · intro g a b V ρ P W σ P' H ht hVs hWs hP _ hP' _
    have hV : E.IsGradient g V := ⟨H.left, hVs⟩
    obtain ⟨i, hi, hv⟩ := H.exists_index
    obtain ⟨k₀, hgrad, hord⟩ := IsMorse.exists_normalised (E := E) ⟨H.isMorse, ht⟩ hv.lt
    have hk₀ : E.IsOrdered k₀ := hord V hV hP.isLinearZero fun p j hp => by
      let q : {p // IsCriticalPoint (𝓡 4) g p} :=
        ⟨p, H.left.eq_zero_iff.1 hp.field_eq_zero⟩
      rw [show j = i q from hp.unique (hi q)]
      exact ⟨hv.low q, hv.middle q, hv.high q⟩
    have hkV := hgrad V hV
    have hkW := hgrad W ⟨H.right, hWs⟩
    refine .rel _ _ ⟨⟨fun _ => ⟨hP'.isLinearZero, _, hk₀, hkW⟩,
      fun _ => ⟨hP.isLinearZero, _, hk₀, hkV⟩⟩, fun _ k k' hk hka hk' hkb => ?_⟩
    exact .trans _ _ _ (hka.eqvGen_isOrderedStep hkV hk hk₀ hP.isLinearZero)
      (hkW.eqvGen_isOrderedStep hkb hk₀ hk' hP'.isLinearZero)

omit [SigmaCompactSpace M] in
/-- A flow map carries an ordered rearrangement of the pullback to one of the function, joined to
it by a step. -/
theorem IsRearrangement.exists_comp_symm (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (hψ : IsFlowMap ψ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hh : E.IsRearrangement (f ∘ ψ) h) :
    E.IsRearrangement f (h ∘ ψ.symm) ∧ E.IsOrderedStep h (h ∘ ψ.symm) := by
  obtain ⟨X, φ, N, hX, hN, hs, hho, hhX⟩ := hh
  obtain ⟨h₁, h₂, h₃⟩ := hho.isOrderedStep_comp_symm hhX hN.isLinearZero ψ hψ
  exact ⟨⟨_, _, N.map ψ, hX.fieldImage ψ hψ hf, hN.map ψ, hs.map ψ hψ, h₁, h₂⟩, h₃⟩

end HandleCalculus.Ends

end
