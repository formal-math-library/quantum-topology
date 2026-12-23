/-
Reduction in stages.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Reduction

/-!
# Reduction in stages

Reducing along some pairs of factors and then along some pairs of the factors left is reducing
along all these pairs at once.

## Main results

* `FurtherTheory.GinzburgKazhdan.IsReduction.stages`: reduction in stages.
* `FurtherTheory.GinzburgKazhdan.IsReductionMap.mem_pairIdeal_iff`: the moment ideals in stages.
-/

noncomputable section

open RightComodule GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α β γ κ κ' : Type}
  {X : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α} {e : β → α}
  {Z : HamiltonianAlgebra fun _ : β ↦ G} {π : pairInvariants X i j →ₐ[ℂ] Z.carrier}

/-- A reduction carries the diagonal actions of pairs of the factors left. -/
theorem IsReductionMap.pairAct_lift (hπ : IsReductionMap X i j e Z π) (i' j' : κ' → β)
    (k : κ') (g : G.Point) (x : pairInvariants X i j) :
    ∃ r : pairInvariants X i j, (r : X.carrier) = pairAct X (e ∘ i') (e ∘ j') k g x ∧
      π r = pairAct Z i' j' k g (π x) := by
  obtain ⟨r, hr, hr'⟩ := hπ.act (j' k) g x
  obtain ⟨s, hs, hs'⟩ := hπ.act (i' k) g r
  exact ⟨s, hs.trans (congrArg _ hr), hs'.trans (congrArg _ hr')⟩

/-- A pair invariant lies in the moment ideal of all the pairs exactly when its image lies in that
of the pairs of factors left. -/
theorem IsReductionMap.mem_pairIdeal_iff [Finite κ] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) (hπ : IsReductionMap X i j e Z π)
    (i' j' : κ' → β) (x : pairInvariants X i j) :
    (x : X.carrier) ∈ pairIdeal X (Sum.elim i (e ∘ i')) (Sum.elim j (e ∘ j')) ↔
      π x ∈ pairIdeal Z i' j' := by
  have hij := injective_pairs he
  let S := pairInvariants X i j
  let I₁ := pairIdeal X i j
  let I₂ := pairIdeal X (e ∘ i') (e ∘ j')
  let I := pairIdeal X (Sum.elim i (e ∘ i')) (Sum.elim j (e ∘ j'))
  have hI₁ : I₁ ≤ I := Ideal.span_le.mpr fun _ ⟨p, hp⟩ ↦
    Ideal.subset_span ⟨(Sum.inl p.1, p.2), hp⟩
  have hI₂ : I₂ ≤ I := Ideal.span_le.mpr fun _ ⟨p, hp⟩ ↦
    Ideal.subset_span ⟨(Sum.inr p.1, p.2), hp⟩
  have hI : I ≤ I₁ ⊔ I₂ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨k | k, ξ⟩, rfl⟩
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨(k, ξ), rfl⟩)
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨(k, ξ), rfl⟩)
  -- the moments of the second pairs are pair invariants of the first
  choose m₁ hm₁ hm₁' using fun p : κ' × G.LieAlg ↦ hπ.comoment (i' p.1) p.2
  choose m₂ hm₂ hm₂' using fun p : κ' × G.LieAlg ↦ hπ.comoment (j' p.1) p.2
  have hm : ∀ p : κ' × G.LieAlg, ((m₁ p + m₂ p : S) : X.carrier) =
      (X.action (e (i' p.1))).comoment p.2 + (X.action (e (j' p.1))).comoment p.2 := fun p ↦
    congrArg₂ (· + ·) (hm₁ p) (hm₂ p)
  have hspan : (Ideal.span (Set.range fun p ↦ m₁ p + m₂ p)).map π = pairIdeal Z i' j' := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun v ↦ Ideal.span (Set.range v)) (funext fun p ↦
      (map_add π _ _).trans (congrArg₂ (· + ·) (hm₁' p) (hm₂' p)))
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hI hx)
    obtain ⟨R, hR₁, hR₂, hR₃, hR₄⟩ := exists_pairAveraging (X := X) hμ hij
    have hRfix : ∀ s ∈ S, R s = s := fun s hs ↦ sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp
      (hR₄ ⊥ (fun k g y hy ↦ by simp only [Submodule.mem_bot] at hy ⊢; rw [hy, map_zero]) s
        fun k g ↦ by simp [mem_pairInvariants.mp hs k g]))
    have hb' : ∀ y ∈ I₂, ∀ c, π ⟨R (c * y), hR₁ _⟩ ∈ pairIdeal Z i' j' := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨p, rfl⟩ := hy
        intro c
        have : (⟨R (c * ((X.action (e (i' p.1))).comoment p.2 +
            (X.action (e (j' p.1))).comoment p.2)), hR₁ _⟩ : S) =
              (m₁ p + m₂ p) * ⟨R c, hR₁ c⟩ := Subtype.ext
          ((congrArg R ((mul_comm c _).trans (congrArg (· * c) (hm p).symm))).trans
            (hR₂ _ (m₁ p + m₂ p).2 c))
        refine (congrArg (· ∈ pairIdeal Z i' j') (congrArg π this)).mpr ?_
        rw [map_mul, map_add, hm₁', hm₂']
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p, rfl⟩)
      | zero =>
        intro c
        rw [show (⟨R (c * 0), hR₁ _⟩ : S) = 0 from Subtype.ext (by simp), map_zero]
        exact zero_mem _
      | add u v _ _ hu hv =>
        intro c
        rw [show (⟨R (c * (u + v)), hR₁ _⟩ : S) = ⟨R (c * u), hR₁ _⟩ + ⟨R (c * v), hR₁ _⟩ from
          Subtype.ext (by simp [mul_add]), map_add]
        exact add_mem (hu c) (hv c)
      | smul d u _ hu => intro c; simpa [smul_eq_mul, mul_assoc] using hu (c * d)
    have hx : x = ⟨R a, hR₁ a⟩ + ⟨R (1 * b), hR₁ _⟩ :=
      Subtype.ext ((hRfix _ x.2).symm.trans ((congrArg R hab.symm).trans (by simp)))
    rw [hx, map_add, (hπ.isInvariantQuotient.2 ⟨R a, hR₁ a⟩).mpr
      (hR₃ (I₁.restrictScalars ℂ) (fun k g y hy ↦ pairAct_mem_pairIdeal hij k g hy) a ha), zero_add]
    exact hb' b hb 1
  · rw [← hspan] at hx
    obtain ⟨y, hy, hy'⟩ := (Ideal.mem_map_iff_of_surjective π hπ.isInvariantQuotient.1).mp hx
    have hy₂ : (y : X.carrier) ∈ I₂ := by
      have := Ideal.mem_map_of_mem S.val hy
      rw [Ideal.map_span, ← Set.range_comp] at this
      refine Ideal.span_mono ?_ this
      rintro _ ⟨p, rfl⟩
      exact ⟨p, (hm p).symm⟩
    rw [← sub_eq_zero, ← map_sub, hπ.isInvariantQuotient.2] at hy'
    have := sub_mem (hI₂ hy₂) (hI₁ hy')
    simpa using this

/-- Reducing in stages is reducing all pairs at once. -/
theorem IsReduction.stages [Finite κ] [Finite κ'] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) {i' j' : κ' → β} {e' : γ → β}
    (he' : Function.Injective (Sum.elim e' (Sum.elim i' j')))
    {W : HamiltonianAlgebra fun _ : γ ↦ G}
    (hZ : IsReduction X i j e Z) (hW : IsReduction Z i' j' e' W) :
    IsReduction X (Sum.elim i (e ∘ i')) (Sum.elim j (e ∘ j')) (e ∘ e') W := by
  obtain ⟨π, hπ⟩ := hZ
  obtain ⟨ρ, hρ⟩ := hW
  have hij := injective_pairs he
  have hij' : Function.Injective (Sum.elim (e ∘ i') (e ∘ j')) := by
    rw [← Sum.comp_elim]
    exact (he.comp Sum.inl_injective).comp (injective_pairs he')
  let S := pairInvariants X i j
  let T := pairInvariants X (Sum.elim i (e ∘ i')) (Sum.elim j (e ∘ j'))
  have hTS : T ≤ S := fun x hx ↦
    mem_pairInvariants.mpr fun k ↦ mem_pairInvariants.mp hx (Sum.inl k)
  have hTS' : T ≤ pairInvariants X (e ∘ i') (e ∘ j') := fun x hx ↦
    mem_pairInvariants.mpr fun k ↦ mem_pairInvariants.mp hx (Sum.inr k)
  have hT : ∀ x : S, (x : X.carrier) ∈ pairInvariants X (e ∘ i') (e ∘ j') → (x : X.carrier) ∈ T :=
    fun x hx ↦ mem_pairInvariants.mpr fun k ↦
      k.rec (mem_pairInvariants.mp x.2) (mem_pairInvariants.mp hx)
  let I₁ := pairIdeal X i j
  have hfix : ∀ x : T, π (Subalgebra.inclusion hTS x) ∈ pairInvariants Z i' j' := fun x ↦
    mem_pairInvariants.mpr fun k g ↦ by
      obtain ⟨r, hr, hr'⟩ := hπ.pairAct_lift i' j' k g (Subalgebra.inclusion hTS x)
      rw [← hr']
      exact congrArg π (Subtype.ext (hr.trans (mem_pairInvariants.mp (hTS' x.2) k g)))
  let σ : T →ₐ[ℂ] W.carrier :=
    ρ.comp ((π.comp (Subalgebra.inclusion hTS)).codRestrict _ hfix)
  refine ⟨σ, ⟨fun w ↦ ?_, fun x ↦
    (hρ.isInvariantQuotient.2 _).trans
      (hπ.mem_pairIdeal_iff hμ he i' j' (Subalgebra.inclusion hTS x)).symm⟩, fun x y ↦ ?_,
    fun b g x ↦ ?_, fun b ξ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hρ.isInvariantQuotient.1 w
    obtain ⟨s, hs⟩ := hπ.isInvariantQuotient.1 (z : Z.carrier)
    obtain ⟨R, hR₁, -, hR₃, hR₄⟩ := exists_pairAveraging (X := X) hμ hij'
    have hact : ∀ k g, ∀ a ∈ S, pairAct X (e ∘ i') (e ∘ j') k g a ∈ S := fun k g a ha ↦
      act_mem_pairInvariants (leg_ne he _) g (act_mem_pairInvariants (leg_ne he _) g ha)
    have hS : R s ∈ S := hR₃ (Subalgebra.toSubmodule S) hact s s.2
    have hd := hR₄ (Subalgebra.toSubmodule S ⊓ I₁.restrictScalars ℂ)
      (fun k g a ha ↦ ⟨hact k g a ha.1, act_mem_pairIdeal (leg_ne he _) g
        (act_mem_pairIdeal (leg_ne he _) g ha.2)⟩) s fun k g ↦ by
      obtain ⟨r, hr, hr'⟩ := hπ.pairAct_lift i' j' k g s
      rw [hs, mem_pairInvariants.mp z.2 k g, ← hs, ← sub_eq_zero, ← map_sub,
        hπ.isInvariantQuotient.2] at hr'
      rw [← hr]
      exact ⟨sub_mem r.2 s.2, hr'⟩
    refine ⟨⟨R s, hT ⟨R s, hS⟩ (hR₁ s)⟩, congrArg ρ (Subtype.ext ?_)⟩
    show π ⟨R s, hS⟩ = z
    rw [← hs, ← sub_eq_zero, ← map_sub]
    exact (hπ.isInvariantQuotient.2 _).mpr hd.2
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket (Subalgebra.inclusion hTS x) (Subalgebra.inclusion hTS y)
    obtain ⟨q, hq, hq'⟩ := hρ.bracket ⟨_, hfix x⟩ ⟨_, hfix y⟩
    exact ⟨⟨_, bracket_mem_pairInvariants x.2 y.2⟩, rfl, (congrArg ρ (Subtype.ext
      ((congrArg π (Subtype.ext hr.symm)).trans (hr'.trans hq.symm)))).trans hq'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act (e' b) g (Subalgebra.inclusion hTS x)
    obtain ⟨q, hq, hq'⟩ := hρ.act b g ⟨_, hfix x⟩
    have hne : ∀ k, e (e' b) ≠ Sum.elim i (e ∘ i') k ∧ e (e' b) ≠ Sum.elim j (e ∘ j') k :=
      fun k ↦ k.rec (leg_ne he _) fun k ↦
        ⟨(he.comp Sum.inl_injective).ne (leg_ne he' b k).1,
          (he.comp Sum.inl_injective).ne (leg_ne he' b k).2⟩
    exact ⟨⟨_, act_mem_pairInvariants hne g x.2⟩, rfl, (congrArg ρ (Subtype.ext
      ((congrArg π (Subtype.ext hr.symm)).trans (hr'.trans hq.symm)))).trans hq'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment (e' b) ξ
    obtain ⟨q, hq, hq'⟩ := hρ.comoment b ξ
    have hne : ∀ k, e (e' b) ≠ Sum.elim i (e ∘ i') k ∧ e (e' b) ≠ Sum.elim j (e ∘ j') k :=
      fun k ↦ k.rec (leg_ne he _) fun k ↦
        ⟨(he.comp Sum.inl_injective).ne (leg_ne he' b k).1,
          (he.comp Sum.inl_injective).ne (leg_ne he' b k).2⟩
    exact ⟨⟨_, comoment_mem_pairInvariants hne ξ⟩, rfl, (congrArg ρ (Subtype.ext
      ((congrArg π (Subtype.ext hr.symm)).trans (hr'.trans hq.symm)))).trans hq'⟩

end FurtherTheory.GinzburgKazhdan
