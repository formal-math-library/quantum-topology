/-
The signs of the closed discs glued from the operators of a chord, in both orders.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.MovedEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OppositeNecks

/-!
# Coherent operators at necks

Coherent operators of a chord are glued with the sign one.  In the other order the cocapping
operator is glued to the capping operator, turned about.  For this the equations of the capping
operator must not read the origin, so they are moved up by little.

## Main definitions

* `KnotContact.EndOperator.raised C ε`: the operator with its equations moved up by `ε`.

## Main results

* `KnotContact.AreCoherent.eventually_hasGluedSign`: the sign of coherent operators.
* `KnotContact.AreCoherent.exists_raised`: the sign in the other order.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

namespace EndOperator

variable {C C' D : EndOperator} {r : Vec} {R ε : ℝ} {κ : ℤˣ}

/-- The equations of the operator read their values at points that are moved up by `ε`. -/
def raised (C : EndOperator) (ε : ℝ) : EndOperator :=
  (C.frame, C.potential, ⟨C.index, fun i ξ => C.forms i fun z => ξ (z + ε * Complex.I)⟩)

/-- Raised equations do not read the origin. -/
theorem IsCap.forms_raised_mem (h : C.IsCap r) (hε : 0 < ε) (i : Fin (C.raised ε).index) :
    (C.raised ε).forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ) := by
  obtain ⟨N, z, l, hz, h1⟩ := mem_discForms_iff.1 (h.isFramed.2.2.2.2.1 i)
  have h2 : (C.raised ε).forms i = ∑ k, fun ξ : ℂ → Vec => l k (ξ (z k + ε * Complex.I)) := by
    funext ξ
    rw [Finset.sum_apply]
    exact h1 _
  rw [h2]
  refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨_, ?_, l k, rfl⟩
  have h3 : 0 < (z k + ε * Complex.I).im := by simpa using add_pos_of_nonneg_of_pos (hz k) hε
  exact mem_puncturedHalf_zero.2 ⟨h3.le, fun h4 => by simp [h4] at h3⟩

/-- **Raised equations** have the same sign, if they are raised by little. -/
theorem IsCap.exists_raised (h : C.IsCap r) :
    ∃ ε > 0, (C.raised ε).IsCap r ∧ (C.raised ε).toProblem.HasSign C r 1 := by
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_hasSign_of_isClose
  obtain ⟨δ₂, hδ₂, h2⟩ := h.exists_hasSign_of_moved
  obtain ⟨δ, hδ⟩ := nonempty_Ioo.2 (lt_min hδ₁ hδ₂)
  obtain ⟨N, A, M, η, hη, h1⟩ := h1 δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hclose : IsClose {-Complex.I} univ η C.frame C.frame C.potential C.potential := by
    refine ⟨fun s _ => ?_, fun s _ => ?_, fun z _ => ?_⟩ <;> simpa using hη.le
  obtain ⟨h3, h4, h5⟩ := h1 C.frame C.potential h.isFramed.isComparable.isOver hclose
  obtain ⟨A', h2⟩ := h2 δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N A M
  obtain ⟨ε, hε, h2⟩ := h2 C.toProblem 1 h3 (fun j => j.elim0) h5 h4
  obtain ⟨-, h6, h7⟩ := h2 (fun z => z + ε * Complex.I) fun z hz _ => by
    refine ⟨?_, ?_⟩
    · simpa [upperHalf] using add_nonneg (show 0 ≤ z.im from hz) hε.le
    · simp [abs_of_pos hε]
  exact ⟨ε, hε, ⟨⟨h6.isOver.1, h6.isOver.2, h6.isOver.3, h6.isFramed⟩, h.exists_isStatic,
    h.hasIndex⟩, h7⟩

/-- The first operator at a neck may be replaced by one with the same coefficients, if its equations
have the sign one. -/
theorem HasGluedSign.congr (hκ : C.HasGluedSign C' r R κ) (hC : C.IsCap r) (hD : D.IsCap r)
    (hF : D.frame = C.frame) (hB : D.potential = C.potential) (h : D.toProblem.HasSign C r 1) :
    D.HasGluedSign C' r R κ := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨S⟩⟩ := hC.exists_realisation
  obtain ⟨W', E', _, _, _, _, _, _, ⟨S'⟩⟩ := hD.exists_realisation
  have hover {A B : EndOperator} {Z : EndProblem} (h : Z.IsOver A) (hF : A.frame = B.frame)
      (hB : A.potential = B.potential) : Z.IsOver B := by
    obtain ⟨ρ, hρ⟩ := h.eq_top
    exact ⟨h.1, h.2, h.3, ρ, hF ▸ hB ▸ hρ⟩
  have h1 : C.toProblem.HasSign D r 1 := by
    have h2 := (EndProblem.hasSign_self S hC.isFramed).trans S hC.isFramed hD.isFramed
      (hover hD.isFramed.isComparable.isOver hF hB) hC.isFramed.isComparable.isOver
      hC.isFramed.isComparable.isFramed h
    rwa [mul_one] at h2
  obtain ⟨δ₀, hδ₀, h0⟩ := hκ
  refine ⟨δ₀, hδ₀, fun δ hδ N A M => ?_⟩
  obtain ⟨Λ, η, hη, h0⟩ := h0 δ hδ N A M
  refine ⟨Λ, η, hη, fun φ Z σ lam ρ F B hφ hφN hZ hu hs hi hp hc hst => ?_⟩
  have h2 := hs.trans S' hD.isFramed hC.isFramed
    (hover hC.isFramed.isComparable.isOver hF.symm hB.symm) hZ.isOver hZ.isFramed h1
  rw [mul_one] at h2
  exact h0 φ Z σ lam ρ F B hφ hφN ⟨hover hZ.isOver hF hB, hZ.isFramed, h2.1, hZ.image_far⟩ hu h2 hi
    hp (hF ▸ hB ▸ hc) hst

end EndOperator

namespace DiscProblem

variable {P : DiscProblem} {k : ℤ} {top D : EndOperator} {E : Fin P.arity → EndOperator}
  {v : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {σ : ℤˣ} {i : Fin P.arity}

/-- The ends of a disc do not depend on the equations of the operators there. -/
theorem HasEnds.update (h : P.HasEnds top E) (hF : D.frame = (E i).frame)
    (hB : D.potential = (E i).potential) : P.HasEnds top (Function.update E i D) := by
  refine ⟨h.1, h.2, h.3, fun j => ?_, h.5⟩
  obtain rfl | hj := eq_or_ne j i
  · have h1 := h.hasEnd j
    simpa only [Function.update_self, HasEnd, EndOperator.IsStatic, hF, hB] using h1
  · rw [Function.update_of_ne hj]
    exact h.hasEnd j

/-- **The sign of a disc** is the same with an operator of sign one at a puncture. -/
theorem HasSign.update (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hE : ∀ j, (E j).IsCap (v j)) (hends : P.HasEnds top E) (hQ : P.IsFramedBy Q)
    (h : P.HasSign top E Q σ) (hD : D.toProblem.IsComparable (E i) (v i))
    (hs : D.toProblem.HasSign (E i) (v i) 1) : P.HasSign top (Function.update E i D) Q σ := by
  refine (hasSign_iff_filled Q σ).2 ?_
  have h1 := h.filled hP htop hE hends hQ (Z := fun j => (Function.update E i D j).toProblem)
    (τ := fun _ => 1) fun j => ?_
  · simpa using h1
  obtain rfl | hj := eq_or_ne j i
  · simpa using ⟨hD, ⟨0, rfl⟩, hs⟩
  · obtain ⟨W, E', _, _, _, _, _, _, ⟨S⟩⟩ := (hE j).exists_realisation
    simpa only [Function.update_of_ne hj] using
      ⟨(hE j).isFramed.isComparable, ⟨0, rfl⟩, EndProblem.hasSign_self S (hE j).isFramed⟩

end DiscProblem

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {c : LinkChord K p}
  {C C' : EndOperator}

/-- **Coherent operators** are glued with the sign one, at each large radius. -/
theorem AreCoherent.eventually_hasGluedSign (h : AreCoherent J c C C')
    (hK : HasMorseLinkChords K p) (hC : IsCapping J c C) (hC' : IsCocapping J c C') :
    ∀ᶠ R in atTop, C.HasGluedSign C' (c.radial J) R 1 := by
  obtain ⟨ρ, Θ, hN⟩ := hC.exists_isNeck hK hC'
  exact hN.mono fun R hR => h.hasGluedSign hR

/-- **Coherent operators in the other order**: the cocapping operator is glued to the capping
operator with raised equations, which has the same signs at punctures. -/
theorem AreCoherent.exists_raised (h : AreCoherent J c C C')
    (hK : HasMorseLinkChords K p) (hC : IsCapping J c C) (hC' : IsCocapping J c C') :
    ∃ D : EndOperator, D.IsCap (c.radial J) ∧ D.frame = C.frame ∧ D.potential = C.potential ∧
      D.index = C.index ∧ (∀ i, D.forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ)) ∧
      (∀ᶠ R in atTop, C'.HasGluedSign D (c.radial J) R (-(-1) ^ C.index)) ∧
      ∀ {P : DiscProblem} {k : ℤ} {top : EndOperator} {E : Fin P.arity → EndOperator}
        {v : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {σ : ℤˣ} {i : Fin P.arity},
        P.HasIndex k → top.IsCap P.radial → (∀ j, (E j).IsCap (v j)) → P.HasEnds top E →
          P.IsFramedBy Q → E i = C → P.HasSign top E Q σ →
            P.HasEnds top (Function.update E i D) ∧ P.HasSign top (Function.update E i D) Q σ := by
  have hc := hC.isCap hK
  obtain ⟨ε, hε, hD, hs⟩ := hc.exists_raised
  have hf := hc.forms_raised_mem hε
  obtain ⟨R₀, ho⟩ := hC.exists_isOpposite hC'
  have ho' : (C.raised ε).IsOpposite C' R₀ := ⟨ho.1, ho.2, ho.3, ho.4, ho.5⟩
  refine ⟨C.raised ε, hD, rfl, rfl, rfl, hf, ?_, fun {P k top E v n Q σ i} hP ht hE he hQ hi hσ =>
    ?_⟩
  · obtain ⟨ρ, Θ, h1⟩ := ho'.exists_isNeck hD (hC'.isCap hK) hC'.2.2.2.2 (hC.index_add hC')
    obtain ⟨ρ', Θ', h2⟩ := ho'.symm.exists_isNeck (hC'.isCap hK) hD hf
      ((add_comm _ _).trans (hC.index_add hC'))
    obtain ⟨R, h3, h4⟩ := (h1.and (h.eventually_hasGluedSign hK hC hC')).exists
    filter_upwards [h2] with R' h5
    have h6 := (h4.congr hc hD rfl rfl hs).symm h3 h5
    rwa [mul_one] at h6
  · subst hi
    have hv : ∀ j, (E j).IsCap (Function.update v i (c.radial J) j) := fun j => by
      obtain rfl | hj := eq_or_ne j i
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hE j
    have hsi := hD.isFramed.isComparable
    refine ⟨he.update rfl rfl, hσ.update hP ht hv he hQ (i := i) ?_ ?_⟩ <;>
      rw [Function.update_self]
    · exact ⟨⟨hsi.1.1, hsi.1.2, hsi.1.3, hsi.1.4⟩, hsi.2, hs.1, hsi.4⟩
    · exact hs

end KnotContact

end
