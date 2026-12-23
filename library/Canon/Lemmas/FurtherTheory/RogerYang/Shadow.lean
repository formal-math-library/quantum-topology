/-
The class of a link in the classical limit depends on its projection.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Flip

/-!
# Links over one system of curves

Let closed curves and arcs of a surface be in general position away from the punctures.  Two links
with vertical framing over them differ by crossing changes when their ends have one order at each
puncture, so they have one class in the classical limit.

## Main definition and result

* `FurtherTheory.RogerYang.IsGeneric V K`: general position away from the punctures.
* `FurtherTheory.RogerYang.IsLift.mk_eq`: the class does not depend on the heights.
-/

open scoped Manifold ContDiff
open Set Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {H H' : Fin n ⊕ Fin m → ℝ → ℝ}
  {r r' : ℝ}

/-- Away from the punctures the curves meet in finitely many points, and each of these is passed
exactly twice, in two directions. -/
structure IsGeneric (V : Set Sbar) (K : Fin n ⊕ Fin m → ℝ → Sbar) : Prop where
  finite : {x | x ∉ V ∧ ∃ κ κ', ∃ t ∈ coreDom (n := n) (m := m) κ,
    ∃ t' ∈ coreDom (n := n) (m := m) κ', K κ t = x ∧ K κ' t' = x ∧ ¬SameParam κ κ' t t'}.Finite
  transversal : ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
    K κ t = K κ' t' → ¬SameParam κ κ' t t' → K κ t ∉ V → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (K κ) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (K κ') t' (1 : ℝ) : EuclideanSpace ℝ (Fin 2))]
  double : ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
    K κ t = K κ' t' → ¬SameParam κ κ' t t' → K κ t ∉ V →
      ∀ κ'', ∀ t'' ∈ coreDom (n := n) (m := m) κ'', K κ'' t'' = K κ t →
        SameParam κ'' κ t'' t ∨ SameParam κ'' κ' t'' t'

/-- **The class of a link in the classical limit does not depend on the heights.** -/
theorem IsLift.mk_eq [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [SigmaCompactSpace Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (u : V → Rˣ) (hV : V.Finite)
    (hK : IsShadow V K) (hgen : IsGeneric V K) (h : IsLift K H r) (h' : IsLift K H' r')
    (hord : ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
      K κ t = K κ' t' → ¬SameParam κ κ' t t' → K κ t ∈ V → H κ t < H κ' t' → H' κ t < H' κ' t') :
    ClassicalLimit.mk o R u (h.link hK) = ClassicalLimit.mk o R u (h'.link hK) := by
  classical
  have key : ∀ S : Finset Sbar, (∀ x ∈ S, x ∉ V) → ∀ (H : Fin n ⊕ Fin m → ℝ → ℝ) (h : IsLift K H r),
      (∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
        K κ t = K κ' t' → ¬SameParam κ κ' t t' → K κ t ∉ S → H κ t < H κ' t' → H' κ t < H' κ' t') →
      ClassicalLimit.mk o R u (h.link hK) = ClassicalLimit.mk o R u (h'.link hK) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ H h hS
      rw [ClassicalLimit.mk, ClassicalLimit.mk, h.mk_eq_of_order hK h'
        fun κ κ' t ht t' ht' e hne => hS κ κ' t ht t' ht' e hne (Finset.notMem_empty _)]
    | insert x S hxS ih =>
      intro hSV H h hS
      have hSV' : ∀ y ∈ S, y ∉ V := fun y hy => hSV y (Finset.mem_insert_of_mem hy)
      by_cases hflip : ∃ κ κ', ∃ t ∈ coreDom (n := n) (m := m) κ,
          ∃ t' ∈ coreDom (n := n) (m := m) κ', K κ t = x ∧ K κ' t' = x ∧ ¬SameParam κ κ' t t' ∧
            H κ t < H κ' t' ∧ ¬H' κ t < H' κ' t'
      · obtain ⟨κ, κ', t, ht, t', ht', e, e', hne, hlt, hlt'⟩ := hflip
        have hx : x ∉ V := hSV x (Finset.mem_insert_self x S)
        have hne' : ¬SameParam κ' κ t' t := fun hs => hne hs.symm
        have honly : ∀ κ'', ∀ t'' ∈ coreDom (n := n) (m := m) κ'', K κ'' t'' = x →
            SameParam κ'' κ' t'' t' ∨ SameParam κ'' κ t'' t := fun κ'' t'' ht'' e'' =>
          hgen.double κ' κ t' ht' t ht (e'.trans e.symm) hne' (e'.symm ▸ hx) κ'' t'' ht''
            (e''.trans e'.symm)
        obtain ⟨H₁, h₁, heq, hlt₁, hsame⟩ := h.exists_flip o R u hV hK hx ht' ht e' e
          (hgen.transversal κ' κ t' ht' t ht (e'.trans e.symm) hne' (e'.symm ▸ hx)) honly hlt
        refine heq.trans (ih hSV' H₁ h₁ fun μ μ' τ hτ τ' hτ' eμ hμ hμS hμlt => ?_)
        by_cases hμx : K μ τ = x
        · rcases honly μ τ hτ hμx with a | a <;> rcases honly μ' τ' hτ' (eμ ▸ hμx) with b | b
          · exact absurd (a.trans b.symm) hμ
          · rw [h'.eq_of_sameParam a, h'.eq_of_sameParam b]
            refine (not_lt.1 hlt').lt_of_ne fun h0 => ?_
            have := h'.separated κ' κ t' ht' t ht (e'.trans e.symm) hne'
            rw [h0, sub_self, abs_zero] at this
            linarith [h'.pos]
          · rw [h₁.eq_of_sameParam a, h₁.eq_of_sameParam b] at hμlt
            exact absurd hμlt hlt₁.le.not_gt
          · exact absurd (a.trans b.symm) hμ
        · rw [hsame μ μ' τ hτ τ' hτ' eμ hμ hμx,
            hsame μ' μ τ' hτ' τ hτ eμ.symm (fun hs => hμ hs.symm) (eμ ▸ hμx)] at hμlt
          exact hS μ μ' τ hτ τ' hτ' eμ hμ (by simp [hμx, hμS]) hμlt
      · refine ih hSV' H h fun κ κ' t ht t' ht' e hne hxS' hlt => ?_
        by_cases hx : K κ t = x
        · by_contra hlt'
          exact hflip ⟨κ, κ', t, ht, t', ht', hx, e ▸ hx, hne, hlt, hlt'⟩
        · exact hS κ κ' t ht t' ht' e hne (by simp [hx, hxS']) hlt
  refine key hgen.finite.toFinset (fun x hx => ((Set.Finite.mem_toFinset _).1 hx).1) H h
    fun κ κ' t ht t' ht' e hne hD => hord κ κ' t ht t' ht' e hne ?_
  by_contra hx
  exact hD ((Set.Finite.mem_toFinset _).2 ⟨hx, κ, κ', t, ht, t', ht', rfl, e.symm, hne⟩)

end FurtherTheory.RogerYang
