/-
The values of the cylinder over two slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimedSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.CylinderValue

/-!
# The cylinder over two slices

The cylinder over two slices is the disjoint union of two cylinders.  So its values are the products
of those of the slices, up to numbers that depend on the degrees.

## Main result

* `FurtherProofs.InstantonKnot.Values.exists_value_eq_of_slices`
-/

open scoped Manifold ContDiff
open Set Manifold Function Module
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {L : Y → Matrix (Fin 2) (Fin 2) ℂ}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {b : ℝ}

/-- **The cylinder over two slices** pairs the classes of each slice with the forms on it. -/
theorem Values.exists_value_eq_of_slices (F : Values) [CompactSpace Y] [T2Space Y]
    (hT : T.IsOriented (realLine.prod o)) (hL : IsLineField (𝓡 3) L) {A P : FloerSlice}
    {a : ∀ i, (Sum.elim (fun _ : Unit => A) (fun _ : Unit => P) i).Space → Y} (ha : IsDivision o a)
    (hN : ∀ i, (Sum.elim (fun _ : Unit => A) (fun _ : Unit => P) i).bundle.IsOfLine
      fun y => L (a i y)) (hb : 0 ≤ b)
    {X : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)
      (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)} {c S}
    (hX : X.IsLined T (fun p => L p.2) univ (fun i p => (p.1 - b, a i p.2))
      (fun i p => (p.1 + b, a i p.2)) c S) :
    ∃ σ : (Unit ⊕ Unit → ZMod 2) → (Unit ⊕ Unit → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
        F.value X x ξ = σ p q * ∏ i, ξ i (x i) := by
  obtain ⟨e, e', he, hin, hout⟩ := (isTimed_refl o b).exists_isLineSpace hb ha ha hT
    (P := fun p => L p.2) ⟨fun a b => (hL.contMDiff a b).comp contMDiff_snd,
      fun p => hL.exists_projectsOnto p.2⟩ (L := L) (fun _ _ => rfl) hN hN
  have hin (i) : ⇑(e i) = fun p => (p.1 - b, a i p.2) := funext (hin i)
  have hout (i) : ⇑(e' i) = fun p => (p.1 + b, a i p.2) := funext (hout i)
  let U (i) : Set (ℝ × Y) := univ ×ˢ range (a i)
  have hU (i) : IsOpen (U i) := isOpen_univ.prod (ha.isLocalDiffeomorph i).isOpenMap.isOpen_range
  have h0 (i) : (U i).Nonempty := by
    have : Nonempty (Sum.elim (fun _ : Unit => A) (fun _ : Unit => P) i).Space := inferInstance
    exact this.elim fun y => ⟨(0, a i y), mem_univ _, mem_range_self y⟩
  have hin' (i) : (e i).target ⊆ U i := fun x hx => by
    rw [← (e i).right_inv hx, hin]
    exact ⟨mem_univ _, mem_range_self _⟩
  have hout' (i) : (e' i).target ⊆ U i := fun x hx => by
    rw [← (e' i).right_inv hx, hout]
    exact ⟨mem_univ _, mem_range_self _⟩
  have hcut : IsLineCut T (fun p => L p.2) e e'
      (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (noSlice k).Space) (ℝ × Y))
      (U (.inl ())) (U (.inr ())) :=
    { he with
      isCut :=
        { isOpen_left := hU _
          isOpen_right := hU _
          disjoint := disjoint_left.2 fun p hp hp' => by
            obtain ⟨-, x, hx⟩ := hp
            obtain ⟨-, y, hy⟩ := hp'
            simpa using congrArg Sigma.fst
              (@ha.bijective.1 ⟨.inl (), x⟩ ⟨.inr (), y⟩ (hx.trans hy.symm))
          compl_eq := by
            have h1 : U (.inl ()) ∪ U (.inr ()) = univ := eq_univ_of_forall fun p => by
              obtain ⟨⟨i | i, y⟩, hy⟩ := ha.bijective.surjective p.2
              exacts [.inl ⟨mem_univ _, y, hy⟩, .inr ⟨mem_univ _, y, hy⟩]
            rw [h1]
            simp
          source_eq := nofun
          source_eq' := nofun
          mem_left := nofun
          mem_right := nofun
          mem_right' := nofun
          mem_left' := nofun }
      nonempty_left := h0 _
      nonempty_right := h0 _
      isLineMark := nofun
      disjoint_neck := by
        rintro (k | i) (k' | j) hij
        exacts [k.elim, k.elim, k'.elim, he.disjoint (ne_of_apply_ne _ hij)]
      incoming_inl := fun i => hin' (.inl i)
      incoming_inr := fun i => hin' (.inr i)
      outgoing_inl := fun i => hout' (.inl i)
      outgoing_inr := fun i => hout' (.inr i) }
  obtain ⟨-, X₁, X₂, _, _, _, _, -, a₁, a₂, -, S₁, S₂, -, -, hX₁, hX₂⟩ := hcut.exists_isComposite
  have hX₁ := hX₁.reindex (Equiv.sumEmpty Unit Empty).symm (Equiv.sumEmpty Unit Empty).symm
  have hX₂ := hX₂.reindex (Equiv.sumEmpty Unit Empty).symm (Equiv.sumEmpty Unit Empty).symm
  obtain ⟨σ, hσ, hσ'⟩ := hcut.exists_value_union F (X := X) (a := c) (S := S)
    (by rw [funext hin, funext hout]; exact hX) hX₁ hX₂
  have h3 (i) {Z : Bordism (fun _ : Unit => Sum.elim (fun _ : Unit => A) (fun _ : Unit => P) i)
      fun _ : Unit => Sum.elim (fun _ : Unit => A) (fun _ : Unit => P) i} {a S}
      (hZ : Z.IsLined T (fun p => L p.2) (U i) (fun _ => e i) (fun _ => e' i) a S) :=
    F.exists_value_eq_of_slice hT (ha.isLocalDiffeomorph i) (ha.preserves i)
      (ha.bijective.1.comp sigma_mk_injective) (hN i) hb (X := Z) (c := a) (S := S) (by
        rw [← hin, ← hout]
        exact hZ)
  obtain ⟨u, hu, hu'⟩ := h3 (.inl ()) hX₁
  obtain ⟨v, hv, hv'⟩ := h3 (.inr ()) hX₂
  refine ⟨fun p q => σ p q * (u * v), fun p q => mul_ne_zero (hσ p q) (mul_ne_zero hu hv),
    fun x ξ p q hx hξ => ?_⟩
  have h4 {s y z : ℂ} : s * (u * y) * (v * z) = s * (u * v) * (y * z) := by ring
  have h5 : ∏ i, ξ i (x i) = ξ (.inl ()) (x (.inl ())) * ξ (.inr ()) (x (.inr ())) :=
    (Fintype.prod_sum_type fun i => ξ i (x i)).trans
      (congrArg₂ (· * ·) (Fintype.prod_unique _) (Fintype.prod_unique _))
  exact (hσ' x ξ p q hx hξ).trans ((congrArg₂ (σ p q * · * ·) (hu' _ _) (hv' _ _)).trans
    (h4.trans (congrArg _ h5.symm)))

end FurtherProofs.InstantonKnot
