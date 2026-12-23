/-
Numbers modulo two of solutions on four-orbifolds which are glued or cut.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Seen

/-!
# Numbers modulo two of glued orbifolds

The numbers modulo two of the solutions on a four-orbifold with ends and a bundle are evaluated on
cycles at the incoming ends and cocycles at the outgoing ends.  A cylinder sees homology.  If two
four-orbifolds are glued along a neck with one generator, then the result sees what both parts see.
A four-orbifold with an exact slice in its middle sees nothing.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.SeesModTwo`

## Main results

* `FurtherProofs.Orbifold.seesModTwo_cylinder`: cylinders.
* `FurtherProofs.Orbifold.IsMarkedCut.seesModTwo_glued`: **gluing**.
* `FurtherProofs.Orbifold.IsMarkedSpace.not_seesModTwo`: **exact slices**.
-/

open scoped Manifold Quaternion
open Function Matrix Set

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism SliceType InstantonKnot.Join

section

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice}

/-- On the four-orbifold with the bundle `F` and the ends `e` and `e'` the numbers modulo two of
solutions do not vanish on the cycles `a` and the cocycles `φ`. -/
def QuaternionBundle.SeesModTwo (F : QuaternionBundle T) (e : ∀ i, ℝ × (datum (N i)).Slice → M)
    (e' : ∀ k, ℝ × (datum (N' k)).Slice → M)
    (m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a : ∀ i, (N i).Generator → ZMod 2)
    (φ : ∀ k, (N' k).Generator → ZMod 2) : Prop :=
  ∃ (X : Bordism N N') (j : OpenPartialHomeomorph X.Space M) (S : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
    X.IsPart F univ e e' m m' j S ∧ X.IsSeenModTwo a φ

theorem Bordism.IsPart.seesModTwo_iff {F : QuaternionBundle T}
    {e : ∀ i, ℝ × (datum (N i)).Slice → M} {e' : ∀ k, ℝ × (datum (N' k)).Slice → M} {m m'}
    {X : Bordism N N'} {j S} (h : X.IsPart F univ e e' m m' j S)
    {a : ∀ i, (N i).Generator → ZMod 2} {φ : ∀ k, (N' k).Generator → ZMod 2}
    (ha : ∀ i, (N i).IsCycle (a i)) (hφ : ∀ k, (N' k).IsCocycle (φ k)) :
    F.SeesModTwo e e' m m' a φ ↔ X.IsSeenModTwo a φ := by
  refine ⟨fun ⟨X', j', S', h', h1⟩ => ?_, fun h1 => ⟨X, j, S, h, h1⟩⟩
  obtain ⟨S₁, h2⟩ := h.isIsomorphism h'
  exact (h2.isSeenModTwo_iff ha hφ).2 h1

/-- The ends may be numbered in another way. -/
theorem QuaternionBundle.SeesModTwo.of_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ']
    [DecidableEq ι'] [DecidableEq κ'] (f : ι' ≃ ι) (f' : κ' ≃ κ) {F : QuaternionBundle T}
    {N : ι' → ModTwoSlice} {N' : κ' → ModTwoSlice} {e : ∀ i, ℝ × (datum (N i)).Slice → M}
    {e' : ∀ k, ℝ × (datum (N' k)).Slice → M} {m m'} {a : ∀ i, (N i).Generator → ZMod 2}
    {φ : ∀ k, (N' k).Generator → ZMod 2} (ha : ∀ i, (N i).IsCycle (a i))
    (hφ : ∀ k, (N' k).IsCocycle (φ k))
    (h : F.SeesModTwo (fun i => e (f.symm i)) (fun k => e' (f'.symm k)) (fun i => m (f.symm i))
      (fun k => m' (f'.symm k)) (fun i => a (f.symm i)) fun k => φ (f'.symm k)) :
    F.SeesModTwo e e' m m' a φ := by
  have key {g : ι' → ι'} {g' : κ' → κ'} (hg : ∀ i, g i = i) (hg' : ∀ k, g' k = k)
      (h : F.SeesModTwo (fun i => e (g i)) (fun k => e' (g' k)) (fun i => m (g i))
        (fun k => m' (g' k)) (fun i => a (g i)) fun k => φ (g' k)) :
      F.SeesModTwo e e' m m' a φ := by
    obtain rfl : g = id := funext hg
    obtain rfl : g' = id := funext hg'
    exact h
  obtain ⟨X, j, S, hX, hs⟩ := h
  exact key f.symm_apply_apply f'.symm_apply_apply ⟨_, j, S, hX.reindex f f',
    (isSeenModTwo_reindex f f' (fun i => ha (f.symm i)) fun k => hφ (f'.symm k)).2 hs⟩

end

/-- **Cylinders** see homology. -/
theorem seesModTwo_cylinder {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι]
    {N : ι → ModTwoSlice} {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
    {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {y : ∀ i, (datum (N i)).Slice → Y}
    {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hy : IsDivision N F y m) {b : ℝ}
    (hb : 0 ≤ b) {a φ : ∀ i, (N i).Generator → ZMod 2} (ha : ∀ i, (N i).IsCycle (a i))
    (hφ : ∀ i, (N i).IsCocycle (φ i)) (h : a default ⬝ᵥ φ default ≠ 0) :
    F.cylinder.SeesModTwo (fun i p => (p.1 - b, y i p.2)) (fun i p => (p.1 + b, y i p.2))
      (fun i p => m i p.2) (fun i p => m i p.2) a φ := by
  obtain ⟨A, rfl⟩ : ∃ A : ModTwoSlice, N = fun _ => A :=
    ⟨N default, funext fun i => congrArg N (Unique.eq_default i)⟩
  have h0 {β : Type} (g : ι → β) : ∃ x, g = fun _ => x :=
    ⟨g default, funext fun i => congrArg g (Unique.eq_default i)⟩
  obtain ⟨a, rfl⟩ := h0 a
  obtain ⟨φ, rfl⟩ := h0 φ
  obtain ⟨y, rfl⟩ := h0 y
  obtain ⟨m, rfl⟩ := h0 m
  have := A.connectedSpace
  obtain ⟨X, hX⟩ := exists_isCylinder A A.datum.hasIndexStep
  obtain ⟨c, hc, hcs, hcm⟩ := exists_piece (S := univ) (s := 0)
    (MetricBundle.AgreesAlong.refl F.cylinder.toMetricBundle) (N := A) (hy.isCoveredAt default)
    (hy.map_mul default) (hy.bijective.1.comp (sigma_mk_injective (i := default))) isOpen_univ
    fun _ _ _ => mem_univ _
  replace hc (p) : c p = (p.1, y p.2) :=
    (hc p).trans (congrArg (fun t => (t, y p.2)) (add_zero p.1))
  obtain ⟨j, S, hj⟩ := hcm.exists_isPart hcs hb hX
  let f : ι ≃ Unit := .ofUnique ι Unit
  refine ⟨X.reindex f f, j, S, (hj.reindex f f).congr ?_ (fun _ p _ => hc _) (fun _ p _ => hc _)
    (fun _ _ => rfl) fun _ _ => rfl, (isSeenModTwo_reindex f f (fun _ => ha default)
      fun _ => hφ default).2 (hX.isSeenModTwo (ha default) (hφ default) h)⟩
  rw [← c.image_source_eq_target, hcs]
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨⟨i, x⟩, hx⟩ := hy.bijective.2 z.2
  exact ⟨(z.1, x), mem_univ _, (hc _).trans (Prod.ext rfl hx)⟩

section Gluing

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁]
  [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
  {N₁ : ι₁ → ModTwoSlice} {N₂ : ι₂ → ModTwoSlice} {N₁' : κ₁ → ModTwoSlice}
  {N₂' : κ₂ → ModTwoSlice} {K : ModTwoSlice} {M₁ M₂ M : Type} [TopologicalSpace M₁] [T2Space M₁]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁] [TopologicalSpace M₂] [T2Space M₂]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂] [TopologicalSpace M] [T2Space M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁ 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂ 4} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F : QuaternionBundle T}
  {e₁ : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ noSlice i)).Slice) M₁}
  {e₁' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' noSlice k)).Slice) M₁}
  {e₂ : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim noSlice N₂ i)).Slice) M₂}
  {e₂' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim noSlice N₂' k)).Slice) M₂}
  {m₁ m₁' m₂ m₂'} {c₁ : OpenPartialHomeomorph (ℝ × (datum K).Slice) M₁}
  {c₂ : OpenPartialHomeomorph (ℝ × (datum K).Slice) M₂} {n} {U₁ V₁ : Set M₁} {U₂ V₂ : Set M₂}

/-- **Two four-orbifolds are glued** along a neck with one generator.  If both see their cycles and
cocycles, then the result sees all of them. -/
theorem IsMarkedCut.seesModTwo_glued {j₁ : OpenPartialHomeomorph M₁ M}
    {j₂ : OpenPartialHomeomorph M₂ M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M} {m m'}
    (h : IsMarkedCut F e e' m m' (fun _ : Unit => c₁.trans j₁) (fun _ => n) (j₁ '' U₁) (j₂ '' V₂))
    (h₁ : IsMarkedCut F₁ e₁ e₁' m₁ m₁' (fun _ : Unit => c₁) (fun _ => n) U₁ V₁)
    (h₂ : IsMarkedCut F₂ e₂ e₂' m₂ m₂' (fun _ : Unit => c₂) (fun _ => n) U₂ V₂)
    (hj₁ : j₁.source = U₁ ∪ c₁.target) (hj₂ : j₂.source = V₂ ∪ c₂.target)
    (hF₁ : F₁.AgreesAlong F.toMetricBundle j₁) (hF₂ : F₂.AgreesAlong F.toMetricBundle j₂)
    (hj : ∀ p ∈ c₁.source, j₁ (c₁ p) = j₂ (c₂ p))
    -- the ends of the result
    (he₁ : ∀ i p, j₁ (e₁ (.inl i) p) = e (.inl i) p ∧ m₁ (.inl i) p = m (.inl i) p)
    (he₂ : ∀ i p, j₂ (e₂ (.inr i) p) = e (.inr i) p ∧ m₂ (.inr i) p = m (.inr i) p)
    (he₁' : ∀ k p, j₁ (e₁' (.inl k) p) = e' (.inl k) p ∧ m₁' (.inl k) p = m' (.inl k) p)
    (he₂' : ∀ k p, j₂ (e₂' (.inr k) p) = e' (.inr k) p ∧ m₂' (.inr k) p = m' (.inr k) p)
    (hK : Nat.card K.Generator = 1) {a₁ : ∀ i, (N₁ i).Generator → ZMod 2}
    {a₂ : ∀ i, (N₂ i).Generator → ZMod 2} {φ₁ : ∀ k, (N₁' k).Generator → ZMod 2}
    {φ₂ : ∀ k, (N₂' k).Generator → ZMod 2} (ha₁ : ∀ i, (N₁ i).IsCycle (a₁ i))
    (ha₂ : ∀ i, (N₂ i).IsCycle (a₂ i)) (hφ₁ : ∀ k, (N₁' k).IsCocycle (φ₁ k))
    (hφ₂ : ∀ k, (N₂' k).IsCocycle (φ₂ k))
    (s₁ : F₁.SeesModTwo (fun i => e₁ i) (fun k => e₁' k) m₁ m₁' (Sum.rec a₁ isEmptyElim)
      (Sum.rec φ₁ isEmptyElim))
    (s₂ : F₂.SeesModTwo (fun i => e₂ i) (fun k => e₂' k) m₂ m₂' (Sum.rec isEmptyElim a₂)
      (Sum.rec isEmptyElim φ₂)) :
    F.SeesModTwo (fun i => e i) (fun k => e' k) m m' (Sum.rec a₁ a₂) (Sum.rec φ₁ φ₂) := by
  obtain ⟨X₁, L₁, R₁, _, _, _, _, x₁, l₁, r₁, S₁, A₁, B₁, hX₁, hx₁, hl₁, -⟩ := h₁.exists_isComposite
  obtain ⟨X₂, L₂, R₂, _, _, _, _, x₂, l₂, r₂, S₂, A₂, B₂, hX₂, hx₂, -, hr₂⟩ := h₂.exists_isComposite
  obtain ⟨X, L, R, _, _, _, _, x, l, r, S, A, B, hX, hx, hl, hr⟩ := h.exists_isComposite
  have hL := ((hX₁.isSeenModTwo_iff (a₂ := isEmptyElim) (φ₂ := isEmptyElim) ha₁ isEmptyElim hφ₁
    isEmptyElim hK).1 ((hx₁.seesModTwo_iff (Sum.rec ha₁ fun i => i.elim)
      (Sum.rec hφ₁ fun k => k.elim)).1 s₁)).1
  have hR := ((hX₂.isSeenModTwo_iff (a₁ := isEmptyElim) (φ₁ := isEmptyElim) isEmptyElim ha₂
    isEmptyElim hφ₂ hK).1 ((hx₂.seesModTwo_iff (Sum.rec (fun i => i.elim) ha₂)
      (Sum.rec (fun k => k.elim) hφ₂)).1 s₂)).2
  have h1 := hl₁.trans (F' := F) hF₁.isPositive (fun _ _ _ => rfl) hF₁.isCovered
    (subset_union_left.trans hj₁.ge)
  have h2 := hr₂.trans (F' := F) hF₂.isPositive (fun _ _ _ => rfl) hF₂.isCovered
    (subset_union_left.trans hj₂.ge)
  obtain ⟨_, h3⟩ := hl.isIsomorphism (h1.congr rfl
    (Sum.rec (fun i p _ => (he₁ i p).1) fun i => i.elim)
    (Sum.rec (fun k p _ => (he₁' k p).1) fun _ _ _ => rfl)
    (Sum.rec (fun i p => (he₁ i p).2) fun i => i.elim)
    (Sum.rec (fun k p => (he₁' k p).2) fun _ _ => rfl))
  have h0 (p : ℝ × (datum K).Slice) (hp : p.1 < -1) :
      j₂ (earlyEnd c₂ p) = earlyEnd (c₁.trans j₁) p := by
    refine (hj _ ?_).symm
    rw [h₁.isCut.source_eq ()]
    have h4 : (0 : ℝ) < (1 - p.1)⁻¹ := inv_pos.2 (by linarith)
    exact ⟨⟨neg_one_lt_zero.trans h4, inv_lt_one_of_one_lt₀ (by linarith)⟩, mem_univ _⟩
  obtain ⟨_, h4⟩ := hr.isIsomorphism (h2.congr rfl
    (Sum.rec (fun i p _ => (he₂ i p).1) fun _ => h0)
    (Sum.rec (fun k p _ => (he₂' k p).1) fun i => i.elim)
    (Sum.rec (fun i p => (he₂ i p).2) fun _ _ => rfl)
    (Sum.rec (fun k p => (he₂' k p).2) fun i => i.elim))
  exact ⟨X, x, S, hx, (hX.isSeenModTwo_iff ha₁ ha₂ hφ₁ hφ₂ hK).2
    ⟨(h3.isSeenModTwo_iff (Sum.rec ha₁ fun i => i.elim)
      (Sum.rec hφ₁ fun _ => K.isCocycle_of_card hK _)).2 hL, (h4.isSeenModTwo_iff
        (Sum.rec ha₂ fun _ => K.isCycle_of_card hK _) (Sum.rec hφ₂ fun k => k.elim)).2 hR⟩⟩

end Gluing

section Exact

variable {M : Type} [TopologicalSpace M] [T2Space M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {K : ModTwoSlice}
  {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M} {n} {U V : Set M}

/-- An exact slice divides the four-orbifold, and the ends on both sides are given. -/
private theorem not_seesModTwo_sum {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
    {N : ι₁ ⊕ ι₂ → ModTwoSlice} {N' : κ₁ ⊕ κ₂ → ModTwoSlice}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M} {m m'}
    (h : IsMarkedSpace F e e' m m') (hK : K.IsExact) (hc : IsMark F K c n)
    (hUV : IsCut (fun _ : Unit => c)
      (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M)
      U V)
    (h₁ : ∀ i, (e (.inl i)).target ⊆ U \ c.target) (h₂ : ∀ i, (e (.inr i)).target ⊆ V \ c.target)
    (h₁' : ∀ k, (e' (.inl k)).target ⊆ U \ c.target)
    (h₂' : ∀ k, (e' (.inr k)).target ⊆ V \ c.target)
    {a : ∀ i, (N i).Generator → ZMod 2} {φ : ∀ k, (N' k).Generator → ZMod 2}
    (ha : ∀ i, (N i).IsCycle (a i)) (hφ : ∀ k, (N' k).IsCocycle (φ k)) :
    ¬ F.SeesModTwo (fun i => e i) (fun k => e' k) m m' a φ := by
  obtain ⟨N₁, N₂, rfl⟩ : ∃ N₁ N₂, N = Sum.elim N₁ N₂ := ⟨_, _, (Sum.elim_comp_inl_inr N).symm⟩
  obtain ⟨N₁', N₂', rfl⟩ : ∃ N₁' N₂', N' = Sum.elim N₁' N₂' :=
    ⟨_, _, (Sum.elim_comp_inl_inr N').symm⟩
  have := K.connectedSpace
  obtain ⟨X, L, R, _, _, _, _, j, _, _, S, _, _, hX, hj, -, -⟩ :=
    (h.isMarkedCut hc hUV h₁ h₂ h₁' h₂').exists_isComposite
  rw [hj.seesModTwo_iff ha hφ]
  have h1 := hX.not_isSeenModTwo (fun i => ha (.inl i)) (fun i => ha (.inr i))
    (fun k => hφ (.inl k)) (fun k => hφ (.inr k)) hK
  have h2 : a = Sum.rec (fun i => a (.inl i)) fun i => a (.inr i) := by
    funext i
    cases i <;> rfl
  have h3 : φ = Sum.rec (fun k => φ (.inl k)) fun k => φ (.inr k) := by
    funext k
    cases k <;> rfl
  rwa [h2, h3]

/-- **An exact slice** in the middle of a four-orbifold: nothing is seen. -/
theorem IsMarkedSpace.not_seesModTwo {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M} {m m'}
    (h : IsMarkedSpace F e e' m m') (hK : K.IsExact) (hc : IsMark F K c n)
    (hUV : IsCut (fun _ : Unit => c)
      (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M)
      U V)
    (he : ∀ i, (e i).target ⊆ U \ c.target ∨ (e i).target ⊆ V \ c.target)
    (he' : ∀ k, (e' k).target ⊆ U \ c.target ∨ (e' k).target ⊆ V \ c.target)
    {a : ∀ i, (N i).Generator → ZMod 2} {φ : ∀ k, (N' k).Generator → ZMod 2}
    (ha : ∀ i, (N i).IsCycle (a i)) (hφ : ∀ k, (N' k).IsCocycle (φ k)) :
    ¬ F.SeesModTwo (fun i => e i) (fun k => e' k) m m' a φ := by
  classical
  let f := Equiv.sumCompl fun i => (e i).target ⊆ U \ c.target
  let f' := Equiv.sumCompl fun k => (e' k).target ⊆ U \ c.target
  rintro ⟨X, j, S, hX, hs⟩
  exact not_seesModTwo_sum (h.reindex f f') hK hc hUV (fun i => i.2)
    (fun i => (he i).resolve_left i.2) (fun k => k.2) (fun k => (he' k).resolve_left k.2)
    (fun i => ha (f i)) (fun k => hφ (f' k)) ⟨_, j, S, hX.reindex f f',
      (isSeenModTwo_reindex f f' ha hφ).2 hs⟩

end Exact

end FurtherProofs.Orbifold
