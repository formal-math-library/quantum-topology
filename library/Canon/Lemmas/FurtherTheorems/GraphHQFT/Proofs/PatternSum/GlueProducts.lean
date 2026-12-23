/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Linear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Points

/-!
# Sums of products of weights on a region glued from two parts

If the weight of a region glued from two parts is a sum of products of weights of the parts, then so
is its state sum.  The products may depend on the colouring of the common triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Gluing.join`: functions on both parts put together.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Gluing.sum_products`: the state sum.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Gluing

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {P₀ P₁ P : Region X x}
  {φ : FundamentalGroup.Concat X x ≃* G} (g : Gluing P₀ P₁ P φ)

section Points

variable {g}

/-- The points of the first part on triangles of the region. -/
theorem exists_face_left (h₀ : P₀.IsProper) (h₁ : P₁.IsRegular) {j : P.Index}
    {p : stdSimplex ℝ (Fin 3)} {q : P₀.around.W} (hq : q ∈ P₀.carrier)
    (h : g.left.map q = P.face j p) :
    ∃ i p', P₀.face i p' = q ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ l, p' (σ l) = p l := by
  obtain ⟨i, -, hi⟩ | ⟨i, -, hi⟩ := g.face_cases j
  · exact ⟨i, p, (g.left.injOn hq (h₀.face_mem i p) (h.trans (hi p))).symm, .refl _, fun _ => rfl⟩
  · have hm := h₁.isProper.face_mem i p
    obtain ⟨c, p', rfl⟩ := g.exists_of_eq q hq _ hm (h.trans (hi p))
    exact ⟨_, p', rfl, h₁.exists_perm (g.right.injOn (h₁.isProper.face_mem (g.second c) p') hm
      ((g.face_eq c p').symm.trans (h.trans (hi p))))⟩

/-- The points of the second part on triangles of the region. -/
theorem exists_face_right (h₀ : P₀.IsRegular) (h₁ : P₁.IsProper) {j : P.Index}
    {p : stdSimplex ℝ (Fin 3)} {q : P₁.around.W} (hq : q ∈ P₁.carrier)
    (h : g.right.map q = P.face j p) :
    ∃ i p', P₁.face i p' = q ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ l, p' (σ l) = p l :=
  exists_face_left (g := g.symm h₁) h₁ h₀ hq h

end Points

section Join

variable {α : Type*} [Nonempty α] (f₀ : P₀.around.W → α) (f₁ : P₁.around.W → α)

open scoped Classical in
/-- **Functions on both parts put together**: on the common triangles it is the first one. -/
def join (w : P.around.W) : α :=
  if h : ∃ q ∈ P₀.carrier, g.left.map q = w then f₀ h.choose
  else if h : ∃ q ∈ P₁.carrier, g.right.map q = w then f₁ h.choose
  else Classical.arbitrary α

variable {f₀ f₁}

theorem join_left {q : P₀.around.W} (hq : q ∈ P₀.carrier) :
    g.join f₀ f₁ (g.left.map q) = f₀ q := by
  have h : ∃ q' ∈ P₀.carrier, g.left.map q' = g.left.map q := ⟨q, hq, rfl⟩
  rw [join, dif_pos h, g.left.injOn h.choose_spec.1 hq h.choose_spec.2]

theorem join_right (h₁ : P₁.IsProper) {q : P₁.around.W} (hq : q ∈ P₁.carrier)
    (h : ∀ c p, P₁.face (g.second c) p = q → f₀ (P₀.face (g.first c) p) = f₁ q) :
    g.join f₀ f₁ (g.right.map q) = f₁ q := by
  by_cases h' : ∃ q' ∈ P₀.carrier, g.left.map q' = g.right.map q
  · obtain ⟨q', hq', e⟩ := h'
    obtain ⟨c, p, rfl⟩ := g.exists_of_eq q' hq' q hq e
    rw [← e, g.join_left hq']
    exact h c p (g.right.injOn (h₁.face_mem _ p) hq ((g.face_eq c p).symm.trans e))
  · have h : ∃ q' ∈ P₁.carrier, g.right.map q' = g.right.map q := ⟨q, hq, rfl⟩
    rw [join, dif_neg h', dif_pos h, g.right.injOn h.choose_spec.1 hq h.choose_spec.2]

theorem join_congr {f₀' : P₀.around.W → α} {f₁' : P₁.around.W → α} {w : P.around.W}
    (h₀ : ∀ q ∈ P₀.carrier, g.left.map q = w → f₀ q = f₀' q)
    (h₁ : ∀ q ∈ P₁.carrier, g.right.map q = w → f₁ q = f₁' q) :
    g.join f₀ f₁ w = g.join f₀' f₁' w := by
  unfold join
  split_ifs with h h'
  exacts [h₀ _ h.choose_spec.1 h.choose_spec.2, h₁ _ h'.choose_spec.1 h'.choose_spec.2, rfl]

theorem join_comp {f : P.around.W → α} {w : P.around.W} (hw : w ∈ P.carrier) :
    g.join (f ∘ g.left.map) (f ∘ g.right.map) w = f w := by
  unfold join
  split_ifs with h h'
  · exact congrArg f h.choose_spec.2
  · exact congrArg f h'.choose_spec.2
  · obtain ⟨q, hq, e⟩ | ⟨q, hq, e⟩ := g.carrier_subset hw
    exacts [(h ⟨q, hq, e⟩).elim, (h' ⟨q, hq, e⟩).elim]

end Join

section Sum

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]
  {Y : Type} [TopologicalSpace Y] [Fintype g.Common] {tri : g.Common → C(stdSimplex ℝ (Fin 3), Y)}
  {d : g.Common → Fin 3 → G}

variable {ι : Colouring tri d R → Type*} [fι : ∀ c, Fintype (ι c)]
  {Φ₀ : ∀ c, ι c → (P₀.around.W → R.Label) → (P₀.around.W → ℕ) → k}
  {Φ₁ : ∀ c, ι c → (P₁.around.W → R.Label) → (P₁.around.W → ℕ) → k}
  (h₀ : P₀.IsRegular) (h₁ : P₁.IsRegular) (hΦ₀ : ∀ c n, P₀.IsWeight R (Φ₀ c n))
  (hΦ₁ : ∀ c n, P₁.IsWeight R (Φ₁ c n)) {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}
  (h : ∀ (c : Colouring tri d R) χ s,
    (∀ i m, χ (g.left.map (P₀.face (g.first i) (sideMiddlePoint m))) = c.label i m) →
      Ψ χ s = ∑ n, Φ₀ c n (χ ∘ g.left.map) (s ∘ g.left.map) *
        Φ₁ c n (χ ∘ g.right.map) (s ∘ g.right.map))

omit [Fintype g.Common] in
include h₀ h₁ hΦ₀ hΦ₁ h in
/-- The weight for labels on both parts with given labels and states on the common triangles. -/
theorem eq_sum_of_frozen {c : Colouring tri d R} {χ s μ r}
    (hz : P₀.frozen g.first c χ s ≠ (0 : k)) (hz' : P₁.frozen g.second c μ r ≠ (0 : k)) :
    Ψ (g.join χ μ) (g.join s r) = ∑ n, Φ₀ c n χ s * Φ₁ c n μ r := by
  have hf := of_not_not fun h => hz (if_neg h)
  have hf' := of_not_not fun h => hz' (if_neg h)
  have hc : ∀ i q, P₀.face i q ∈ P₀.carrier := h₀.isProper.face_mem
  have hc' : ∀ i q, P₁.face i q ∈ P₁.carrier := h₁.isProper.face_mem
  refine (h c _ _ fun i m => (g.join_left (hc _ _)).trans (hf.1 i m)).trans
    (Finset.sum_congr rfl fun n _ => congrArg₂ (· * ·)
      (hΦ₀ c n (fun i m => g.join_left (hc _ _)) fun i => g.join_left (hc _ _))
      (hΦ₁ c n (fun i m => g.join_right h₁.isProper (hc' _ _) fun j p e => ?_) fun i =>
        g.join_right h₁.isProper (hc' _ _) fun j p e => ?_))
  · obtain ⟨σ, hσ⟩ := h₁.exists_perm e
    rw [← e, eq_sideMiddlePoint_of_perm hσ rfl]
    exact (hf.1 j _).trans (hf'.1 j _).symm
  · obtain ⟨σ, hσ⟩ := h₁.exists_perm e
    rw [← e, eq_barycenter_of_perm hσ rfl]
    exact (hf.2 j).trans (hf'.2 j).symm

include h₀ h₁ hΦ₀ hΦ₁ h in
/-- **The state sum of a region glued from two regular parts**, for a weight that is a sum of
products whenever the labels on the common triangles are given. -/
theorem sum_products (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (htri : ∀ c c' q q', tri c q = tri c' q' ↔
      P₀.face (g.first c) q = P₀.face (g.first c') q')
    (hd : ∀ c m, P₀.IsSideDegree φ (g.first c) m (d c m)) (hΨ : P.IsWeight R Ψ) :
    P.sum φ R Ψ = ∑ c : Colouring tri d R, ∑ n, c.norm *
      (P₀.sum φ R (fun χ s => P₀.frozen g.first c χ s * Φ₀ c n χ s) *
        P₁.sum φ R fun χ s => P₁.frozen g.second c χ s * Φ₁ c n χ s) := by
  obtain ⟨T, hT⟩ := hP.exists_system φ
  obtain ⟨S₀, -⟩ := h₀.exists_system φ
  obtain ⟨S₁, -⟩ := h₁.exists_system φ
  have hj : (fun χ s => Ψ (g.join (χ ∘ g.left.map) (χ ∘ g.right.map))
      (g.join (s ∘ g.left.map) (s ∘ g.right.map))) = Ψ := funext₂ fun χ s =>
    hΨ (fun j m => g.join_comp (hP.isProper.face_mem j _))
      fun j => g.join_comp (hP.isProper.face_mem j _)
  have key := g.sum_nested h₀.isProper h₁.isProper hP hγ hc S₀ S₁ T hT htri
    (fun c m => hd c m (g.left.pull S₀ T hT)) (Ψ := fun χ s μ r => Ψ (g.join χ μ) (g.join s r))
    (fun μ r χ χ' s s' hχ hs => hΨ (fun j m => g.join_congr (fun q hq e => ?_) fun _ _ _ => rfl)
      fun j => g.join_congr (fun q hq e => ?_) fun _ _ _ => rfl)
    (fun χ s μ μ' r r' hμ hr => hΨ
      (fun j m => g.join_congr (fun _ _ _ => rfl) fun q hq e => ?_)
        fun j => g.join_congr (fun _ _ _ => rfl) fun q hq e => ?_)
    ((congrArg (P.IsWeight R) hj).mpr hΨ)
  · rw [hj] at key
    refine key.trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [← Finset.mul_sum]
    refine congrArg (c.norm * ·) ?_
    have e₁ : ∀ n, P₁.sum φ R (fun χ s => P₁.frozen g.second c χ s * Φ₁ c n χ s) =
        (g.right.pull S₁ T hT).value R fun χ s => P₁.frozen g.second c χ s * Φ₁ c n χ s := fun n =>
      sum_eq_value h₁ hγ hc _ ((hΦ₁ c n).frozen_mul g.second c)
    have e₀ : ∀ n, P₀.sum φ R (fun χ s => P₀.frozen g.first c χ s * Φ₀ c n χ s) =
        (g.left.pull S₀ T hT).value R fun χ s => P₀.frozen g.first c χ s * Φ₀ c n χ s := fun n =>
      sum_eq_value h₀ hγ hc _ ((hΦ₀ c n).frozen_mul g.first c)
    have h₂ : ∀ χ s, P₀.frozen g.first c χ s * ((g.right.pull S₁ T hT).value R fun μ r =>
        P₁.frozen g.second c μ r * Ψ (g.join χ μ) (g.join s r)) =
          ∑ n, P₁.sum φ R (fun χ s => P₁.frozen g.second c χ s * Φ₁ c n χ s) *
            (P₀.frozen g.first c χ s * Φ₀ c n χ s) := fun χ s => by
      by_cases hz : P₀.frozen g.first c χ s = (0 : k)
      · simp [hz]
      have h₃ : ∀ μ r, P₁.frozen g.second c μ r * Ψ (g.join χ μ) (g.join s r) =
          ∑ n, Φ₀ c n χ s * (P₁.frozen g.second c μ r * Φ₁ c n μ r) := fun μ r => by
        by_cases hz' : P₁.frozen g.second c μ r = (0 : k)
        · simp [hz']
        · rw [g.eq_sum_of_frozen h₀ h₁ hΦ₀ hΦ₁ h hz hz', Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
      have : ((g.right.pull S₁ T hT).value R fun μ r =>
          P₁.frozen g.second c μ r * Ψ (g.join χ μ) (g.join s r)) =
          ∑ n, Φ₀ c n χ s * (g.right.pull S₁ T hT).value R fun μ r =>
            P₁.frozen g.second c μ r * Φ₁ c n μ r :=
        (congrArg ((g.right.pull S₁ T hT).value R) (funext₂ h₃)).trans
          (systemSumWith_sum_mul _ _ _ _ _ _ _ Finset.univ (fun n => Φ₀ c n χ s) _)
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [e₁]; ring
    refine (congrArg ((g.left.pull S₀ T hT).value R) (funext₂ h₂)).trans ?_
    refine (systemSumWith_sum_mul _ _ _ _ _ _ _ Finset.univ _ _).trans
      (Finset.sum_congr rfl fun n _ => ?_)
    rw [e₀, mul_comm]
    rfl
  · obtain ⟨i, p, rfl, σ, hσ⟩ := exists_face_left h₀.isProper h₁ hq e
    rw [eq_sideMiddlePoint_of_perm hσ rfl]
    exact hχ _ _
  · obtain ⟨i, p, rfl, σ, hσ⟩ := exists_face_left h₀.isProper h₁ hq e
    rw [eq_barycenter_of_perm hσ rfl]
    exact hs _
  · obtain ⟨i, p, rfl, σ, hσ⟩ := exists_face_right h₀ h₁.isProper hq e
    rw [eq_sideMiddlePoint_of_perm hσ rfl]
    exact hμ _ _
  · obtain ⟨i, p, rfl, σ, hσ⟩ := exists_face_right h₀ h₁.isProper hq e
    rw [eq_barycenter_of_perm hσ rfl]
    exact hr _

end Sum

end FurtherTheorems.GraphHQFT.Region.Gluing

end
