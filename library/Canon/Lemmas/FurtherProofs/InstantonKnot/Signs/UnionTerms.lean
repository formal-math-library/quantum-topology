/-
Operators over unions which are glued from operators over the halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionClasses

/-!
# Operators with given limits over unions

Some ends of two manifolds are joined in longer and longer necks.  Let operators over the two halves
be sums of a principal part and of a part of order zero, and let the parts of order zero commute
with cutting in the neck.  These two parts act together on the sections over the union, and so there
are operators over the unions which are glued from those over the halves.

## Main definition

* `FurtherProofs.InstantonKnot.Pieces.Commutes`: an operator on the pieces commutes with cutting
  what is glued.

## Main result

* `FurtherProofs.InstantonKnot.AreUnions.isGlueingAlong`: **operators with given limits** over
  unions.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

section Cuts

variable {E F E' F' E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E₁₂]
  [NormedSpace ℝ E₁₂] [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup E₂₃]
  [NormedSpace ℝ E₂₃] [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃]
  [NormedSpace ℝ E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- The operator `S` on the pieces commutes with cutting what is glued. -/
def Pieces.Commutes (P : Pieces E F E' F') (S : E' →L[ℝ] F') : Prop :=
  ∀ v, P.cutF (P.glueF (S v)) = S (P.cut (P.glue v))

/-- An operator on the pieces which commutes with cutting acts on the whole. -/
private theorem Pieces.Commutes.isSplit {P : Pieces E F E' F'} {S : E' →L[ℝ] F'}
    (h : P.Commutes S) : P.IsSplit (P.glueF ∘L S ∘L P.cut) S 0 where
  comm_cut u := by
    have h1 : P.cutF ((P.glueF ∘L S ∘L P.cut) u) = S (P.cut u) :=
      (h (P.cut u)).trans (congrArg (fun x => S (P.cut x)) (P.glue_cut u))
    rw [h1, sub_self, norm_zero, zero_mul]
  comm_glue v := by
    have h1 : (P.glueF ∘L S ∘L P.cut) (P.glue v) = P.glueF (S v) :=
      (congrArg P.glueF (h v)).symm.trans (P.glueF_cutF _)
    rw [h1, sub_self, norm_zero, zero_mul]

/-- Sums commute with cutting. -/
private theorem Pieces.Commutes.add {P : Pieces E F E' F'} {S S' : E' →L[ℝ] F'}
    (h : P.Commutes S) (h' : P.Commutes S') : P.Commutes (S + S') := fun v => by
  rw [add_apply, add_apply, map_add, map_add, h, h']

/-- Sums commute with cutting. -/
private theorem Pieces.Commutes.sum {P : Pieces E F E' F'} {κ : Type*} {s : Finset κ}
    {S : κ → E' →L[ℝ] F'} (h : ∀ k ∈ s, P.Commutes (S k)) : P.Commutes (∑ k ∈ s, S k) := fun v => by
  rw [sum_apply, sum_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k hk => h k hk v

/-- Operators which are attached to both halves act on the whole. -/
private theorem attach_add_attach (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) (T₁ : E₁ →L[ℝ] F₁)
    (T₂ : E₂ →L[ℝ] F₂) : P.attach T₂ + P.swap.attach T₁ = P.glueF ∘L T₁.prodMap T₂ ∘L P.cut := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h1 : P.swap.attach T₁ u = P.glueF (T₁ (P.cut u).1, 0) := rfl
  rw [add_apply, Pieces.attach_apply, h1, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  rfl

variable {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)} {B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)}
  {C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)} {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)} {c ε : ℝ}
  {U : E₂₃ →L[ℝ] F₂₃} {U₂ : E₂ →L[ℝ] F₂} {U₃ : E₃ →L[ℝ] F₃}

/-- Operators which are attached to an outer end commute with cutting in the neck. -/
private theorem commutes_attach {A : Pieces E F (E × E₃) (F × F₃)}
    {C : Pieces E F (E₁ × E₂) (F₁ × F₂)} {D : Pieces E₂ F₂ (E₂ × E₃) (F₂ × F₃)}
    (h : Pieces.IsTwoCuts A C C D) (U : E₃ →L[ℝ] F₃) :
    C.Commutes ((0 : E₁ →L[ℝ] F₁).prodMap (D.attach U)) := fun v => by
  have h0 : (A.cut (C.glue v)).2 = (D.cut v.2).2 := congrArg Prod.snd (h.cut_glue v.1 v.2)
  have h1 := (congrArg Prod.snd (h.cut_snd (C.glue v))).trans h0
  have h2 : C.glueF (0, D.glueF (0, U (D.cut v.2).2)) = A.glueF (0, U (D.cut v.2).2) := by
    rw [← h.glueF_glueF, Prod.mk_zero_zero, map_zero]
  have h3 := h.cutF_glueF' 0 (U (D.cut v.2).2)
  rw [map_zero] at h3
  show C.cutF (C.glueF (0, D.glueF (0, U (D.cut v.2).2))) =
    (0, D.glueF (0, U (D.cut (C.cut (C.glue v)).2).2))
  rw [h1, h2, h3]
  rfl

/-- Operators on the halves act on the whole.  At a later place the result splits like the operator
on the second half. -/
private theorem isSplit_glueF_comp_of_isTwoCuts (h : Pieces.IsTwoCuts A B C D)
    (hB : B.IsBoundedBy c) (hC : C.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hU : D.IsSplit U (U₂.prodMap U₃) ε) (U₁ : E₁ →L[ℝ] F₁) :
    A.IsSplit (C.glueF ∘L U₁.prodMap U ∘L C.cut)
      ((B.glueF ∘L U₁.prodMap U₂ ∘L B.cut).prodMap U₃) (c ^ 2 * ε) := by
  have h1 := (h.isSplit_attach hB hC hc hε hU).add
    (Pieces.IsTwoCuts.isSplit_attach_swap (B := B.swap) (C := C.swap) h U₁)
  have h2 : (B.attach U₂).prodMap U₃ + (B.swap.attach U₁).prodMap 0 =
      (B.attach U₂ + B.swap.attach U₁).prodMap U₃ :=
    ContinuousLinearMap.ext fun v => Prod.ext rfl (add_zero _)
  rwa [add_zero, h2, attach_add_attach, attach_add_attach] at h1

/-- The same if the place moves away. -/
private theorem isSplitting_glueF_comp {ν : Type*} {m : Filter ν}
    {A : ν → Pieces E F (E × E₃) (F × F₃)} {C : Pieces E F (E₁ × E₂) (F₁ × F₂)}
    {P : ν → Pieces E₂ F₂ (E₂ × E₃) (F₂ × F₃)} (h : ∀ b, Pieces.IsTwoCuts (A b) C C (P b))
    (hC : C.IsBoundedBy c) (hc : 1 ≤ c) {D B : E₂ →L[ℝ] F₂} {U D₀ : E₃ →L[ℝ] F₃}
    (hD : IsSplitting m P (fun _ => D) (D.prodMap D₀))
    (hB : IsSplitting m P (fun _ => D + B) ((D + B).prodMap U)) (B₁ : E₁ →L[ℝ] F₁) :
    IsSplitting m A (fun _ => C.glueF ∘L B₁.prodMap B ∘L C.cut)
      ((C.glueF ∘L B₁.prodMap B ∘L C.cut).prodMap (U - D₀)) := fun ε hε => by
  have hc2 : 0 < c ^ 2 := by positivity
  have h1 : (D + B).prodMap U - D.prodMap D₀ = B.prodMap (U - D₀) :=
    ContinuousLinearMap.ext fun v => Prod.ext (add_sub_cancel_left _ _) rfl
  have h2 := hB.sub hD
  simp only [add_sub_cancel_left, h1] at h2
  filter_upwards [h2 (ε / c ^ 2) (by positivity)] with b hb
  exact (isSplit_glueF_comp_of_isTwoCuts (h b) hC hC hc (by positivity) hb B₁).mono
    (mul_div_cancel₀ ε hc2.ne').le

end Cuts

variable {ι ν : Type*} {l : Filter ι} {m : Filter ν} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {𝒮 : Type*} {E₀ F₀ : 𝒮 → Type*}
  [∀ N, NormedAddCommGroup (E₀ N)] [∀ N, NormedSpace ℝ (E₀ N)] [∀ N, NormedAddCommGroup (F₀ N)]
  [∀ N, NormedSpace ℝ (F₀ N)] {η κ κ' : Type*} [Fintype η] [Fintype κ] [Fintype κ'] {K : η → 𝒮}
  {N : κ → 𝒮} {N' : κ' → 𝒮} {X : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {P₁ : ∀ k, ν → Pieces E₁ F₁ (E₁ × E₀ (Sum.elim K N k)) (F₁ × F₀ (Sum.elim K N k))}
  {P₂ : ∀ k, ν → Pieces E₂ F₂ (E₂ × E₀ (Sum.elim K N' k)) (F₂ × F₀ (Sum.elim K N' k))}
  {P : ∀ i k, ν → Pieces (E i) (F i) (E i × E₀ (Sum.elim N N' k)) (F i × F₀ (Sum.elim N N' k))}
  {r : ι → ν} {a : ∀ k, ν → E₀ (K k) ≃ₗᵢ[ℝ] E₀ (K k)} {a' : ∀ k, ν → F₀ (K k) ≃ₗᵢ[ℝ] F₀ (K k)}
  {D₀ : ∀ S, E₀ S →L[ℝ] F₀ S} {D : ∀ i, E i →L[ℝ] F i} {D₁ : E₁ →L[ℝ] F₁} {D₂ : E₂ →L[ℝ] F₂}
  {U : ∀ k, E₀ (Sum.elim N N' k) →L[ℝ] F₀ (Sum.elim N N' k)}
  {U₁ C₁ : ∀ k, E₀ (Sum.elim K N k) →L[ℝ] F₀ (Sum.elim K N k)}
  {U₂ C₂ : ∀ k, E₀ (Sum.elim K N' k) →L[ℝ] F₀ (Sum.elim K N' k)}

/-- Attached operators over the halves commute with cutting in the neck if they do on each joined
end. -/
private theorem AreUnions.eventually_commutes (h : AreUnions l m X P₁ P₂ P r a a') {b : ν}
    (hC : ∀ k : η, ∀ᶠ i in l, (X i).Commutes
      (((P₁ (.inl k) b).attach (C₁ (.inl k))).prodMap ((P₂ (.inl k) b).attach (C₂ (.inl k))))) :
    ∀ᶠ i in l, (X i).Commutes
      ((∑ k, (P₁ k b).attach (C₁ k)).prodMap (∑ k, (P₂ k b).attach (C₂ k))) := by
  filter_upwards [eventually_all.2 hC] with i hi
  have h1 (k : κ) : (X i).Commutes (((P₁ (.inr k) b).attach (C₁ (.inr k))).prodMap 0) := by
    have h2 := commutes_attach (h.isTwoCuts_left i k b) (C₁ (.inr k))
    exact fun v => congrArg Prod.swap (h2 v.swap)
  have h2 (k : κ') : (X i).Commutes
      ((0 : E₁ →L[ℝ] F₁).prodMap ((P₂ (.inr k) b).attach (C₂ (.inr k)))) :=
    commutes_attach (h.isTwoCuts_right i k b) (C₂ (.inr k))
  have h3 := ((Pieces.Commutes.sum (s := .univ) fun k _ => hi k).add
    (.sum (s := .univ) fun k _ => h1 k)).add (.sum (s := .univ) fun k _ => h2 k)
  convert h3 using 1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_ <;>
    simp [Prod.fst_sum, Prod.snd_sum]

/-- **Operators with given limits are glued.**  Here `D` are the principal parts, and the parts of
order zero are given by operators over the cylinders which are attached to the ends. -/
theorem AreUnions.isGlueingAlong (h : AreUnions l m X P₁ P₂ P r a a') (hX : IsExhausting l X)
    (hD : IsSplitting l X D (D₁.prodMap D₂))
    (hP : ∀ i k, IsSplitting m (P i k) (fun _ => D i) ((D i).prodMap (D₀ _)))
    (hP₁ : ∀ k, IsSplitting m (P₁ (.inr k)) (fun _ => D₁) (D₁.prodMap (D₀ _)))
    (hP₂ : ∀ k, IsSplitting m (P₂ (.inr k)) (fun _ => D₂) (D₂.prodMap (D₀ _))) {b : ν}
    (h₁ : D₁ + ∑ k, (P₁ k b).attach (C₁ k) ∈ endClass m P₁ D₁ U₁)
    (h₂ : D₂ + ∑ k, (P₂ k b).attach (C₂ k) ∈ endClass m P₂ D₂ U₂)
    (hU : ∀ k, U (.inl k) = U₁ (.inr k)) (hU' : ∀ k, U (.inr k) = U₂ (.inr k))
    (hC : ∀ k : η, ∀ᶠ i in l, (X i).Commutes
      (((P₁ (.inl k) b).attach (C₁ (.inl k))).prodMap ((P₂ (.inl k) b).attach (C₂ (.inl k)))))
    (hc : ∀ i, ∀ᶠ b' in m, ((X i).glueF ∘L
      (∑ k, (P₁ k b).attach (C₁ k)).prodMap (∑ k, (P₂ k b).attach (C₂ k)) ∘L (X i).cut) ∘L
        core (P i) b' ∈ approximable (E i) (F i))
    (ha : ∀ i k, ∀ C ∈ approximable (E i) (F i), IsSplitting m (P i k) (fun _ => C) (C.prodMap 0))
    (hO : ∀ i, IsOperatorClass (endClass m (P i) (D i) U))
    (hO₁ : IsOperatorClass (endClass m P₁ D₁ U₁)) (hO₂ : IsOperatorClass (endClass m P₂ D₂ U₂)) :
    IsGlueingAlong l X (fun i => endClass m (P i) (D i) U) (endClass m P₁ D₁ U₁)
      (endClass m P₂ D₂ U₂) := by
  obtain ⟨c, hc1, -, hXc⟩ := hX.exists_one_le 1
  refine hX.isGlueingAlong (T := fun i => D i + (X i).glueF ∘L
    (∑ k, (P₁ k b).attach (C₁ k)).prodMap (∑ k, (P₂ k b).attach (C₂ k)) ∘L (X i).cut)
      hO hO₁ hO₂ h₁ h₂ ?_ ?_
  · filter_upwards [hXc] with i hi C hC
    refine ⟨(hc i).mono fun b hb => ?_, fun k => ?_⟩
    · have h3 := add_mem hb (mem_approximable_comp hC (core (P i) b))
      rwa [← ContinuousLinearMap.add_comp, ← add_sub_cancel_left (D i) (_ + C), ← add_assoc] at h3
    · have h3 : IsSplitting m (P i k) (fun _ => (X i).glueF ∘L
          (∑ k, (P₁ k b).attach (C₁ k)).prodMap (∑ k, (P₂ k b).attach (C₂ k)) ∘L (X i).cut)
          (((X i).glueF ∘L (∑ k, (P₁ k b).attach (C₁ k)).prodMap (∑ k, (P₂ k b).attach (C₂ k)) ∘L
            (X i).cut).prodMap (U k - D₀ _)) := by
        rcases k with k | k
        · rw [hU]
          exact isSplitting_glueF_comp (h.isTwoCuts_left i k) (Pieces.IsBoundedBy.swap hi) hc1
            (hP₁ k) (h₁.2 (.inr k)) _
        · rw [hU']
          exact isSplitting_glueF_comp (h.isTwoCuts_right i k) hi hc1 (hP₂ k) (h₂.2 (.inr k)) _
      have h4 := ((hP i k).add h3).add (ha i k C hC)
      convert h4 using 1
      exact ContinuousLinearMap.ext fun v => Prod.ext rfl (by simp)
  · exact hD.add fun ε hε => (h.eventually_commutes hC).mono fun i hi => hi.isSplit.mono hε.le

end FurtherProofs.InstantonKnot
