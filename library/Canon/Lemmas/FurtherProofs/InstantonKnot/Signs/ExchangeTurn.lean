/-
Symmetries of four families of operators which consist of the same pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Exchange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Beside
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# The exchange of pieces and the signs of symmetries

Let isomorphisms carry the operators `D₁ z` and `D₂ z`, side by side, to the operators `D₃ z` and
`D₄ z`, up to limits of operators of finite rank, for all points `z` of a connected space.  If
symmetries of the four families are compatible with the isomorphisms, then the signs by which they
turn orientations of the first two families have the same product as those for the last two.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.IsTurned.mul_eq_mul`: the products are equal.
* `FurtherProofs.InstantonKnot.Exchange.mul_eq_mul`: the same for the maps of an exchange.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP
open ContinuousLinearMap (IsFredholm)

namespace Tail

/-- Two shifts one after the other. -/
theorem shift_comp_shift_sub_mem (m n p q : ℕ) :
    shift m n ∘L shift p q - shift (m + p) (n + q) ∈ approximable Tail Tail := by
  have h1 : shift m n ∘L shift p q = shift (p + (m - q)) (n + (q - m)) := by
    ext y k
    change shift m n (shift p q y) k = _
    rw [shift_apply, shift_apply, shift_apply]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  rw [h1]
  exact shift_sub_mem (by omega)

/-- The first `m` numbers of one sequence and the first `n` numbers of another change places. -/
def exchange (m n : ℕ) : (Tail × Tail) ≃L[ℝ] Tail × Tail :=
  ((cons m).symm.prodCongr (cons n).symm).trans
    ((ContinuousLinearEquiv.prodProdProdComm ℝ (Fin m → ℝ) Tail (Fin n → ℝ) Tail).trans
      (((ContinuousLinearEquiv.prodComm ℝ (Fin m → ℝ) (Fin n → ℝ)).prodCongr
        (.refl ℝ (Tail × Tail))).trans
          ((ContinuousLinearEquiv.prodProdProdComm ℝ (Fin n → ℝ) (Fin m → ℝ) Tail Tail).trans
            ((cons n).prodCongr (cons m)))))

theorem exchange_sub_mem (m n : ℕ) :
    (exchange m n : Tail × Tail →L[ℝ] Tail × Tail) - (shift m n).prodMap (shift n m) ∈
      approximable (Tail × Tail) (Tail × Tail) := by
  have h1 (i : ℕ) (A : Tail × Tail →L[ℝ] Tail) : (cons i : _ →L[ℝ] Tail) ∘L
      .inl ℝ (Fin i → ℝ) Tail ∘L .fst ℝ (Fin i → ℝ) Tail ∘L ((cons i).symm : Tail →L[ℝ] _) ∘L A ∈
        approximable (Tail × Tail) Tail :=
    comp_mem_approximable _ (comp_mem_approximable _
      (mem_approximable_of_finiteDimensional _ (.inr inferInstance)))
  have h2 {i : ℕ} (u : Fin i → ℝ) (y : Tail) : cons i (u, y) - cons i (0, y) = cons i (u, 0) := by
    rw [← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
  refine mem_approximable_prod ?_ ?_
  · convert h1 n (.snd ℝ Tail Tail) using 1
    exact ContinuousLinearMap.ext fun y => h2 _ _
  · convert h1 m (.fst ℝ Tail Tail) using 1
    exact ContinuousLinearMap.ext fun y => h2 _ _

end Tail

section Frame

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- An invertible operator with the corner `T`. -/
private structure Frame (T : E →L[ℝ] F) where
  p : ℕ
  q : ℕ
  op : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)
  corner_op : corner op = T
  isInvertible : op.IsInvertible

namespace Frame

variable {T : E →L[ℝ] F} {T' : E' →L[ℝ] F'}

private theorem index (f : Frame T) : T.toLinearMap.index = f.q - f.p := by
  have h := index_corner f.isInvertible
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  rw [← h, f.corner_op]

private theorem nonempty [CompleteSpace E] [CompleteSpace F] (h : IsFredholm T) :
    Nonempty (Frame T) :=
  let ⟨p, q, S, hS, hSi⟩ := exists_corner_eq h
  ⟨p, q, S, hS, hSi⟩

/-- Two operators side by side. -/
private def pair (f : Frame T) (f' : Frame T') :
    (E × E') × (Tail × Tail) →L[ℝ] (F × F') × (Tail × Tail) := beside (padded f.op) (padded f'.op)

private theorem isInvertible_pair (f : Frame T) (f' : Frame T') : (f.pair f').IsInvertible :=
  isInvertible_beside (isInvertible_padded f.isInvertible) (isInvertible_padded f'.isInvertible)

private theorem pair_sub_mem (f : Frame T) (f' : Frame T') :
    f.pair f' - (T.prodMap T').prodMap ((Tail.shift f.p f.q).prodMap (Tail.shift f'.p f'.q)) ∈
      approximable _ _ := by
  have h := beside_sub_mem (padded_sub_prodMap_mem f.op) (padded_sub_prodMap_mem f'.op)
  rw [f.corner_op, f'.corner_op] at h
  convert h using 1
  exact ContinuousLinearMap.ext fun x => rfl

end Frame

end Frame

variable {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃]
  [NormedAddCommGroup X₄] [NormedSpace ℝ X₄] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
  [NormedAddCommGroup Y₄] [NormedSpace ℝ Y₄] {U : (X₁ × X₂) ≃L[ℝ] X₃ × X₄}
  {V : (Y₁ × Y₂) ≃L[ℝ] Y₃ × Y₄}

section

variable {T₁ : X₁ →L[ℝ] Y₁} {T₂ : X₂ →L[ℝ] Y₂} {T₃ : X₃ →L[ℝ] Y₃} {T₄ : X₄ →L[ℝ] Y₄}

private theorem exchange_sub_mem
    (h : T₃.prodMap T₄ ∘L (U : X₁ × X₂ →L[ℝ] X₃ × X₄) - (V : Y₁ × Y₂ →L[ℝ] Y₃ × Y₄) ∘L
      T₁.prodMap T₂ ∈ approximable _ _) (f₁ : Frame T₁) (f₂ : Frame T₂) (f₃ : Frame T₃)
    (f₄ : Frame T₄) {m n : ℕ} (h₁ : n + f₁.q + f₃.p = f₃.q + (m + f₁.p))
    (h₂ : m + f₂.q + f₄.p = f₄.q + (n + f₂.p)) :
    f₃.pair f₄ ∘L (U : X₁ × X₂ →L[ℝ] X₃ × X₄).prodMap (.id ℝ (Tail × Tail)) -
      (V : Y₁ × Y₂ →L[ℝ] Y₃ × Y₄).prodMap (Tail.exchange m n : Tail × Tail →L[ℝ] Tail × Tail) ∘L
        f₁.pair f₂ ∈ approximable _ _ := by
  let σ := (Tail.shift f₁.p f₁.q).prodMap (Tail.shift f₂.p f₂.q)
  let τ := (Tail.shift f₃.p f₃.q).prodMap (Tail.shift f₄.p f₄.q)
  let W : Tail × Tail →L[ℝ] Tail × Tail := Tail.exchange m n
  have h3 : W ∘L σ - τ ∈ approximable _ _ := by
    have h5 := prodMap_mem_approximable
      (add_mem (Tail.shift_comp_shift_sub_mem m n f₁.p f₁.q) (Tail.shift_sub_mem h₁))
      (add_mem (Tail.shift_comp_shift_sub_mem n m f₂.p f₂.q) (Tail.shift_sub_mem h₂))
    rw [sub_add_sub_cancel, sub_add_sub_cancel] at h5
    have h6 := add_mem (mem_approximable_comp (Tail.exchange_sub_mem m n) σ) h5
    rw [ContinuousLinearMap.sub_comp] at h6
    convert h6 using 1
    refine ContinuousLinearMap.ext fun x => ?_
    change W (σ x) - τ x = W (σ x) - (Tail.shift m n).prodMap (Tail.shift n m) (σ x) +
      ((Tail.shift m n).prodMap (Tail.shift n m) (σ x) - τ x)
    abel
  have h4 := sub_mem (add_mem (mem_approximable_comp (f₃.pair_sub_mem f₄)
    ((U : X₁ × X₂ →L[ℝ] X₃ × X₄).prodMap (.id ℝ (Tail × Tail))))
    (prodMap_mem_approximable h (neg_mem h3)))
      (comp_mem_approximable ((V : Y₁ × Y₂ →L[ℝ] Y₃ × Y₄).prodMap W) (f₁.pair_sub_mem f₂))
  convert h4 using 1
  refine ContinuousLinearMap.ext fun x => ?_
  have h5 (y : (Y₁ × Y₂) × (Tail × Tail)) (a b) :
      (V : Y₁ × Y₂ →L[ℝ] Y₃ × Y₄).prodMap W (y - (a, b)) =
        (V : Y₁ × Y₂ →L[ℝ] Y₃ × Y₄).prodMap W y - (V a, W b) := by
    rw [map_sub]
    rfl
  change f₃.pair f₄ (U x.1, x.2) - (V : Y₁ × Y₂ →L[ℝ] Y₃ × Y₄).prodMap W (f₁.pair f₂ x) =
    f₃.pair f₄ (U x.1, x.2) - (T₃.prodMap T₄ (U x.1), τ x.2) +
      (T₃.prodMap T₄ (U x.1) - V (T₁.prodMap T₂ x.1), -(W (σ x.2) - τ x.2)) -
        (V : Y₁ × Y₂ →L[ℝ] Y₃ × Y₄).prodMap W (f₁.pair f₂ x - (T₁.prodMap T₂ x.1, σ x.2))
  rw [h5]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add] <;>
    abel

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₄]
  [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₄]

private theorem index_add_index
    (h : T₃.prodMap T₄ ∘L (U : X₁ × X₂ →L[ℝ] X₃ × X₄) - (V : Y₁ × Y₂ →L[ℝ] Y₃ × Y₄) ∘L
      T₁.prodMap T₂ ∈ approximable _ _) (h₁ : IsFredholm T₁) (h₂ : IsFredholm T₂)
    (h₃ : IsFredholm T₃) (h₄ : IsFredholm T₄) :
    T₁.toLinearMap.index + T₂.toLinearMap.index = T₃.toLinearMap.index + T₄.toLinearMap.index := by
  obtain ⟨h5, hi⟩ := FloerAnalysis.isFredholm_prodMap h₁ h₂
  rw [← hi, ← (FloerAnalysis.isFredholm_prodMap h₃ h₄).2]
  exact (FloerAnalysis.isFredholm_index_eq_of_intertwine h5 U V
    (isCompactOperator_of_mem_approximable h)).2.symm

end

namespace Orientation

variable {Z : Type*} [TopologicalSpace Z]

private theorem pair_eq {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {D : Z → X →L[ℝ] Y} {D' : Z → X' →L[ℝ] Y'}
    (o : Orientation D) (o' : Orientation D') {z : Z} (f g : Frame (D z)) (f' g' : Frame (D' z)) :
    g.pair g' - f.pair f' ∈ approximable _ _ ∧ o.sign z g.op * o'.sign z g'.op =
      o.sign z f.op * o'.sign z f'.op * relSign (f.pair f') (g.pair g') := by
  have h := padded_sub_mem f.isInvertible g.isInvertible (f.corner_op.trans g.corner_op.symm)
  have h' := padded_sub_mem f'.isInvertible g'.isInvertible (f'.corner_op.trans g'.corner_op.symm)
  refine ⟨beside_sub_mem h h', ?_⟩
  rw [Frame.pair, Frame.pair, relSign_beside (isInvertible_padded f.isInvertible)
    (isInvertible_padded g.isInvertible) (isInvertible_padded f'.isInvertible)
    (isInvertible_padded g'.isInvertible) h h',
    o.sign_eq_mul_relSign f.corner_op g.corner_op f.isInvertible g.isInvertible,
    o'.sign_eq_mul_relSign f'.corner_op g'.corner_op f'.isInvertible g'.isInvertible]
  ring

variable {D₁ : Z → X₁ →L[ℝ] Y₁} {D₂ : Z → X₂ →L[ℝ] Y₂}
  {D₃ : Z → X₃ →L[ℝ] Y₃} {D₄ : Z → X₄ →L[ℝ] Y₄}

/-- The sign of an exchange. -/
private def exchangeSign (o₁ : Orientation D₁) (o₂ : Orientation D₂) (o₃ : Orientation D₃)
    (o₄ : Orientation D₄) (A : ((X₁ × X₂) × (Tail × Tail)) ≃L[ℝ] (X₃ × X₄) × (Tail × Tail))
    (B : ((Y₁ × Y₂) × (Tail × Tail)) ≃L[ℝ] (Y₃ × Y₄) × (Tail × Tail)) (z : Z) (f₁ : Frame (D₁ z))
    (f₂ : Frame (D₂ z)) (f₃ : Frame (D₃ z)) (f₄ : Frame (D₄ z)) : ℤ :=
  o₁.sign z f₁.op * o₂.sign z f₂.op * (o₃.sign z f₃.op * o₄.sign z f₄.op) *
    relSign (B.toContinuousLinearMap ∘L f₁.pair f₂) (f₃.pair f₄ ∘L A.toContinuousLinearMap)

variable {o₁ : Orientation D₁} {o₂ : Orientation D₂} {o₃ : Orientation D₃} {o₄ : Orientation D₄}
  {A : ((X₁ × X₂) × (Tail × Tail)) ≃L[ℝ] (X₃ × X₄) × (Tail × Tail)}
  {B : ((Y₁ × Y₂) × (Tail × Tail)) ≃L[ℝ] (Y₃ × Y₄) × (Tail × Tail)} {z : Z}

private theorem exchangeSign_eq {f₁ g₁ : Frame (D₁ z)} {f₂ g₂ : Frame (D₂ z)}
    {f₃ g₃ : Frame (D₃ z)} {f₄ g₄ : Frame (D₄ z)}
    (h : f₃.pair f₄ ∘L A.toContinuousLinearMap - B.toContinuousLinearMap ∘L f₁.pair f₂ ∈
      approximable _ _) :
    exchangeSign o₁ o₂ o₃ o₄ A B z g₁ g₂ g₃ g₄ = exchangeSign o₁ o₂ o₃ o₄ A B z f₁ f₂ f₃ f₄ := by
  obtain ⟨h1, h2⟩ := pair_eq o₁ o₂ g₁ f₁ g₂ f₂
  obtain ⟨h3, h4⟩ := pair_eq o₃ o₄ f₃ g₃ f₄ g₄
  have hf : (B.toContinuousLinearMap ∘L f₁.pair f₂).IsInvertible :=
    ContinuousLinearMap.IsInvertible.comp ⟨B, rfl⟩ (f₁.isInvertible_pair f₂)
  have hg : (B.toContinuousLinearMap ∘L g₁.pair g₂).IsInvertible :=
    ContinuousLinearMap.IsInvertible.comp ⟨B, rfl⟩ (g₁.isInvertible_pair g₂)
  have hf' : (f₃.pair f₄ ∘L A.toContinuousLinearMap).IsInvertible :=
    (f₃.isInvertible_pair f₄).comp ⟨A, rfl⟩
  have hg' : (g₃.pair g₄ ∘L A.toContinuousLinearMap).IsInvertible :=
    (g₃.isInvertible_pair g₄).comp ⟨A, rfl⟩
  have h5 := comp_mem_approximable B.toContinuousLinearMap h1
  have h6 := mem_approximable_comp h3 A.toContinuousLinearMap
  rw [ContinuousLinearMap.comp_sub] at h5
  rw [ContinuousLinearMap.sub_comp] at h6
  have h7 := (congrArg (· ∈ approximable _ _) (sub_add_sub_cancel _ _ _)).mp (add_mem h h5)
  have h8 := relSign_mul_relSign hg hf' hg' h7 h6
  have h9 := relSign_mul_relSign hg hf hf' h5 h
  rw [relSign_comp_left ⟨B, rfl⟩] at h9
  rw [relSign_comp_right (f₃.isInvertible_pair f₄) (g₃.isInvertible_pair g₄) h3 ⟨A, rfl⟩] at h8
  rw [exchangeSign, exchangeSign, ← h8, ← h9, h4, h2]
  rcases relSign_eq_one_or (f₃.isInvertible_pair f₄) (g₃.isInvertible_pair g₄) h3 with h | h <;>
    rw [h] <;> ring

/-- The operators near a point. -/
private theorem exists_frames {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] {D : Z → X →L[ℝ] Y}
    (hD : Continuous D) (o : Orientation D) (f : Frame (D z)) :
    (Continuous fun w => withCorner f.op (D w)) ∧ withCorner f.op (D z) = f.op ∧
      ∀ᶠ w in 𝓝 z, ∃ g : Frame (D w), o.sign w g.op = o.sign z f.op ∧
        padded g.op = padded (withCorner f.op (D w)) ∧ (g.q : ℤ) - g.p = f.q - f.p := by
  have h1 : withCorner f.op (D z) = f.op :=
    (congrArg (withCorner f.op) f.corner_op.symm).trans (withCorner_corner _)
  have h2 : Continuous fun w => withCorner f.op (D w) := (continuous_withCorner _).comp hD
  refine ⟨h2, h1, ?_⟩
  have h3 : Tendsto (fun w => (w, withCorner f.op (D w))) (𝓝 z) (𝓝 (z, f.op)) := by
    have h4 := (continuous_id.prodMk h2).tendsto z
    rwa [h1] at h4
  filter_upwards [h3.eventually (o.eventually_sign_eq f.corner_op f.isInvertible),
    h3.eventually (f.isInvertible.eventually_nhds.prod_inr_nhds z)] with w h4 h5
  exact ⟨⟨f.p, f.q, _, corner_withCorner _ _, h5⟩, h4 (corner_withCorner _ _), rfl, rfl⟩

/-- The operators side by side depend continuously on the operators. -/
private theorem continuous_beside {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {p q p' q' : ℕ}
    {R : Z → X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ)} (hR : Continuous R)
    {R' : Z → X' × (Fin p' → ℝ) →L[ℝ] Y' × (Fin q' → ℝ)} (hR' : Continuous R') :
    Continuous fun w => beside (padded (R w)) (padded (R' w)) := by
  unfold beside
  exact continuous_const.clm_comp (((continuous_padded.comp hR).prod_mapL ℝ
    (continuous_padded.comp hR')).clm_comp continuous_const)

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₄]

private theorem eventually_exchangeSign_eq (hD₁ : Continuous D₁) (hD₂ : Continuous D₂)
    (hD₃ : Continuous D₃) (hD₄ : Continuous D₄)
    (h : ∀ (z : Z) (f₁ : Frame (D₁ z)) (f₂ : Frame (D₂ z)) (f₃ : Frame (D₃ z)) (f₄ : Frame (D₄ z)),
      f₃.pair f₄ ∘L A.toContinuousLinearMap - B.toContinuousLinearMap ∘L f₁.pair f₂ ∈
        approximable _ _) (f₁ : Frame (D₁ z)) (f₂ : Frame (D₂ z)) (f₃ : Frame (D₃ z))
    (f₄ : Frame (D₄ z)) : ∀ᶠ w in 𝓝 z, ∀ g₁ g₂ g₃ g₄,
      exchangeSign o₁ o₂ o₃ o₄ A B w g₁ g₂ g₃ g₄ = exchangeSign o₁ o₂ o₃ o₄ A B z f₁ f₂ f₃ f₄ := by
  obtain ⟨c₁, e₁, h₁⟩ := exists_frames hD₁ o₁ f₁
  obtain ⟨c₂, e₂, h₂⟩ := exists_frames hD₂ o₂ f₂
  obtain ⟨c₃, e₃, h₃⟩ := exists_frames hD₃ o₃ f₃
  obtain ⟨c₄, e₄, h₄⟩ := exists_frames hD₄ o₄ f₄
  have h5 : Continuous (fun w => (B.toContinuousLinearMap ∘L beside
      (padded (withCorner f₁.op (D₁ w))) (padded (withCorner f₂.op (D₂ w))),
      beside (padded (withCorner f₃.op (D₃ w))) (padded (withCorner f₄.op (D₄ w))) ∘L
        A.toContinuousLinearMap)) :=
    (continuous_const.clm_comp (continuous_beside c₁ c₂)).prodMk
      ((continuous_beside c₃ c₄).clm_comp continuous_const)
  have h6 := eventually_relSign_eq
    (ContinuousLinearMap.IsInvertible.comp ⟨B, rfl⟩ (f₁.isInvertible_pair f₂))
    ((f₃.isInvertible_pair f₄).comp ⟨A, rfl⟩) (h z f₁ f₂ f₃ f₄)
  have h7 := h5.tendsto z
  rw [e₁, e₂, e₃, e₄] at h7
  filter_upwards [h₁, h₂, h₃, h₄, h7.eventually h6] with w ⟨k₁, s₁, p₁, _⟩ ⟨k₂, s₂, p₂, _⟩
    ⟨k₃, s₃, p₃, _⟩ ⟨k₄, s₄, p₄, _⟩ h8 g₁ g₂ g₃ g₄
  rw [exchangeSign_eq (h w k₁ k₂ k₃ k₄), exchangeSign, exchangeSign, s₁, s₂, s₃, s₄]
  congr 1
  have h9 := h w k₁ k₂ k₃ k₄
  rw [Frame.pair, Frame.pair, p₁, p₂, p₃, p₄] at h9 ⊢
  exact h8 h9

omit [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₄] in
private theorem index_eq [PreconnectedSpace Z] {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    {D : Z → X →L[ℝ] Y} (hD : Continuous D) (o : Orientation D) (h : ∀ z, IsFredholm (D z))
    (z w : Z) : (D z).toLinearMap.index = (D w).toLinearMap.index := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq fun z => (D z).toLinearMap.index).2 fun z => ?_) z w
  obtain ⟨p, q, S, hS, hSi⟩ := exists_corner_eq (h z)
  filter_upwards [(exists_frames hD o ⟨p, q, S, hS, hSi⟩).2.2] with w ⟨g, _, _, hg⟩
  rw [g.index, hg]
  exact (Frame.index ⟨p, q, S, hS, hSi⟩).symm

variable [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₄]

omit [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₄]
  [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₄] in
private theorem exists_carried {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Z → X →L[ℝ] Y} {o : Orientation D} {w : Z}
    {a : X ≃L[ℝ] X} {b : Y ≃L[ℝ] Y} {s : ℤ} (h : o.IsTurned o z w a b s) (f : Frame (D z)) :
    ∃ g : Frame (D w), o.sign w g.op = s * o.sign z f.op ∧
      padded g.op = b.toContinuousLinearMap.prodMap (.id ℝ Tail) ∘L padded f.op ∘L
        a.symm.toContinuousLinearMap.prodMap (.id ℝ Tail) :=
  ⟨⟨f.p, f.q, carried a b f.op, corner_carried_eq h.apply_eq f.corner_op,
    isInvertible_carried f.isInvertible⟩, h.sign_carried f.corner_op f.isInvertible, rfl⟩

/-- **Symmetries of an exchange.**  The signs of the symmetries have the same product on both
sides. -/
theorem IsTurned.mul_eq_mul [PreconnectedSpace Z] (hD₁ : Continuous D₁) (hD₂ : Continuous D₂)
    (hD₃ : Continuous D₃) (hD₄ : Continuous D₄) (hF₁ : ∀ z, IsFredholm (D₁ z))
    (hF₂ : ∀ z, IsFredholm (D₂ z)) (hF₃ : ∀ z, IsFredholm (D₃ z)) (hF₄ : ∀ z, IsFredholm (D₄ z))
    (h : ∀ z, (D₃ z).prodMap (D₄ z) ∘L U.toContinuousLinearMap - V.toContinuousLinearMap ∘L
      (D₁ z).prodMap (D₂ z) ∈ approximable _ _) {z' : Z} {a₁ : X₁ ≃L[ℝ] X₁} {a₂ : X₂ ≃L[ℝ] X₂}
    {a₃ : X₃ ≃L[ℝ] X₃} {a₄ : X₄ ≃L[ℝ] X₄} {b₁ : Y₁ ≃L[ℝ] Y₁} {b₂ : Y₂ ≃L[ℝ] Y₂}
    {b₃ : Y₃ ≃L[ℝ] Y₃} {b₄ : Y₄ ≃L[ℝ] Y₄} {s₁ s₂ s₃ s₄ : ℤ}
    (h₁ : o₁.IsTurned o₁ z z' a₁ b₁ s₁) (h₂ : o₂.IsTurned o₂ z z' a₂ b₂ s₂)
    (h₃ : o₃.IsTurned o₃ z z' a₃ b₃ s₃) (h₄ : o₄.IsTurned o₄ z z' a₄ b₄ s₄)
    (hU : ∀ x, U (a₁ x.1, a₂ x.2) = (a₃ (U x).1, a₄ (U x).2))
    (hV : ∀ y, V (b₁ y.1, b₂ y.2) = (b₃ (V y).1, b₄ (V y).2)) : s₁ * s₂ = s₃ * s₄ := by
  have hD : ∃ m n : ℕ, (n : ℤ) - m = (D₃ z).toLinearMap.index - (D₁ z).toLinearMap.index :=
    ⟨((D₁ z).toLinearMap.index - (D₃ z).toLinearMap.index).toNat,
      ((D₃ z).toLinearMap.index - (D₁ z).toLinearMap.index).toNat, by omega⟩
  obtain ⟨m, n, hmn⟩ := hD
  let A : ((X₁ × X₂) × (Tail × Tail)) ≃L[ℝ] (X₃ × X₄) × (Tail × Tail) := U.prodCongr (.refl ℝ _)
  let B : ((Y₁ × Y₂) × (Tail × Tail)) ≃L[ℝ] (Y₃ × Y₄) × (Tail × Tail) :=
    V.prodCongr (Tail.exchange m n)
  have hmem (w : Z) (f₁ : Frame (D₁ w)) (f₂ : Frame (D₂ w)) (f₃ : Frame (D₃ w))
      (f₄ : Frame (D₄ w)) : f₃.pair f₄ ∘L A.toContinuousLinearMap -
        B.toContinuousLinearMap ∘L f₁.pair f₂ ∈ approximable _ _ := by
    have e := index_add_index (h w) (hF₁ w) (hF₂ w) (hF₃ w) (hF₄ w)
    have e₁ := index_eq hD₁ o₁ hF₁ z w
    have e₃ := index_eq hD₃ o₃ hF₃ z w
    rw [e₁, e₃] at hmn
    rw [f₁.index, f₂.index, f₃.index, f₄.index] at e
    rw [f₁.index, f₃.index] at hmn
    exact exchange_sub_mem (h w) f₁ f₂ f₃ f₄ (by omega) (by omega)
  have k₁ := fun w => Classical.choice (Frame.nonempty (hF₁ w))
  have k₂ := fun w => Classical.choice (Frame.nonempty (hF₂ w))
  have k₃ := fun w => Classical.choice (Frame.nonempty (hF₃ w))
  have k₄ := fun w => Classical.choice (Frame.nonempty (hF₄ w))
  have hloc : IsLocallyConstant fun w =>
      exchangeSign o₁ o₂ o₃ o₄ A B w (k₁ w) (k₂ w) (k₃ w) (k₄ w) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun w =>
      (eventually_exchangeSign_eq hD₁ hD₂ hD₃ hD₄ hmem (k₁ w) (k₂ w) (k₃ w) (k₄ w)).mono
        fun v hv => hv _ _ _ _
  obtain ⟨g₁, q₁, p₁⟩ := exists_carried h₁ (k₁ z)
  obtain ⟨g₂, q₂, p₂⟩ := exists_carried h₂ (k₂ z)
  obtain ⟨g₃, q₃, p₃⟩ := exists_carried h₃ (k₃ z)
  obtain ⟨g₄, q₄, p₄⟩ := exists_carried h₄ (k₄ z)
  have h5 := (hloc.apply_eq_of_preconnectedSpace z z').trans
    (exchangeSign_eq (o₁ := o₁) (o₂ := o₂) (o₃ := o₃) (o₄ := o₄) (hmem z' g₁ g₂ g₃ g₄))
  rw [exchangeSign, exchangeSign, q₁, q₂, q₃, q₄] at h5
  have hU' (x : X₁ × X₂) : U (a₁.symm x.1, a₂.symm x.2) = (a₃.symm (U x).1, a₄.symm (U x).2) := by
    have e := hU (a₁.symm x.1, a₂.symm x.2)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at e
    rw [e]
    simp
  let α : ((X₁ × X₂) × (Tail × Tail)) ≃L[ℝ] (X₁ × X₂) × (Tail × Tail) :=
    (a₁.symm.prodCongr a₂.symm).prodCongr (.refl ℝ _)
  let β : ((Y₃ × Y₄) × (Tail × Tail)) ≃L[ℝ] (Y₃ × Y₄) × (Tail × Tail) :=
    (b₃.prodCongr b₄).prodCongr (.refl ℝ _)
  have e₁ : B.toContinuousLinearMap ∘L g₁.pair g₂ = β.toContinuousLinearMap ∘L
      (B.toContinuousLinearMap ∘L (k₁ z).pair (k₂ z)) ∘L α.toContinuousLinearMap := by
    rw [Frame.pair, Frame.pair, p₁, p₂]
    exact ContinuousLinearMap.ext fun x =>
      Prod.ext (hV (beside (padded (k₁ z).op) (padded (k₂ z).op) (α x)).1) rfl
  have e₂ : g₃.pair g₄ ∘L A.toContinuousLinearMap = β.toContinuousLinearMap ∘L
      ((k₃ z).pair (k₄ z) ∘L A.toContinuousLinearMap) ∘L α.toContinuousLinearMap := by
    rw [Frame.pair, Frame.pair, p₃, p₄]
    refine ContinuousLinearMap.ext fun x => ?_
    change _ = β (beside (padded (k₃ z).op) (padded (k₄ z).op)
      (U (a₁.symm x.1.1, a₂.symm x.1.2), x.2))
    rw [hU']
    rfl
  have i₁ : (B.toContinuousLinearMap ∘L (k₁ z).pair (k₂ z)).IsInvertible :=
    ContinuousLinearMap.IsInvertible.comp ⟨B, rfl⟩ ((k₁ z).isInvertible_pair (k₂ z))
  have i₂ : ((k₃ z).pair (k₄ z) ∘L A.toContinuousLinearMap).IsInvertible :=
    ((k₃ z).isInvertible_pair (k₄ z)).comp ⟨A, rfl⟩
  have e₃ := (relSign_comp_left ⟨β, rfl⟩ ((B.toContinuousLinearMap ∘L (k₁ z).pair (k₂ z)) ∘L
    α.toContinuousLinearMap) (((k₃ z).pair (k₄ z) ∘L A.toContinuousLinearMap) ∘L
      α.toContinuousLinearMap)).trans
        (relSign_comp_right i₁ i₂ (hmem z (k₁ z) (k₂ z) (k₃ z) (k₄ z)) ⟨α, rfl⟩)
  rw [e₁, e₂, e₃] at h5
  have t₁ := o₁.sign_mul_self (k₁ z).corner_op (k₁ z).isInvertible
  have t₂ := o₂.sign_mul_self (k₂ z).corner_op (k₂ z).isInvertible
  have t₃ := o₃.sign_mul_self (k₃ z).corner_op (k₃ z).isInvertible
  have t₄ := o₄.sign_mul_self (k₄ z).corner_op (k₄ z).isInvertible
  have t₃' := o₃.sign_mul_self g₃.corner_op g₃.isInvertible
  have t₄' := o₄.sign_mul_self g₄.corner_op g₄.isInvertible
  rw [q₃] at t₃'
  rw [q₄] at t₄'
  have t₅ : relSign (B.toContinuousLinearMap ∘L (k₁ z).pair (k₂ z))
      ((k₃ z).pair (k₄ z) ∘L A.toContinuousLinearMap) * relSign (B.toContinuousLinearMap ∘L
        (k₁ z).pair (k₂ z)) ((k₃ z).pair (k₄ z) ∘L A.toContinuousLinearMap) = 1 := by
    rcases relSign_eq_one_or i₁ i₂ (hmem z (k₁ z) (k₂ z) (k₃ z) (k₄ z)) with h | h <;> simp [h]
  generalize relSign (B.toContinuousLinearMap ∘L (k₁ z).pair (k₂ z))
      ((k₃ z).pair (k₄ z) ∘L A.toContinuousLinearMap) = r at h5 t₅
  generalize o₁.sign z (k₁ z).op = x₁ at *
  generalize o₂.sign z (k₂ z).op = x₂ at *
  generalize o₃.sign z (k₃ z).op = x₃ at *
  generalize o₄.sign z (k₄ z).op = x₄ at *
  have u₃ : s₃ * s₃ = 1 := by linear_combination t₃' - s₃ * s₃ * t₃
  have u₄ : s₄ * s₄ = 1 := by linear_combination t₄' - s₄ * s₄ * t₄
  have hN : (x₁ * x₂ * (x₃ * x₄) * r) * (x₁ * x₂ * (x₃ * x₄) * r) = 1 := by
    have : (x₁ * x₂ * (x₃ * x₄) * r) * (x₁ * x₂ * (x₃ * x₄) * r) =
      (x₁ * x₁) * (x₂ * x₂) * ((x₃ * x₃) * (x₄ * x₄)) * (r * r) := by ring
    rw [this, t₁, t₂, t₃, t₄, t₅]
    norm_num
  have h6 : s₁ * s₂ * (s₃ * s₄) = 1 := by
    linear_combination (-(x₁ * x₂ * (x₃ * x₄) * r)) * h5 - (s₁ * s₂ * (s₃ * s₄) - 1) * hN
  linear_combination (s₃ * s₄) * h6 - s₁ * s₂ * s₄ * s₄ * u₃ - s₁ * s₂ * u₄

end Orientation

/-- **Cutting and pasting, with symmetries.**  Let four families of Fredholm operators commute with
the maps of an exchange up to compact operators, and let symmetries of the families commute with
these maps.  Then the signs by which the symmetries turn orientations have the same product for the
first two families and for the last two. -/
theorem Exchange.mul_eq_mul {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃]
    [NormedSpace ℝ X₃] [NormedAddCommGroup X₄] [NormedSpace ℝ X₄] [NormedAddCommGroup Y₁]
    [InnerProductSpace ℝ Y₁] [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂]
    [NormedAddCommGroup Y₃] [InnerProductSpace ℝ Y₃] [NormedAddCommGroup Y₄]
    [InnerProductSpace ℝ Y₄] [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃]
    [CompleteSpace X₄] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₄]
    (S : Exchange ℝ X₁ X₂ X₃ X₄) (T : Exchange ℝ Y₁ Y₂ Y₃ Y₄) {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] {D₁ : Z → X₁ →L[ℝ] Y₁} {D₂ : Z → X₂ →L[ℝ] Y₂} {D₃ : Z → X₃ →L[ℝ] Y₃}
    {D₄ : Z → X₄ →L[ℝ] Y₄} (hD₁ : Continuous D₁) (hD₂ : Continuous D₂) (hD₃ : Continuous D₃)
    (hD₄ : Continuous D₄) (hF₁ : ∀ z, IsFredholm (D₁ z)) (hF₂ : ∀ z, IsFredholm (D₂ z))
    (hF₃ : ∀ z, IsFredholm (D₃ z)) (hF₄ : ∀ z, IsFredholm (D₄ z))
    (h₁₃ : ∀ z, IsCompactOperator (D₃ z ∘L S.outer₁₃ - T.outer₁₃ ∘L D₁ z))
    (h₁₄ : ∀ z, IsCompactOperator (D₄ z ∘L S.inner₁₄ - T.inner₁₄ ∘L D₁ z))
    (h₂₃ : ∀ z, IsCompactOperator (D₃ z ∘L S.inner₂₃ - T.inner₂₃ ∘L D₂ z))
    (h₂₄ : ∀ z, IsCompactOperator (D₄ z ∘L S.outer₂₄ - T.outer₂₄ ∘L D₂ z))
    {o₁ : Orientation D₁} {o₂ : Orientation D₂} {o₃ : Orientation D₃} {o₄ : Orientation D₄}
    {z z' : Z} {a₁ : X₁ ≃L[ℝ] X₁} {a₂ : X₂ ≃L[ℝ] X₂} {a₃ : X₃ ≃L[ℝ] X₃} {a₄ : X₄ ≃L[ℝ] X₄}
    {b₁ : Y₁ ≃L[ℝ] Y₁} {b₂ : Y₂ ≃L[ℝ] Y₂} {b₃ : Y₃ ≃L[ℝ] Y₃} {b₄ : Y₄ ≃L[ℝ] Y₄} {s₁ s₂ s₃ s₄ : ℤ}
    (t₁ : o₁.IsTurned o₁ z z' a₁ b₁ s₁) (t₂ : o₂.IsTurned o₂ z z' a₂ b₂ s₂)
    (t₃ : o₃.IsTurned o₃ z z' a₃ b₃ s₃) (t₄ : o₄.IsTurned o₄ z z' a₄ b₄ s₄)
    (hS₁₃ : ∀ x, S.outer₁₃ (a₁ x) = a₃ (S.outer₁₃ x))
    (hS₁₄ : ∀ x, S.inner₁₄ (a₁ x) = a₄ (S.inner₁₄ x))
    (hS₂₃ : ∀ x, S.inner₂₃ (a₂ x) = a₃ (S.inner₂₃ x))
    (hS₂₄ : ∀ x, S.outer₂₄ (a₂ x) = a₄ (S.outer₂₄ x))
    (hT₁₃ : ∀ y, T.outer₁₃ (b₁ y) = b₃ (T.outer₁₃ y))
    (hT₁₄ : ∀ y, T.inner₁₄ (b₁ y) = b₄ (T.inner₁₄ y))
    (hT₂₃ : ∀ y, T.inner₂₃ (b₂ y) = b₃ (T.inner₂₃ y))
    (hT₂₄ : ∀ y, T.outer₂₄ (b₂ y) = b₄ (T.outer₂₄ y)) : s₁ * s₂ = s₃ * s₄ := by
  have hU (x : X₁ × X₂) : S.equiv x =
      (S.outer₁₃ x.1 + S.inner₂₃ x.2, -S.inner₁₄ x.1 + S.outer₂₄ x.2) := rfl
  have hV (y : Y₁ × Y₂) : T.equiv y =
      (T.outer₁₃ y.1 + T.inner₂₃ y.2, -T.inner₁₄ y.1 + T.outer₂₄ y.2) := rfl
  refine Orientation.IsTurned.mul_eq_mul (U := S.equiv) (V := T.equiv) hD₁ hD₂ hD₃ hD₄ hF₁ hF₂ hF₃
    hF₄ (fun w => mem_approximable_prod ?_ ?_) t₁ t₂ t₃ t₄ (fun x => ?_) fun y => ?_
  · refine mem_approximable_of_isCompactOperator ?_
    have hK := ((h₁₃ w).comp_clm (.fst ℝ X₁ X₂)).add ((h₂₃ w).comp_clm (.snd ℝ X₁ X₂))
    refine (congrArg IsCompactOperator (funext fun x => ?_)).mp hK
    change D₃ w (S.outer₁₃ x.1) - T.outer₁₃ (D₁ w x.1) +
      (D₃ w (S.inner₂₃ x.2) - T.inner₂₃ (D₂ w x.2)) =
        D₃ w (S.outer₁₃ x.1 + S.inner₂₃ x.2) - (T.outer₁₃ (D₁ w x.1) + T.inner₂₃ (D₂ w x.2))
    rw [map_add]
    abel
  · refine mem_approximable_of_isCompactOperator ?_
    have hK := ((h₂₄ w).comp_clm (.snd ℝ X₁ X₂)).sub ((h₁₄ w).comp_clm (.fst ℝ X₁ X₂))
    refine (congrArg IsCompactOperator (funext fun x => ?_)).mp hK
    change D₄ w (S.outer₂₄ x.2) - T.outer₂₄ (D₂ w x.2) -
      (D₄ w (S.inner₁₄ x.1) - T.inner₁₄ (D₁ w x.1)) =
        D₄ w (-S.inner₁₄ x.1 + S.outer₂₄ x.2) - (-T.inner₁₄ (D₁ w x.1) + T.outer₂₄ (D₂ w x.2))
    rw [map_add, map_neg]
    abel
  · rw [hU, hU]
    simp only [hS₁₃, hS₁₄, hS₂₃, hS₂₄, map_add, map_neg]
  · rw [hV, hV]
    simp only [hT₁₃, hT₁₄, hT₂₃, hT₂₄, map_add, map_neg]

end FurtherProofs.InstantonKnot
