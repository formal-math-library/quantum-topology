/-
The structure of the fingered twisted code is the twist.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Strip
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Bands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Cancel
import Canon.Lemmas.BorderedFloer.GeometricTwist.Matrix

/-!
# The structure of the fingered code

Without the label `3` the kept generators have the arrows of the twisted code with the face of
the corner `2` marked.  The generators on the near side lead by the identity to those on the far
side; cancelling them adds the detours, which are the arrows of the twist that this marking lost.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_fingerCode`: the structure is the twist.
-/

open Function Matrix BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  BorderedFloer.CurveTwist BorderedFloer.CurveClassification HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {up : Fin m → Fin (g + 1)}

/-- The five kinds of coefficients without the label `3`. -/
def IsShortLabel (k l : Fin 4) (J : Finset (ZMod 4)) : Prop :=
  (k, l, J) ∈ ({(0, 0, ∅), (1, 1, ∅), (0, 1, {1}), (1, 2, {2}), (0, 2, {1, 2})} :
    Finset (Fin 4 × Fin 4 × Finset (ZMod 4)))

theorem coe_ρ_of_isShortLabel {k l : Fin 4} {K : Finset (ZMod 4)} (h : IsShortLabel k l K)
    (J : Finset (ZMod 4)) : (TorusAlgebra.ρ J).1 k l = if J = K then 1 else 0 := by
  obtain ⟨h00, h11, h01, h12, -, h02, -⟩ := coe_ρ_apply J
  simp only [IsShortLabel, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  exacts [h00, h11, h01, h12, h02]

theorem three_notMem_of_isShortLabel {k l : Fin 4} {K : Finset (ZMod 4)}
    (h : IsShortLabel k l K) : (3 : ZMod 4) ∉ K := by
  simp only [IsShortLabel, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;> decide

/-- A coefficient of the structure matrix that sees one set of labels. -/
theorem block_eq_count {N : ℕ} {q₀ : Fin N} {f : Fin N × ZMod 4 → Fin N × ZMod 4}
    {low' : Fin N → Fin g ⊕ Fin 2} {up' : Fin N → Fin (g + 1)} {Q : Finset (Fin N × ZMod 4)}
    (hf : ∀ d, f (f d) = d) (hQ : ∀ d, faceNext f d ∈ Q ↔ d ∈ Q) {k l : Fin 4}
    {K : Finset (ZMod 4)} (hρ : ∀ J, (TorusAlgebra.ρ J).1 k l = if J = K then 1 else 0)
    (x y : {x : Finset (Fin N) // IsBorderedGenerator q₀ low' up' x}) :
    block (typeDMatrix q₀ f low' up' Q) k l x y =
      if sideIdem k = generatorIdem low' x.1 ∧ sideIdem l = generatorIdem low' y.1 then
        labelCount q₀ f Q K x.1 y.1
      else 0 := by
  rw [block_typeDMatrix hf hQ]
  simp [hρ]

variable (s : TwistSite p₀ edge low P n) (R : ℕ) (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
  (hlt : ∀ k < R, (s.pt k, s.dir k) ∉ P) (h : IsLoopCode p₀ edge low P)
  (h' : IsLoopCode (kept R (old n p₀)) (fingerEdge s R) (fingerLow s R) (fingerMarked s R))
  {N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}}
  (hi : ∀ x, N.idem x = generatorIdem low x.1) (hδ : N.δ = typeDMatrix p₀ edge low up P)
  {N₂ : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}}
  (hi₂ : ∀ x, N₂.idem x = generatorIdem low x.1)
  (hδ₂ : N₂.δ = typeDMatrix p₀ edge low up (P ∪ faceOf edge (p₀, 2)))

include h hi hδ in
theorem block_eq_count_old {k l : Fin 4} {K : Finset (ZMod 4)}
    (hρ : ∀ J, (TorusAlgebra.ρ J).1 k l = if J = K then 1 else 0)
    (x y : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}) :
    block N.δ k l x y =
      if sideIdem k = N.idem x ∧ sideIdem l = N.idem y then labelCount p₀ edge P K x.1 y.1
      else 0 := by
  rw [hδ, block_eq_count h.edge_edge h.faceNext_mem hρ, hi, hi]

include s h hi hδ hi₂ hδ₂ in
/-- Without the label `3` the twist is given by the counts of the twisted code with the face of
the corner `2` marked. -/
theorem block_twistδ_eq {k l : Fin 4} {K : Finset (ZMod 4)} (hK : IsShortLabel k l K)
    (u v : TwistGen N.idem) :
    block (twistδ N) k l u v =
      if sideIdem k = twistIdem N.idem u ∧ sideIdem l = twistIdem N.idem v then
        labelCount (old n p₀) s.twistEdge (twistMarkTwo s) K (s.generatorMap up u).1
          (s.generatorMap up v).1
      else 0 := by
  obtain ⟨i₂, δ₂, hc, hsq⟩ := N₂
  obtain rfl : i₂ = N.idem := funext fun x => (hi₂ x).trans (hi x).symm
  have hsmall : HasSmallFaces p₀ edge (P ∪ faceOf edge (p₀, 2)) :=
    fun d hd => h.hasSmallFaces d fun hP => hd (Finset.mem_union_left _ hP)
  let N₂ : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} := ⟨N.idem, δ₂, hc, hsq⟩
  have h23 : ∀ {k l : Fin 4} {J : Finset (ZMod 4)}, (2 : ZMod 4) ∉ J →
      (∀ J', (TorusAlgebra.ρ J').1 k l = if J' = J then 1 else 0) →
      block N₂.δ k l = block N.δ k l := fun hJ hρ => Matrix.ext fun x y => by
    rw [block_eq_count_old h hi hδ hρ, hi, hi, show N₂.δ = _ from hδ₂,
      block_eq_count s.edge_edge (markTwo s).faceNext_mem_iff hρ, labelCount_markTwo s hJ]
  have e00 := h23 (Finset.notMem_empty _) fun J => (coe_ρ_apply J).1
  have e11 := h23 (Finset.notMem_empty _) fun J => (coe_ρ_apply J).2.1
  have e01 := h23 (J := {1}) (by decide) fun J => (coe_ρ_apply J).2.2.1
  have e23 := h23 (J := {3}) (by decide) fun J => (coe_ρ_apply J).2.2.2.2.1
  have hblock : block (twistδ N) k l = block (twistδ N₂) k l := by
    simp only [IsShortLabel, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hK
    rcases hK with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      simp only [twistδ, block_ofParts_00, block_ofParts_11, block_ofParts_01, block_ofParts_12,
        block_ofParts_02, e00, e11, e01, e23] <;> rfl
  rw [hblock, ← (markTwo s).generatorIdem_generatorMap (i := N.idem) hi u,
    ← (markTwo s).generatorIdem_generatorMap (i := N.idem) hi v]
  refine Eq.trans ?_ (block_eq_count (markTwo s).twistEdge_twistEdge
    (markTwo s).faceNext_mem_twistBase (coe_ρ_of_isShortLabel hK) _ _)
  exact congrArg (fun a : TorusAlgebra => a.1 k l)
    ((markTwo s).typeDMatrix_twist (two_mem_markTwo s) hsmall N₂ hi hδ₂ u v).symm

include hR hRP hlt h h' hi hδ hi₂ hδ₂ in
/-- **The structure of the fingered twisted code is homotopy equivalent to the twist** of that of
the old code. -/
theorem isHomotopyEquivalent_fingerCode
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hup' : ∀ d, ¬IsAlphaEnd (kept R (old n p₀)) d →
      fingerUp s R up (fingerEdge s R d).1 = fingerUp s R up d.1)
    (N' : TypeD {z : Finset (Fin (m + n + (R + R))) //
      IsBorderedGenerator (kept R (old n p₀)) (fingerLow s R) (fingerUp s R up) z})
    (hi' : ∀ z, N'.idem z = generatorIdem (fingerLow s R) z.1)
    (hδ' : N'.δ = typeDMatrix (kept R (old n p₀)) (fingerEdge s R) (fingerLow s R)
      (fingerUp s R up) (fingerMarked s R)) :
    (CurveTwist.twist N).IsHomotopyEquivalent N' := by
  let e := Equiv.ofBijective _ (fingerGen_bijective (up := up) s R (i := N.idem) hi hR)
  let ix := fingerIdem (up := up) s R (i := N.idem)
  have hidx : ∀ u, N'.idem (e u) = ix u := fun u =>
    (hi' _).trans (generatorIdem_fingerGen s R hi hR u)
  let M : TypeD (TwistGen N.idem ⊕ (ReachedGen up s R ⊕ ReachedGen up s R)) :=
    { idem := ix
      δ := N'.δ.submatrix e e
      idem_mul_δ_mul_idem := fun u v => by
        rw [← hidx u, ← hidx v]
        exact N'.idem_mul_δ_mul_idem _ _
      δ_mul_δ := by rw [Matrix.submatrix_mul_equiv, N'.δ_mul_δ]; rfl }
  -- coefficients by counts
  let c := fun J (u v : TwistGen N.idem ⊕ (ReachedGen up s R ⊕ ReachedGen up s R)) =>
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) J (fingerGen up s R u).1
      (fingerGen up s R v).1
  have hM : ∀ {k l : Fin 4} {K : Finset (ZMod 4)},
      (∀ J, (TorusAlgebra.ρ J).1 k l = if J = K then 1 else 0) → ∀ u v,
      block M.δ k l u v = if sideIdem k = ix u ∧ sideIdem l = ix v then c K u v else 0 := by
    intro k l K hρ u v
    have hb : block M.δ k l u v = block N'.δ k l (fingerGen up s R u) (fingerGen up s R v) := rfl
    rw [hb, hδ', block_eq_count h'.edge_edge h'.faceNext_mem hρ,
      generatorIdem_fingerGen s R hi hR, generatorIdem_fingerGen s R hi hR]
  have hsupp : ∀ {k l : Fin 4} {u v}, ¬(ix u = sideIdem k ∧ ix v = sideIdem l) →
      block M.δ k l u v = 0 := fun {k l u v} hn =>
    not_not.1 fun hne => hn (idem_of_block_ne_zero isCompatible_δ hne)
  have ρ12 := fun J => (coe_ρ_apply J).2.2.2.1
  have ρ23 := fun J => (coe_ρ_apply J).2.2.2.2.1
  have hshort : ∀ {k l : Fin 4} {K}, IsShortLabel k l K → ∀ u v,
      block M.δ k l (.inl u) (.inl v) = block (twistδ N) k l u v := fun {k l K} hK u v => by
    rw [hM (coe_ρ_of_isShortLabel hK), block_twistδ_eq s h hi hδ hi₂ hδ₂ hK]
    refine if_congr Iff.rfl ?_ rfl
    exact labelCount_kept s R hR hRP h.hasSmallFaces (three_notMem_of_isShortLabel hK) _ _
  have h02 : ∀ u v, block M.δ 0 2 u v = 0 := fun u v => by
    have := congrFun (congrFun (block_02_eq_zero (up := fingerUp s R up) h')
      (fingerGen up s R u)) (fingerGen up s R v)
    rw [← hδ'] at this
    exact this
  have h13 : ∀ u v, block M.δ 1 3 u v = 0 := fun u v => by
    have := congrFun (congrFun (block_13_eq_zero (up := fingerUp s R up) h')
      (fingerGen up s R u)) (fingerGen up s R v)
    rw [← hδ'] at this
    exact this
  have h03 : block M.δ 0 3 = block M.δ 2 3 * (block M.δ 1 2 * block M.δ 0 1) := by
    ext u v
    have := congrFun (congrFun (block_03_eq (up := fingerUp s R up) h' hup')
      (fingerGen up s R u)) (fingerGen up s R v)
    rw [← hδ'] at this
    refine this.trans ?_
    simp only [Matrix.mul_apply]
    refine (e.sum_comp _).symm.trans (Finset.sum_congr rfl fun w _ => ?_)
    refine congrArg _ ?_
    exact (e.sum_comp _).symm
  -- counts at the finger
  have hY : ∀ y : ReachedGen up s R, N.idem y.1 = 0 := fun y => by
    obtain ⟨k, hk, hk', hky⟩ := exists_pt_of_reached s R y.2
    rw [hi]
    exact (s.generatorIdem_eq_zero_iff y.1.2).2 ⟨k, hk, hk'.trans hR, hky⟩
  have near_notMem : ∀ (v : TwistGen N.idem) k, 1 ≤ k → k ≤ R →
      near s R k ∉ (fingerGen up s R (.inl v)).1 := fun v k a b => near_notMem_kept s R a b
  have toNear : ∀ {J}, (3 : ZMod 4) ∉ J → ∀ v (y : ReachedGen up s R),
      c J (.inl v) (.inr (.inl y)) = 0 := fun hJ v y =>
    labelCount_to_near s R hR hRP hJ y.1.2 y.2 (near_notMem v)
  have fromNear : ∀ {J}, (3 : ZMod 4) ∉ J → ∀ v (y : ReachedGen up s R),
      c J (.inr (.inl y)) (.inl v) = 0 := fun hJ v y =>
    labelCount_near_kept s R hR hRP hJ y.1.2 y.2 _
  let E : Matrix (ReachedGen up s R) (TwistGen N.idem) (ZMod 2) := Matrix.of fun y v =>
    if v = Sum.inr ⟨y.1, hY y⟩ then 1 else 0
  have hE : ∀ y v, block M.δ 2 3 (.inr (.inl y)) (.inl v) = E y v := fun y v => by
    rw [hM ρ23]
    show (if sideIdem 2 = 0 ∧ sideIdem 3 = twistIdem N.idem v then labelCount _ _ _ _
      (y.1.1.image (sideCrossing s R (near s R))) ((s.generatorMap up v).1.image (kept R)) else 0) = _
    rw [labelCount_three_near s R hR h' y.1.2 y.2 (s.generatorMap up v).2]
    have hiff : (s.generatorMap up v).1 = y.1.1.image (s.mainCrossing true) ↔
        v = Sum.inr ⟨y.1, hY y⟩ :=
      ⟨fun e => (s.generatorMap_bijective hi).1 (Subtype.ext e), fun e => e ▸ rfl⟩
    simp only [E, Matrix.of_apply, hiff]
    split_ifs with a b c <;> try rfl
    exact absurd ⟨rfl, by rw [c]; rfl⟩ a
  have hC12 : ∀ x y, block M.δ 1 2 (.inl (.inl x)) (.inr (.inr y)) = block N.δ 1 2 x y.1 :=
    fun x y => by
      rw [hM ρ12, block_eq_count_old h hi hδ ρ12, hY y]
      exact if_congr Iff.rfl (labelCount_two_far s R hR hRP h' h hlt x.2 y.1.2 y.2) rfl
  have hC12' : ∀ r y, block M.δ 1 2 (.inl (.inr r)) (.inr (.inr y)) = 0 := fun r y => by
    rw [hM ρ12]
    exact ite_eq_right_iff.2 fun _ => labelCount_two_copy s R hR hRP h' h r.1.2
      ((hi r.1).symm.trans r.2) y.1.2 y.2
  have hD12 : ∀ x y, ¬Reached s R y.1 → block N.δ 1 2 x y = 0 := fun x y hy => by
    rw [block_eq_count_old h hi hδ ρ12]
    exact ite_eq_right_iff.2 fun _ => not_not.1 fun hne =>
      hy (reached_of_labelCount_two s R hR hRP h x.2 y.2 hne)
  have hN23 : ∀ {x w}, N.idem x ≠ 0 → block N.δ 2 3 x w = 0 := fun hx =>
    not_not.1 fun hne => hx (idem_of_block_ne_zero isCompatible_δ hne).1
  have zero12 : ∀ r y, block M.δ 1 2 (.inl (.inr r)) (.inr y) = 0 := fun r y => by
    rcases y with y | y
    · rw [hM ρ12, toNear (by decide), ite_self]
    · exact hC12' r y
  -- the square of the matrix gives the arrows to the far side
  have hΓ : ∀ (u : TwistGen N.idem) y, block M.δ 0 0 (.inl u) (.inr (.inr y)) =
      Sum.elim (fun x => (block N.δ 2 3 * block N.δ 1 2) x y.1) 0 u := by
    rintro (x | r) y
    swap
    · exact hsupp fun hc => one_ne_zero (show (1 : ZMod 2) = 0 from hc.1)
    show _ = (block N.δ 2 3 * block N.δ 1 2) x y.1
    by_cases hx : N.idem x = 0
    swap
    · rw [hsupp (k := 0) (u := .inl (.inl x)) fun hc => hx hc.1, Matrix.mul_apply]
      exact (Finset.sum_eq_zero fun w _ => by rw [hN23 hx, zero_mul]).symm
    have hsq := congrArg (fun f => block f 1 2 (.inl (.inr ⟨x, hx⟩)) (.inr (.inr y))) M.δ_mul_δ
    simp only [block_zero, Matrix.zero_apply] at hsq
    rw [block_mul_12, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at hsq
    have h11z : ∀ w, block M.δ 1 1 (.inl (.inr ⟨x, hx⟩)) (.inr w) = 0 := fun w =>
      hsupp fun hc => by rcases w with w | w <;> exact zero_ne_one (show (0 : ZMod 2) = 1 from hc.2)
    have h11 : ∀ w, block M.δ 1 1 (.inl (.inr ⟨x, hx⟩)) (.inl (.inl w)) =
        block N.δ 2 3 x w := fun w => by
      rw [hshort (K := ∅) (by simp [IsShortLabel])]
      simp [twistδ, incl, Matrix.mul_apply]
    have h12 : ∀ w, block M.δ 1 2 (.inl (.inr ⟨x, hx⟩)) (.inl w) =
        if w = Sum.inl x then 1 else 0 := fun w => by
      rw [hshort (K := {2}) (by simp [IsShortLabel])]
      rcases w with w | w <;> simp [twistδ, incl, eq_comm]
    simp only [Fintype.sum_sum_type, h11, h11z, h12, hC12, hC12', zero12, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsq
    rw [Matrix.mul_apply]
    exact (CharTwo.add_eq_zero.1 hsq).symm
  -- the three products through the copies
  let F : Matrix (ReachedGen up s R) (TwistGen N.idem) (ZMod 2) := Matrix.of fun y v =>
    Sum.elim (fun z => block N.δ 0 1 y.1 z) 0 v
  have hF : ∀ y v, block M.δ 0 3 (.inr (.inl y)) (.inl v) = F y v := fun y v => by
    rw [h03, Matrix.mul_apply, Fintype.sum_sum_type]
    have h23X : ∀ w, block M.δ 2 3 (.inr (.inl y)) (.inr w) = 0 := fun w =>
      hsupp fun hc => by rcases w with w | w <;> exact zero_ne_one (show (0 : ZMod 2) = 1 from hc.2)
    simp only [hE, h23X, zero_mul, Finset.sum_const_zero, add_zero, E, Matrix.of_apply, ite_mul,
      one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_eq_single (Sum.inl y.1)]
    · simp only [zero12, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hshort (K := {2}) (by simp [IsShortLabel]), hshort (K := {1}) (by simp [IsShortLabel])]
      rcases v with v | v <;> simp [twistδ, F, incl]
    · intro w _ hw
      rw [hshort (K := {2}) (by simp [IsShortLabel])]
      rcases w with w | w
      · simp [twistδ, incl, show ¬(y.1 = w) from fun e => hw (e ▸ rfl)]
      · simp [twistδ]
    · simp
  let VX : Matrix (TwistGen N.idem) (ReachedGen up s R) TorusAlgebra := Matrix.of fun u y =>
    M.δ (.inl u) (.inr (.inr y))
  let XV : Matrix (ReachedGen up s R) (TwistGen N.idem) TorusAlgebra := Matrix.of fun y v =>
    M.δ (.inr (.inl y)) (.inl v)
  let VV : Matrix (TwistGen N.idem) (TwistGen N.idem) TorusAlgebra := Matrix.of fun u v =>
    M.δ (.inl u) (.inl v)
  have hVX : ∀ {k l : Fin 4}, sideIdem l ≠ 0 → block VX k l = 0 := fun hl =>
    Matrix.ext fun u y => hsupp fun hc => hl hc.2.symm
  have hXV : ∀ {k l : Fin 4}, sideIdem k ≠ 0 → block XV k l = 0 := fun hk =>
    Matrix.ext fun y v => hsupp fun hc => hk hc.1.symm
  have x00 : block XV 0 0 = 0 := Matrix.ext fun y v => by
    show block M.δ 0 0 (.inr (.inl y)) (.inl v) = 0
    rw [hM (fun J => (coe_ρ_apply J).1), fromNear (Finset.notMem_empty _), ite_self]
  have x01 : block XV 0 1 = 0 := Matrix.ext fun y v => by
    show block M.δ 0 1 (.inr (.inl y)) (.inl v) = 0
    rw [hM (fun J => (coe_ρ_apply J).2.2.1), fromNear (by decide), ite_self]
  have x02 : block XV 0 2 = 0 := Matrix.ext fun y v => h02 _ _
  have v02 : block VX 0 2 = 0 := Matrix.ext fun u y => h02 _ _
  have x23 : block XV 2 3 = E := Matrix.ext hE
  have x03 : block XV 0 3 = F := Matrix.ext hF
  have short : ∀ {k l : Fin 4} {K}, IsShortLabel k l K → block VV k l = block (twistδ N) k l :=
    fun hK => Matrix.ext (hshort hK)
  have vv23 : ∀ u w, block M.δ 2 3 (.inl u) w = 0 := fun u w => by
    rw [hM ρ23]
    exact ite_eq_right_iff.2 fun _ => labelCount_three_kept s R hR hRP h'
      (s.generatorMap up u).2 (fingerGen up s R w).2
  have vv13 : block VV 1 3 = 0 := Matrix.ext fun u v => h13 _ _
  have vv03 : block VV 0 3 = 0 := Matrix.ext fun u v => by
    show block M.δ 0 3 (.inl u) (.inl v) = 0
    rw [h03, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun w _ => by rw [vv23, zero_mul]
  have n13 : block N.δ 1 3 = 0 := hδ ▸ block_13_eq_zero h
  have n02 : block N.δ 0 2 = 0 := hδ ▸ block_02_eq_zero h
  have n03 : block N.δ 0 3 = block N.δ 2 3 * (block N.δ 1 2 * block N.δ 0 1) :=
    hδ ▸ block_03_eq h hup
  have hsum : ∀ (T : {x // IsBorderedGenerator p₀ low up x} → ZMod 2),
      (∀ y, ¬Reached s R y.1 → T y = 0) → ∑ y : ReachedGen up s R, T y.1 = ∑ y, T y := by
    intro T hT
    refine (Finset.sum_subtype (Finset.univ.filter fun y => Reached s R y.1) (by simp) T).symm.trans
      (Finset.sum_filter_of_ne fun y _ hne => not_not.1 fun hy => hne (hT y hy))
  have hT : ∀ (x : {x // IsBorderedGenerator p₀ low up x})
      (f : {x // IsBorderedGenerator p₀ low up x} → ZMod 2),
      ∑ y : ReachedGen up s R, (block N.δ 2 3 * block N.δ 1 2) x y.1 * f y.1 =
        ∑ y, (block N.δ 2 3 * block N.δ 1 2) x y * f y := fun x f =>
    hsum (fun y => (block N.δ 2 3 * block N.δ 1 2) x y * f y) fun y hy => by
      simp [Matrix.mul_apply, hD12 _ _ hy]
  have p23 : block VX 0 0 * E =
      fromBlocks 0 (block N.δ 2 3 * block N.δ 1 2 * (incl N.idem)ᵀ) 0 0 := Matrix.ext fun u v => by
    rw [Matrix.mul_apply]
    show ∑ y, block M.δ 0 0 (.inl u) (.inr (.inr y)) * E y v = _
    simp only [hΓ]
    rcases u with x | x <;> rcases v with z | z <;> simp only [E, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, reduceCtorEq, if_false,
      mul_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply]
    rw [mul_transpose_incl_apply]
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
      ((hT x fun y => if z.1 = y then 1 else 0).trans (by simp))
    simp [Subtype.ext_iff]
  have p13 : block VX 1 2 * E = fromBlocks 0 (block N.δ 1 2 * (incl N.idem)ᵀ) 0 0 :=
    Matrix.ext fun u v => by
    rw [Matrix.mul_apply]
    show ∑ y, block M.δ 1 2 (.inl u) (.inr (.inr y)) * E y v = _
    rcases u with x | x <;> rcases v with z | z <;> simp only [hC12, hC12', E, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, reduceCtorEq, if_false, mul_zero, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
    rw [mul_transpose_incl_apply]
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
      ((hsum (fun y => block N.δ 1 2 x y * if z.1 = y then 1 else 0)
        fun y hy => by simp [hD12 _ _ hy]).trans (by simp))
    simp [Subtype.ext_iff]
  have p03 : block VX 0 0 * F = fromBlocks (block N.δ 0 3) 0 0 0 := Matrix.ext fun u v => by
    rw [Matrix.mul_apply]
    show ∑ y, block M.δ 0 0 (.inl u) (.inr (.inr y)) * F y v = _
    simp only [hΓ]
    rcases u with x | x <;> rcases v with z | z <;> simp only [F, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
    rw [hT x fun y => block N.δ 0 1 y z, ← Matrix.mul_apply, Matrix.mul_assoc, ← n03]
  have v11 : block VX 1 1 = 0 := hVX (by decide)
  have v01 : block VX 0 1 = 0 := hVX (by decide)
  have v23 : block VX 2 3 = 0 := hVX (by decide)
  have v13 : block VX 1 3 = 0 := hVX (by decide)
  have v03 : block VX 0 3 = 0 := hVX (by decide)
  have key : twistδ N = VV + VX * XV := by
    have vv23' : block VV 2 3 = 0 := Matrix.ext fun u v => vv23 _ _
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [block_add, block_mul_00, block_mul_11, block_mul_01, block_mul_12, block_mul_23,
        block_mul_02, block_mul_13, block_mul_03, x00, x01, x02, x23, x03, v02, v11, v01, v23, v13,
        v03, vv23', vv13, vv03, p23, p13, p03, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    · exact (short (K := ∅) (by simp [IsShortLabel])).symm
    · exact (short (K := ∅) (by simp [IsShortLabel])).symm
    · exact (short (K := {1}) (by simp [IsShortLabel])).symm
    · exact (short (K := {2}) (by simp [IsShortLabel])).symm
    · simp [twistδ, n13]
    · exact (short (K := {1, 2}) (by simp [IsShortLabel])).symm
    · simp [twistδ, n13]
    · simp [twistδ, n02]
  have hiso : M.IsHomotopyEquivalent N' := CurveUniqueness.isHomotopyEquivalent_of_renaming e hidx
    fun u v => rfl
  refine CurveExistence.isHomotopyEquivalent_trans (CurveExistence.isHomotopyEquivalent_symm
    (isHomotopyEquivalent_of_cancel (N := M) (fun v => rfl) (fun y => rfl) (fun y y' => ?_)
      fun u v => ?_)) hiso
  · -- the identity across the finger
    refine TorusAlgebra.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show block M.δ 0 0 (.inr (.inl y)) (.inr (.inr y')) = _
      rw [hM fun J => (coe_ρ_apply J).1]
      show (if sideIdem 0 = 0 ∧ sideIdem 0 = 0 then labelCount _ _ _ ∅
        (y.1.1.image (sideCrossing s R (near s R))) (y'.1.1.image (sideCrossing s R (far s R)))
          else 0) = _
      rw [if_pos ⟨rfl, rfl⟩,
        labelCount_near_far s R hR hRP h.hasSmallFaces y.1.2 y'.1.2 y.2 y'.2]
      simp only [← Subtype.ext_iff]
      split_ifs <;> rfl
    · exact (hsupp (k := 1) (l := 1) (u := .inr (.inl y)) (v := .inr (.inr y'))
        fun hc => zero_ne_one (show (0 : ZMod 2) = 1 from hc.1)).trans
        (by split_ifs <;> rfl)
    · exact (hsupp (k := 0) (l := 1) (u := .inr (.inl y)) (v := .inr (.inr y'))
        fun hc => zero_ne_one (show (0 : ZMod 2) = 1 from hc.2)).trans
        (by split_ifs <;> rfl)
    · exact (hsupp (k := 1) (l := 2) (u := .inr (.inl y)) (v := .inr (.inr y'))
        fun hc => zero_ne_one (show (0 : ZMod 2) = 1 from hc.1)).trans
        (by split_ifs <;> rfl)
    · exact (hsupp (k := 2) (l := 3) (u := .inr (.inl y)) (v := .inr (.inr y'))
        fun hc => zero_ne_one (show (0 : ZMod 2) = 1 from hc.2)).trans
        (by split_ifs <;> rfl)
    · exact (h02 _ _).trans (by split_ifs <;> rfl)
    · exact (h13 _ _).trans (by split_ifs <;> rfl)
    · exact (hsupp (k := 0) (l := 3) (u := .inr (.inl y)) (v := .inr (.inr y'))
        fun hc => zero_ne_one (show (0 : ZMod 2) = 1 from hc.2)).trans
        (by split_ifs <;> rfl)
  · show twistδ N u v = _
    rw [key, Matrix.add_apply, Matrix.mul_apply]
    rfl

end FloerTheory.BorderedUniqueness
