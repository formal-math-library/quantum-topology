import Canon.FockGoncharov.DonaldsonThomas.Proofs.SignCoherence
import Canon.Lemmas.FurtherTheorems.QuantumDouble.SeedStep
import Canon.Lemmas.FurtherTheorems.QuantumDouble.SignedLattice
import Canon.Lemmas.FurtherTheorems.QuantumDouble.TorusSeed
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Twist

/-!
# Runs of quantum mutations of the double

A run of quantum mutations of the double of a feed with multipliers `1` is a monomial map followed
by two automorphisms of the skew field: a composite `Ξ` of twists by monomials in the elements
`X k` and a composite `Θ` of twists by monomials in the elements `X̃ k`.  The signs of the monomial
maps are those of the tropical run.  Each of the two automorphisms is the change of toric frames of
a run of quantum seeds with principal coefficients.

## Main definitions and results

* `FurtherTheorems.QuantumDouble.IsSplit`: the decomposition of a run.
* `FurtherTheorems.QuantumDouble.IsSplit.step`: one more mutation.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble Cluster.QuantumSeed
open GarsideBaxter.DonaldsonThomas (principalIndices inlIndex squarePart squarePart_matrixMutation)
open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The vector of a monomial in the generators `B`. -/
def bVec (a : I → ℤ) : I ⊕ I → ℤ := Sum.elim a 0

/-- The vector of a monomial in the generators `X`. -/
def xVec (c : I → ℤ) : I ⊕ I → ℤ := Sum.elim 0 c

/-- The exponents of the toric frame whose exchangeable variables are the generators `B`, followed
by `S`, and whose frozen variables are the generators `X`. -/
def frameT (S : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ)) : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ) :=
  AddMonoidHom.mk' (fun α => S (bVec fun j => α (Sum.inl j)) + xVec fun j => α (Sum.inr j))
    fun α β => by
      have h : bVec (fun j => (α + β) (Sum.inl j)) =
          bVec (fun j => α (Sum.inl j)) + bVec fun j => β (Sum.inl j) := by
        ext (j | j) <;> simp [bVec]
      have h' : xVec (fun j => (α + β) (Sum.inr j)) =
          xVec (fun j => α (Sum.inr j)) + xVec fun j => β (Sum.inr j) := by
        ext (j | j) <;> simp [xVec]
      rw [h, h', map_add]
      abel

/-- The exponents of the toric frame whose exchangeable variables are the inverses of the
generators `B`, followed by `S`, and whose frozen variables are the elements `X̃`. -/
def frameX (f : Feed I) (S : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ)) : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ) :=
  AddMonoidHom.mk' (fun α => tVec f (fun j => α (Sum.inr j)) - S (bVec fun j => α (Sum.inl j)))
    fun α β => by
      have h : bVec (fun j => (α + β) (Sum.inl j)) =
          bVec (fun j => α (Sum.inl j)) + bVec fun j => β (Sum.inl j) := by
        ext (j | j) <;> simp [bVec]
      have h' : tVec f (fun j => (α + β) (Sum.inr j)) =
          tVec f (fun j => α (Sum.inr j)) + tVec f fun j => β (Sum.inr j) := by
        simp only [tVec, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [h, h', map_add]
      abel

/-- **The decomposition of a run** of quantum mutations of the double from the feed `f` to the feed
`g`, with the values `φ`: a monomial map `S` followed by the automorphisms `Ξ` and `Θ`.  The lower
block of the exchange matrices gives the images of the generators `X k` and of the elements `X̃ k`
under `S`, and the automorphisms give the toric frames of the quantum seeds `T` and `U`. -/
structure IsSplit (f g : Feed I)
    (φ : (doubleFeed g).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField)
    (T : QuantumSeed laurentRoot⁻¹ (doubleFeed f).SkewField (principalIndices I))
    (U : QuantumSeed laurentRoot (doubleFeed f).SkewField (principalIndices I))
    (S : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ))
    (Θ Ξ : (doubleFeed f).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField) : Prop where
  /-- The monomial map is an isometry. -/
  isometry : ∀ x y, (doubleFeed f).torusForm (S x) (S y) = (doubleFeed g).torusForm x y
  /-- The values of the run. -/
  apply : ∀ x, φ (gen g x) = Θ (Ξ (gen f (S x)))
  /-- The second automorphism commutes with the twists by monomials in the elements `X̃`. -/
  comm : ∀ c z, Ξ (twist (doubleFeed f).torusForm_self (tVec f c) z) =
    twist (doubleFeed f).torusForm_self (tVec f c) (Ξ z)
  /-- The two seeds have the same exchange matrix. -/
  matrix_eq : U.B = T.B
  /-- The upper block of the exchange matrix. -/
  matrix_inl : ∀ j k, T.B (Sum.inl j) (inlIndex k) = g.ε k j
  /-- The images of the generators `X`. -/
  map_inr : ∀ k, S (Pi.single (Sum.inr k) 1) = xVec fun j => T.B (Sum.inr j) (inlIndex k)
  /-- The images of the elements `X̃`. -/
  map_tilde : ∀ k, S (tildeVec g k) = tVec f fun j => T.B (Sum.inr j) (inlIndex k)
  /-- The images of the monomials in the generators `B` are such monomials. -/
  map_inl : ∀ a j, S (bVec a) (Sum.inr j) = 0
  /-- The frame of the first seed. -/
  frame_fst : ∀ α, T.M α = Θ (gen f (frameT S α))
  /-- The form of the first seed. -/
  form_fst : ∀ α β, T.form α β = -(doubleFeed f).torusForm (frameT S α) (frameT S β)
  /-- The frame of the second seed. -/
  frame_snd : ∀ α, U.M α = Ξ (gen f (frameX f S α))
  /-- The form of the second seed. -/
  form_snd : ∀ α β, U.form α β = (doubleFeed f).torusForm (frameX f S α) (frameX f S β)

/-- The quantum mutation of the double of a feed with multipliers `1` in terms of twists. -/
theorem doubleMutation_gen_eq_twist {g g' : Feed I} (hg : ∀ k, g.d k = 1) (k : I) (hd : g'.d = g.d)
    (hε : g'.ε = matrixMutation id g.ε k) (x : I ⊕ I → ℤ) :
    doubleMutation g g' k hd hε (gen g' x) = twist (doubleFeed g).torusForm_self (tildeVec g k)
      ((twist (doubleFeed g).torusForm_self (Pi.single (Sum.inr k) 1)).symm
        (gen g (latticeMap g.ε k x))) := by
  have hq : qk g k = laurentRoot := by rw [qk, scale_eq_one hg, pow_one]
  have hX : ∀ y, (doubleFeed g).torusForm y (Pi.single (Sum.inr k) 1) = expX g k y := fun y => by
    rw [form_single_inr, scale_eq_one hg, Nat.cast_one, one_mul]
  have hT : ∀ y, (doubleFeed g).torusForm y (tildeVec g k) = expT k y := fun y => by
    rw [form_tildeVec, scale_eq_one hg, Nat.cast_one, one_mul]
  have hc := (DilogTwist.commute_ratio_ratio (q := laurentRoot) (commute_gen_tildeVec_gen_inr g k)
    (expT k (latticeMap g.ε k x)) (expX g k (latticeMap g.ε k x))).inv_right₀
  rw [doubleMutation_gen_aux, twist_twist_symm_e _ (by rw [hT, expT_single_inr]), hX, hT, hq,
    ← mul_assoc, hc.eq, mul_assoc]

/-- The entries of a mutated matrix, in terms of a sign of the column of the mutation. -/
theorem matrixMutation_of_sign {m n : Type*} [DecidableEq m] [DecidableEq n] (f : n → m)
    (B : Matrix m n ℤ) {i l : n} {j : m} (hj : j ≠ f i) (hl : l ≠ i) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : 0 ≤ s * B j i) :
    matrixMutation f B i j l = B j l + B j i * max (s * B (f i) l) 0 := by
  rw [matrixMutation_of_ne f B i j l hj hl]
  have h1 := max_zero_sub_max_neg_zero (B (f i) l)
  rcases hs with rfl | rfl
  · rw [one_mul] at h ⊢
    rw [max_eq_left h]
    linear_combination -B j i * h1
  · have h2 : B j i ≤ 0 := by omega
    rw [max_eq_right h2, neg_one_mul]
    ring

omit [Fintype I] [DecidableEq I] in
/-- The vector of a sum of exponents. -/
theorem xVec_add (c c' : I → ℤ) : xVec (c + c') = xVec c + xVec c' := by
  ext (j | j) <;> simp [xVec]

omit [Fintype I] [DecidableEq I] in
/-- The vector of a multiple of exponents. -/
theorem xVec_smul (n : ℤ) (c : I → ℤ) : xVec (n • c) = n • xVec c := by
  ext (j | j) <;> simp [xVec]

omit [Fintype I] [DecidableEq I] in
/-- The vector of the opposite exponents. -/
theorem xVec_neg (c : I → ℤ) : xVec (-c) = -xVec c := by
  ext (j | j) <;> simp [xVec]

/-- The vector of a sum of exponents. -/
theorem tVec_add (f : Feed I) (c c' : I → ℤ) : tVec f (c + c') = tVec f c + tVec f c' := by
  simp only [tVec, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The vector of a multiple of exponents. -/
theorem tVec_smul (f : Feed I) (n : ℤ) (c : I → ℤ) : tVec f (n • c) = n • tVec f c := by
  simp only [tVec, Pi.smul_apply, smul_assoc, Finset.smul_sum]

/-- The exponents of one monomial of the exchange relation at `k`, for a sign `s`. -/
def stepVec (B : Matrix (I ⊕ I) (principalIndices I) ℤ) (k : I) (s : ℤ) : I ⊕ I → ℤ :=
  fun j => max (-(s * B j (inlIndex k))) 0 - (Pi.single (Sum.inl k) 1 : I ⊕ I → ℤ) j

/-- The two exponent vectors of an exchange relation, in terms of a sign. -/
theorem stepVec_cases {v : ℚ[T;T⁻¹]ˣ} {F : Type*} [DivisionRing F] [Algebra ℚ[T;T⁻¹] F]
    (S : QuantumSeed v F (principalIndices I)) (k : I) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    stepVec S.B k s = S.ePlus (inlIndex k) ∧ stepVec S.B k (-s) = S.eMinus (inlIndex k) ∨
      stepVec S.B k s = S.eMinus (inlIndex k) ∧ stepVec S.B k (-s) = S.ePlus (inlIndex k) := by
  have h1 : stepVec S.B k 1 = S.eMinus (inlIndex k) := by
    funext j
    rw [stepVec, one_mul]
    rfl
  have h2 : stepVec S.B k (-1) = S.ePlus (inlIndex k) := by
    funext j
    rw [stepVec, neg_one_mul, neg_neg]
    rfl
  rcases hs with rfl | rfl
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h2, by rw [neg_neg]; exact h1⟩

/-- The frozen entries of a vector after the replacement of the basis vector of `k`. -/
theorem replaceBasis_stepVec_inr (B : Matrix (I ⊕ I) (principalIndices I) ℤ) {k : I} {s : ℤ}
    (hc : ∀ j, 0 ≤ s * B (Sum.inr j) (inlIndex k)) (α : I ⊕ I → ℤ) (j : I) :
    replaceBasis (inlIndex k : I ⊕ I) (stepVec B k s) α (Sum.inr j) = α (Sum.inr j) := by
  have h := hc j
  have h1 : max (-(s * B (Sum.inr j) (inlIndex k))) 0 = 0 := max_eq_right (by omega)
  have h2 : (inlIndex k : I ⊕ I) = Sum.inl k := rfl
  simp [replaceBasis_apply, h2, stepVec, h1]

/-- The exchangeable entries of a vector after the replacement of the basis vector of `k`. -/
theorem bVec_replaceBasis_stepVec (B : Matrix (I ⊕ I) (principalIndices I) ℤ) {g : Feed I} {k : I}
    {s : ℤ} (hB : ∀ j, B (Sum.inl j) (inlIndex k) = g.ε k j) (α : I ⊕ I → ℤ) :
    (bVec fun j => replaceBasis (inlIndex k : I ⊕ I) (stepVec B k s) α (Sum.inl j)) =
      latticeMap (s • g.ε) k (bVec fun j => α (Sum.inl j)) := by
  rw [bVec, bVec, latticeMap_elim]
  congr 1
  funext j
  have h2 : (inlIndex k : I ⊕ I) = Sum.inl k := rfl
  rcases eq_or_ne j k with rfl | hj
  · rw [coeffB_self]
    simp [replaceBasis_apply, h2, stepVec, hB, ε_self]
    ring
  · rw [coeffB_of_ne _ hj]
    simp [replaceBasis_apply, h2, stepVec, hB, hj]

/-- **One more mutation of a run.** -/
theorem IsSplit.step {f g g' : Feed I} (hf : ∀ k, f.d k = 1) (hg : ∀ k, g.d k = 1)
    {φ : (doubleFeed g).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField}
    {T : QuantumSeed laurentRoot⁻¹ (doubleFeed f).SkewField (principalIndices I)}
    {U : QuantumSeed laurentRoot (doubleFeed f).SkewField (principalIndices I)}
    {S : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ)}
    {Θ Ξ : (doubleFeed f).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField}
    (H : IsSplit f g φ T U S Θ Ξ) (k : I) (hd : g'.d = g.d) (hε : g'.ε = matrixMutation id g.ε k)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hc : ∀ j, 0 ≤ s * T.B (Sum.inr j) (inlIndex k)) :
    ∃ S' Θ' Ξ', IsSplit f g' ((doubleMutation g g' k hd hε).trans φ) (T.mutate (inlIndex k))
      (U.mutate (inlIndex k)) S' Θ' Ξ' := by
  have h0 := (doubleFeed f).torusForm_self
  have hg0 := (doubleFeed g).torusForm_self
  set c : I → ℤ := fun j => T.B (Sum.inr j) (inlIndex k) with hcdef
  set u := tVec f c with hu
  set w := xVec c with hw
  have hSu : S (tildeVec g k) = u := H.map_tilde k
  have hSw : S (Pi.single (Sum.inr k) 1) = w := H.map_inr k
  have huw : (doubleFeed f).torusForm u w = 0 := form_tVec_inr hf c c
  obtain ⟨A, B, hA0, hA1, hB0, hB1, hAc, hBc, hAB⟩ :=
    exists_signed_twists (R := ℚ[T;T⁻¹]) (t := laurentRoot) h0 huw hs
  set M := (latticeMap (s • g.ε) k).toAddMonoidHom with hM
  have hneg : -u = tVec f (-c) := by simp [hu, tVec]
  have hΞA : ∀ z, Ξ (A z) = A (Ξ z) := hAc Ξ (H.comm c) (by rw [hneg]; exact H.comm (-c))
  have hlow : ∀ l, (fun j => (T.mutate (inlIndex k)).B (Sum.inr j) (inlIndex l)) =
      if l = k then -c else (fun j => T.B (Sum.inr j) (inlIndex l)) + max (s * g.ε l k) 0 • c := by
    intro l
    funext j
    change matrixMutation _ T.B (inlIndex k) (Sum.inr j) (inlIndex l) = _
    split_ifs with h
    · rw [h, matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl)]
      rfl
    · rw [matrixMutation_of_sign _ _ (by simp [inlIndex]) (by simpa [inlIndex, Subtype.ext_iff])
        hs (hc j)]
      change _ + _ * max (s * T.B (Sum.inl k) (inlIndex l)) 0 = _
      rw [H.matrix_inl, mul_comm]
      rfl
  set e := stepVec T.B k s with hedef
  have he := stepVec_cases T k hs
  have he' := stepVec_cases U k hs
  rw [H.matrix_eq] at he'
  have hTG : ∀ α, frameT S (replaceBasis (inlIndex k : I ⊕ I) e α) = frameT (S.comp M) α := by
    intro α
    change S _ + xVec _ = S (M _) + xVec _
    rw [bVec_replaceBasis_stepVec T.B fun j => H.matrix_inl j k]
    simp only [hedef, replaceBasis_stepVec_inr T.B hc]
    rfl
  have hUG : ∀ α, frameX f S (replaceBasis (inlIndex k : I ⊕ I) e α) = frameX f (S.comp M) α := by
    intro α
    change tVec f _ - S _ = tVec f _ - S (M _)
    rw [bVec_replaceBasis_stepVec T.B fun j => H.matrix_inl j k]
    simp only [hedef, replaceBasis_stepVec_inr T.B hc]
    rfl
  have hb : ∀ a, (doubleFeed g).torusForm (bVec a) (tildeVec g k) = -a k := fun a =>
    form_tilde hg ..
  have hb' : ∀ a, (doubleFeed g).torusForm (bVec a) (Pi.single (Sum.inr k) 1) = -a k := fun a => by
    rw [form_inr hg]
    simp [bVec]
  have hTu : ∀ α, (doubleFeed f).torusForm (frameT S α) u = -α (inlIndex k : I ⊕ I) := by
    intro α
    change (doubleFeed f).torusForm (S _ + xVec _) u = _
    have h1 : (doubleFeed f).torusForm (xVec fun j => α (Sum.inr j)) u = 0 := by
      rw [form_antisymm h0, neg_eq_zero]
      exact form_tVec_inr hf c _
    rw [map_add, AddMonoidHom.add_apply, ← hSu, H.isometry, hb, hSu, h1, add_zero]
    rfl
  have hUw : ∀ α, (doubleFeed f).torusForm (frameX f S α) w = α (inlIndex k : I ⊕ I) := by
    intro α
    change (doubleFeed f).torusForm (tVec f _ - S _) w = _
    rw [map_sub, AddMonoidHom.sub_apply, hw, xVec, form_tVec_inr hf, ← xVec, ← hw, ← hSw,
      H.isometry, hb', zero_sub, neg_neg]
    rfl
  have hek : e (inlIndex k : I ⊕ I) = -1 := by
    rcases he with he | he
    · rw [hedef, he.1, T.ePlus_self]
    · rw [hedef, he.1, T.eMinus_self]
  have hE : IsTwisted laurentRoot⁻¹ (-(doubleFeed f).torusForm) (gen f) := by
    refine ⟨(isTwisted_gen f).1, fun x y => ?_⟩
    rw [(isTwisted_gen f).mul, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, inv_zpow', neg_neg]
  have hstep : stepVec T.B k (-s) = e + s • T.col (inlIndex k) := by
    funext j
    have h1 := max_zero_sub_max_neg_zero (s * T.B j (inlIndex k))
    change max (-(-s * T.B j (inlIndex k))) 0 - _ =
      max (-(s * T.B j (inlIndex k))) 0 - _ + s * T.B j (inlIndex k)
    rw [neg_mul, neg_neg]
    linear_combination h1
  have htil : tildeVec g k = bVec (fun j => T.B (Sum.inl j) (inlIndex k)) +
      Pi.single (Sum.inr k) 1 := by
    ext (j | j)
    · simp [tildeVec, bVec, H.matrix_inl]
    · simp [tildeVec, bVec, Pi.single_apply]
  have hcol : frameT S e + s • u = frameT S (stepVec T.B k (-s)) := by
    rw [hstep, map_add, map_zsmul]
    congr 2
    rw [← hSu, htil, map_add, hSw]
    rfl
  have hcol' : frameX f S e + s • w = frameX f S (stepVec T.B k (-s)) := by
    rw [hstep, map_add, map_zsmul]
    congr 2
    have h1 : frameX f S (T.col (inlIndex k)) =
        u - S (bVec fun j => T.B (Sum.inl j) (inlIndex k)) := rfl
    rw [h1, ← hSu, htil, map_add, hSw, add_sub_cancel_left]
  refine ⟨S.comp M, A.trans Θ, B.trans Ξ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact (H.isometry _ _).trans (form_latticeMap_sign hg hd hε hs x y)
  · intro x
    have hwv : (doubleFeed g).torusForm (Pi.single (Sum.inr k) 1) (tildeVec g k) = 0 := by
      rw [form_tilde hg]
      simp
    have h1 := map_twist_twist_symm (R := ℚ[T;T⁻¹]) (t := laurentRoot) h0 hg0 (φ := φ)
      (Φ := Ξ.trans Θ) (S := S) H.isometry H.apply hwv (latticeMap g.ε k x)
    have h2 : (if s = 1 then S (latticeMap g.ε k x) else S (latticeMap g.ε k x) -
        (doubleFeed f).torusForm (S (latticeMap g.ε k x)) w • w +
          (doubleFeed f).torusForm (S (latticeMap g.ε k x)) u • u) = S (M x) := by
      rcases hs with rfl | rfl
      · rw [if_pos rfl, hM, one_smul]
        rfl
      · rw [if_neg (by norm_num), ← hSu, ← hSw, H.isometry, H.isometry, ← map_zsmul, ← map_zsmul,
          ← map_sub, ← map_add, ← latticeMap_neg hg, hM, neg_one_smul]
        rfl
    rw [hSu, hSw, hAB, h2] at h1
    change φ (doubleMutation g g' k hd hε (gen g' x)) = Θ (A (Ξ (B (gen f (S (M x))))))
    rw [doubleMutation_gen_eq_twist hg, ← hΞA]
    exact h1
  · intro c' z
    have h1 : (doubleFeed f).torusForm (tVec f c') w = 0 := form_tVec_inr hf c' c
    exact (congrArg Ξ (hBc _ h1 z)).trans (H.comm c' _)
  · change matrixMutation _ U.B _ = matrixMutation _ T.B _
    rw [H.matrix_eq]
  · intro j l
    have h1 := congrFun (congrFun (squarePart_matrixMutation T.B k) j) l
    refine h1.trans ?_
    simp only [hε, matrixMutation, squarePart, Matrix.of_apply, id, H.matrix_inl,
      or_comm (a := j = k), mul_comm |g.ε k j|, mul_comm (g.ε k j), add_comm (|g.ε l k| * g.ε k j)]
  · intro l
    change S (latticeMap (s • g.ε) k _) = _
    rw [latticeMap_inr, map_add, map_zsmul, H.map_inr, hSw, hlow]
    split_ifs with h
    · rw [h, coeffX_self, xVec_neg, ← hcdef, ← hw]
      module
    · rw [coeffX_of_ne _ h, xVec_add, xVec_smul]
      rfl
  · intro l
    change S (latticeMap (s • g.ε) k _) = _
    rw [latticeMap_sign_tildeVec hg hε hs, hlow]
    split_ifs with h
    · rw [map_neg, hSu, hneg]
    · rw [map_add, map_zsmul, H.map_tilde, hSu, tVec_add, tVec_smul]
  · intro a j
    change S (latticeMap (s • g.ε) k _) _ = _
    rw [bVec, latticeMap_elim]
    exact H.map_inl _ j
  · intro α
    rw [← hTG]
    refine mutate_M_eq T (inlIndex k) (ω := -(doubleFeed f).torusForm) (fun x => ?_) hE H.form_fst
      H.frame_fst he (fun β hβ => hA0 _ ?_) ?_ α
    · rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, h0, neg_zero]
    · rw [hTu, hβ, neg_zero]
    · have h1 := hA1 (frameT S e) (by rw [hTu, hek, neg_neg])
      rw [hcol] at h1
      exact h1
  · intro α β
    rw [mutate_form_eq T (inlIndex k) (he.imp And.left And.left), H.form_fst, hTG, hTG]
  · intro α
    rw [← hUG]
    refine mutate_M_eq U (inlIndex k) h0 (isTwisted_gen f) H.form_snd
      H.frame_snd he' (fun β hβ => hB0 _ ?_) ?_ α
    · rw [hUw, hβ]
    · have h1 := hB1 (frameX f S e) (by rw [hUw, hek])
      rw [hcol'] at h1
      exact h1
  · intro α β
    rw [mutate_form_eq U (inlIndex k) (he'.imp And.left And.left), H.form_snd, hUG, hUG]

end FurtherTheorems.QuantumDouble
