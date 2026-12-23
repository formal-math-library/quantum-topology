/-
Both edges of the step on the twisted matrix are exact at `u = 1`, from hat vanishing at the tips.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ConeSplit
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EdgeHat

/-!
# The edges of the twisted step

At the last pair of points the difference of the multiplicities is zero or one, one only from
type r to type m.  At the tip `T` the discs of difference zero have the multiplicity at the base
point moved by a coboundary and the others are never at level zero; at the tip `B` the same holds
with the discs of difference zero from r to m as the others.  If the hat complexes at both tips are
exact, the cones that `hasTwoClasses_twistedMatrix` takes are exact.

## Main results

* `FloerTheory.TorsionNonvanishing.isExact_cone_sides`: both cones.
-/

open Set Matrix HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d m : ℕ} {α β : Fin d → Circle → S} {L R : Fin (m + 1) → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {G : Set (Gen α β)}

/-- **The squares of the two sides at `u = 1`.**  When a difference one comes only after none, the
side of difference zero squares to zero and commutes with that of difference one. -/
theorem sideMatrix_map_sq (h : TwistedInputs α β (Fin.append L R) J G)
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) [Fintype G]
    (hexp : ∀ x y : G, ∀ t : Disc α β J x.1 y.1, ∃ b : Bool,
      exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) =
        exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m)) + b.toNat)
    (hone : ∀ y w x : G,
      sideMatrix α β L R J G true y w * sideMatrix α β L R J G true w x = 0) :
    (sideMatrix α β L R J G false).map (atOne m) *
        (sideMatrix α β L R J G false).map (atOne m) = 0 ∧
      (sideMatrix α β L R J G false).map (atOne m) * (sideMatrix α β L R J G true).map (atOne m) +
        (sideMatrix α β L R J G true).map (atOne m) * (sideMatrix α β L R J G false).map (atOne m)
          = 0 := by
  set u : Tower (m + 1) := (towerUnit (m + 1) (Fin.last m) : Tower (m + 1))
  set A := sideMatrix α β L R J G false
  set A' := sideMatrix α β L R J G true
  have hA : A' * A' = 0 := Matrix.ext fun y x =>
    (Matrix.mul_apply).trans (Finset.sum_eq_zero fun w _ => hone y w x)
  have hM : twistedMatrix α β (Fin.append L R) J (turnUnits (m + 1)) G =
      A.map (towerC m) + u • A'.map (towerC m) := Matrix.ext (twistedMatrix_eq_sides h hexp)
  have hsq := h.twistedMatrix_mul_self hα hβ hαβ (turnUnits (m + 1))
  rw [hM] at hsq
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul,
    hA, Matrix.map_zero _ (map_zero (towerC m)), smul_zero, add_zero] at hsq
  have key : ∀ y x, (A * A) y x = 0 ∧ (A * A' + A' * A) y x = 0 := fun y x => by
    refine eq_zero_of_towerC_add_unit_mul ?_
    have := congrFun (congrFun hsq y) x
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.zero_apply] at this
    rw [Matrix.add_apply, map_add, ← this]
    ring
  constructor
  · rw [← Matrix.map_mul, show A * A = 0 from Matrix.ext fun y x => (key y x).1,
      Matrix.map_zero _ (map_zero _)]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      show A * A' + A' * A = 0 from Matrix.ext fun y x => (key y x).2,
      Matrix.map_zero _ (map_zero _)]

/-- The squares give the chain maps of the cones. -/
theorem chainMaps_of_blocks {X I K : Type*} [Fintype X] [Fintype I] [Fintype K] (e : I ⊕ K ≃ X)
    {N₀ N₁ : Matrix X X (ZMod 2)} {a : Matrix I I (ZMod 2)} {b : Matrix K K (ZMod 2)}
    {v k : Matrix K I (ZMod 2)} (h₀ : N₀.submatrix e e = fromBlocks a 0 v b)
    (h₁ : N₁.submatrix e e = fromBlocks 0 0 k 0) (hsq : N₀ * N₀ = 0)
    (hcomm : N₀ * N₁ + N₁ * N₀ = 0) :
    a * a = 0 ∧ b * b = 0 ∧ b * v = v * a ∧ b * k = k * a := by
  have e₀ : fromBlocks a 0 v b * fromBlocks a 0 v b = 0 := by
    rw [← h₀, submatrix_mul_equiv, hsq]
    rfl
  have e₁ : fromBlocks a 0 v b * fromBlocks 0 0 k 0 + fromBlocks 0 0 k 0 * fromBlocks a 0 v b =
      0 := by
    rw [← h₀, ← h₁, submatrix_mul_equiv, submatrix_mul_equiv]
    exact (congrArg (fun N : Matrix X X (ZMod 2) => N.submatrix e e) hcomm).trans rfl
  rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at e₀
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero,
    fromBlocks_inj] at e₁
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at e₀ e₁
  exact ⟨e₀.1, e₀.2.2.2,
    Matrix.ext fun i j => CharTwo.add_eq_zero.1 (by
      simpa [add_comm] using congrFun (congrFun e₀.2.2.1 i) j),
    Matrix.ext fun i j => CharTwo.add_eq_zero.1 (by
      simpa using congrFun (congrFun e₁.2.2.1 i) j)⟩

/-- **Both edges of the step are quasi-isomorphisms at `u = 1`** when the hat complexes at the two
tips are exact. -/
theorem isExact_cone_sides (h : TwistedInputs α β (Fin.append L R) J G)
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) [Fintype G] (r : G → Prop) [DecidablePred r]
    (hexp : ∀ x y : G, ∀ t : Disc α β J x.1 y.1, ∀ nL nR : ℤ,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (L (Fin.last m)) t.1.1 nL →
        IsClassMultiplicity (range ∘ α) (range ∘ β) (R (Fin.last m)) t.1.1 nR →
          (r y → r x ∧ nR = nL) ∧ (¬r x → nR = nL) ∧ (nR = nL ∨ nR = nL + 1))
    {z T B : S} (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
    (hTo : T ∈ offCurves (range ∘ α) (range ∘ β)) (hBo : B ∈ offCurves (range ∘ α) (range ∘ β))
    (M s s' : G → ℤ)
    (hgrade : ∀ x y : G, ∀ t : Disc α β J x.1 y.1, ∀ n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n → 0 ≤ n ∧ M x - M y + 2 * n = 1)
    (hT : ∀ x y : G, ∀ t : Disc α β J x.1 y.1, ∀ n nT nL nR : ℤ,
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n →
      IsClassMultiplicity (range ∘ α) (range ∘ β) T t.1.1 nT →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (L (Fin.last m)) t.1.1 nL →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (R (Fin.last m)) t.1.1 nR →
        0 ≤ nT ∧ (nR = nL → nT = n + s x - s y) ∧ (nR ≠ nL → nT ≠ 0))
    (hB : ∀ x y : G, ∀ t : Disc α β J x.1 y.1, ∀ n nB nL nR : ℤ,
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n →
      IsClassMultiplicity (range ∘ α) (range ∘ β) B t.1.1 nB →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (L (Fin.last m)) t.1.1 nL →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (R (Fin.last m)) t.1.1 nR →
        0 ≤ nB ∧ (¬(r x ∧ ¬r y ∧ nR = nL) → nB = n + s' x - s' y) ∧
          (r x ∧ ¬r y ∧ nR = nL → nB ≠ 0))
    (hhatT : IsExact (Matrix.of fun y x : G => DiscLevels.count α β T J x.1 y.1 0))
    (hhatB : IsExact (Matrix.of fun y x : G => DiscLevels.count α β B J x.1 y.1 0)) :
    IsExact (cone
        (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // r x} → G)
          Subtype.val).map (atOne m))
        (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // ¬r x} → G)
          Subtype.val).map (atOne m))
        (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // ¬r x} → G)
          (Subtype.val : {x : G // r x} → G)).map (atOne m))) ∧
      IsExact (cone
        (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // r x} → G)
          Subtype.val).map (atOne m))
        (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // ¬r x} → G)
          Subtype.val).map (atOne m))
        (((sideMatrix α β L R J G true).submatrix (Subtype.val : {x : G // ¬r x} → G)
          (Subtype.val : {x : G // r x} → G)).map (atOne m))) := by
  classical
  have hfin : ∀ x y : G, Finite (Disc α β J x.1 y.1) := fun x y => h.finite x.1 x.2 y.1 y.2
  have hL : L (Fin.last m) ∈ offCurves (range ∘ α) (range ∘ β) := by
    simpa only [Fin.append_left] using h.off (Fin.castAdd (m + 1) (Fin.last m))
  have hR : R (Fin.last m) ∈ offCurves (range ∘ α) (range ∘ β) := by
    simpa only [Fin.append_right] using h.off (Fin.natAdd (m + 1) (Fin.last m))
  choose nz hnz using fun (x y : G) (t : Disc α β J x.1 y.1) => (existsUnique_mult t.1.1 hz).exists
  choose nT hnT using fun (x y : G) (t : Disc α β J x.1 y.1) =>
    (existsUnique_mult t.1.1 hTo).exists
  choose nB hnB using fun (x y : G) (t : Disc α β J x.1 y.1) =>
    (existsUnique_mult t.1.1 hBo).exists
  choose nL hnL using fun (x y : G) (t : Disc α β J x.1 y.1) => (existsUnique_mult t.1.1 hL).exists
  choose nR hnR using fun (x y : G) (t : Disc α β J x.1 y.1) => (existsUnique_mult t.1.1 hR).exists
  have hf := fun x y t => hexp x y t _ _ (hnL x y t) (hnR x y t)
  have hg := fun x y t => hgrade x y t _ (hnz x y t)
  have hT' := fun x y t => hT x y t _ _ _ _ (hnz x y t) (hnT x y t) (hnL x y t) (hnR x y t)
  have hB' := fun x y t => hB x y t _ _ _ _ (hnz x y t) (hnB x y t) (hnL x y t) (hnR x y t)
  let f : ∀ x y : G, Disc α β J x.1 y.1 → Bool := fun x y t => decide (nR x y t ≠ nL x y t)
  set N₀ : Matrix G G (ZMod 2) := (sideMatrix α β L R J G false).map (atOne m)
  set N₁ : Matrix G G (ZMod 2) := (sideMatrix α β L R J G true).map (atOne m)
  -- the exponents at the last pair as multiplicities
  have hexp' : ∀ x y t,
      exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m)) = (nL x y t).toNat ∧
      exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) = (nR x y t).toNat ∧
      0 ≤ nL x y t ∧ 0 ≤ nR x y t := fun x y t => by
    have e₁ : IsClassMultiplicity (range ∘ α) (range ∘ β)
        (Fin.append L R (Fin.castAdd (m + 1) (Fin.last m))) t.1.1 (nL x y t) := by
      simpa only [Fin.append_left] using hnL x y t
    have e₂ : IsClassMultiplicity (range ∘ α) (range ∘ β)
        (Fin.append L R (Fin.natAdd (m + 1) (Fin.last m))) t.1.1 (nR x y t) := by
      simpa only [Fin.append_right] using hnR x y t
    exact ⟨exponent_apply h.off e₁, exponent_apply h.off e₂, h.nonneg _ _ _ ⟨_, t.2.2⟩ _ _ e₁,
      h.nonneg _ _ _ ⟨_, t.2.2⟩ _ _ e₂⟩
  have hN₀ : ∀ y x : G, N₀ y x =
      Nat.card {t : Disc α β J x.1 y.1 // f x y t = false} := fun y x => by
    refine (sideMatrix_map_atOne h false y x).trans (congrArg (Nat.cast (R := ZMod 2))
      (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)))
    obtain ⟨e₁, e₂, p₁, p₂⟩ := hexp' x y t
    simp only [e₁, e₂, f, decide_eq_false_iff_not, not_not, Bool.toNat_false]
    omega
  have hN₁ : ∀ y x : G, N₁ y x =
      Nat.card {t : Disc α β J x.1 y.1 // f x y t = true} := fun y x => by
    refine (sideMatrix_map_atOne h true y x).trans (congrArg (Nat.cast (R := ZMod 2))
      (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)))
    obtain ⟨e₁, e₂, p₁, p₂⟩ := hexp' x y t
    obtain ⟨-, -, h₃⟩ := hf x y t
    simp only [e₁, e₂, f, decide_eq_true_eq, Bool.toNat_true]
    omega
  let e := Equiv.sumCompl r
  have hr : ∀ x : G, (e.symm x).isLeft ↔ r x := fun x => by
    by_cases hx : r x <;>
      simp [e, hx, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg]
  have hr' : ∀ x : G, (e.symm x).isRight ↔ ¬r x := fun x => by
    rw [← hr]
    cases e.symm x <;> simp
  have hflag : ∀ x y t, f x y t = true → (e.symm x).isLeft ∧ (e.symm y).isRight :=
    fun x y t ht => by
    obtain ⟨h₁, h₂, -⟩ := hf x y t
    have ht' : nR x y t ≠ nL x y t := by simpa [f] using ht
    exact ⟨(hr x).2 (by_contra fun hx => ht' (h₂ hx)), (hr' y).2 fun hy => ht' (h₁ hy).2⟩
  have hback : ∀ i j, N₀ (e (.inl i)) (e (.inr j)) = 0 := fun i j => by
    have : IsEmpty {t : Disc α β J j.1.1 i.1.1 // f j.1 i.1 t = false} :=
      ⟨fun t => j.2 ((hf j.1 i.1 t.1).1 i.2).1⟩
    simpa [e] using (hN₀ i.1 j.1).trans (by rw [Nat.card_of_isEmpty, Nat.cast_zero])
  -- the chain maps, from the square of the twisted matrix
  have hS : ∀ y w x : G,
      sideMatrix α β L R J G true y w * sideMatrix α β L R J G true w x = 0 := fun y w x => by
    by_cases hw : r w
    · refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun t => absurd t.2 ?_)
      obtain ⟨e₁, e₂, p₁, p₂⟩ := hexp' x w t.1
      have := ((hf x w t.1).1 hw).2
      simp only [e₁, e₂, Bool.toNat_true]
      omega
    · refine mul_eq_zero_of_left (finsum_eq_zero_of_forall_eq_zero fun t => absurd t.2 ?_) _
      obtain ⟨e₁, e₂, p₁, p₂⟩ := hexp' w y t.1
      have := (hf w y t.1).2.1 hw
      simp only [e₁, e₂, Bool.toNat_true]
      omega
  have hsq := sideMatrix_map_sq h hα hβ hαβ (fun x y t => by
    obtain ⟨e₁, e₂, p₁, p₂⟩ := hexp' x y t
    rcases (hf x y t).2.2 with e' | e'
    · exact ⟨false, by simp only [e₁, e₂, Bool.toNat_false]; omega⟩
    · exact ⟨true, by simp only [e₁, e₂, Bool.toNat_true]; omega⟩) hS
  set a := N₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  set b := N₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  set v := N₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  set k := N₁.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  have h₁ : N₁.submatrix e e = fromBlocks 0 0 k 0 := by
    have hz₁ : ∀ y x : G, ¬(r x ∧ ¬r y) → N₁ y x = 0 := fun y x hxy => by
      have : IsEmpty {t : Disc α β J x.1 y.1 // f x y t = true} :=
        ⟨fun t => hxy ⟨(hr x).1 (hflag x y t.1 t.2).1, (hr' y).1 (hflag x y t.1 t.2).2⟩⟩
      rw [hN₁, Nat.card_of_isEmpty, Nat.cast_zero]
    ext (i | i) (j | j) <;> simp [k, e, hz₁, i.2, j.2]
  have h₀ : N₀.submatrix e e = fromBlocks a 0 v b := by
    ext (i | i) (j | j) <;> simp [a, b, v, hback]
  obtain ⟨haa, hbb, hbv, hbk⟩ := chainMaps_of_blocks e h₀ h₁ hsq.1 hsq.2
  constructor
  · exact isExact_cone_exponent_zero e (fun x y t => (hg x y t).2) (fun x y t => (hg x y t).1)
      (fun x y t => (hT' x y t).1)
      (fun x y t ht => (hT' x y t).2.1 (by simpa [f] using ht))
      (fun x y t ht => (hT' x y t).2.2 (by simpa [f] using ht)) hN₀ hback rfl rfl rfl haa hbb hbv
      (isExact_natCard_of_count hα hβ hαβ hTo hfin nT hnT hhatT)
  · exact isExact_cone_exponent_one e (fun x y t => (hg x y t).2) (fun x y t => (hg x y t).1)
      (fun x y t => (hB' x y t).1) hflag
      (fun x y t ht hx hy => (hB' x y t).2.2 ⟨(hr x).1 hx, (hr' y).1 hy, by simpa [f] using ht⟩)
      (fun x y t ht => (hB' x y t).2.1 fun ⟨hx, hy, hn⟩ => ht.elim (fun e' => by simp [f, hn] at e')
        fun e' => e' ⟨(hr x).2 hx, (hr' y).2 hy⟩) hN₀ hN₁ hback rfl rfl rfl haa hbb hbk
      (isExact_natCard_of_count hα hβ hαβ hBo hfin nB hnB hhatB)

end FloerTheory.TorsionNonvanishing
