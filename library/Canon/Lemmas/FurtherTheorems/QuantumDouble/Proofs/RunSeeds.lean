import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.DoubleRun

/-!
# The seeds at the start of a run of quantum mutations of the double

The two quantum seeds with principal coefficients in the skew field of the double of a feed with
multipliers `1`, from which the toric frames of a run start.

## Main definitions and results

* `FurtherTheorems.QuantumDouble.seedT`, `FurtherTheorems.QuantumDouble.seedX`: the seeds.
* `FurtherTheorems.QuantumDouble.IsSplit.refl`: the decomposition of the empty run.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble Cluster.QuantumSeed
open GarsideBaxter.DonaldsonThomas (principalIndices inlIndex inlEquiv)
open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exchange matrix with principal coefficients of a feed: its columns are the vectors of the
elements `X̃`. -/
def doubleMatrix (f : Feed I) : Matrix (I ⊕ I) (principalIndices I) ℤ :=
  Matrix.of fun i k => tildeVec f (Sum.elim id id (k : I ⊕ I)) i

omit [DecidableEq I] in
/-- A property of all exchangeable indices of the extension. -/
theorem forall_principalIndices {p : principalIndices I → Prop} (h : ∀ k, p (inlIndex k))
    (k : principalIndices I) : p k := by
  obtain ⟨k, rfl⟩ := (inlEquiv (I := I)).surjective k
  exact h k

omit [Fintype I] [DecidableEq I] in
/-- The toric frame of the first seed, at the start of a run, is the identity. -/
theorem frameT_id (α : I ⊕ I → ℤ) : frameT (AddMonoidHom.id _) α = α := by
  ext (j | j) <;> simp [frameT, bVec, xVec]

/-- The toric frame of the second seed, at the start of a run, is an involution. -/
theorem frameX_id_frameX_id (f : Feed I) (α : I ⊕ I → ℤ) :
    frameX f (AddMonoidHom.id _) (frameX f (AddMonoidHom.id _) α) = α := by
  have h : ∀ α : I ⊕ I → ℤ, frameX f (AddMonoidHom.id _) α =
      tVec f (fun j => α (Sum.inr j)) - bVec fun j => α (Sum.inl j) := fun α => rfl
  have h' : ∀ (α : I ⊕ I → ℤ) (j : I), frameX f (AddMonoidHom.id _) α (Sum.inr j) =
      α (Sum.inr j) := fun α j => by
    rw [h, Pi.sub_apply, tVec_inr]
    exact sub_zero _
  ext (j | j)
  · rw [h]
    simp only [h']
    simp [h, bVec]
  · rw [h', h']

/-- The vector of the monomial `X̃ k`. -/
theorem tVec_single (f : Feed I) (k : I) : tVec f (Pi.single k 1) = tildeVec f k := by
  simp [tVec, Pi.single_apply, ite_smul]

/-- The first seed at the start of a run. -/
def seedT (f : Feed I) (hf : ∀ k, f.d k = 1) :
    QuantumSeed laurentRoot⁻¹ (doubleFeed f).SkewField (principalIndices I) :=
  torusSeed laurentRoot⁻¹ (AddEquiv.refl _) (-(doubleFeed f).torusForm) (doubleMatrix f)
    (fun α => by rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, torusForm_self, neg_zero])
    (fun α => forall_principalIndices fun k => by
      rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply]
      exact (congrArg Neg.neg (form_tilde hf k α)).trans (neg_neg _))
    (fun α β => by
      rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, inv_zpow', neg_neg]
      rfl)

/-- The second seed at the start of a run. -/
def seedX (f : Feed I) (hf : ∀ k, f.d k = 1) :
    QuantumSeed laurentRoot (doubleFeed f).SkewField (principalIndices I) :=
  torusSeed laurentRoot
    { frameX f (AddMonoidHom.id _) with
      invFun := frameX f (AddMonoidHom.id _)
      left_inv := frameX_id_frameX_id f
      right_inv := frameX_id_frameX_id f }
    (((doubleFeed f).torusForm.comp (frameX f (AddMonoidHom.id _))).compl₂
      (frameX f (AddMonoidHom.id _))) (doubleMatrix f)
    (fun α => torusForm_self _ _)
    (fun α => forall_principalIndices fun k => by
      have h : frameX f (AddMonoidHom.id _) (tildeVec f k) = Pi.single (Sum.inr k) 1 := by
        rw [← frameX_id_frameX_id f (Pi.single (Sum.inr k) 1)]
        congr 1
        ext (j | j)
        · simp [frameX, tVec, tildeVec, bVec, Pi.single_apply]
        · simp [frameX, tVec_inr, tildeVec, bVec, Pi.single_apply]
      change (doubleFeed f).torusForm (tVec f _ - bVec _) (frameX f _ (tildeVec f k)) = _
      have h1 : (doubleFeed f).torusForm (tVec f fun j => α (Sum.inr j))
          (Pi.single (Sum.inr k) 1) = 0 := by
        rw [← Sum.elim_zero_single]
        exact form_tVec_inr hf _ _
      rw [h, map_sub, AddMonoidHom.sub_apply, h1, form_inr hf]
      simp [bVec, inlIndex])
    (fun α β => rfl)

/-- The decomposition of the empty run. -/
theorem IsSplit.refl (f : Feed I) (hf : ∀ k, f.d k = 1) :
    IsSplit f f AlgEquiv.refl (seedT f hf) (seedX f hf) (AddMonoidHom.id _) AlgEquiv.refl
      AlgEquiv.refl where
  isometry x y := rfl
  apply x := rfl
  comm c z := rfl
  matrix_eq := rfl
  matrix_inl j k := rfl
  map_inr k := by
    ext (j | j)
    · simp [xVec]
    · simp [xVec, seedT, torusSeed, doubleMatrix, tildeVec, inlIndex, Pi.single_apply]
  map_tilde k := (tVec_single f k).symm
  map_inl a j := rfl
  frame_fst α := by
    rw [frameT_id]
    rfl
  form_fst α β := by
    rw [frameT_id, frameT_id]
    exact torusSeed_form ..
  frame_snd α := rfl
  form_snd α β := torusSeed_form ..

end FurtherTheorems.QuantumDouble
