/-
An invariant vector at a point with invertible matrices of new arrows.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FramePair
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FramePower
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameUnit
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.ProjectiveFibre

/-!
# An invariant vector at a point with invertible matrices of new arrows

Let the algebra of the framed quiver act on a space such that the central functions take the values
of a point where the matrix of the new arrows out of every old vertex is the identity.  At every
old vertex this matrix and the moment matrix give operators with nilpotent entries.  Those of
different vertices commute, and on their common zeros the moment matrices are scalars.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_ne_zero_of_family`: commuting nilpotent quantum matrices
  have a common zero.
* `FurtherProofs.QuiverAzumaya.exists_nilpotent_of_frames`: the operators of a vertex.
* `FurtherProofs.QuiverAzumaya.exists_invariant_of_frames`: the invariant vector.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

namespace FurtherProofs.QuiverAzumaya

section Family

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

/-- **Nilpotent quantum matrices that commute have a common zero.** -/
theorem exists_ne_zero_of_family {M V : Type*} [AddCommGroup M] [Module B M] [Nontrivial M]
    [Finite V] {d : V → ℕ} {D : ∀ v, Fin (d v) → Fin (d v) → B} (h : ∀ v, IsQMatrix q (D v))
    (hnil : ∀ v i j, IsNilpotent (D v i j))
    (hcomm : ∀ v w, v ≠ w → ∀ i j a b, Commute (D v i j) (D w a b)) :
    ∃ m : M, m ≠ 0 ∧ ∀ v i j, D v i j • m = 0 := by
  classical
  have := Fintype.ofFinite V
  suffices ∀ s : Finset V, ∃ m : M, m ≠ 0 ∧ ∀ v ∈ s, ∀ i j, D v i j • m = 0 by
    obtain ⟨m, h0, hm⟩ := this Finset.univ
    exact ⟨m, h0, fun v => hm v (Finset.mem_univ v)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact ⟨m, hm, by simp⟩
  | insert w s hw ih =>
    obtain ⟨m, h0, hm⟩ := ih
    let L : AddSubgroup M := ⨅ v ∈ s, ⨅ i, ⨅ j, (DistribSMul.toAddMonoidHom M (D v i j)).ker
    have hL : ∀ m, m ∈ L ↔ ∀ v ∈ s, ∀ i j, D v i j • m = 0 := fun m => by
      simp [L, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    obtain ⟨m, hm, h0, hz⟩ := exists_ne_zero_of_isQMatrix (L := L) (h w) (S := Set.univ)
      (fun _ _ _ _ _ _ _ _ => trivial) (fun u _ => hnil w _ _)
      (fun hbot => h0 (by simpa [hbot] using (hL m).2 hm)) fun u _ m hm => (hL _).2
        fun v hv i j => by
          rw [← mul_smul, (hcomm v w (fun e => hw (e ▸ hv)) _ _ _ _).eq, mul_smul,
            (hL m).1 hm v hv, smul_zero]
    refine ⟨m, h0, fun v hv i j => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hz (i, j) trivial
    · exact (hL m).1 hm v hv i j

/-- An element commutes with the entries of a matrix if its diagonal matrix commutes with it. -/
theorem commute_diagonal_iff {n : Type*} [Fintype n] [DecidableEq n] {B : Type*} [Ring B] {z : B}
    {A : Matrix n n B} : Commute (Matrix.diagonal fun _ => z) A ↔ ∀ i j, Commute z (A i j) := by
  rw [commute_iff_eq, ← Matrix.ext_iff]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, commute_iff_eq]

end Family

section Commute

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {V : Type*}
  [DecidableEq V] {d : V → ℕ}

/-- The entries of two matrices without common vertices commute. -/
theorem commute_of_isBraidPair_of_ne {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (h : IsBraidPair q d P P') (h₁ : r ≠ r')
    (h₂ : r ≠ c') (h₃ : c ≠ r') (h₄ : c ≠ c') (i j a b) : Commute (P i j) (P' a b) := by
  simp only [IsBraidPair, vertexRMatrix_ne _ _ h₁, vertexRMatrix_ne _ _ h₂,
    vertexRMatrix_ne _ _ h₃, vertexRMatrix_ne _ _ h₄, Matrix.one_mul, Matrix.mul_one] at h
  have e := congrFun (congrFun h (i, a)) (j, b)
  rw [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] at e
  exact e.symm

/-- The entries of a matrix at a vertex commute with those of a matrix elsewhere that it crosses. -/
theorem commute_of_crosses {v r c : V} {φ : Matrix (Fin (d v)) (Fin (d v)) B}
    {P : Matrix (Fin (d r)) (Fin (d c)) B} (h : Crosses q φ P) (h₁ : v ≠ r) (h₂ : v ≠ c)
    (i j a b) : Commute (φ i j) (P a b) := by
  unfold Crosses Braiding.conj at h
  simp only [Braiding.symm, stdBraiding_hom_ne q h₁, stdBraiding_inv_ne q h₂.symm,
    stdBraiding_inv_ne q h₁, stdBraiding_hom_ne q h₂.symm, ← legTwo_eq_flip] at h
  have e := congrFun (congrFun h (i, a)) (j, b)
  rwa [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] at e

end Commute

section Vertex

/-- The parameter is not its own inverse. -/
theorem sub_inv_ne_zero {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) : (q : ℂ) - ↑q⁻¹ ≠ 0 := sub_ne_zero.2 fun e => by
  have h2 : (q : ℂ) ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [e]
    exact q.mul_inv
  obtain rfl : ℓ = 2 := le_antisymm (Nat.le_of_dvd two_pos (hq.dvd_of_pow_eq_one 2 h2)) hℓ1
  exact absurd hℓ (by decide)

variable {q : ℂˣ} {ℓ : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] [Fintype (Frame d)]
  {G : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) B}
  {Gs : ∀ e, Matrix (Fin (frameDim d v₀ ((frameQuiver d v₀).s e)))
    (Fin (frameDim d v₀ ((frameQuiver d v₀).s e))) B}
  {Gt : ∀ e, Matrix (Fin (frameDim d v₀ ((frameQuiver d v₀).t e)))
    (Fin (frameDim d v₀ ((frameQuiver d v₀).t e))) B}

omit [Fintype Q.I₁] [Fintype (Frame d)] in
/-- The new arrows out of different vertices commute. -/
theorem commute_frameMatrix (h : IsQuiverFamily q G) {v w : Q.I₀} (hvw : v ≠ w) (i j a b) :
    Commute (frameMatrix G v i j) (frameMatrix G w a b) := by
  have hne : (some ⟨v, j⟩ : Frame d) ≠ some ⟨w, b⟩ := fun e =>
    hvw (congrArg Sigma.fst (Option.some_injective _ e))
  have hne' : frame d v₀ (some ⟨v, j⟩) ≠ frame d v₀ (some ⟨w, b⟩) := fun e =>
    hne (Sum.inr_injective (toLex.injective e))
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact commute_of_isBraidPair_of_ne (h.braid (.inl (frame d v₀ (some ⟨v, j⟩)))
      (.inl (frame d v₀ (some ⟨w, b⟩))) hlt) (Sum.inl_injective.ne hvw) Sum.inl_ne_inr
      Sum.inr_ne_inl (Sum.inr_injective.ne hne) i (0 : Fin 1) a (0 : Fin 1)
  · exact (commute_of_isBraidPair_of_ne (h.braid (.inl (frame d v₀ (some ⟨w, b⟩)))
      (.inl (frame d v₀ (some ⟨v, j⟩))) hlt) (Sum.inl_injective.ne hvw.symm) Sum.inl_ne_inr
      Sum.inr_ne_inl (Sum.inr_injective.ne hne.symm) a (0 : Fin 1) i (0 : Fin 1)).symm

/-- **The operators of a vertex**: nilpotent entries of an edge pair whose common zeros are the
vectors on which the moment matrix is a scalar. -/
theorem exists_nilpotent_of_frames (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (h : IsLocalizedFamily q G Gs Gt) {v : Q.I₀}
    (hmono : StrictMono fun i : Fin (d v) => (some ⟨v, i⟩ : Frame d)) {c : ℂ} (hc : c ≠ 0)
    (hF : ∀ i j, frameMatrix G v i j ^ ℓ = if i = j then algebraMap ℂ B c else 0)
    {f : ReflectionAlgebra q (d v) →ₐ[ℂ] B} {z : ℂˣ}
    (hf : (reflGen q (d v)).map f = momentProduct ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl v))
    (hf₀ : (reflectionCoeff q (d v) ℓ).map f = ((z : ℂ) ^ ℓ) • 1) :
    ∃ D : Matrix (Fin (d v)) (Fin (d v)) B, IsEdgePair q (frameMatrix G v) D ∧
      (∀ i j, D i j ^ ℓ = 0) ∧
      (∀ b, (∀ i j, Commute b (frameMatrix G v i j)) → (∀ i j, Commute b (f (reflGen q _ i j))) →
        ∀ i j, Commute b (D i j)) ∧
      ∀ {M : Type} [AddCommGroup M] [Module B M] (m : M), (∀ i j, D i j • m = 0) →
        ∀ i k, f (reflGen q _ i k) • m = (algebraMap ℂ B (if i = k then (z : ℂ) else 0)) • m := by
  have hq₀ := sub_inv_ne_zero hℓ hℓ1 hq
  obtain ⟨U, hU⟩ := isUnit_of_pow (exch_frameMatrix h.toIsQuiverFamily hmono) hℓ.pos.ne' hc hF
  obtain ⟨W, hW⟩ : ∃ W : (Matrix (Fin (d v)) (Fin (d v)) B)ˣ,
      W.val = momentProduct ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl v) :=
    (isReflection_momentProduct h (Sum.inl v)).2
  let K : Matrix (Fin (d v)) (Fin (d v)) B := (z : ℂ) • W⁻¹.val
  let D : Matrix (Fin (d v)) (Fin (d v)) B := ((q : ℂ) - ↑q⁻¹)⁻¹ • (U⁻¹.val * (K - 1))
  have hUD : frameMatrix G v * D = ((q : ℂ) - ↑q⁻¹)⁻¹ • (K - 1) := by
    rw [← hU, Matrix.mul_smul, ← Matrix.mul_assoc, U.mul_inv, Matrix.one_mul]
  have hK : K = 1 + ((q : ℂ) - ↑q⁻¹) • (frameMatrix G v * D) := by
    rw [hUD, smul_smul, mul_inv_cancel₀ hq₀, one_smul, add_sub_cancel]
  have hWK : W.val * K = (z : ℂ) • 1 := by rw [Matrix.mul_smul, W.mul_inv]
  have hKW : K * W.val = (z : ℂ) • 1 := by rw [Matrix.smul_mul, W.inv_mul]
  have hE : IsEdgePair q (frameMatrix G v) D :=
    isEdgePair_frameMatrix (IsUnit.mk0 _ hq₀) h hmono (X' := U⁻¹.val) (by rw [← hU, U.inv_mul]) hK
      hW hWK hKW
  refine ⟨D, hE, pow_eq_zero_of_isEdgePair hℓ hℓ1 hq hE hc hF z.ne_zero
    (by rw [hf, ← hK, ← hW, hWK]) hf₀, fun b h₁ h₂ => ?_, fun m hm i k => ?_⟩
  · have h₁' : Commute (Matrix.diagonal fun _ => b) U.val := by
      rw [hU]
      exact commute_diagonal_iff.2 h₁
    have h₂' : Commute (Matrix.diagonal fun _ => b) W.val := by
      rw [hW, ← hf]
      exact commute_diagonal_iff.2 h₂
    exact commute_diagonal_iff.1 ((h₁'.units_inv_right.mul_right
      ((h₂'.units_inv_right.smul_right _).sub_right (Commute.one_right _))).smul_right _)
  · have hKm : ∀ j k, K j k • m = if j = k then m else 0 := fun j k => by
      rw [hK, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, add_smul,
        Finset.sum_smul, Finset.sum_eq_zero fun a _ => ?_, add_zero, Matrix.one_apply, ite_smul,
        one_smul, zero_smul]
      rw [← mul_smul_comm, mul_smul, Algebra.smul_def, mul_smul, hm, smul_zero, smul_zero]
    have e := congrArg (· • m) (congrFun (congrFun hWK i) k)
    rw [← Matrix.map_apply (f := f), hf, ← hW]
    simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul, hKm, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    rw [e, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp [Algebra.smul_def]

end Vertex

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {M : Type} [AddCommGroup M]
  [Module (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) M]

/-- **An invariant vector** of a module over a point at which the matrix of the new arrows out of
every old vertex is the identity. -/
theorem exists_invariant_of_frames [Nontrivial M] {ξ : Q.I₀ → ℂˣ}
    (hmono : ∀ v, StrictMono fun i : Fin (d v) => (some ⟨v, i⟩ : Frame d))
    (hμ : ∀ v i k (m : M), frobeniusEmbedding (frameQuiver d v₀) (frameDim d v₀) hℓ hℓ1 hq
        (FramedCoordinateRing.momentMap ℂ (frameQuiver d v₀) _ (Sum.inl v) i k) • m =
      algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀))
        (if i = k then (ξ v : ℂ) ^ ℓ else 0) • m)
    (hΦ : ∀ (v : Q.I₀) (i k : Fin (d v)) (m : M),
      frobeniusEmbedding (frameQuiver d v₀) (frameDim d v₀) hℓ hℓ1 hq
        (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _ (.inl (frame d v₀ (some ⟨v, k⟩))) i
          (0 : Fin 1)) • m = if i = k then m else 0) :
    ∃ m : M, m ≠ 0 ∧ ∀ v i k, DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀)
        (frameDim d v₀) (Sum.inl v) i k • m =
      algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀))
        (if i = k then (ξ v : ℂ) else 0) • m := by
  let A := DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)
  let _ : Module ℂ M := Module.compHom M (algebraMap ℂ A)
  have : IsScalarTower ℂ A M := .of_algebraMap_smul fun _ _ => rfl
  have : SMulCommClass A ℂ M := IsScalarTower.to_smulCommClass'
  let ρ : A →ₐ[ℂ] Module.End ℂ M := Algebra.lsmul ℂ ℂ M
  have hG := (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q)
    (Q := frameQuiver d v₀) (d := frameDim d v₀)).map ρ
  let G : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) (Module.End ℂ M) := fun x =>
    (DetLocalizedQuantumQuiverAlgebra.gen q (frameQuiver d v₀) (frameDim d v₀) x).map ρ
  choose f hf hf₀ using fun v : Q.I₀ => ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding
    (Q := frameQuiver d v₀) (d := frameDim d v₀) hℓ hℓ1 hq (Sum.inl v)
  have hρf : ∀ v i k, (ρ.comp (f v)) (reflGen q _ i k) =
      ρ (DetLocalizedQuantumQuiverAlgebra.momentMap q _ _ (Sum.inl v) i k) := fun v i k =>
    congrArg ρ (congrFun (congrFun (hf v) i) k)
  have hq₁ : ((q : ℂ) - ↑q⁻¹) ^ ℓ ≠ 0 := pow_ne_zero _ (sub_inv_ne_zero hℓ hℓ1 hq)
  have hF : ∀ v i j, frameMatrix G v i j ^ ℓ =
      if i = j then algebraMap ℂ (Module.End ℂ M) (((q : ℂ) - ↑q⁻¹) ^ ℓ)⁻¹ else 0 := by
    intro v i j
    have e := ((isFramedPowerMap_frobeniusEmbedding (frameQuiver d v₀) (frameDim d v₀) hℓ hℓ1
      hq).1 (frame d v₀ (some ⟨v, j⟩)) Sum.inl_ne_inr i (0 : Fin 1)).1
    have e' : ((q : ℂ) - ↑q⁻¹) ^ ℓ • frameMatrix G v i j ^ ℓ = if i = j then 1 else 0 := by
      refine LinearMap.ext fun m => ?_
      refine Eq.trans ?_ ((hΦ v i j m).trans (by split_ifs <;> rfl))
      refine Eq.trans ?_ (congrArg (fun a : A => a • m) e.symm)
      change _ = ρ _ m
      rw [map_smul, map_pow]
      rfl
    rw [← inv_smul_smul₀ hq₁ (frameMatrix G v i j ^ ℓ), e', smul_ite, smul_zero,
      Algebra.algebraMap_eq_smul_one]
  have hc₀ : ∀ v, (reflectionCoeff q (d v) ℓ).map (ρ.comp (f v)) = ((ξ v : ℂ) ^ ℓ) • 1 := by
    intro v
    ext i k m
    refine (congrArg (fun a : A => a • m) (congrFun (congrFun (hf₀ v) i) k)).trans
      ((hμ v i k m).trans ?_)
    change algebraMap ℂ A (if i = k then (ξ v : ℂ) ^ ℓ else 0) • m = _
    rw [Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · rfl
    · rw [map_zero, zero_smul, smul_zero, LinearMap.zero_apply]
  have hρ : ∀ v, (reflGen q (d v)).map (ρ.comp (f v)) = (DetLocalizedQuantumQuiverAlgebra.momentMap
      q (frameQuiver d v₀) (frameDim d v₀) (Sum.inl v)).map ρ := fun v =>
    Matrix.ext fun i k => hρf v i k
  choose D hE hD hcomm hinv using fun v => exists_nilpotent_of_frames (q := q) (G := G) hℓ hℓ1 hq hG
    (hmono v) (inv_ne_zero hq₁) (hF v) (f := ρ.comp (f v)) (z := ξ v)
    ((hρ v).trans (DetLocalizedQuantumQuiverAlgebra.map_momentMap ρ (Sum.inl v))) (hc₀ v)
  have hFF : ∀ v w, v ≠ w → ∀ i j a b,
      Commute (frameMatrix G v i j) (frameMatrix G w a b) := fun v w hvw i j a b =>
    commute_frameMatrix hG.toIsQuiverFamily hvw i j a b
  have hμF : ∀ v w, v ≠ w → ∀ i j a b,
      Commute (ρ.comp (f v) (reflGen q _ i j)) (frameMatrix G w a b) := fun v w hvw i j a b => by
    have h := commute_of_crosses
      (crosses_momentProduct hG (Sum.inl v) (.inl (frame d v₀ (some ⟨w, b⟩))))
      (Sum.inl_injective.ne hvw) Sum.inl_ne_inr i j a (0 : Fin 1)
    rw [← DetLocalizedQuantumQuiverAlgebra.map_momentMap ρ (Sum.inl v)] at h
    rw [hρf]
    exact h
  have hμμ : ∀ v w, v ≠ w → ∀ i j a b, Commute (ρ.comp (f v) (reflGen q _ i j))
      (ρ.comp (f w) (reflGen q _ a b)) := fun v w hvw i j a b => by
    rw [hρf, hρf]
    exact (commute_momentMap (Q := frameQuiver d v₀) (v := Sum.inl v) (w := Sum.inl w)
      (Sum.inl_injective.ne hvw) i j a b).map ρ
  have hDD : ∀ v w, v ≠ w → ∀ i j a b, Commute (D v i j) (D w a b) := fun v w hvw i j a b =>
    hcomm w _ (fun a b => (hcomm v _ (fun i j => hFF w v hvw.symm _ _ _ _)
      (fun i j => (hμF v w hvw _ _ _ _).symm) i j).symm)
      (fun a b => (hcomm v _ (fun i j => hμF w v hvw.symm _ _ _ _)
        (fun i j => hμμ w v hvw.symm _ _ _ _) i j).symm) a b
  obtain ⟨m, h0, hm⟩ := exists_ne_zero_of_family (M := M) (q := q)
    (D := fun v i j => D v i j.rev) (fun v => isQMatrix_rev (hE v).dd)
    (fun v i j => ⟨ℓ, hD v _ _⟩) (fun v w hvw i j a b => hDD v w hvw _ _ _ _)
  exact ⟨m, h0, fun v i k => (LinearMap.congr_fun (hρf v i k) m).symm.trans
    (hinv v m (fun i j => by simpa using hm v i j.rev) i k)⟩

end FurtherProofs.QuiverAzumaya

end
