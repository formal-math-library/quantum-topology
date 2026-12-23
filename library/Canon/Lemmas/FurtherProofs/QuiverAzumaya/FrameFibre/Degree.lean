/-
The degrees of the invariants of the framed quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentEquation
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.CentralCharacter
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Grading
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameGrading

/-!
# The degrees of the invariants of the framed quiver

The moment matrix at a new vertex of the framed quiver has size one.  On the homogeneous elements of
the left ideal of the lowest monomial it is the power of `q` given by the degree.  So the central
character determines the degree in the new arrow into the old vertex, up to multiples of the order
of `q`, by the other degrees.

* `FurtherProofs.QuiverAzumaya.IsFrameFibre.momentMap_new_mul`: the moment matrices at the new
  vertices.
* `FurtherProofs.QuiverAzumaya.IsFrameFibre.modEq_of_ne_bot`: the degrees of the invariants.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
open MvPolynomial (X)

namespace FurtherProofs.QuiverAzumaya

section OneDimensional

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

/-- The R-matrix of `gl_1` is `q`. -/
theorem rMat_of_eq_one {n : ℕ} (hn : n = 1) : (rMat q n : Matrix _ _ B) = (q : k) • 1 := by
  subst hn
  ext x y
  rw [Subsingleton.elim x y, rMat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    ← Algebra.algebraMap_eq_smul_one]
  simp [glRMatrix, Subsingleton.elim y.1 y.2]

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {v r c : V}

/-- At a vertex of dimension one the braiding is a scalar times the flip. -/
theorem stdBraiding_hom_of_eq_one (hv : d v = 1) (w : V) :
    (stdBraiding B q d).hom v w = ((if v = w then q else 1 : kˣ) : k) • flipMat B (d v) (d w) := by
  split_ifs with h
  · subst h
    rw [stdBraiding_hom_self, rMat_of_eq_one hv, Matrix.smul_mul, Matrix.one_mul]
  · rw [stdBraiding_hom_ne q h, Units.val_one, one_smul]

/-- At a vertex of dimension one the braiding is a scalar times the flip. -/
theorem stdBraiding_hom_of_eq_one' (hv : d v = 1) (w : V) :
    (stdBraiding B q d).hom w v = ((if v = w then q else 1 : kˣ) : k) • flipMat B (d w) (d v) := by
  split_ifs with h
  · subst h
    rw [stdBraiding_hom_self, rMat_of_eq_one hv, Matrix.smul_mul, Matrix.one_mul]
  · rw [stdBraiding_hom_ne q (Ne.symm h), Units.val_one, one_smul]

/-- The inverse of the braiding at a vertex of dimension one. -/
theorem stdBraiding_inv_of_eq_one (hv : d v = 1) (w : V) :
    (stdBraiding B q d).inv v w =
      ((if v = w then q⁻¹ else 1 : kˣ) : k) • flipMat B (d v) (d w) := by
  split_ifs with h
  · subst h
    rw [stdBraiding_inv_self, rMat_of_eq_one hv, Matrix.mul_smul, Matrix.mul_one]
  · rw [stdBraiding_inv_ne q h, Units.val_one, one_smul]

/-- The inverse of the braiding at a vertex of dimension one. -/
theorem stdBraiding_inv_of_eq_one' (hv : d v = 1) (w : V) :
    (stdBraiding B q d).inv w v =
      ((if v = w then q⁻¹ else 1 : kˣ) : k) • flipMat B (d w) (d v) := by
  split_ifs with h
  · subst h
    rw [stdBraiding_inv_self, rMat_of_eq_one hv, Matrix.mul_smul, Matrix.mul_one]
  · rw [stdBraiding_inv_ne q (Ne.symm h), Units.val_one, one_smul]

/-- A matrix that crosses a matrix of size one commutes with its entries up to a scalar. -/
theorem mul_apply_of_crosses {φ : Matrix (Fin (d v)) (Fin (d v)) B}
    {P : Matrix (Fin (d r)) (Fin (d c)) B} (h : Crosses q φ P) (hv : d v = 1) (z : Fin (d v))
    (i j) :
    φ z z * P i j =
      ((q ^ (2 * ((if v = c then 1 else 0) - if v = r then 1 else 0) : ℤ) : kˣ) : k) •
        (P i j * φ z z) := by
  have : Subsingleton (Fin (d v)) := hv ▸ inferInstance
  unfold Crosses Braiding.conj at h
  simp only [Braiding.symm, stdBraiding_hom_of_eq_one hv, stdBraiding_hom_of_eq_one' hv,
    stdBraiding_inv_of_eq_one hv, stdBraiding_inv_of_eq_one' hv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← legTwo_eq_flip] at h
  have e := congrFun (congrFun h (z, i)) (z, j)
  rw [Matrix.smul_apply, Matrix.smul_apply, legOne_mul_legTwo_apply, legTwo_mul_legOne_apply,
    ← Units.val_mul, ← Units.val_mul, ← Units.smul_def, ← Units.smul_def,
    smul_eq_iff_eq_inv_smul, smul_smul] at e
  rw [e, ← Units.smul_def]
  congr 1
  split_ifs <;> simp [zpow_neg, sq]

end OneDimensional

section Vacuum

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}
  {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}

/-- The diagonal entries of `1 + (q - q⁻¹) D X` act on a vector killed by the entries of `D` as a
power of `q`. -/
theorem one_add_smul_mul_apply_mul (h : IsEdgePair q X D) {w : B} (hw : ∀ a i, D a i * w = 0)
    (a : Fin M) :
    (1 + ((q : k) - ↑q⁻¹) • (D * X) : Matrix (Fin M) (Fin M) B) a a * w =
      ((q : k) ^ (2 * N)) • w := by
  have key : ∀ m ≤ N, w + ((q : k) - (↑q⁻¹ : k)) • ∑ s : Fin N with s.1 < m, D a s * X s a * w =
      ((q : k) ^ (2 * m)) • w := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have e := congrArg (· * w) (h.sameIndex_both ⟨m, hm⟩ a)
      simp only [add_mul, smul_mul_assoc, mul_assoc, hw, mul_zero, smul_zero, zero_add, one_mul,
        Finset.sum_mul, Finset.sum_const_zero] at e
      have hi : Finset.univ.filter (fun s : Fin N => s.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.Iio ⟨m, hm⟩) := by
        ext s
        simp [Fin.le_def]
      have hi' : Finset.univ.filter (fun s : Fin N => s.1 < m) = Finset.Iio ⟨m, hm⟩ := by
        ext s
        simp [Fin.lt_def]
      have ih := ih (Nat.le_of_succ_le hm)
      have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
      rw [hi'] at ih
      rw [hi, Finset.sum_insert (by simp)]
      simp only [mul_assoc] at ih ⊢
      set T := ∑ x < ⟨m, hm⟩, D a x * (X x a * w)
      set E := D a ⟨m, hm⟩ * (X ⟨m, hm⟩ a * w)
      have e' : E = (q : k) • (w + ((q : k) - (↑q⁻¹ : k)) • T) := by
        linear_combination (norm := module) (q : k) • e - hq • E
      rw [e']
      linear_combination (norm := module) ((q : k) ^ 2) • ih - hq • (w + ((q : k) - (↑q⁻¹ : k)) • T)
  have := key N le_rfl
  rw [Finset.filter_true_of_mem fun s _ => s.2] at this
  rw [← this, Matrix.add_apply, Matrix.one_apply_eq, add_mul, one_mul, Matrix.smul_apply,
    smul_mul_assoc, Matrix.mul_apply, Finset.sum_mul]

/-- If a matrix of size one is inverse to `1 + c X D`, then it fixes a vector killed by the entries
of `D`. -/
theorem mul_eq_of_mul_one_add_eq_one {X : Matrix (Fin 1) (Fin M) B} {D : Matrix (Fin M) (Fin 1) B}
    {S : Matrix (Fin 1) (Fin 1) B} {c : k} (h : S * (1 + c • (X * D)) = 1) {w : B}
    (hw : ∀ a i, D a i * w = 0) : S 0 0 * w = w := by
  have e : (1 + c • (X * D) : Matrix (Fin 1) (Fin 1) B) 0 0 * w = w := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, add_mul, one_mul, Matrix.smul_apply, smul_mul_assoc,
      Matrix.mul_apply, Finset.sum_mul,
      Finset.sum_eq_zero fun a _ => by rw [mul_assoc, hw, mul_zero], smul_zero, add_zero]
  have e' := congrArg (· * w) (congrFun (congrFun h 0) 0)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, mul_assoc, e, Matrix.one_apply_eq, one_mul] at e'
  exact e'

end Vacuum

section Frames

variable {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁]
  {d : P.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}
  {κ : Type} {f : κ → P.I₁} {B : Type} [Ring B] [Algebra ℂ B]

/-- The elements that an element `μ` passes with the factor `ω ^ g c`. -/
def passPart (μ : B) (ω : ℂˣ) (c : κ) (g : κ → ℤ) : Submodule ℂ B where
  carrier := {b | μ * b = ((ω ^ g c : ℂˣ) : ℂ) • (b * μ)}
  zero_mem' := by simp
  add_mem' h h' := by
    change μ * _ = _ at h h'
    change μ * _ = _
    rw [mul_add, add_mul, h, h', smul_add]
  smul_mem' r b h := by
    change μ * _ = _ at h
    change μ * _ = _
    rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]

theorem mem_passPart {μ b : B} {ω : ℂˣ} {c : κ} {g : κ → ℤ} :
    b ∈ passPart μ ω c g ↔ μ * b = ((ω ^ g c : ℂˣ) : ℂ) • (b * μ) := Iff.rfl

instance (μ : B) (ω : ℂˣ) (c : κ) : SetLike.GradedMonoid (passPart μ ω c) where
  one_mem := by simp [mem_passPart]
  mul_mem g g' a b ha hb := by
    rw [mem_passPart] at ha hb ⊢
    rw [← mul_assoc, ha, smul_mul_assoc, mul_assoc, hb, mul_smul_comm, smul_smul, ← Units.val_mul,
      ← zpow_add, ← mul_assoc, Pi.add_apply]

variable [Fintype κ] [DecidableEq κ] {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B}
  {𝒜 : (κ → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜] [Algebra (MvPolynomial (FramePlace d f) ℂ) B]
  {y : FramedCoordinateRing ℂ P d →ₐ[ℂ] MvPolynomial (FramePlace d f) ℂ}

/-- An element that passes the entries of the matrices with factors given by their degrees does so
with all homogeneous elements. -/
theorem IsFibre.mul_eq_smul_of_mem (h : IsFibre hℓ hℓ1 hq y j)
    (h₁ : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (h₂ : ∀ u : FramePlace d f,
      algebraMap (MvPolynomial (FramePlace d f) ℂ) B (X u) ∈ 𝒜 (Pi.single u.1 (ℓ : ℤ)))
    {μ : B} {ω : ℂˣ} (hω : ω ^ ℓ = 1) {c : κ}
    (hμ : ∀ x i k, μ * j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) =
      ((ω ^ letterDegree f x c : ℂˣ) : ℂ) •
        (j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) * μ))
    {g : κ → ℤ} {b : B} (hb : b ∈ 𝒜 g) : μ * b = ((ω ^ g c : ℂˣ) : ℂ) • (b * μ) := by
  have hle : 𝒜 g ≤ passPart μ ω c g := by
    refine (h.le_span h₁ h₂ g).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨γ, m, rfl, rfl⟩
    refine SetLike.mul_mem_graded (algebraMap_monomial_mem (fun u => ?_) γ)
      (map_monomial_mem (𝒜 := passPart μ ω c) hμ fun e => (m e : ℕ))
    rw [mem_passPart, ← Algebra.commutes]
    rcases eq_or_ne c u.1 with rfl | hc
    · rw [Pi.single_eq_same, zpow_natCast, hω, Units.val_one, one_smul]
    · rw [Pi.single_eq_of_ne hc, zpow_zero, Units.val_one, one_smul]
  exact hle hb

end Frames

section Single

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {P : SourceTargetQuiver.{0, 0}}
  [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁] {d : P.I₀ → ℕ}

/-- At a vertex with one arrow the moment matrix is that of this arrow. -/
theorem momentProduct_eq_arrowMoment (c : k) (G : P.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (P.s e))) (Fin (d (P.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (P.t e))) (Fin (d (P.t e))) B) {v : P.I₀} {e : P.I₁}
    (h : ∀ e' ≠ e, P.s e' ≠ v ∧ P.t e' ≠ v) :
    momentProduct c G Gs Gt v = arrowMoment c G Gs Gt v e := by
  have h₁ : ∀ e' ≠ e, arrowMoment c G Gs Gt v e' = 1 := fun e' he => by
    rw [arrowMoment, dif_neg (h e' he).1, dif_neg (h e' he).2]
  rw [momentProduct, List.prod_map_eq_pow_single e _ fun e' he _ => h₁ e' he,
    List.count_eq_one_of_mem (List.nodup_reverse.2 (Finset.sort_nodup _ _)) (by simp), pow_one]

end Single

section New

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {B : Type} [Ring B] [Algebra ℂ B]
  [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜]
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}

variable (d) in
/-- One at the new arrows out of the old vertices, minus one at the new arrow into `v₀`. -/
def frameSign (c : Frame d) : ℤ := c.elim (-1) fun _ => 1

omit [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] in
/-- A new vertex sees the degree. -/
theorem frameSign_mul_letterDegree (c : Frame d)
    (a : (frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁) :
    frameSign d c * letterDegree (frame d v₀) a c =
      (if .inr c = (frameQuiver d v₀).doubledTarget a then 1 else 0) -
        if .inr c = (frameQuiver d v₀).doubledSource a then 1 else 0 := by
  suffices h : ∀ e : (frameQuiver d v₀).I₁,
      frameSign d c * letterDegree (frame d v₀) (.inl e) c =
        (if .inr c = (frameQuiver d v₀).t e then 1 else 0) -
          if .inr c = (frameQuiver d v₀).s e then 1 else 0 by
    rcases a with e | e
    · exact h e
    · rw [eq_neg_of_add_eq_zero_right (letterDegree_add e), Pi.neg_apply, mul_neg, h, neg_sub]
      rfl
  rintro (e | o)
  · rw [letterDegree_eq_zero fun c hc => ?_, Pi.zero_apply, mul_zero]
    · change _ = (if (.inr c : Q.I₀ ⊕ Frame d) = .inl (Q.t e) then (1 : ℤ) else 0) -
        if (.inr c : Q.I₀ ⊕ Frame d) = .inl (Q.s e) then 1 else 0
      simp
    · exact Sum.inl_ne_inr (toLex.injective hc)
  · change frameSign d c * letterDegree (frame d v₀) (.inl (frame d v₀ o)) c = _
    classical
    rw [letterDegree_frame frame_injective, Pi.single_apply]
    rcases o with _ | i
    · change _ = (if (.inr c : Q.I₀ ⊕ Frame d) = .inl v₀ then (1 : ℤ) else 0) -
        if (.inr c : Q.I₀ ⊕ Frame d) = .inr none then 1 else 0
      rcases c with _ | c <;> simp [frameSign]
    · change _ = (if (.inr c : Q.I₀ ⊕ Frame d) = .inr (some i) then (1 : ℤ) else 0) -
        if (.inr c : Q.I₀ ⊕ Frame d) = .inl i.1 then 1 else 0
      rcases c with _ | c <;> simp [frameSign]

/-- The moment matrix at a new vertex passes the entries of the matrices. -/
theorem momentMap_new_mul_gen (c : Frame d) (a : (frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁)
    (i k) :
    DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
        (.inr c) (0 : Fin 1) (0 : Fin 1) *
          DetLocalizedQuantumQuiverAlgebra.gen q _ (frameDim d v₀) a i k =
      (((q ^ (2 * frameSign d c)) ^ letterDegree (frame d v₀) a c : ℂˣ) : ℂ) •
        (DetLocalizedQuantumQuiverAlgebra.gen q _ (frameDim d v₀) a i k *
          DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
            (.inr c) (0 : Fin 1) (0 : Fin 1)) := by
  rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq]
  have h := mul_apply_of_crosses (crosses_momentProduct
    (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := frameQuiver d v₀)
      (d := frameDim d v₀)) (.inr c) a) (v := .inr c) rfl (0 : Fin 1) i k
  refine h.trans ?_
  rw [← zpow_mul, mul_assoc, frameSign_mul_letterDegree]

omit [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B] in
/-- The moment matrix at a new vertex acts on a vector that the reverse of the new arrow kills. -/
theorem momentProduct_new_mul {G : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) B} {Gs Gt}
    (hG : IsLocalizedFamily q G Gs Gt) (c : Frame d) {w : B}
    (hw : ∀ i k, G (.inr (frame d v₀ c)) i k * w = 0) :
    momentProduct ((q : ℂ) - ↑q⁻¹) G Gs Gt (.inr c) (0 : Fin 1) (0 : Fin 1) * w =
      ((q : ℂ) ^ c.elim 0 fun i => 2 * d i.1) • w := by
  have hc : ∀ e' ≠ frame d v₀ c,
      (frameQuiver d v₀).s e' ≠ .inr c ∧ (frameQuiver d v₀).t e' ≠ .inr c := by
    rintro (e | _ | i) he
    · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
    · exact ⟨fun h => he (congrArg (frame d v₀) (Sum.inr_injective h)), Sum.inl_ne_inr⟩
    · exact ⟨Sum.inl_ne_inr, fun h => he (congrArg (frame d v₀) (Sum.inr_injective h))⟩
  rw [momentProduct_eq_arrowMoment _ _ _ _ hc]
  have hE := hG.edge (frame d v₀ c) (frame_source_ne_target c)
  rcases c with _ | i
  · have e : arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (.inr none) (frame d v₀ none) =
        atVertexMatrix rfl (Gs (frame d v₀ none)) := (dif_pos rfl).trans (dif_neg Sum.inl_ne_inr)
    have e' : sourceFactor ((q : ℂ) - ↑q⁻¹) G (frame d v₀ none) = _ :=
      dif_neg (frame_source_ne_target none)
    rw [e, Option.elim_none, pow_zero, one_smul]
    exact mul_eq_of_mul_one_add_eq_one (e' ▸ hG.mul_source (frame d v₀ none)) hw
  · have e : arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (.inr (some i)) (frame d v₀ (some i)) =
        atVertexMatrix rfl (targetFactor ((q : ℂ) - ↑q⁻¹) G (frame d v₀ (some i))) :=
      (dif_neg Sum.inl_ne_inr).trans (dif_pos rfl)
    have e' : targetFactor ((q : ℂ) - ↑q⁻¹) G (frame d v₀ (some i)) = _ :=
      dif_neg (frame_source_ne_target (some i))
    rw [e, e']
    exact one_add_smul_mul_apply_mul hE hw (0 : Fin 1)

end New

section Final

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {B : Type} [Ring B] [Algebra ℂ B]
  [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜]
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} {ξ : Q.I₀ → ℂˣ}

/-- The moment matrices at the new vertices are scalars on the homogeneous elements of the left
ideal of the lowest monomial. -/
theorem IsFrameFibre.momentMap_new_mul (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j) (c : Frame d)
    {a : Frame d → ℤ} {b : B} (hb : b ∈ 𝒜 a) :
    j (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
        (.inr c) (0 : Fin 1) (0 : Fin 1)) *
          (b * j (lowestMonomial (frameDim d v₀) (frame d v₀) q ℓ)) =
      ((q ^ (2 * (frameSign d c * a c) + c.elim 0 fun i => 2 * (d i.1 : ℤ)) : ℂˣ) : ℂ) •
        (b * j (lowestMonomial (frameDim d v₀) (frame d v₀) q ℓ)) := by
  have hq1 : q ^ ℓ = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have h₁ := h.isFibre.mul_eq_smul_of_mem h.gen_mem h.X_mem (ω := q ^ (2 * frameSign d c)) (c := c)
    (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq1, one_zpow])
    (fun a i k => by rw [← map_mul, momentMap_new_mul_gen, map_smul, map_mul]) hb
  have h₂ := momentProduct_new_mul ((DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q)
    (Q := frameQuiver d v₀) (d := frameDim d v₀)).map j) c (h.isFibre.gen_mul_eq_zero h.gen_mem
      h.X_mem rfl (map_lowestMonomial_mem h.gen_mem ℓ))
  rw [← DetLocalizedQuantumQuiverAlgebra.map_momentMap] at h₂
  rw [← mul_assoc, h₁, smul_mul_assoc, mul_assoc]
  refine (congrArg (fun z => _ • (b * z)) h₂).trans ?_
  rw [mul_smul_comm, smul_smul, zpow_add, Units.val_mul, ← zpow_mul, mul_assoc]
  congr 2
  rcases c with _ | i
  · simp
  · exact_mod_cast rfl

/-- **The degrees of the invariants.** -/
theorem IsFrameFibre.modEq_of_ne_bot (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j)
    (hξ : ∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e))) {a : Frame d → ℕ}
    (ha : frameInvariants ℓ 𝒜 j ξ a ≠ ⊥) : a none ≡ ∑ i, a (some i) [MOD ℓ] := by
  obtain ⟨w, ⟨hg, hspan, hkill⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hspan
  rw [smul_eq_mul] at hg hkill hw0
  set t := j (lowestMonomial (frameDim d v₀) (frame d v₀) q ℓ)
  obtain ⟨b', hb', hbt⟩ : ∃ b' ∈ 𝒜 fun c => (a c : ℤ), b * t = b' * t := by
    refine ⟨_, SetLike.coe_mem (DirectSum.decompose 𝒜 b fun c => (a c : ℤ)), ?_⟩
    rw [← DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 h.lowestMonomial_mem]
    exact (DirectSum.decompose_of_mem_same 𝒜 hg).symm
  rw [hbt] at hkill hw0
  let ξ' : (frameQuiver d v₀).I₀ → ℂˣ := Sum.elim (frameScalar v₀ q ξ) fun c =>
    q ^ (2 * (frameSign d c * a c) + c.elim 0 fun i => 2 * (d i.1 : ℤ))
  have key := prod_pow_eq_of_isLocalizedFamily hℓ hℓ1 hq _ _
    ((DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q)
      (Q := frameQuiver d v₀) (d := frameDim d v₀)).map j) (M := B) (ξ := fun v => (ξ' v : ℂ)) hw0
      fun v i k => by
        rw [← DetLocalizedQuantumQuiverAlgebra.map_momentMap]
        rcases v with v | c
        · have e := hkill _ ⟨v, i, k, rfl⟩
          rw [sub_mul, sub_eq_zero] at e
          refine e.trans ?_
          rw [← Algebra.smul_def, Matrix.one_apply]
          split_ifs
          · exact (one_smul ..).symm
          · rw [zero_smul, zero_smul]
        · have : Subsingleton (Fin (frameDim d v₀ (Sum.inr c))) :=
            inferInstanceAs (Subsingleton (Fin 1))
          rw [Subsingleton.elim k i, Matrix.one_apply_eq, one_smul]
          obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
          exact h.momentMap_new_mul c hb'
  have key' : ∏ v, ξ' v ^ frameDim d v₀ v = q ^ (2 * ∑ e, frameDim d v₀ ((frameQuiver d v₀).s e) *
      frameDim d v₀ ((frameQuiver d v₀).t e)) := Units.ext (by push_cast; exact key)
  have hsum : ∑ e, frameDim d v₀ ((frameQuiver d v₀).s e) *
      frameDim d v₀ ((frameQuiver d v₀).t e) =
        ∑ e, d (Q.s e) * d (Q.t e) + (d v₀ + ∑ i : Σ v, Fin (d v), d i.1) := by
    refine (Fintype.sum_sum_type (α₁ := Q.I₁) (α₂ := Frame d) _).trans (congrArg _ ?_)
    rw [Fintype.sum_option]
    exact congrArg₂ _ (one_mul _) (Finset.sum_congr rfl fun i _ => mul_one _)
  have hold : ∏ v, frameScalar v₀ q ξ v ^ d v = q ^ (2 * d v₀) * ∏ v, ξ v ^ d v := by
    have e : ∀ v, frameScalar v₀ q ξ v ^ d v =
        (if v = v₀ then q ^ (2 * d v) else 1) * ξ v ^ d v := fun v => by
      unfold frameScalar
      split_ifs
      · rw [mul_pow, pow_mul]
      · rw [one_mul]
    rw [Finset.prod_congr rfl fun v _ => e v, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      if_pos (Finset.mem_univ _)]
  have hnew : ∏ c : Frame d, ξ' (Sum.inr c) ^ frameDim d v₀ (Sum.inr c) =
      (q ^ (2 * a none))⁻¹ * q ^ ∑ i : Σ v, Fin (d v), (2 * a (some i) + 2 * d i.1) := by
    rw [Fintype.prod_option, ← Finset.prod_pow_eq_pow_sum]
    refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun i _ => ?_)
    · change (q ^ (2 * (-1 * (a none : ℤ)) + 0)) ^ 1 = _
      rw [pow_one, ← zpow_natCast, ← zpow_neg]
      congr 1
      push_cast
      ring
    · change (q ^ (2 * (1 * (a (some i) : ℤ)) + 2 * (d i.1 : ℤ))) ^ 1 = _
      rw [pow_one, ← zpow_natCast]
      congr 1
      push_cast
      ring
  rw [Fintype.prod_sum_type, hsum, hnew] at key'
  have key'' : q ^ (2 * a none) = q ^ (2 * ∑ i, a (some i)) := by
    have e : ∏ v, ξ' (Sum.inl v) ^ frameDim d v₀ (Sum.inl v) = _ := hold.trans (by rw [hξ])
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_add, pow_add,
      pow_add, pow_add] at key'
    refine inv_mul_eq_one.1 (mul_right_cancel (b := q ^ (2 * d v₀) * q ^ (2 * ∑ e, d (Q.s e) *
      d (Q.t e)) * q ^ (2 * ∑ i : Σ v, Fin (d v), d i.1)) ?_)
    rw [one_mul]
    refine Eq.trans ?_ (key'.trans ?_) <;> ac_rfl
  rw [pow_eq_pow_iff_modEq, ← orderOf_units, ← hq.eq_orderOf] at key''
  exact key''.cancel_left_of_coprime hℓ.coprime_two_right

end Final

end FurtherProofs.QuiverAzumaya

end
