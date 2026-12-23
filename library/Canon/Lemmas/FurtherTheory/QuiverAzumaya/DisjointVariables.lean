/-
Functions of disjoint sets of variables are coprime.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Twist
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius

/-!
# Functions of disjoint sets of variables

Let `φ : R → R ⊗ R` be a homomorphism followed by the multiplication to the identity.  If
`φ f = f ⊗ 1` and `φ g = 1 ⊗ g`, then `f` and `g` depend on different variables, and `f` divides
`c` as soon as it divides `g c`.  On the coordinate ring of the framed representations of a quiver
there is such a homomorphism for every set of arrows.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace FurtherTheory.QuiverAzumaya

section Split

variable {K R S : Type*} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- In a tensor product over a field, an element of the second factor that is not a zero divisor
there is not a zero divisor modulo an element of the first factor. -/
theorem tmul_one_dvd_of_dvd_mul [IsDomain S] {f : R} {g : S} (hg : g ≠ 0) {c : R ⊗[K] S}
    (h : f ⊗ₜ 1 ∣ (1 ⊗ₜ g) * c) : f ⊗ₜ[K] (1 : S) ∣ c := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨r, hr⟩ := (LinearMap.mulLeft K g).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hg))
  have h₁ : ∀ x : R ⊗[K] S, r.lTensor R ((1 ⊗ₜ g) * x) = x := fun x => by
    induction x with
    | zero => simp
    | tmul a s => simpa using congrArg (a ⊗ₜ[K] ·) (LinearMap.congr_fun hr s)
    | add x y hx hy => rw [mul_add, map_add, hx, hy]
  have h₂ : ∀ x : R ⊗[K] S, r.lTensor R ((f ⊗ₜ 1) * x) = (f ⊗ₜ 1) * r.lTensor R x := fun x => by
    induction x with
    | zero => simp
    | tmul a s => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  exact ⟨r.lTensor R b, by rw [← h₂, ← hb, h₁]⟩

/-- **Functions of disjoint sets of variables are coprime.** -/
theorem dvd_of_dvd_mul_of_split [IsDomain R] (φ : R →ₐ[K] R ⊗[K] R)
    (hφ : ∀ c, Algebra.TensorProduct.lmul' K (φ c) = c) {f g : R} (hf : φ f = f ⊗ₜ 1)
    (hg : φ g = 1 ⊗ₜ g) (h0 : g ≠ 0) {c : R} (h : f ∣ g * c) : f ∣ c := by
  have e := map_dvd φ h
  rw [map_mul, hf, hg] at e
  simpa [hφ] using map_dvd (Algebra.TensorProduct.lmul' K) (tmul_one_dvd_of_dvd_mul h0 e)

end Split

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ShortProofs.QuiverFinite

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

section Arrows

variable (p : Q.I₁ → Prop) [Fintype {e // p e}]

/-- Functions of the arrows in `p` are functions of all arrows. -/
def arrowFunctions : FramedCoordinateRing ℂ (subquiver Q p) d →ₐ[ℂ] FramedCoordinateRing ℂ Q d :=
  framedHom (restrictFamily p (FramedCoordinateRing.gen ℂ Q d))
    (fun e => (isUnit_framedFactors e.1).1) fun e => (isUnit_framedFactors e.1).2

/-- The values on the coordinate functions. -/
theorem arrowFunctions_gen (x i j) :
    arrowFunctions (d := d) p (FramedCoordinateRing.gen ℂ (subquiver Q p) d x i j) =
      restrictFamily p (FramedCoordinateRing.gen ℂ Q d) x i j :=
  framedHom_gen _ _ _ x i j

variable {p} {p' : Q.I₁ → Prop} [Fintype {e // p' e}] (hc : ∀ e, p' e ↔ ¬ p e)
include hc

/-- **Functions of the arrows in `p` and functions of the other arrows are coprime.** -/
theorem dvd_of_dvd_mul_arrowFunctions (f : FramedCoordinateRing ℂ (subquiver Q p) d)
    {g : FramedCoordinateRing ℂ (subquiver Q p') d} (hg : arrowFunctions p' g ≠ 0)
    {c : FramedCoordinateRing ℂ Q d} (h : arrowFunctions p f ∣ arrowFunctions p' g * c) :
    arrowFunctions p f ∣ c := by
  classical
  let Z := FramedCoordinateRing ℂ Q d
  let ι₁ : Z →ₐ[ℂ] Z ⊗[ℂ] Z := Algebra.TensorProduct.includeLeft
  let ι₂ : Z →ₐ[ℂ] Z ⊗[ℂ] Z := Algebra.TensorProduct.includeRight
  let G : Q.MatrixFamily d (Z ⊗[ℂ] Z) := fun x => (FramedCoordinateRing.gen ℂ Q d x).map ι₁
  let H : Q.MatrixFamily d (Z ⊗[ℂ] Z) := fun x => (FramedCoordinateRing.gen ℂ Q d x).map ι₂
  have hs : ∀ e, IsUnit (sourceFactor (1 : ℂ)
      (combineFamily hc (restrictFamily p G) (restrictFamily p' H)) e) := fun e => by
    rw [sourceFactor_combineFamily, combineEnd]
    split_ifs with he
    · exact map_sourceFactor ι₁ (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e ▸
        (isUnit_framedFactors e).1.map ι₁.mapMatrix
    · exact map_sourceFactor ι₂ (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e ▸
        (isUnit_framedFactors e).1.map ι₂.mapMatrix
  have ht : ∀ e, IsUnit (targetFactor (1 : ℂ)
      (combineFamily hc (restrictFamily p G) (restrictFamily p' H)) e) := fun e => by
    rw [targetFactor_combineFamily, combineEnd]
    split_ifs with he
    · exact map_targetFactor ι₁ (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e ▸
        (isUnit_framedFactors e).2.map ι₁.mapMatrix
    · exact map_targetFactor ι₂ (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e ▸
        (isUnit_framedFactors e).2.map ι₂.mapMatrix
  refine dvd_of_dvd_mul_of_split (framedHom _ hs ht) (fun c => ?_) ?_ ?_ hg h
  · refine DFunLike.congr_fun (f := (Algebra.TensorProduct.lmul' ℂ).comp (framedHom _ hs ht))
      (g := AlgHom.id ℂ Z) (framed_algHom_ext fun x i j => ?_) c
    rw [AlgHom.comp_apply, framedHom_gen]
    rcases x with e | e <;> by_cases he : p e
    · rw [combineFamily_inl_pos hc he]
      exact (Algebra.TensorProduct.lmul'_apply_tmul _ _).trans (mul_one _)
    · rw [combineFamily_inl_neg hc he]
      exact (Algebra.TensorProduct.lmul'_apply_tmul _ _).trans (one_mul _)
    · rw [combineFamily_inr_pos hc he]
      exact (Algebra.TensorProduct.lmul'_apply_tmul _ _).trans (mul_one _)
    · rw [combineFamily_inr_neg hc he]
      exact (Algebra.TensorProduct.lmul'_apply_tmul _ _).trans (one_mul _)
  · refine DFunLike.congr_fun (f := (framedHom _ hs ht).comp (arrowFunctions p))
      (g := ι₁.comp (arrowFunctions p)) (framed_algHom_ext fun x i j => ?_) f
    rw [AlgHom.comp_apply, AlgHom.comp_apply, arrowFunctions_gen]
    rcases x with e | e
    · exact (framedHom_gen _ hs ht (.inl e.1) i j).trans
        (congrFun (congrFun (combineFamily_inl_pos hc e.2) i) j)
    · exact (framedHom_gen _ hs ht (.inr e.1) i j).trans
        (congrFun (congrFun (combineFamily_inr_pos hc e.2) i) j)
  · refine DFunLike.congr_fun (f := (framedHom _ hs ht).comp (arrowFunctions p'))
      (g := ι₂.comp (arrowFunctions p')) (framed_algHom_ext fun x i j => ?_) g
    rw [AlgHom.comp_apply, AlgHom.comp_apply, arrowFunctions_gen]
    rcases x with e | e
    · exact (framedHom_gen _ hs ht (.inl e.1) i j).trans
        (congrFun (congrFun (combineFamily_inl_neg hc ((hc e.1).1 e.2)) i) j)
    · exact (framedHom_gen _ hs ht (.inr e.1) i j).trans
        (congrFun (congrFun (combineFamily_inr_neg hc ((hc e.1).1 e.2)) i) j)

end Arrows

end FurtherTheory.QuiverAzumaya

end
