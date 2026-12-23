/-
Automorphisms of a torus and families of frames.
-/
import Canon.Lemmas.FurtherTheorems.TorusFrames.Structure
import Canon.Lemmas.FurtherTheorems.TorusFrames.Transport

/-!
# Automorphisms of a torus

A diffeomorphism of a product of circles changes a family of frames by composition with it and
with its derivative, and keeps the value of a theory up to equivalence.  Two kinds are used: the
shears, which multiply one coordinate by another, and the inversions of one coordinate.

## Main results

* `FurtherTheorems.TorusFrames.Framing.isInvertible_iff_of_shear`: shears.
* `FurtherTheorems.TorusFrames.Framing.isInvertible_iff_of_inv`: inversions.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord HigherBord.Torus
open scoped ContDiff

namespace FurtherTheorems.TorusFrames

variable {κ : Type} [Fintype κ] {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj} {hn : n = Fintype.card κ + 1}

namespace Framing

/-- **Diffeomorphisms of the product of the circles** keep invertible values. -/
theorem isInvertible_iff_of_diffeomorph (hC : IsSymmetricMonoidalComplete C)
    {ℓ ℓ' : Framing F E (κ → Circle) (Speeds κ)} {g h : (κ → Fin 2 → ℝ) → κ → Fin 2 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgM : MapsTo g (sphereProd fun _ => 1) (sphereProd fun _ => 1))
    (hhM : MapsTo h (sphereProd fun _ => 1) (sphereProd fun _ => 1))
    (hhg : LeftInvOn h g (sphereProd fun _ => 1)) (hgh : LeftInvOn g h (sphereProd fun _ => 1))
    {ε : ℝ} (hε : ε ≠ 0)
    (hℓ : ∀ (z : κ → Fin 2 → ℝ) (hz : z ∈ sphereProd fun _ => 1) (u : CircleLine κ),
      ℓ'.total (toCircles (hgM hz)) (lieSpeed (g z, 0) (fderiv ℝ g z u.1, ε * u.2)) =
        ℓ.total (toCircles hz) (lieSpeed (z, 0) u)) :
    ℓ.IsInvertible Z hn ↔ ℓ'.IsInvertible Z hn :=
  axisInvertible_iff_of_diffeomorph hC rfl rfl hg hh hgM hhM hhg hgh hε
    fun v u hv _ _ _ => hℓ v.1 hv.1 u

/-- **The reversal of the line** keeps invertible values. -/
theorem isInvertible_iff_of_neg (hC : IsSymmetricMonoidalComplete C)
    {ℓ ℓ' : Framing F E (κ → Circle) (Speeds κ)}
    (h : ∀ z w, ℓ'.total z (w.1, -w.2) = ℓ.total z w) :
    ℓ.IsInvertible Z hn ↔ ℓ'.IsInvertible Z hn :=
  isInvertible_iff_of_diffeomorph hC contDiff_id contDiff_id (mapsTo_id _) (mapsTo_id _)
    (fun _ _ => rfl) (fun _ _ => rfl) (neg_ne_zero.2 one_ne_zero) fun z hz u => by
      rw [fderiv_id, neg_one_mul]
      exact h (toCircles hz) (lieSpeed (z, 0) u)

end Framing

section Coordinates

/-- The product of complex numbers in coordinates. -/
def mulCoords (x y : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0 * y 0 - x 1 * y 1, x 0 * y 1 + x 1 * y 0]

variable [DecidableEq κ]

/-- The coordinate `i` multiplied by the coordinate `j`, the latter conjugated for `ε = -1`. -/
def shearCoords (i j : κ) (ε : ℝ) (z : κ → Fin 2 → ℝ) : κ → Fin 2 → ℝ :=
  update z i (mulCoords (z i) ![z j 0, ε * z j 1])

theorem contDiff_shearCoords (i j : κ) (ε : ℝ) : ContDiff ℝ ∞ (shearCoords i j ε) := by
  have h : ∀ (k : κ) (l : Fin 2), ContDiff ℝ ∞ fun z : κ → Fin 2 → ℝ => z k l := fun k l =>
    (contDiff_apply ℝ ℝ l).comp (contDiff_apply ℝ (Fin 2 → ℝ) k)
  refine contDiff_pi.2 fun k => ?_
  by_cases hk : k = i
  · subst hk
    simp only [shearCoords, update_self]
    refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact ((h k 0).mul (h j 0)).sub ((h k 1).mul (contDiff_const.mul (h j 1)))
    · exact ((h k 0).mul (contDiff_const.mul (h j 1))).add ((h k 1).mul (h j 0))
  · simp only [shearCoords, update_of_ne hk]
    exact contDiff_apply ℝ (Fin 2 → ℝ) k

/-- The derivative of the multiplication of coordinates. -/
theorem fderiv_shearCoords (i j : κ) (ε : ℝ) (z u : κ → Fin 2 → ℝ) :
    fderiv ℝ (shearCoords i j ε) z u =
      update u i (mulCoords (u i) ![z j 0, ε * z j 1] + mulCoords (z i) ![u j 0, ε * u j 1]) := by
  have h : HasDerivAt (fun t : ℝ => shearCoords i j ε (z + t • u)) _ 0 :=
    ((contDiff_shearCoords i j ε).differentiable (by simp) z).hasFDerivAt.hasLineDerivAt u
  have hl : ∀ (k : κ) (l : Fin 2), HasDerivAt (fun t : ℝ => (z + t • u) k l) (u k l) 0 :=
    fun k l => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u k l)).const_add (z k l)
  funext k l
  have hkl := hasDerivAt_pi.1 (hasDerivAt_pi.1 h k) l
  by_cases hk : k = i
  · subst hk
    simp only [shearCoords, update_self] at hkl ⊢
    revert l
    refine Fin.forall_fin_two.2 ⟨fun hkl => ?_, fun hkl => ?_⟩
    · refine hkl.unique ((((hl k 0).mul (hl j 0)).sub
        ((hl k 1).mul ((hl j 1).const_mul ε))).congr_deriv ?_)
      simp [mulCoords]
      ring
    · refine hkl.unique ((((hl k 0).mul ((hl j 1).const_mul ε)).add
        ((hl k 1).mul (hl j 0))).congr_deriv ?_)
      simp [mulCoords]
      ring
  · simp only [shearCoords, update_of_ne hk] at hkl ⊢
    exact hkl.unique (hl k l)

omit [Fintype κ] in
theorem shearCoords_mem {i j : κ} {ε : ℝ} (hε : ε ^ 2 = 1) {z : κ → Fin 2 → ℝ}
    (hz : z ∈ sphereProd fun _ => 1) : shearCoords i j ε z ∈ sphereProd fun _ => 1 := fun k => by
  have h := fun k => (Fin.sum_univ_two _).symm.trans (hz k)
  by_cases hk : k = i
  · subst hk
    rw [Fin.sum_univ_two]
    simp only [shearCoords, update_self, mulCoords, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (z k 0 ^ 2 + z k 1 ^ 2) * h j + h k +
      (z k 0 ^ 2 + z k 1 ^ 2) * z j 1 ^ 2 * hε
  · simpa only [shearCoords, update_of_ne hk] using hz k

omit [Fintype κ] in
theorem shearCoords_shearCoords {i j : κ} (hij : i ≠ j) {ε : ℝ} (hε : ε ^ 2 = 1)
    {z : κ → Fin 2 → ℝ} (hz : z ∈ sphereProd fun _ => 1) :
    shearCoords i j (-ε) (shearCoords i j ε z) = z := by
  have h := (Fin.sum_univ_two _).symm.trans (hz j)
  funext k
  by_cases hk : k = i
  · subst hk
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    all_goals
      simp only [shearCoords, update_self, update_of_ne hij.symm, mulCoords, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · linear_combination z k 0 * h + z k 0 * z j 1 ^ 2 * hε
    · linear_combination z k 1 * h + z k 1 * z j 1 ^ 2 * hε
  · simp only [shearCoords, update_of_ne hk]

/-- The conjugation of the coordinate `j`. -/
def conjCoords (j : κ) : (κ → Fin 2 → ℝ) →ₗ[ℝ] κ → Fin 2 → ℝ where
  toFun z := update z j ![z j 0, -z j 1]
  map_add' z u := funext fun k => by
    by_cases hk : k = j
    · subst hk
      exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp; ring⟩)
    · simp [hk]
  map_smul' c z := funext fun k => by
    by_cases hk : k = j
    · subst hk
      exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
    · simp [hk]

omit [Fintype κ] in
theorem conjCoords_conjCoords (j : κ) (z : κ → Fin 2 → ℝ) : conjCoords j (conjCoords j z) = z := by
  funext k
  by_cases hk : k = j
  · subst hk
    exact funext (Fin.forall_fin_two.2 ⟨by simp [conjCoords], by simp [conjCoords]⟩)
  · simp [conjCoords, hk]

omit [Fintype κ] in
theorem conjCoords_mem {j : κ} {z : κ → Fin 2 → ℝ} (hz : z ∈ sphereProd fun _ => 1) :
    conjCoords j z ∈ sphereProd fun _ => 1 := fun k => by
  by_cases hk : k = j
  · subst hk
    have h := (Fin.sum_univ_two _).symm.trans (hz k)
    rw [Fin.sum_univ_two]
    simpa [conjCoords] using h
  · simpa [conjCoords, hk] using hz k

omit [Fintype κ] in
theorem fderiv_conjCoords [Finite κ] (j : κ) (z u : κ → Fin 2 → ℝ) :
    fderiv ℝ (conjCoords j) z u = conjCoords j u :=
  congrArg (fun l => l u) (conjCoords j).toContinuousLinearMap.fderiv

omit [Fintype κ] in
theorem toCircles_conjCoords {j : κ} {z : κ → Fin 2 → ℝ} (hz : z ∈ sphereProd fun _ => 1) :
    toCircles (conjCoords_mem (j := j) hz) = update (toCircles hz) j (toCircles hz j)⁻¹ := by
  funext k
  by_cases hk : k = j
  · subst hk
    rw [update_self]
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [Circle.coe_inv_eq_conj, Complex.conj_re]
      simp [toCircles, conjCoords]
    · rw [Circle.coe_inv_eq_conj, Complex.conj_im]
      simp [toCircles, conjCoords]
  · rw [update_of_ne hk]
    exact Circle.ext (Complex.ext (by simp [toCircles, conjCoords, hk])
      (by simp [toCircles, conjCoords, hk]))

omit [Fintype κ] in
theorem lieSpeed_conjCoords (j : κ) (z u : κ → Fin 2 → ℝ) (t r : ℝ) :
    lieSpeed (conjCoords j z, t) (conjCoords j u, r) =
      (update (lieSpeed (z, t) (u, r)).1 j (-(lieSpeed (z, t) (u, r)).1 j), r) := by
  refine Prod.ext (funext fun k => ?_) rfl
  by_cases hk : k = j
  · subst hk
    simp [lieSpeed, conjCoords]
    ring
  · simp [lieSpeed, conjCoords, hk]

end Coordinates

namespace Framing

variable [DecidableEq κ]

/-- **Shears of the torus**, which multiply the coordinate `i` by the coordinate `j`, keep
invertible values. -/
theorem isInvertible_iff_of_shear (hC : IsSymmetricMonoidalComplete C) {i j : κ} (hij : i ≠ j)
    {ℓ ℓ' : Framing F E (κ → Circle) (Speeds κ)}
    (h : ∀ z w, ℓ'.total (update z i (z i * z j)) (update w.1 i (w.1 i + w.1 j), w.2) =
      ℓ.total z w) : ℓ.IsInvertible Z hn ↔ ℓ'.IsInvertible Z hn := by
  refine isInvertible_iff_of_diffeomorph hC (contDiff_shearCoords i j 1)
    (contDiff_shearCoords i j (-1)) (fun z hz => shearCoords_mem (by norm_num) hz)
    (fun z hz => shearCoords_mem (by norm_num) hz)
    (fun z hz => shearCoords_shearCoords hij (by norm_num) hz)
    (fun z hz => by simpa using shearCoords_shearCoords hij (ε := -1) (by norm_num) hz)
    one_ne_zero fun z hz u => ?_
  have hs := fun k => (Fin.sum_univ_two _).symm.trans (hz k)
  rw [← h, one_mul]
  congr 1
  · funext k
    by_cases hk : k = i
    · subst hk
      rw [update_self]
      refine Circle.ext (Complex.ext ?_ ?_)
      · rw [Circle.coe_mul, Complex.mul_re]
        simp [toCircles, shearCoords, mulCoords]
      · rw [Circle.coe_mul, Complex.mul_im]
        simp [toCircles, shearCoords, mulCoords]
    · rw [update_of_ne hk]
      exact Circle.ext (Complex.ext (by simp [toCircles, shearCoords, hk])
        (by simp [toCircles, shearCoords, hk]))
  · rw [fderiv_shearCoords]
    refine Prod.ext (funext fun k => ?_) rfl
    by_cases hk : k = i
    · subst hk
      simp [lieSpeed, shearCoords, mulCoords]
      linear_combination (z k 0 * u.1 k 1 - z k 1 * u.1 k 0) * hs j +
        (z j 0 * u.1 j 1 - z j 1 * u.1 j 0) * hs k
    · simp [lieSpeed, shearCoords, hk]

/-- **The inversion of the coordinate `j`** of the torus keeps invertible values. -/
theorem isInvertible_iff_of_inv (hC : IsSymmetricMonoidalComplete C) {j : κ}
    {ℓ ℓ' : Framing F E (κ → Circle) (Speeds κ)}
    (h : ∀ z w, ℓ'.total (update z j (z j)⁻¹) (update w.1 j (-w.1 j), w.2) = ℓ.total z w) :
    ℓ.IsInvertible Z hn ↔ ℓ'.IsInvertible Z hn := by
  have hd : ContDiff ℝ ∞ (conjCoords j) := (conjCoords j).toContinuousLinearMap.contDiff
  refine isInvertible_iff_of_diffeomorph hC hd hd (fun z hz => conjCoords_mem hz)
    (fun z hz => conjCoords_mem hz) (fun z _ => conjCoords_conjCoords j z)
    (fun z _ => conjCoords_conjCoords j z) one_ne_zero fun z hz u => ?_
  rw [one_mul, fderiv_conjCoords, lieSpeed_conjCoords, toCircles_conjCoords]
  exact h _ _

end Framing

end FurtherTheorems.TorusFrames
