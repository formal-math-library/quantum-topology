/-
The cone over a closed set of pairs of subspaces.
-/
import Canon.Lemmas.Grassmannian.Projector
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The cone over a closed set of pairs of subspaces

In a basis the Plücker coordinates of the points of a closed set `Z` of pairs of subspaces, with
arbitrary factors, form a set that polynomials cut out where neither family of coordinates vanishes.
The products of the coordinates of the two subspaces are homogeneous coordinates of the pair, and
they form a Zariski closed cone.

## Main definitions

* `FurtherNotions.WeightFiltration.pairCone e Z`: the Plücker coordinates of the points of `Z`.
* `FurtherNotions.WeightFiltration.segreCone e Z`: the products of the coordinates of two members.

## Main results

* `FurtherNotions.WeightFiltration.exists_equations_pairCone`
* `FurtherNotions.WeightFiltration.isZariskiClosed_insert_segreCone`
-/

open Function (Surjective update comp_update)
open Module Module.Grassmannian MvPolynomial

namespace FurtherNotions.WeightFiltration

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] (e : Basis ι ℂ V) {l a b : ℕ}

/-- The Plücker coordinates in the basis `e` of the members of `Z`, with arbitrary factors. -/
def pairCone (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) :
    Set ((Fin a → ι) ⊕ (Fin b → ι) → ℂ) :=
  {x | ∃ W ∈ Z, ∃ φ ψ, W.1.IsCoframe φ ∧ W.2.IsCoframe ψ ∧ ∃ c d : ℂˣ,
    (∀ I, x (Sum.inl I) = c * pluckerCoord φ (e ∘ I)) ∧
      ∀ J, x (Sum.inr J) = d * pluckerCoord ψ (e ∘ J)}

/-- The forms whose values at the members of the basis are the coordinates next to `I`. -/
noncomputable def chartForm (I : Fin l → ι) (u : (Fin l → ι) → ℂ) (i : Fin l) : Dual ℂ V :=
  e.constr ℂ fun k => u (update I i k)

variable {e}

/-- The forms next to the coordinate `I` of a family of forms, by Cramer's rule. -/
theorem chartForm_eq (φ : Fin l → Dual ℂ V) (I : Fin l → ι) :
    chartForm e I (fun K => pluckerCoord φ (e ∘ K) / pluckerCoord φ (e ∘ I)) =
      fun i => ∑ k, (Matrix.of fun i j => φ i (e (I j)))⁻¹ i k • φ k := by
  refine funext fun i => e.ext fun k => ?_
  rw [chartForm, Basis.constr_basis, comp_update, pluckerCoord_update, Matrix.inv_def,
    Matrix.cramer_eq_adjugate_mulVec, pluckerCoord, Ring.inverse_eq_inv']
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, LinearMap.pi_apply, Function.comp_apply]
  rw [div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- Where the coordinate `I` of a coframe is not zero, the forms next to `I` are a coframe of the
same point, and their Plücker coordinates are the quotients by the coordinate `I`. -/
theorem isCoframe_chartForm {W : Grassmannian ℂ V l} {φ : Fin l → Dual ℂ V} (hφ : W.IsCoframe φ)
    {I : Fin l → ι} (hI : pluckerCoord φ (e ∘ I) ≠ 0) {u : (Fin l → ι) → ℂ}
    (hu : ∀ K, u K = pluckerCoord φ (e ∘ K) / pluckerCoord φ (e ∘ I)) :
    W.IsCoframe (chartForm e I u) ∧
      ∀ v, pluckerCoord (chartForm e I u) v = pluckerCoord φ v / pluckerCoord φ (e ∘ I) := by
  obtain rfl := funext hu
  have h : ∀ v, pluckerCoord (chartForm e I fun K => pluckerCoord φ (e ∘ K) /
      pluckerCoord φ (e ∘ I)) v = pluckerCoord φ v / pluckerCoord φ (e ∘ I) := fun v => by
    have hM : (Matrix.of fun i j => φ i (e (I j)))⁻¹.det = (pluckerCoord φ (e ∘ I))⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      rfl
    rw [chartForm_eq φ I, div_eq_inv_mul, ← hM, pluckerCoord, pluckerCoord, ← Matrix.det_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply]
  refine ⟨isCoframe_of_pluckerCoord_ne_zero (v := e ∘ I) (fun i x hx => ?_) ?_, h⟩
  · rw [chartForm_eq φ I, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [LinearMap.smul_apply, hφ.mem_iff.1 hx k, smul_zero]
  · rw [h, div_self hI]
    exact one_ne_zero

/-- Forms with a Plücker coordinate that is not zero are the coframe of a point. -/
theorem exists_isCoframe_of_pluckerCoord_ne_zero {φ : Fin l → Dual ℂ V} {v : Fin l → V}
    (hv : pluckerCoord φ v ≠ 0) : ∃ W : Grassmannian ℂ V l, W.IsCoframe φ := by
  have hs : Surjective (LinearMap.pi φ) := fun y => by
    have hy := Matrix.mulVec_cramer (Matrix.of fun i j => φ i (v j)) y
    refine ⟨(pluckerCoord φ v)⁻¹ • ∑ j, (Matrix.of fun i j => φ i (v j)).cramer y j • v j,
      funext fun i => ?_⟩
    have hyi := congrFun hy i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hyi
    rw [LinearMap.pi_apply, map_smul, map_sum, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hv, pluckerCoord,
      ← hyi]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨W, hW⟩ := exists_toSubmodule_eq (l := l) (LinearMap.ker (LinearMap.pi φ)) (by
    rw [((LinearMap.pi φ).quotKerEquivOfSurjective hs).rank_eq]
    simp)
  exact ⟨W, by rw [IsCoframe, hW, LinearMap.ker_pi]⟩

/-- The Plücker coordinates of a family of forms at any vectors, as polynomials in the values at the
members of the basis. -/
noncomputable def chartPoly (e : Basis ι ℂ V) (I : Fin l → ι) (v : Fin l → V) :
    MvPolynomial (Fin l → ι) ℂ :=
  (Matrix.of fun i j => (e.repr (v j)).sum fun k c => C c * X (update I i k)).det

/-- The values of this polynomial are the Plücker coordinates of the forms next to `I`. -/
theorem eval_chartPoly (I : Fin l → ι) (v : Fin l → V) (u : (Fin l → ι) → ℂ) :
    eval u (chartPoly e I v) = pluckerCoord (chartForm e I u) v := by
  rw [chartPoly, RingHom.map_det, pluckerCoord]
  congr 1
  ext i j
  simp [chartForm, Basis.constr_apply, Finsupp.sum]

/-- Polynomials in the Plücker coordinates of two families of forms as polynomials in the values at
the members of the basis. -/
noncomputable def chartSubst (e : Basis ι ℂ V) (I : Fin a → ι) (J : Fin b → ι) :
    MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ →ₐ[ℂ]
      MvPolynomial ((Fin a → ι) ⊕ (Fin b → ι)) ℂ :=
  bind₁ (Sum.elim (fun v => rename Sum.inl (chartPoly e I v))
    fun v => rename Sum.inr (chartPoly e J v))

/-- The values of these polynomials are the values at the forms next to `I` and `J`. -/
theorem eval_chartSubst (I : Fin a → ι) (J : Fin b → ι) (u : (Fin a → ι) → ℂ)
    (v : (Fin b → ι) → ℂ) (p : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ) :
    eval (Sum.elim u v) (chartSubst e I J p) =
      eval (pairCoord (chartForm e I u) (chartForm e J v)) p :=
  (eval₂Hom_bind₁ (RingHom.id ℂ) _ _ p).trans (congrArg (eval · p) (funext fun s => by
    rcases s with s | s
    · exact (eval_rename _ _ _).trans (eval_chartPoly I s _)
    · exact (eval_rename _ _ _).trans (eval_chartPoly J s _)))

/-- The Plücker coordinates at any vectors in terms of those at the members of a basis. -/
theorem pluckerCoord_eq_sum [Fintype ι] (e : Basis ι ℂ V) (φ : Fin l → Dual ℂ V) (v : Fin l → V) :
    pluckerCoord φ v = ∑ I : Fin l → ι, (∏ j, e.repr (v j) (I j)) * pluckerCoord φ (e ∘ I) := by
  have h : ∀ w : Fin l → V, pluckerCoord φ w =
      Matrix.detRowAlternating fun j => LinearMap.pi φ (w j) :=
    fun w => (Matrix.det_transpose _).symm
  rw [h]
  have hv : (fun j => LinearMap.pi φ (v j)) = fun j => ∑ k, e.repr (v j) k • LinearMap.pi φ (e k) :=
    funext fun j => by
      conv_lhs => rw [← e.sum_repr (v j)]
      simp only [map_sum, map_smul]
  rw [hv, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MultilinearMap.map_smul_univ, h]
  rfl

/-- Some Plücker coordinate at members of a basis is not zero. -/
theorem exists_pluckerCoord_basis_ne_zero [Finite ι] (e : Basis ι ℂ V) {W : Grassmannian ℂ V l}
    {φ : Fin l → Dual ℂ V} (hφ : W.IsCoframe φ) : ∃ I, pluckerCoord φ (e ∘ I) ≠ 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨v, hv⟩ := hφ.exists_pluckerCoord_ne_zero
  rw [pluckerCoord_eq_sum e] at hv
  obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  exact ⟨I, right_ne_zero_of_mul hI⟩

/-- **The cone in a chart.**  Where the coordinates `I` and `J` are not zero, the quotients by them
are the coordinates of their own chart forms, and these are coframes of a member of `Z`. -/
theorem mem_pairCone_iff {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    {P : Set (MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ)}
    (hP : ∀ (W : Grassmannian ℂ V a × Grassmannian ℂ V b) (φ : Fin a → Dual ℂ V)
      (ψ : Fin b → Dual ℂ V), W.1.IsCoframe φ → W.2.IsCoframe ψ →
        (W ∈ Z ↔ ∀ p ∈ P, eval (pairCoord φ ψ) p = 0))
    {x : (Fin a → ι) ⊕ (Fin b → ι) → ℂ} {I : Fin a → ι} {J : Fin b → ι} (hI : x (Sum.inl I) ≠ 0)
    (hJ : x (Sum.inr J) ≠ 0) {u : (Fin a → ι) → ℂ} {v : (Fin b → ι) → ℂ}
    (hu : ∀ K, u K = x (Sum.inl K) / x (Sum.inl I))
    (hv : ∀ K, v K = x (Sum.inr K) / x (Sum.inr J)) :
    x ∈ pairCone e Z ↔ (∀ K, u K = pluckerCoord (chartForm e I u) (e ∘ K)) ∧
      (∀ K, v K = pluckerCoord (chartForm e J v) (e ∘ K)) ∧
        ∀ p ∈ P, eval (pairCoord (chartForm e I u) (chartForm e J v)) p = 0 := by
  constructor
  · rintro ⟨W, hW, φ, ψ, hφ, hψ, c, d, hc, hd⟩
    rw [hc] at hI
    rw [hd] at hJ
    have h1 := isCoframe_chartForm hφ (right_ne_zero_of_mul hI) (u := u) fun K => by
      rw [hu, hc, hc, mul_div_mul_left _ _ c.ne_zero]
    have h2 := isCoframe_chartForm hψ (right_ne_zero_of_mul hJ) (u := v) fun K => by
      rw [hv, hd, hd, mul_div_mul_left _ _ d.ne_zero]
    refine ⟨fun K => ?_, fun K => ?_, (hP W _ _ h1.1 h2.1).1 hW⟩
    · rw [h1.2, hu, hc, hc, mul_div_mul_left _ _ c.ne_zero]
    · rw [h2.2, hv, hd, hd, mul_div_mul_left _ _ d.ne_zero]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨W, hW⟩ := exists_isCoframe_of_pluckerCoord_ne_zero (φ := chartForm e I u)
      (v := e ∘ I) (by
        rw [← h1, hu, div_self hI]
        exact one_ne_zero)
    obtain ⟨W', hW'⟩ := exists_isCoframe_of_pluckerCoord_ne_zero (φ := chartForm e J v)
      (v := e ∘ J) (by
        rw [← h2, hv, div_self hJ]
        exact one_ne_zero)
    refine ⟨(W, W'), (hP (W, W') _ _ hW hW').2 h3, _, _, hW, hW', Units.mk0 _ hI, Units.mk0 _ hJ,
      fun K => ?_, fun K => ?_⟩
    · rw [← h1, hu, Units.val_mk0, mul_div_cancel₀ _ hI]
    · rw [← h2, hv, Units.val_mk0, mul_div_cancel₀ _ hJ]

/-- The value of a polynomial at quotients with one denominator is, up to a power of the
denominator, the value of a polynomial. -/
theorem exists_eval_quotient {σ τ : Type} (N : σ → MvPolynomial τ ℂ) (D : MvPolynomial τ ℂ)
    (p : MvPolynomial σ ℂ) : ∃ (P : MvPolynomial τ ℂ) (n : ℕ), ∀ w : τ → ℂ, eval w D ≠ 0 →
      eval w P = eval w D ^ n * eval (fun i => eval w (N i) / eval w D) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, fun w _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, n, hP⟩ := hp
    obtain ⟨Q, m, hQ⟩ := hq
    refine ⟨D ^ m * P + D ^ n * Q, n + m, fun w hw => ?_⟩
    simp only [map_add, map_mul, map_pow, hP w hw, hQ w hw]
    ring
  | mul_X p i hp =>
    obtain ⟨P, n, hP⟩ := hp
    refine ⟨P * N i, n + 1, fun w hw => ?_⟩
    simp only [map_mul, eval_X, hP w hw]
    field_simp
    ring

/-- **The cone over a closed set** is cut out by polynomials where neither family of coordinates
vanishes. -/
theorem exists_equations_pairCone (e : Basis ι ℂ V)
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z) :
    ∃ P : Set (MvPolynomial ((Fin a → ι) ⊕ (Fin b → ι)) ℂ), ∀ x, (∃ I, x (Sum.inl I) ≠ 0) →
      (∃ J, x (Sum.inr J) ≠ 0) → (x ∈ pairCone e Z ↔ ∀ p ∈ P, eval x p = 0) := by
  obtain ⟨P, hP⟩ := hZ
  -- the equations in the coordinates of a chart
  let Q (I : Fin a → ι) (J : Fin b → ι) : Set (MvPolynomial ((Fin a → ι) ⊕ (Fin b → ι)) ℂ) :=
    Set.range (fun K => X (Sum.inl K) - rename Sum.inl (chartPoly e I (e ∘ K))) ∪
      Set.range (fun K => X (Sum.inr K) - rename Sum.inr (chartPoly e J (e ∘ K))) ∪
        chartSubst e I J '' P
  have hQ : ∀ I J u v, (∀ q ∈ Q I J, eval (Sum.elim u v) q = 0) ↔
      (∀ K, u K = pluckerCoord (chartForm e I u) (e ∘ K)) ∧
        (∀ K, v K = pluckerCoord (chartForm e J v) (e ∘ K)) ∧
          ∀ p ∈ P, eval (pairCoord (chartForm e I u) (chartForm e J v)) p = 0 := by
    intro I J u v
    simp only [Q, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image,
      map_sub, eval_X, eval_rename, sub_eq_zero, eval_chartSubst, Sum.elim_inl, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, eval_chartPoly, and_assoc]
  choose H n hH using fun (I : Fin a → ι) (J : Fin b → ι) => exists_eval_quotient
    (Sum.elim (fun K => X (Sum.inl K) * X (Sum.inr J)) fun K => X (Sum.inr K) * X (Sum.inl I))
      (X (Sum.inl I) * X (Sum.inr J) : MvPolynomial ((Fin a → ι) ⊕ (Fin b → ι)) ℂ)
  have key : ∀ I J (x : (Fin a → ι) ⊕ (Fin b → ι) → ℂ), x (Sum.inl I) ≠ 0 → x (Sum.inr J) ≠ 0 →
      (x ∈ pairCone e Z ↔ ∀ q ∈ Q I J, eval x (H I J q) = 0) := by
    intro I J x hI hJ
    rw [mem_pairCone_iff hP hI hJ (fun _ => rfl) fun _ => rfl, ← hQ]
    refine forall₂_congr fun q _ => ?_
    have hD : eval x (X (Sum.inl I) * X (Sum.inr J)) ≠ 0 := by simpa using ⟨hI, hJ⟩
    have hx : (Sum.elim (fun K => x (Sum.inl K) / x (Sum.inl I))
        fun K => x (Sum.inr K) / x (Sum.inr J)) = fun i => eval x (Sum.elim
          (fun K => X (Sum.inl K) * X (Sum.inr J)) (fun K => X (Sum.inr K) * X (Sum.inl I)) i) /
            eval x (X (Sum.inl I) * X (Sum.inr J)) := by
      funext i
      rcases i with K | K
      · simp [mul_div_mul_right _ _ hJ]
      · simp [mul_comm (x (Sum.inl I)), mul_div_mul_right _ _ hI]
    rw [hH I J q x hD, mul_eq_zero, or_iff_right (pow_ne_zero _ hD), hx]
  refine ⟨⋃ I, ⋃ J, (X (Sum.inl I) * X (Sum.inr J) * H I J ·) '' Q I J,
    fun x ⟨I, hI⟩ ⟨J, hJ⟩ => ⟨fun hx p hp => ?_, fun hx => (key I J x hI hJ).2 fun q hq => ?_⟩⟩
  · simp only [Set.mem_iUnion, Set.mem_image] at hp
    obtain ⟨I, J, q, hq, rfl⟩ := hp
    by_cases hI : x (Sum.inl I) = 0
    · simp [hI]
    by_cases hJ : x (Sum.inr J) = 0
    · simp [hJ]
    rw [map_mul, (key I J x hI hJ).1 hx q hq, mul_zero]
  · have := hx _ (Set.mem_iUnion₂.2 ⟨I, J, Set.mem_image_of_mem _ hq⟩)
    simpa [hI, hJ] using this

/-- The products of the Plücker coordinates in the basis `e` of the two members of each pair in `Z`,
with an arbitrary factor: homogeneous coordinates for the Segre embedding. -/
def segreCone (e : Basis ι ℂ V) (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) :
    Set ((Fin a → ι) × (Fin b → ι) → ℂ) :=
  {x | ∃ W ∈ Z, ∃ φ ψ, W.1.IsCoframe φ ∧ W.2.IsCoframe ψ ∧ ∃ c : ℂˣ,
    ∀ K, x K = c * (pluckerCoord φ (e ∘ K.1) * pluckerCoord ψ (e ∘ K.2))}

/-- Where a coordinate is not zero, the members of the Segre cone are those matrices of rank one
whose row and column through this coordinate are Plücker coordinates of a member of `Z`. -/
theorem mem_segreCone_iff {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    {x : (Fin a → ι) × (Fin b → ι) → ℂ} {I : Fin a → ι} {J : Fin b → ι} (hx : x (I, J) ≠ 0) :
    x ∈ segreCone e Z ↔ (Sum.elim (fun K => x (K, J)) fun L => x (I, L)) ∈ pairCone e Z ∧
      ∀ K L, x (K, L) * x (I, J) = x (K, J) * x (I, L) := by
  constructor
  · rintro ⟨W, hW, φ, ψ, hφ, hψ, c, hc⟩
    have h := hx
    rw [hc] at h
    have hI := left_ne_zero_of_mul (right_ne_zero_of_mul h)
    have hJ := right_ne_zero_of_mul (right_ne_zero_of_mul h)
    refine ⟨⟨W, hW, φ, ψ, hφ, hψ, c * Units.mk0 _ hJ, c * Units.mk0 _ hI, fun K => ?_, fun L => ?_⟩,
      fun K L => ?_⟩
    · rw [Sum.elim_inl, hc, Units.val_mul, Units.val_mk0]
      ring
    · rw [Sum.elim_inr, hc, Units.val_mul, Units.val_mk0]
      ring
    · simp only [hc]
      ring
  · rintro ⟨⟨W, hW, φ, ψ, hφ, hψ, c, d, hc, hd⟩, h⟩
    refine ⟨W, hW, φ, ψ, hφ, hψ, c * d / Units.mk0 _ hx, fun ⟨K, L⟩ => ?_⟩
    have hK : x (K, J) = _ := hc K
    have hL : x (I, L) = _ := hd L
    have := h K L
    rw [hK, hL, ← eq_div_iff hx] at this
    rw [this, Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0]
    ring

/-- **The Segre cone over a closed set is Zariski closed**, together with the origin. -/
theorem isZariskiClosed_insert_segreCone (e : Basis ι ℂ V)
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z) :
    IsZariskiClosed (insert 0 (segreCone e Z)) := by
  obtain ⟨P, hP⟩ := exists_equations_pairCone e hZ
  have key : ∀ x I J, x (I, J) ≠ 0 → (x ∈ segreCone e Z ↔
      (∀ p ∈ P, eval x (rename (Sum.elim (fun K => (K, J)) fun L => (I, L)) p) = 0) ∧
        ∀ K L, x (K, L) * x (I, J) = x (K, J) * x (I, L)) := by
    intro x I J hx
    rw [mem_segreCone_iff hx, hP _ ⟨I, hx⟩ ⟨J, hx⟩]
    simp only [eval_rename]
    rw [show x ∘ Sum.elim (fun K => (K, J)) (fun L => (I, L)) =
      Sum.elim (fun K => x (K, J)) fun L => x (I, L) from Sum.comp_elim _ _ _]
  refine ⟨(⋃ I, ⋃ J, (X (I, J) * rename (Sum.elim (fun K => (K, J)) fun L => (I, L)) ·) '' P) ∪
    Set.range fun K : ((Fin a → ι) × (Fin b → ι)) × ((Fin a → ι) × (Fin b → ι)) =>
      X K.2 * (X K.1 * X K.2 - X (K.1.1, K.2.2) * X (K.2.1, K.1.2)), fun x => ?_⟩
  have h1 : (∀ p ∈ (⋃ I, ⋃ J,
      (X (I, J) * rename (Sum.elim (fun K => (K, J)) fun L => (I, L)) ·) '' P) ∪
        Set.range fun K : ((Fin a → ι) × (Fin b → ι)) × ((Fin a → ι) × (Fin b → ι)) =>
          X K.2 * (X K.1 * X K.2 - X (K.1.1, K.2.2) * X (K.2.1, K.1.2)), eval x p = 0) ↔
      ∀ I J, x (I, J) ≠ 0 → x ∈ segreCone e Z := by
    simp only [Set.mem_union, or_imp, forall_and, Set.mem_iUnion, forall_exists_index,
      Set.forall_mem_range, map_mul, map_sub, eval_X, Prod.forall, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩ I J hx
      refine (key x I J hx).2 ⟨fun p hp => ?_, fun K L => (h2 K L I J).resolve_left hx⟩
      have := h1 _ I J (Set.mem_image_of_mem _ hp)
      rw [map_mul, eval_X] at this
      exact (mul_eq_zero.1 this).resolve_left hx
    · refine fun h => ⟨fun p I J hp => ?_, fun K L I J => or_iff_not_imp_left.2 fun hx =>
        ((key x I J hx).1 (h I J hx)).2 K L⟩
      obtain ⟨p, hp, rfl⟩ := hp
      by_cases hx : x (I, J) = 0
      · simp [hx]
      · rw [map_mul, ((key x I J hx).1 (h I J hx)).1 p hp, mul_zero]
  rw [h1, Set.mem_insert_iff]
  refine ⟨?_, fun h => or_iff_not_imp_left.2 fun hx => ?_⟩
  · rintro (rfl | hx) I J h0
    · exact absurd rfl h0
    · exact hx
  · obtain ⟨⟨I, J⟩, hIJ⟩ := Function.ne_iff.1 hx
    exact h I J hIJ

end FurtherNotions.WeightFiltration
