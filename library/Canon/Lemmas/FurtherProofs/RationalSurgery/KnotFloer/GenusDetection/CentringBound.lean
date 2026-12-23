/-
A bound on the centre of the levels of a diagram from the loops of a slab.
-/
import Canon.Lemmas.Algebra.CentringDegree
import Canon.Lemmas.KnotFloer.GenusDetection.GeneratorChoices
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.PairingMaps

/-!
# The centre of the levels from the loops of a slab

In the surface of a diagram whose circles span let `q k` be crossings of different lower and upper
circles `rA k`, `rB k`, and let a generator have weight the number of its points among them.  Let
`p j` be loops and `W i` maps to the circle, both meeting no other circles algebraically, with
invertible matrix of degrees.  Let the degree of a map on a loop be read in either of the two ways
off the circles through the crossings, let the maps pair antisymmetrically by their degrees on
these circles, and let every function on the crossings that kills the loops kill the maps and come
from a map of the surface that is zero on the loops.  If the signed count of the generators by
weights is symmetric about `c`, then twice `c` is at least the number of loops.

## Main results

* `FloerAnalysis.GenusDetection.sum_cornerSign_mul_zpow_eq_det`: the count by weights.
* `FloerAnalysis.GenusDetection.card_le_two_mul_centre`: the bound.
-/

open Set Function HeegaardFloer Matrix
open HeegaardFloer.ClassMaslov (cornerSign lineSign)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection

open _root_.FloerAnalysis _root_.FloerAnalysis.GenusDetection
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} [Fintype D.Generator] {σ τ : D.Generator → Fin D.d → Circle}
  {ρ : D.Generator → Equiv.Perm (Fin D.d)}
  {C : Fin D.d → Fin D.d → Finset D.Surface} {ν : D.Surface → ℤˣ}

/-- **The count by weights.**  Counting the generators with their signs and a power of `t` for the
number of their points in a set gives the determinant of the crossings weighted by `t` there. -/
theorem sum_cornerSign_mul_zpow_eq_det
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (hC : ∀ a b p, p ∈ C a b ↔ p ∈ range (D.lower a) ∧ p ∈ range (D.upper b))
    (hν : ∀ a b s t, D.lower a s = D.upper b t →
      ν (D.lower a s) = lineSign (velocity (D.lower a) s) (velocity (D.upper b) t))
    (Q : Set D.Surface) [DecidablePred (· ∈ Q)] (t : ℚ) :
    ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) *
        t ^ (Finset.univ.filter fun j => D.lower j (σ x j) ∈ Q).card =
      (of fun a b => ∑ p ∈ C a b, ((ν p : ℤ) : ℚ) * if p ∈ Q then t else 1).det := by
  classical
  have h := Grid.sum_cornerSign_mul_eq_sum_choices hσ hρ hC hν
    fun y => ∏ b, if y b ∈ Q then t else 1
  simp only [det_apply, of_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
  simp only [fun j => congrFun (hρ x) j, Function.comp_apply]
  rw [Equiv.prod_comp (ρ x) fun j => if D.lower j (σ x j) ∈ Q then t else 1, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one]

/-- **The bound on the centre of a diagram.**  If the signed count by slab points is symmetric
about `c`, then the number of slab loops is at most twice `c`. -/
theorem card_le_two_mul_centre (hD : D.IsSpanned)
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (hne : ∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) ≠ 0)
    (hC : ∀ a b p, p ∈ C a b ↔ p ∈ range (D.lower a) ∧ p ∈ range (D.upper b))
    (hν : ∀ a b s t, D.lower a s = D.upper b t →
      ν (D.lower a s) = lineSign (velocity (D.lower a) s) (velocity (D.upper b) t))
    {u v : Fin D.d → C(D.Surface, Circle)}
    (hu0 : ∀ a a', Circle.degree
      ((u a).comp ⟨D.lower a', D.isCurveFamily_lower.continuous a'⟩) = 0)
    (hv0 : ∀ b b', Circle.degree
      ((v b).comp ⟨D.upper b', D.isCurveFamily_upper.continuous b'⟩) = 0)
    (hu : ∀ a b, Circle.degree ((u a).comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) =
      ∑ p ∈ C a b, (ν p : ℤ))
    (hv : ∀ a b, Circle.degree ((v b).comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) =
      -∑ p ∈ C a b, (ν p : ℤ))
    {κ : Type*} [Fintype κ] {q : κ → D.Surface} [DecidablePred (· ∈ range q)]
    {rA rB : κ → Fin D.d} (hrA : Injective rA) (hrB : Injective rB)
    (hqA : ∀ k, q k ∈ range (D.lower (rA k))) (hqB : ∀ k, q k ∈ range (D.upper (rB k)))
    {n : Type*} [Fintype n] [DecidableEq n] {p : n → C(Circle, D.Surface)}
    {W : n → C(D.Surface, Circle)}
    (hpA : ∀ i a, a ∉ range rA → Circle.degree ((u a).comp (p i)) = 0)
    (hpB : ∀ i b, b ∉ range rB → Circle.degree ((v b).comp (p i)) = 0)
    (hWA : ∀ i a, a ∉ range rA → Circle.degree
      ((W i).comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) = 0)
    (hWB : ∀ i b, b ∉ range rB → Circle.degree
      ((W i).comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) = 0)
    (hΩ : (of fun i j => Circle.degree ((W i).comp (p j))).det ≠ 0)
    (hlower : ∀ i j, Circle.degree ((W i).comp (p j)) =
      ∑ k, Circle.degree
        ((W i).comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) *
          ((ν (q k) : ℤ) * Circle.degree ((u (rA k)).comp (p j))))
    (hupper : ∀ i j, Circle.degree ((W i).comp (p j)) =
      -∑ k, Circle.degree
        ((W i).comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩) *
          ((ν (q k) : ℤ) * Circle.degree ((v (rB k)).comp (p j))))
    (hanti : ∀ i i', ∑ k, (ν (q k) : ℤ) *
      (Circle.degree ((W i).comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) *
          Circle.degree ((W i').comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩) +
        Circle.degree ((W i').comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) *
          Circle.degree ((W i).comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩)) = 0)
    (hkill : ∀ l : κ → ℤ,
      (∀ j, ∑ k, l k * ((ν (q k) : ℤ) * Circle.degree ((u (rA k)).comp (p j))) = 0) →
      ∀ i, ∑ k, l k * ((ν (q k) : ℤ) * Circle.degree
        ((W i).comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩)) = 0)
    (hinv : ∀ l : κ → ℤ,
      (∀ j, ∑ k, l k * ((ν (q k) : ℤ) * Circle.degree ((u (rA k)).comp (p j))) = 0) →
      ∃ Z : C(D.Surface, Circle),
        (∀ a, Circle.degree (Z.comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) = 0) ∧
        (∀ k, Circle.degree
          (Z.comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) = l k) ∧
        (∀ b, b ∉ range rB →
          Circle.degree (Z.comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) = 0) ∧
        ∀ j, Circle.degree (Z.comp (p j)) = 0)
    {c : ℤ} (hsymm : ∀ t : ℚ, t ≠ 0 →
      ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) *
          t ^ (c - (Finset.univ.filter fun j => D.lower j (σ x j) ∈ range q).card) =
        ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) *
          t ^ (-(c - (Finset.univ.filter fun j => D.lower j (σ x j) ∈ range q).card : ℤ))) :
    (Fintype.card n : ℤ) ≤ 2 * c := by
  classical
  set M : Matrix (Fin D.d) (Fin D.d) ℚ := of fun a b => ∑ z ∈ C a b, ((ν z : ℤ) : ℚ) with hMdef
  have hM : IsUnit M.det := isUnit_iff_ne_zero.2 (by
    rw [← sum_cornerSign_eq_det (R := ℚ) hσ hρ hC hν]
    exact_mod_cast hne)
  have huM : ∀ a b, (Circle.degree
      ((u a).comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) : ℚ) = M a b := fun a b => by
    rw [hu]
    simp [hMdef]
  have hvM : ∀ a b, (Circle.degree
      ((v b).comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) : ℚ) = -M a b := fun a b => by
    rw [hv]
    simp [hMdef]
  set T : Matrix κ κ ℚ := of fun k l => M⁻¹ (rB k) (rA l) * ((ν (q l) : ℤ) : ℚ) with hTdef
  set K : Matrix κ n ℚ :=
    of fun k i => ((ν (q k) : ℤ) : ℚ) * (Circle.degree ((u (rA k)).comp (p i)) : ℚ) with hKdef
  set L : Matrix n κ ℚ := of fun i k => (Circle.degree
    ((W i).comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) : ℚ) with hLdef
  -- the crossings of the maps with the upper circles, and the loops with these crossings
  set E : Matrix κ n ℚ := of fun k i => ((ν (q k) : ℤ) : ℚ) * (Circle.degree
    ((W i).comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩) : ℚ) with hEdef
  set Y₀ : Matrix n κ ℚ := of fun j k => -(Circle.degree ((v (rB k)).comp (p j)) : ℚ) with hY₀def
  set Ω : Matrix n n ℚ := (Int.castRingHom ℚ).mapMatrix
    (of fun i j => Circle.degree ((W i).comp (p j))) with hΩdef
  have hΩu : IsUnit Ω.det := by
    rw [hΩdef, ← RingHom.map_det, isUnit_iff_ne_zero]
    simpa using hΩ
  have hν2 : ∀ k, ((ν (q k) : ℤ) : ℚ) * ((ν (q k) : ℤ) : ℚ) = 1 := fun k => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hLK : L * K = Ω := Matrix.ext fun i j => by
    simp [mul_apply, hLdef, hKdef, hΩdef, hlower i j]
  have hYE : (Y₀ * E)ᵀ = Ω := Matrix.ext fun i j => by
    simp only [transpose_apply, mul_apply, hY₀def, hEdef, hΩdef, RingHom.mapMatrix_apply,
      map_apply, of_apply, Int.coe_castRingHom, hupper i j, Int.cast_neg, Int.cast_sum,
      Int.cast_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hLE : (L * E)ᵀ = -(L * E) := Matrix.ext fun i j => by
    rw [transpose_apply, Matrix.neg_apply, eq_neg_iff_add_eq_zero, mul_apply, mul_apply,
      ← Finset.sum_add_distrib]
    have h : ((∑ k, (ν (q k) : ℤ) *
      (Circle.degree ((W j).comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) *
          Circle.degree ((W i).comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩) +
        Circle.degree ((W i).comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) *
          Circle.degree ((W j).comp
            ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩)) : ℤ) : ℚ) = 0 := by
      rw [hanti j i, Int.cast_zero]
    push_cast at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
    simp only [hLdef, hEdef, of_apply]
    ring
  -- the coefficients on the middle upper circles
  have hcoef : ∀ (x : Fin D.d → ℚ), (∀ a, a ∉ range rA → x a = 0) → ∀ k,
      (M⁻¹ *ᵥ x) (rB k) = ∑ l, T k l * (((ν (q l) : ℤ) : ℚ) * x (rA l)) := fun x hx k => by
    simp only [mulVec, dotProduct, hTdef, of_apply]
    refine (Finset.sum_of_injOn rA hrA.injOn (by simp) (fun a _ ha => ?_) fun l _ => ?_).symm
    · rw [hx a (by simpa using ha), mul_zero]
    · rw [mul_assoc, ← mul_assoc ((ν (q l) : ℤ) : ℚ), hν2, one_mul]
  have hdot : ∀ (y x : Fin D.d → ℚ), (∀ b, b ∉ range rB → y b = 0) →
      y ⬝ᵥ x = ∑ k, y (rB k) * x (rB k) := fun y x hy => by
    simp only [dotProduct]
    refine (Finset.sum_of_injOn rB hrB.injOn (by simp) (fun b _ hb => ?_) fun _ _ => rfl).symm
    rw [hy b (by simpa using hb), zero_mul]
  have hTK : ∀ k i, (T * K) k i =
      (M⁻¹ *ᵥ fun a => (Circle.degree ((u a).comp (p i)) : ℚ)) (rB k) := fun k i => by
    rw [hcoef _ (fun a ha => by rw [hpA i a ha, Int.cast_zero]), mul_apply]
    rfl
  have hTE : ∀ k i, (T * E) k i = (M⁻¹ *ᵥ fun a => (Circle.degree
      ((W i).comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) : ℚ)) (rB k) := fun k i => by
    rw [hcoef _ (fun a ha => by rw [hWA i a ha, Int.cast_zero]), mul_apply]
    rfl
  have hformula : Ω = L * T * K + (Y₀ * (T * E))ᵀ := Matrix.ext fun i j => by
    simp only [hΩdef, Matrix.add_apply, transpose_apply, RingHom.mapMatrix_apply, map_apply,
      of_apply, Int.coe_castRingHom]
    rw [degree_comp_eq_of_isSpanned hD hM hu0 hv0 huM hvM (W i) (p j),
      hdot _ _ (fun b hb => by rw [hWB i b hb, Int.cast_zero]),
      hdot _ _ (fun b hb => by rw [hpB j b hb, Int.cast_zero, neg_zero]), Matrix.mul_assoc,
      mul_apply (M := L), mul_apply (M := Y₀)]
    simp only [hTK, hTE]
    rfl
  -- what kills the loops kills their images and the maps
  have hspan : ∀ y : κ → ℚ,
      (∀ f : κ → ℤ, (∀ j, ∑ k, f k * ((ν (q k) : ℤ) * Circle.degree ((u (rA k)).comp (p j))) = 0) →
        ∑ k, (f k : ℚ) * y k = 0) →
      y ∈ Submodule.span ℚ (range fun j k => K k j) := fun y hy => by
    by_contra hi
    obtain ⟨f, hfi, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
    have hfK : ∀ j, f (fun k => K k j) = 0 := fun j =>
      LinearMap.le_ker_iff_map.2 hf (Submodule.subset_span ⟨j, rfl⟩)
    set φ : κ → ℚ := fun k => f (Pi.single k 1) with hφdef
    have hfφ : ∀ y, f y = ∑ k, φ k * y k := fun y => by
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp [hφdef, mul_comm]
    obtain ⟨⟨m, hm⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors ℤ) φ
    choose l hl using hint
    have hm0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hm)
    have hl' : ∀ k, (l k : ℚ) = m * φ k := fun k => by simpa [zsmul_eq_mul] using hl k
    have h := hy l fun j => by
      have h := congrArg (fun z => (m : ℚ) * z) (hfK j)
      simp only [hfφ, mul_zero, Finset.mul_sum, ← mul_assoc, ← hl', hKdef, of_apply] at h
      have h' : ∑ k, (l k : ℚ) * (((ν (q k) : ℤ) : ℚ) *
          (Circle.degree ((u (rA k)).comp (p j)) : ℚ)) = 0 := by simpa [mul_assoc] using h
      exact_mod_cast h'
    refine hfi ((mul_eq_zero.1 (?_ : (m : ℚ) * f _ = 0)).resolve_left hm0)
    rw [hfφ, Finset.mul_sum]
    simpa only [← mul_assoc, ← hl'] using h
  have hrange : ∀ Z : Matrix κ n ℚ, (∀ i, (fun k => Z k i) ∈
      Submodule.span ℚ (range fun j k => K k j)) → ∃ A : Matrix n n ℚ, Z = K * A := fun Z hZ => by
    choose y hy using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hZ i)
    refine ⟨of fun j i => y i j, Matrix.ext fun k i => ?_⟩
    have h := congrFun (hy i) k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    show _ = ∑ j, K k j * y i j
    exact h.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix n n ℚ, T * K = K * Y := hrange _ fun i => hspan _ fun l hl => by
    obtain ⟨Z, hZA, hZB, hZB', hZp⟩ := hinv l hl
    have h := degree_comp_eq_of_isSpanned hD hM hu0 hv0 huM hvM Z (p i)
    simp only [hZp, hZA, Int.cast_zero] at h
    rw [show (fun _ : Fin D.d => (0 : ℚ)) = 0 from rfl, mulVec_zero, dotProduct_zero, add_zero,
      hdot _ _ (fun b hb => by rw [hZB' b hb, Int.cast_zero])] at h
    simpa [hZB, hTK] using h.symm
  obtain ⟨A, hA⟩ : ∃ A : Matrix n n ℚ, E = K * A := hrange _ fun i => hspan _ fun l hl => by
    have h := hkill l hl i
    simp only [hEdef, of_apply]
    exact_mod_cast h
  -- the loops that are dual to the maps
  have hAu : IsUnit A.det := by
    have h := congrArg det hYE
    rw [det_transpose, hA, ← Matrix.mul_assoc, det_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ hΩu)
  have hanti' : (Ω * A)ᵀ = -(Ω * A) := by
    rw [← hLK, Matrix.mul_assoc, ← hA]
    exact hLE
  have hY₀K : Aᵀ * (Y₀ * E) = -(Ω * A) := by
    rw [← hanti', transpose_mul]
    congr 1
    exact transpose_transpose (Y₀ * E) ▸ congrArg transpose hYE
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℚ, T * (K * A) = K * A * B := ⟨A⁻¹ * Y * A, by
    rw [← Matrix.mul_assoc, hY]
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left A _ hAu]⟩
  have hdual : L * T * (K * A) - (L * T * (K * A))ᵀ = L * (K * A) := by
    have h := congrArg (fun Z => Z * A) hformula
    simp only [Matrix.add_mul, Matrix.mul_assoc] at h
    rw [← Matrix.mul_assoc L K A, hLK]
    rw [h, Matrix.mul_assoc L T, sub_eq_add_neg]
    congr 1
    rw [show (Y₀ * (T * E))ᵀ * A = (Aᵀ * (Y₀ * (T * E)))ᵀ by
      rw [transpose_mul Aᵀ, transpose_transpose A], ← transpose_neg]
    congr 1
    rw [hA, hB, ← Matrix.mul_assoc Y₀ (K * A), ← Matrix.mul_assoc Aᵀ, ← hA, hY₀K, hA,
      ← Matrix.mul_assoc L (K * A) B, ← Matrix.mul_assoc L K A, hLK, Matrix.neg_mul]
  have hunit : IsUnit (L * (K * A)).det := by
    rw [← Matrix.mul_assoc, hLK, det_mul]
    exact hΩu.mul hAu
  -- the count by weights is the determinant of the middle fibres
  have hcount : ∀ t : ℚ,
      ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) *
        t ^ (Finset.univ.filter fun j => D.lower j (σ x j) ∈ range q).card =
      M.det * (1 + (t - 1) • T).det := fun t => by
    set A : Matrix (Fin D.d) κ ℚ :=
      of fun a k => if rA k = a then ((ν (q k) : ℤ) : ℚ) else 0 with hAdef
    set B : Matrix κ (Fin D.d) ℚ := of fun k b => if rB k = b then 1 else 0 with hBdef
    rw [sum_cornerSign_mul_zpow_eq_det hσ hρ hC hν (range q) t,
      show (of fun a b => ∑ z ∈ C a b, ((ν z : ℤ) : ℚ) * if z ∈ range q then t else 1) =
        M * (1 + M⁻¹ * A * ((t - 1) • B)) from ?_, det_mul, det_one_add_mul_comm]
    · congr 2
      rw [Matrix.smul_mul]
      congr 2
      ext k l
      simp [hTdef, hAdef, hBdef, mul_apply]
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hM, Matrix.one_mul, Matrix.mul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_apply, hMdef, hAdef, hBdef, of_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hQ : ∑ k, (if rB k = b then if rA k = a then ((ν (q k) : ℤ) : ℚ) else 0 else 0) =
        ∑ z ∈ (C a b).filter (· ∈ range q), ((ν z : ℤ) : ℚ) := by
      have hq : Injective q := fun k k' h => hrA (by
        by_contra hne'
        exact disjoint_left.1 (D.lower_disjoint hne') (hqA k) (h ▸ hqA k'))
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_bij (fun k _ => q k) (fun k hk => ?_) (fun k _ k' _ h => hq h)
        (fun z hz => ?_) fun k _ => rfl
      · obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨(hC _ _ _).2 ⟨hqA k, hqB k⟩, mem_range_self k⟩
      · obtain ⟨hz, k, rfl⟩ := Finset.mem_filter.1 hz
        obtain ⟨hza, hzb⟩ := (hC _ _ _).1 hz
        refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_, ?_⟩, rfl⟩
        · by_contra h
          exact disjoint_left.1 (D.upper_disjoint h) (hqB k) hzb
        · by_contra h
          exact disjoint_left.1 (D.lower_disjoint h) (hqA k) hza
    rw [hQ, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  refine card_le_two_mul_of_symmetric ⟨B, hB⟩ hdual hunit fun t ht => ?_
  refine mul_left_cancel₀ hM.ne_zero ((hcount t⁻¹).symm.trans ?_)
  rw [mul_left_comm, ← hcount t, ← mul_right_inj' (zpow_ne_zero c ht), ← mul_assoc,
    ← zpow_add₀ ht, Finset.mul_sum, Finset.mul_sum]
  refine Eq.trans ?_ ((hsymm t ht).trans ?_) <;> refine Finset.sum_congr rfl fun x _ => ?_
  · rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, mul_left_comm, ← zpow_add₀ ht, sub_eq_add_neg]
  · rw [← zpow_natCast, mul_left_comm, ← zpow_add₀ ht]
    congr 2
    ring

end FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection

end
