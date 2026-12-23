/-
The classes of representations in SU(2) of a Seifert group with three exceptional fibres.
-/
import Canon.Lemmas.Gauge.SeifertRigid.Representation

/-!
# Classes of representations, and groups with infinitely many

For three exceptional fibres the homomorphisms into `SU(2)` with an image which is not abelian
are determined up to conjugation by the traces of the images of `h` and of the three generators,
and one exists for all `±1` and cosines which satisfy the relations and the strict spherical
triangle inequality.  A group with a non-trivial homomorphism to the integers has infinitely many
classes, and so has the relation set of a Seifert manifold over the projective plane with at
least two exceptional fibres.

## Main results

* `Gauge.exists_conj_of_re_eq`, `Gauge.exists_representation_of_triangle_lt`: the classes.
* `Gauge.not_finite_representations_of_hom_int`: groups which map to the integers.
* `Quaternion.infinite_re_mul_projective`: the projective plane.
-/

open Metric Matrix Filter Topology
open scoped Quaternion

noncomputable section

namespace Quaternion

/-- Every unit quaternion is the square of one. -/
theorem exists_sq_eq {X : ℍ[ℝ]} (hX : normSq X = 1) : ∃ A : ℍ[ℝ], normSq A = 1 ∧ A ^ 2 = X := by
  have hre : X.re ^ 2 ≤ 1 := by
    rw [normSq_def'] at hX
    nlinarith
  rw [sq_le_one_iff_abs_le_one, abs_le] at hre
  obtain ⟨φ, hφ⟩ := exists_algHom_exp_eq hX (θ := Real.arccos X.re)
    (Real.cos_arccos hre.1 hre.2).symm
  refine ⟨φ (Complex.exp ((Real.arccos X.re / 2 : ℝ) * Complex.I)), ?_, ?_⟩
  · have h : φ (Complex.exp ((Real.arccos X.re / 2 : ℝ) * Complex.I)) ^ 2 = X := by
      rw [← map_pow, ← Complex.exp_nat_mul]
      convert hφ using 3
      push_cast
      ring
    have hn := congrArg normSq h
    rw [map_pow, hX, sq_eq_one_iff] at hn
    exact hn.resolve_right fun e => by linarith [normSq_nonneg (a :=
      φ (Complex.exp ((Real.arccos X.re / 2 : ℝ) * Complex.I)))]
  · rw [← map_pow, ← Complex.exp_nat_mul]
    convert hφ using 3
    push_cast
    ring

/-- Over the projective plane with at least two exceptional fibres the relations have solutions
with `h = -1` for which the real part of the product of the first two images takes infinitely
many values. -/
theorem infinite_re_mul_projective {L : List (ℕ × ℤ)} (hlen : 2 ≤ L.length)
    (hL : ∀ x ∈ L, 2 ≤ x.1 ∧ IsCoprime x.2 (x.1 : ℤ)) (b : ℤ) :
    {t : ℝ | ∃ A Xs, normSq A = 1 ∧
      List.Forall₂ (fun X x => normSq X = 1 ∧ X ^ x.1 = (-1) ^ x.2) Xs L ∧
        A ^ 2 * Xs.prod = (-1) ^ b ∧ ((Xs.take 2).prod).re = t}.Infinite := by
  obtain ⟨x₀, x₁, L, rfl⟩ : ∃ x₀ x₁ L', L = x₀ :: x₁ :: L' := by
    rcases L with _ | ⟨x₀, _ | ⟨x₁, L'⟩⟩ <;> simp at hlen
    exact ⟨x₀, x₁, L', rfl⟩
  simp only [List.forall_mem_cons] at hL
  obtain ⟨a₀, ha₀, hA₀, -⟩ := exists_cos_admissible hL.1.1 hL.1.2
  obtain ⟨a₁, ha₁, hA₁, -⟩ := exists_cos_admissible hL.2.1.1 hL.2.1.2
  obtain ⟨Rs, hRs⟩ : ∃ Rs : List ℍ[ℝ],
      List.Forall₂ (fun X x => normSq X = 1 ∧ X ^ x.1 = (-1) ^ x.2) Rs L := by
    have h := hL.2.2
    clear hlen hL
    induction L with
    | nil => exact ⟨[], .nil⟩
    | cons x L ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨Rs, hRs⟩ := ih h.2
      obtain ⟨c, hc, hA, -⟩ := exists_cos_admissible h.1.1 h.1.2
      obtain ⟨X, h0, h1, h2, h3⟩ : ∃ X : ℍ[ℝ], X.re = c ∧ X.imI = √(1 - c ^ 2) ∧ X.imJ = 0 ∧
          X.imK = 0 := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
      have hX : normSq X = 1 := by
        rw [normSq_def', h0, h1, h2, h3, Real.sq_sqrt (by linarith)]
        ring
      exact ⟨X :: Rs, .cons ⟨hX, hA X hX h0⟩ hRs⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℝ, u ≠ 0 ∧ (a₀ ^ 2 + a₁ ^ 2 < 1 ∨ 0 < u * (a₀ * a₁)) := by
    rcases eq_or_ne (a₀ * a₁) 0 with h | h
    · refine ⟨1, one_ne_zero, Or.inl ?_⟩
      rcases mul_eq_zero.1 h with h | h <;> subst h <;> linarith
    · exact ⟨a₀ * a₁, h, Or.inr (mul_self_pos.2 h)⟩
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      a₀ ^ 2 + a₁ ^ 2 + (s * u) ^ 2 ≤ 1 + 2 * a₀ * a₁ * (s * u) ∧ (s * u) ^ 2 ≤ 1 := by
    have h0 : Tendsto (fun s : ℝ => (s * u) ^ 2) (𝓝 0) (𝓝 0) := by
      have := Continuous.tendsto (f := fun s : ℝ => (s * u) ^ 2) (by fun_prop) 0
      simpa using this
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s * u) ^ 2 ≤ 1 :=
      nhdsWithin_le_nhds (h0.eventually_le_const one_pos)
    rcases hu' with h | h
    · have hc : Tendsto (fun s : ℝ => a₀ ^ 2 + a₁ ^ 2 + (s * u) ^ 2 - 2 * a₀ * a₁ * (s * u))
          (𝓝 0) (𝓝 (a₀ ^ 2 + a₁ ^ 2)) := by
        have := Continuous.tendsto (f := fun s : ℝ =>
          a₀ ^ 2 + a₁ ^ 2 + (s * u) ^ 2 - 2 * a₀ * a₁ * (s * u)) (by fun_prop) 0
        simpa using this
      filter_upwards [nhdsWithin_le_nhds (hc.eventually_lt_const h), h1] with s hs hs1
      exact ⟨by linarith, hs1⟩
    · have hc : Tendsto (fun s : ℝ => s * u ^ 2) (𝓝 0) (𝓝 0) := by
        have := Continuous.tendsto (f := fun s : ℝ => s * u ^ 2) (by fun_prop) 0
        simpa using this
      filter_upwards [nhdsWithin_le_nhds (hc.eventually_lt_const h), h1, self_mem_nhdsWithin]
        with s hs hs1 (hs0 : 0 < s)
      exact ⟨by nlinarith [mul_lt_mul_of_pos_left hs hs0, mul_pos hs0 h], hs1⟩
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine (((Set.Ioo_infinite hδ).image (f := fun s => s * u)
    (mul_left_injective₀ hu).injOn)).mono ?_
  rintro t ⟨s, hs, rfl⟩
  obtain ⟨ht, ht1⟩ := hsub hs
  obtain ⟨P, p0, p1, p2, p3⟩ : ∃ P : ℍ[ℝ], P.re = s * u ∧ P.imI = √(1 - (s * u) ^ 2) ∧
      P.imJ = 0 ∧ P.imK = 0 := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have hP : normSq P = 1 := by
    rw [normSq_def', p0, p1, p2, p3, Real.sq_sqrt (by linarith)]
    ring
  obtain ⟨X, Y, hX, hXa, hY, hYb, hXY⟩ := exists_mul_eq_of_re hP (a := a₀) (b := a₁)
    (by linarith) (by rw [p0]; exact ht)
  have hF : List.Forall₂ (fun X x => normSq X = 1 ∧ X ^ x.1 = (-1) ^ x.2)
      (X :: Y :: Rs) (x₀ :: x₁ :: L) :=
    .cons ⟨hX, hA₀ X hX hXa⟩ (.cons ⟨hY, hA₁ Y hY hYb⟩ hRs)
  have hn : normSq (X :: Y :: Rs).prod = 1 := by
    rw [map_list_prod]
    refine List.prod_eq_one fun r hr => ?_
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
    exact ((List.forall₂_iff_get.1 hF).2 i hi (hF.length_eq ▸ hi)).1
  have hb : normSq ((-1 : ℍ[ℝ]) ^ b * (X :: Y :: Rs).prod⁻¹) = 1 := by
    rw [map_mul, map_zpow₀, map_inv₀, hn]
    simp
  obtain ⟨A, hA, hA2⟩ := exists_sq_eq hb
  refine ⟨A, _, hA, hF, ?_, ?_⟩
  · rw [hA2, inv_mul_cancel_right₀ (normSq_ne_zero.1 (by rw [hn]; exact one_ne_zero))]
  · simp [hXY, p0]

end Quaternion

namespace Gauge

/-- A group with a non-trivial homomorphism to the integers has infinitely many classes of
homomorphisms into `SU(2)`. -/
theorem not_finite_representations_of_hom_int {π : Type*} [Group π]
    {χ : π →* Multiplicative ℤ} (hχ : χ ≠ 1) :
    ¬ ∃ T : Finset (π →* specialUnitaryGroup (Fin 2) ℂ), ∀ φ : π →* _, ∃ ψ ∈ T, ∃ g,
      ∀ a, φ a = g * ψ a * g⁻¹ := by
  rintro ⟨T, hT⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a, χ a ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext h)
  set n : ℤ := Multiplicative.toAdd (χ a₀)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast fun h => ha₀ (by simpa [n] using h)
  refine Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)
    ((T.finite_toSet.image fun ψ => (specialUnitaryToQuaternion (ψ a₀)).re).subset ?_)
  intro c hc
  set θ : ℝ := Real.arccos c / n
  obtain ⟨z, hz⟩ : ∃ z : sphere (0 : ℍ[ℝ]) 1,
      (z : ℍ[ℝ]) = Quaternion.ofComplex (Complex.exp (θ * Complex.I)) := by
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
      ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.coe_ofComplex, Quaternion.normSq_def', Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  let φ : π →* specialUnitaryGroup (Fin 2) ℂ :=
    (zpowersHom _ (sphereMulEquivSpecialUnitaryGroup z)).comp χ
  obtain ⟨ψ, hψ, g, hg⟩ := hT φ
  refine ⟨ψ, hψ, ?_⟩
  have h1 : (specialUnitaryToQuaternion (φ a₀)).re = c := by
    simp only [φ, MonoidHom.comp_apply, zpowersHom_apply, specialUnitaryToQuaternion_zpow]
    rw [specialUnitaryToQuaternion_apply, MulEquiv.symm_apply_apply, hz, ← map_zpow₀,
      ← Complex.exp_int_mul, Quaternion.coe_ofComplex, Quaternion.re_coeComplex]
    have : ((n : ℂ) * ((θ : ℂ) * Complex.I)) = ((Real.arccos c : ℝ) : ℂ) * Complex.I := by
      rw [← mul_assoc]
      congr 1
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_mul]
      congr 1
      simp only [θ]
      field_simp
    rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hc.1 hc.2]
  simp only [← h1, hg, re_specialUnitaryToQuaternion_conj]

/-- With three exceptional fibres, two representations with the same four traces, one of which is
not abelian, are conjugate. -/
theorem exists_conj_of_re_eq {π : Type*} [Group π] {h x₀ x₁ x₂ : π} {L : List (ℕ × ℤ)} {b : ℤ}
    (hgen : Subgroup.closure {h, x₀, x₁, x₂} = ⊤)
    (hrel : List.Forall₂ (fun a x => Commute h a ∧ a ^ x.1 * h ^ x.2 = 1) [x₀, x₁, x₂] L)
    (hprod : x₀ * (x₁ * x₂) = h ^ b) {φ ψ : π →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∃ a c, ¬ Commute (φ a) (φ c))
    (heq : ∀ a ∈ [h, x₀, x₁, x₂],
      (specialUnitaryToQuaternion (φ a)).re = (specialUnitaryToQuaternion (ψ a)).re)
    (hh : φ h = ψ h) :
    ∃ g, ∀ a, ψ a = g * φ a * g⁻¹ := by
  set f := specialUnitaryToQuaternion
  have hinj := injective_specialUnitaryToQuaternion
  have tuple : ∀ χ : π →* specialUnitaryGroup (Fin 2) ℂ,
      Quaternion.IsSeifertTuple L b (f (χ h)) [f (χ x₀), f (χ x₁), f (χ x₂)] := by
    intro χ
    refine ⟨normSq_specialUnitaryToQuaternion _, ?_, ?_⟩
    · rw [show [f (χ x₀), f (χ x₁), f (χ x₂)] = [x₀, x₁, x₂].map (fun a => f (χ a)) from rfl,
        List.forall₂_map_left_iff]
      refine hrel.imp fun a x ha =>
        ⟨normSq_specialUnitaryToQuaternion _, (ha.1.map χ).map f, ?_⟩
      have := congrArg (fun z => f (χ z)) ha.2
      simpa only [f, map_mul, map_pow, map_zpow, specialUnitaryToQuaternion_zpow, map_one]
        using this
    · simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul, hprod, map_zpow, f]
  have hirr : ∃ X ∈ [f (φ x₀), f (φ x₁), f (φ x₂)], ∃ Y ∈ [f (φ x₀), f (φ x₁), f (φ x₂)],
      ¬ Commute X Y := by
    by_contra! hcom
    obtain ⟨a, c, hac⟩ := hφ
    refine hac ?_
    rcases hrel with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨_, _⟩⟩⟩⟩
    simp at hcom
    have hS : ∀ x ∈ ({h, x₀, x₁, x₂} : Set π), ∀ y ∈ ({h, x₀, x₁, x₂} : Set π),
        Commute (φ x) (φ y) := by
      rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
        first
        | exact Commute.refl _
        | exact h0.1.map φ
        | exact h1.1.map φ
        | exact h2.1.map φ
        | exact (h0.1.map φ).symm
        | exact (h1.1.map φ).symm
        | exact (h2.1.map φ).symm
        | (refine hinj ?_; rw [map_mul, map_mul]; grind [Commute, SemiconjBy])
    clear hac
    have hmem : ∀ x, x ∈ Subgroup.closure ({h, x₀, x₁, x₂} : Set π) := fun x => by
      rw [hgen]; trivial
    have h3 : ∀ y ∈ ({h, x₀, x₁, x₂} : Set π), ∀ x, Commute (φ x) (φ y) := by
      intro y hy x
      induction hmem x using Subgroup.closure_induction with
      | mem x hx => exact hS x hx y hy
      | one => rw [map_one]; exact Commute.one_left _
      | mul x z _ _ hx hz => rw [map_mul]; exact hx.mul_left hz
      | inv x _ hx => rw [map_inv]; exact hx.inv_left
    induction hmem c using Subgroup.closure_induction with
    | mem y hy => exact h3 y hy a
    | one => rw [map_one]; exact Commute.one_right _
    | mul y z _ _ hy hz => rw [map_mul]; exact hy.mul_right hz
    | inv y _ hy => rw [map_inv]; exact hy.inv_right
  simp only [List.forall_mem_cons] at heq
  obtain ⟨g, hg, hgH, hgX⟩ := (tuple φ).exists_conj_of_three (hh ▸ tuple ψ) hirr heq.2.1.symm
    heq.2.2.1.symm heq.2.2.2.1.symm
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hgX
  have hgn : ‖g‖ = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self] at hg
    nlinarith [norm_nonneg g]
  obtain ⟨G, hG⟩ : ∃ G, f G = g :=
    ⟨sphereMulEquivSpecialUnitaryGroup ⟨g, by simp [hgn]⟩,
      by simp [f, specialUnitaryToQuaternion_apply]⟩
  refine ⟨G, DFunLike.congr_fun (g := (MulAut.conj G).toMonoidHom.comp φ)
    (MonoidHom.eq_of_eqOn_dense hgen ?_)⟩
  intro a ha
  refine hinj ?_
  have hinv : f G⁻¹ = star g := by
    refine left_inv_eq_right_inv (a := g) ?_ ?_
    · rw [← hG, ← map_mul, inv_mul_cancel, map_one]
    · rw [Quaternion.self_mul_star, hg, Quaternion.coe_one]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul]
  rw [show specialUnitaryToQuaternion G⁻¹ = star g from hinv,
    show specialUnitaryToQuaternion G = g from hG]
  rcases ha with rfl | rfl | rfl | rfl
  · rw [← hh]; exact hgH.symm
  · exact hgX.1.symm
  · exact hgX.2.1.symm
  · exact hgX.2.2.symm

/-- A representation which is not abelian exists for `h = ε` and three cosines that satisfy the
relations and the strict triangle inequality. -/
theorem exists_representation_of_triangle_lt {π : Type*} [Group π] {h x₀ x₁ x₂ : π}
    {y₀ y₁ y₂ : ℕ × ℤ} {b : ℤ}
    (hlift : ∀ (H : specialUnitaryGroup (Fin 2) ℂ) (Xs : List (specialUnitaryGroup (Fin 2) ℂ)),
      List.Forall₂ (fun X x => Commute H X ∧ X ^ x.1 * H ^ x.2 = 1) Xs [y₀, y₁, y₂] →
        Xs.prod = H ^ b →
          ∃ φ : π →* specialUnitaryGroup (Fin 2) ℂ, φ h = H ∧ [x₀, x₁, x₂].map φ = Xs)
    {e a c d : ℝ} (he : e = 1 ∨ e = -1) (ha : a ^ 2 ≤ 1) (hd : d ^ 2 ≤ 1)
    (hA : ∀ X : ℍ[ℝ], Quaternion.normSq X = 1 → X.re = a → X ^ y₀.1 * (e : ℍ[ℝ]) ^ y₀.2 = 1)
    (hC : ∀ X : ℍ[ℝ], Quaternion.normSq X = 1 → X.re = c → X ^ y₁.1 * (e : ℍ[ℝ]) ^ y₁.2 = 1)
    (hD : ∀ X : ℍ[ℝ], Quaternion.normSq X = 1 → X.re = d → X ^ y₂.1 * (e : ℍ[ℝ]) ^ y₂.2 = 1)
    (htri : a ^ 2 + c ^ 2 + d ^ 2 < 1 + 2 * a * c * (e ^ b * d)) :
    ∃ φ : π →* specialUnitaryGroup (Fin 2) ℂ, ¬ Commute (φ x₀) (φ x₁) ∧
      specialUnitaryToQuaternion (φ h) = (e : ℍ[ℝ]) ∧
      (specialUnitaryToQuaternion (φ x₀)).re = a ∧ (specialUnitaryToQuaternion (φ x₁)).re = c ∧
      (specialUnitaryToQuaternion (φ x₂)).re = d := by
  set f := specialUnitaryToQuaternion
  have heb : e ^ b = 1 ∨ e ^ b = -1 := by
    rcases he with rfl | rfl
    · exact Or.inl (one_zpow b)
    · rcases Int.even_or_odd b with hb | hb
      · exact Or.inl hb.neg_one_zpow
      · exact Or.inr hb.neg_one_zpow
  obtain ⟨X, Y, Z, hX, hY, hZ, hXa, hYc, hZd, hXYZ, hnc⟩ :=
    (Quaternion.exists_triple_iff_triangle_lt heb ha hd).2 htri
  have hsurj : ∀ Q : ℍ[ℝ], Quaternion.normSq Q = 1 → ∃ G, f G = Q := by
    intro Q hQ
    have hn : ‖Q‖ = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self] at hQ
      nlinarith [norm_nonneg Q]
    exact ⟨sphereMulEquivSpecialUnitaryGroup ⟨Q, by simp [hn]⟩,
      by simp [f, specialUnitaryToQuaternion_apply]⟩
  obtain ⟨X', hX'⟩ := hsurj X hX
  obtain ⟨Y', hY'⟩ := hsurj Y hY
  obtain ⟨Z', hZ'⟩ := hsurj Z hZ
  obtain ⟨H', hH'⟩ := hsurj (e : ℍ[ℝ]) (by rcases he with rfl | rfl <;> simp)
  have hinj := injective_specialUnitaryToQuaternion
  have hcomm : ∀ W, Commute H' W := fun W => hinj (by
    rw [map_mul, map_mul]
    exact (congrArg (· * f W) hH').trans ((Quaternion.coe_commutes e _).trans
      (congrArg (f W * ·) hH'.symm)))
  have hrelof : ∀ {W : specialUnitaryGroup (Fin 2) ℂ} {y : ℕ × ℤ},
      f W ^ y.1 * (e : ℍ[ℝ]) ^ y.2 = 1 → W ^ y.1 * H' ^ y.2 = 1 := fun {W y} hW => hinj (by
    rw [map_mul, map_pow, specialUnitaryToQuaternion_zpow, map_one]; exact hH' ▸ hW)
  obtain ⟨φ, hφh, hφx⟩ := hlift H' [X', Y', Z']
    (.cons ⟨hcomm _, hrelof (hX' ▸ hA X hX hXa)⟩ (.cons ⟨hcomm _, hrelof (hY' ▸ hC Y hY hYc)⟩
      (.cons ⟨hcomm _, hrelof (hZ' ▸ hD Z hZ hZd)⟩ .nil)))
    (hinj (by
      simp only [List.prod_cons, List.prod_nil, mul_one, map_mul]
      rw [hX', hY', hZ', specialUnitaryToQuaternion_zpow, show specialUnitaryToQuaternion H' =
        (e : ℍ[ℝ]) from hH', ← mul_assoc, hXYZ]
      exact (map_zpow₀ (algebraMap ℝ ℍ[ℝ]) e b)))
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hφx
  refine ⟨φ, fun h => hnc ?_, by rw [hφh]; exact hH', ?_, ?_, ?_⟩
  · rw [← hX', ← hY']
    rw [hφx.1, hφx.2.1] at h
    exact h.map f
  all_goals simp only [hφx, hX', hY', hZ', hXa, hYc, hZd]

end Gauge
