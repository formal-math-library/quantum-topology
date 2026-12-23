/-
Torus varieties are covered by smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Bertini.RootCover
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Cover
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.PairCone
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.PureWeights
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Stage
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Quotient

/-!
# Torus varieties are covered by smooth projective varieties

A torus variety is a smooth variety with the action of a torus whose quotient is compact, but may be
singular, as points may have finite stabilisers.  Roots of general semi-invariant functions make the
action free, and then the quotient is a smooth projective variety.  Divisors with normal crossings
that coordinates of the torus variety cut out stay such divisors.

## Main results

* `FurtherNotions.WeightFiltration.TorusVariety.exists_freeCover`: a torus variety is the image of a
  smooth variety on which a torus acts freely.
* `FurtherNotions.WeightFiltration.TorusVariety.exists_coneCover`: it is covered by a smooth projective
  variety, with divisors with normal crossings over such divisors.
-/

open Function (Surjective)
open Module Module.Grassmannian MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- Algebraic sets are closed for the usual topology. -/
theorem IsZariskiClosed.isClosed {σ : Type} {A : Set (σ → ℂ)} (hA : IsZariskiClosed A) :
    IsClosed A := by
  obtain ⟨P, hP⟩ := hA
  have : A = ⋂ p ∈ P, {x | eval x p = 0} := by
    ext x
    simp [hP]
  rw [this]
  exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

namespace TorusVariety

variable {κ : Type} (Y : TorusVariety κ)

/-- A torus variety is the image of a smooth variety on which a torus acts freely.  Coordinates are
transverse on this variety wherever they are so on the given one. -/
theorem exists_freeCover : ∃ (σ : Type) (_ : Fintype σ) (ψ : σ → Fin Y.rank → ℤ) (X : Set (σ → ℂ))
    (p : Y.ι → σ) (P : Set (MvPolynomial σ ℂ)) (K : Set (σ → ℂ)),
    (∀ t, ∀ x ∈ X, torusAct ψ t x ∈ X) ∧ (∀ x ∈ X, ∀ j, ∃ i, ψ i = Pi.single j 1 ∧ x i ≠ 0) ∧
    (∀ x : σ → ℂ, (∀ j, ∃ i, ψ i = Pi.single j 1 ∧ x i ≠ 0) → (x ∈ X ↔ ∀ q ∈ P, eval x q = 0)) ∧
    (∀ x ∈ X, ∀ I : Set Y.ι, IsTransverseAt Y.carrier (fun (i : I) y => y i) (x ∘ p) →
      IsTransverseAt X (fun (i : I) x => x (p i)) x) ∧
    IsCompact K ∧ K ⊆ X ∧ (∀ x ∈ X, ∃ t, torusAct ψ t x ∈ K) ∧
    (∃ χ : (Fin Y.rank → ℂˣ) → ℂˣ, ∀ t x k,
      torusAct ψ t x (p (Y.base k)) = χ t * x (p (Y.base k))) ∧
    (fun x => x ∘ p) '' X = Y.carrier := by
  obtain ⟨ψ, f, hf, hψ, hψ1, D, hD, hQ⟩ := exists_pureWeights Y.weight_pos Y.weight_eq_zero
  choose Q hQ hQY using hQ
  obtain ⟨A, hA, hYA⟩ := Y.exists_isZariskiClosed
  have hstable : ∀ y ∈ Y.carrier, ∀ j, ∃ i ∈ Y.block j, y i ≠ 0 := fun y hy => by
    rw [hYA] at hy
    exact hy.2
  obtain ⟨h, hc, hne, hsub⟩ := exists_rootCover Y.isSubmanifoldAt hD
    (ι := fun j => {q // q ∈ Q j}) (q := fun j q => q.1) fun j y hy => by
      obtain ⟨q, hq, hqy⟩ := hQY j y (hstable y hy)
      exact ⟨⟨q, hq⟩, hqy⟩
  obtain ⟨P, hP⟩ := hA.rootCover D h
  obtain ⟨C, hC⟩ := Y.isBounded
  -- the points of bounded size at which no block is small
  let K : Set (Y.ι → ℂ) := {y ∈ A | (∀ i, ‖y i‖ ≤ C) ∧ ∀ j, ∃ i ∈ Y.block j, 1 ≤ C * ‖y i‖}
  have hKY : K ⊆ Y.carrier := fun y hy => hYA ▸ ⟨hy.1, fun j => by
    obtain ⟨i, hi, hyi⟩ := hy.2.2 j
    exact ⟨i, hi, fun h0 => by rw [h0, norm_zero, mul_zero] at hyi; exact zero_lt_one.not_ge hyi⟩⟩
  have hK : IsCompact K := by
    have h1 : K = A ∩ ((⋂ i, {y | ‖y i‖ ≤ C}) ∩ ⋂ j, ⋃ i ∈ Y.block j, {y | 1 ≤ C * ‖y i‖}) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, exists_prop]
      rfl
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [h1]
      refine hA.isClosed.inter (IsClosed.inter (isClosed_iInter fun i => ?_)
        (isClosed_iInter fun j => (Y.block j).toFinite.isClosed_biUnion fun i _ => ?_))
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_le continuous_const (by fun_prop)
    · exact isBounded_iff_forall_norm_le.2 ⟨|C|, fun y hy =>
        (pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (hy.2.1 i).trans (le_abs_self C)⟩
  let ψ₁ : Y.ι ⊕ Fin Y.rank × Option Y.ι → Fin Y.rank → ℤ :=
    Sum.elim ψ fun k => Pi.single k.1 1
  have hψ₁ : ∀ (x : Y.ι ⊕ Fin Y.rank × Option Y.ι → ℂ) (j : Fin Y.rank),
      (∃ i, ψ₁ i = Pi.single j 1 ∧ x i ≠ 0) ↔ ∃ i, x (Sum.inr (j, i)) ≠ 0 := fun x j => by
    constructor
    · rintro ⟨i | ⟨j', i⟩, hi, hxi⟩
      · exact absurd hi (hψ1 i j)
      · obtain rfl : j' = j := by
          by_contra hne
          have h1 : (Pi.single j' 1 : Fin Y.rank → ℤ) j' = (Pi.single j 1 : _ → ℤ) j' :=
            congrFun hi j'
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
          exact one_ne_zero h1
        exact ⟨i, hxi⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, rfl, hi⟩
  have hT : ∀ t, ∀ x ∈ rootCover Y.carrier D h, torusAct ψ₁ t x ∈ rootCover Y.carrier D h := by
    intro t x hx
    refine torusAct_mem_rootCover (fun y hy => ?_) (fun k y => ?_) hx
    · rw [hψ]
      exact Y.torusAct_mem _ y hy
    · obtain ⟨c, hc⟩ := hc k
      rw [Finset.prod_eq_single_of_mem k.1 (Finset.mem_univ _) fun j _ hj => by
        rw [Pi.single_eq_of_ne hj, zpow_zero], Pi.single_eq_same, zpow_one, hc, map_sum, map_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eval, smul_eval, (hQ k.1 i.1 i.2).1, mul_left_comm]
  refine ⟨_, inferInstance, ψ₁, rootCover Y.carrier D h, Sum.inl, P, rootCover K D h, hT,
    fun x hx j => (hψ₁ x j).2 ?_, fun x hx => ?_, hsub, isCompact_rootCover hK hD h,
    fun x hx => ⟨hKY hx.1, hx.2⟩, fun x hx => ?_, ?_, image_rootCover _ hD h⟩
  · obtain ⟨i, hi⟩ := hne j _ hx.1
    exact ⟨i, fun h0 => hi (by rw [← hx.2, h0, zero_pow hD])⟩
  · rw [← hP]
    refine and_congr_left fun hxh => ?_
    rw [hYA]
    refine and_iff_left fun j => ?_
    obtain ⟨i, hi⟩ := (hψ₁ x j).1 (hx j)
    obtain ⟨c, hc⟩ := hc (j, i)
    have h0 : eval (x ∘ Sum.inl) (h (j, i)) ≠ 0 := by
      rw [← hxh]
      exact pow_ne_zero D hi
    rw [hc, map_sum] at h0
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    rw [smul_eval] at hq
    exact (hQ j q.1 q.2).2 _ (right_ne_zero_of_mul hq)
  · obtain ⟨t, ht⟩ := hC _ hx.1
    obtain ⟨t, rfl⟩ := hf t
    have hx' := Y.torusAct_mem (f t) _ hx.1
    rw [← hψ] at ht hx'
    exact ⟨t, ⟨(hYA ▸ hx').1, ht⟩, (hT t x hx).2⟩
  · obtain hκ | ⟨⟨k₀⟩⟩ := isEmpty_or_nonempty κ
    · exact ⟨1, fun t x k => isEmptyElim k⟩
    · refine ⟨fun t => ∏ j, f t j ^ Y.weight (Y.base k₀) j, fun t x k => ?_⟩
      rw [Y.weight_base k₀ k]
      exact congrFun (congrFun (hψ t) (x ∘ Sum.inl)) (Y.base k)

end TorusVariety

variable {n a b : ℕ} {T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- The coordinates at the members of a basis determine those at any vectors. -/
theorem isPluckerMultiple_of_mem_segreCone {t : Grassmannian ℂ (Fin n → ℂ) a ×
    Grassmannian ℂ (Fin n → ℂ) b} {x : (Fin a → Fin n) × (Fin b → Fin n) → ℂ}
    (hx : x ∈ segreCone (Pi.basisFun ℂ (Fin n)) {t}) (I : Fin a → Fin n) (J : Fin b → Fin n) :
    IsPluckerMultiple (fun v => ∑ K : Fin a → Fin n, (∏ j, v j (K j)) * x (K, J)) t.1 ∧
      IsPluckerMultiple (fun v => ∑ K : Fin b → Fin n, (∏ j, v j (K j)) * x (I, K)) t.2 := by
  obtain ⟨_, rfl, φ, ψ, hφ, hψ, c, hc⟩ := hx
  refine ⟨⟨φ, hφ, c * pluckerCoord ψ (Pi.basisFun ℂ (Fin n) ∘ J), fun v => ?_⟩,
    ψ, hψ, c * pluckerCoord φ (Pi.basisFun ℂ (Fin n) ∘ I), fun v => ?_⟩
  · rw [pluckerCoord_eq_sum (Pi.basisFun ℂ (Fin n)) φ v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hc]
    simp only [Pi.basisFun_repr]
    ring
  · rw [pluckerCoord_eq_sum (Pi.basisFun ℂ (Fin n)) ψ v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hc]
    simp only [Pi.basisFun_repr]
    ring

/-- A member of the Segre cone is not zero. -/
theorem exists_ne_zero_of_mem_segreCone {x : (Fin a → Fin n) × (Fin b → Fin n) → ℂ}
    (hx : x ∈ segreCone (Pi.basisFun ℂ (Fin n)) T) : ∃ I J, x (I, J) ≠ 0 := by
  obtain ⟨W, -, φ, ψ, hφ, hψ, c, hc⟩ := hx
  obtain ⟨I, hI⟩ := exists_pluckerCoord_basis_ne_zero (Pi.basisFun ℂ (Fin n)) hφ
  obtain ⟨J, hJ⟩ := exists_pluckerCoord_basis_ne_zero (Pi.basisFun ℂ (Fin n)) hψ
  exact ⟨I, J, by rw [hc]; exact mul_ne_zero c.ne_zero (mul_ne_zero hI hJ)⟩

/-- The extension of the coordinates at the members of the standard basis to all vectors. -/
theorem sum_prod_single_mul {l : ℕ} (I : Fin l → Fin n) (f : (Fin l → Fin n) → ℂ) :
    ∑ K : Fin l → Fin n, (∏ j, (Pi.single (I j) 1 : Fin n → ℂ) (K j)) * f K = f I := by
  rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ _) fun K _ hK => ?_]
  · simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hK
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj _), zero_mul]

/-- Homogeneous coordinates of a pair lie in the cone over `T` only if the pair belongs to `T`. -/
theorem mem_insert_segreCone_iff
    {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
    {x : (Fin a → Fin n) × (Fin b → Fin n) → ℂ} (hx : x ∈ segreCone (Pi.basisFun ℂ (Fin n)) {W}) :
    x ∈ insert 0 (segreCone (Pi.basisFun ℂ (Fin n)) T) ↔ W ∈ T := by
  obtain ⟨I, J, hIJ⟩ := exists_ne_zero_of_mem_segreCone hx
  constructor
  · rintro (rfl | ⟨W', hW', h⟩)
    · exact absurd rfl hIJ
    have h₁ := isPluckerMultiple_of_mem_segreCone hx I J
    have h₂ := isPluckerMultiple_of_mem_segreCone ⟨W', rfl, h⟩ I J
    have hW : W = W' := Prod.ext
      (h₁.1.eq h₂.1 (w := fun j => Pi.single (I j) 1)
        (by rwa [sum_prod_single_mul I fun K => x (K, J)]))
      (h₁.2.eq h₂.2 (w := fun j => Pi.single (J j) 1)
        (by rwa [sum_prod_single_mul J fun K => x (I, K)]))
    exact hW ▸ hW'
  · obtain ⟨_, rfl, h⟩ := hx
    exact fun hW => Or.inr ⟨_, hW, h⟩

namespace TorusVariety

variable (Y : TorusVariety ((Fin a → Fin n) × (Fin b → Fin n)))

/-- **A torus variety is covered by a smooth projective variety**, with normal crossings.  If the
image of a torus variety consists of homogeneous coordinates of members of `T`, then these members
are covered by a cone.  If the preimage of `Z` in the torus variety is near each point the zero set
of a product of transverse coordinates, then its preimage in the cone is a divisor with normal
crossings. -/
theorem exists_coneCover (hY : Y.image ⊆ segreCone (Pi.basisFun ℂ (Fin n)) T)
    {Z : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hYZ : ∀ y ∈ Y.carrier, ∃ I : Set Y.ι, IsTransverseAt Y.carrier (fun (i : I) x => x i) y ∧
      ∀ᶠ x in 𝓝 y, x ∈ Y.carrier →
        ((fun k => x (Y.base k)) ∈ segreCone (Pi.basisFun ℂ (Fin n)) Z ↔ ∃ i ∈ I, x i = 0)) :
    ∃ C : ConeCover T Z, ∀ t, ∀ x ∈ Y.image, x ∈ segreCone (Pi.basisFun ℂ (Fin n)) {t} →
      ∃ w ∈ C.carrier, C.IsOver w t := by
  obtain ⟨σ, _, ψ, X, p, P, K, hT, h0, hP, hX, hK, hKX, hXK, ⟨χ, hχ⟩, hXY⟩ := Y.exists_freeCover
  have hpY : ∀ x ∈ X, x ∘ p ∈ Y.carrier := fun x hx => hXY ▸ ⟨x, hx, rfl⟩
  obtain ⟨N, q, C, hC, hq, hC0, hCs, -, hpoly⟩ := exists_projectiveQuotient hT h0 hP
    (fun x hx => (hX x hx ∅ (Y.isSubmanifoldAt _ (hpY x hx)).isTransverseAt_of_isEmpty)
      |>.isSubmanifoldAt) hK hKX hXK
  choose! G d hd hG using hpoly (F := fun k => MvPolynomial.X (p (Y.base k))) (χ := χ)
    fun k t x _ => by rw [eval_X, eval_X, hχ]
  have hsegre : ∀ x ∈ X, ∃ t ∈ T, (fun k => x (p (Y.base k))) ∈
      segreCone (Pi.basisFun ℂ (Fin n)) {t} := fun x hx => by
    obtain ⟨W, hW, h⟩ := hY ⟨x ∘ p, hXY ▸ ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨W, hW, W, rfl, h⟩
  -- the Plücker coordinates as polynomials on the cone
  let F (k : X × (Fin a → Fin n) × (Fin b → Fin n)) (v : Fin a → Fin n → ℂ) :
      MvPolynomial (Fin N) ℂ :=
    ∑ K : Fin a → Fin n, MvPolynomial.C (∏ j, v j (K j)) * G k.1 (K, k.2.2)
  let F' (k : X × (Fin a → Fin n) × (Fin b → Fin n)) (v : Fin b → Fin n → ℂ) :
      MvPolynomial (Fin N) ℂ :=
    ∑ K : Fin b → Fin n, MvPolynomial.C (∏ j, v j (K j)) * G k.1 (k.2.1, K)
  have hF : ∀ k x, x ∈ X → ∀ c : ℂˣ, ∃ m : ℂ, (x = k.1 → m ≠ 0) ∧
      (∀ v, eval ((c : ℂ) • q x) (F k v) =
        m * ∑ K : Fin a → Fin n, (∏ j, v j (K j)) * x (p (Y.base (K, k.2.2)))) ∧
      ∀ v, eval ((c : ℂ) • q x) (F' k v) =
        m * ∑ K : Fin b → Fin n, (∏ j, v j (K j)) * x (p (Y.base (k.2.1, K))) := by
    intro k x hx c
    obtain ⟨m, hm, hmG⟩ := hG k.1 k.1.2 x hx c
    refine ⟨m, hm, fun v => ?_, fun v => ?_⟩
    · simp only [F, map_sum, map_mul, eval_C, hmG, eval_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => mul_left_comm _ _ _
    · simp only [F', map_sum, map_mul, eval_C, hmG, eval_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => mul_left_comm _ _ _
  have hmult : ∀ x ∈ X, ∀ c : ℂˣ, ∀ t, (fun k => x (p (Y.base k))) ∈
      segreCone (Pi.basisFun ℂ (Fin n)) {t} → ∀ k,
        IsPluckerMultiple (fun v => eval ((c : ℂ) • q x) (F k v)) t.1 ∧
          IsPluckerMultiple (fun v => eval ((c : ℂ) • q x) (F' k v)) t.2 := by
    intro x hx c t ht k
    obtain ⟨m, -, hm, hm'⟩ := hF k x hx c
    obtain ⟨h1, h2⟩ := isPluckerMultiple_of_mem_segreCone ht k.2.1 k.2.2
    simp only [hm, hm']
    exact ⟨h1.smul m, h2.smul m⟩
  have hcone : IsPuncturedCone C := by
    subst hC
    refine ⟨?_, fun {c} hc _ ⟨u, y, hy, h⟩ => ⟨Units.mk0 c hc * u, y, hy, ?_⟩⟩
    · rintro ⟨c, y, hy, h⟩
      exact hq y hy ((smul_eq_zero.1 h.symm).resolve_left c.ne_zero)
    · rw [h, smul_smul, Units.val_mul, Units.val_mk0]
  have hne : ∀ w ∈ C, ∃ k, (∃ v, eval w (F k v) ≠ 0) ∧ ∃ v, eval w (F' k v) ≠ 0 := by
    subst hC
    rintro _ ⟨c, x, hx, rfl⟩
    obtain ⟨t, -, ht⟩ := hsegre x hx
    obtain ⟨I, J, hIJ⟩ := exists_ne_zero_of_mem_segreCone ht
    obtain ⟨m, hm, hm1, hm2⟩ := hF (⟨x, hx⟩, I, J) x hx c
    refine ⟨(⟨x, hx⟩, I, J), ⟨fun j => Pi.single (I j) 1, ?_⟩, fun j => Pi.single (J j) 1, ?_⟩
    · rw [hm1, sum_prod_single_mul I fun K => x (p (Y.base (K, J)))]
      exact mul_ne_zero (hm rfl) hIJ
    · rw [hm2, sum_prod_single_mul J fun K => x (p (Y.base (I, K)))]
      exact mul_ne_zero (hm rfl) hIJ
  have hT' : ∀ w ∈ C, ∃ t ∈ T, ∀ k, IsPluckerMultiple (fun v => eval w (F k v)) t.1 ∧
      IsPluckerMultiple (fun v => eval w (F' k v)) t.2 := by
    subst hC
    rintro _ ⟨c, x, hx, rfl⟩
    obtain ⟨t, ht, hxt⟩ := hsegre x hx
    exact ⟨t, ht, hmult x hx c t hxt⟩
  have hhom : ∀ (k : X × (Fin a → Fin n) × (Fin b → Fin n)) K (c : ℂ),
      (MvPolynomial.C c * G k.1 K).IsHomogeneous (d k.1) := fun k K c => by
    simpa using (isHomogeneous_C (Fin N) c).mul (hd k.1 k.1.2 K)
  have hcross : ∀ w ∈ C, IsCrossingAt C {w | ∃ t ∈ Z, ∀ k,
      IsPluckerMultiple (fun v => eval w (F k v)) t.1 ∧
        IsPluckerMultiple (fun v => eval w (F' k v)) t.2} w := by
    intro w hw
    obtain ⟨z, hz, hzX, hzt⟩ := hCs w hw
    have hzw := (hzX.self_of_nhds hw).1
    obtain ⟨I, hI, hIZ⟩ := hYZ _ (hpY _ hzw)
    have hzp : ContinuousAt (fun v => z v ∘ p) w :=
      (by fun_prop : Continuous fun x : σ → ℂ => x ∘ p).continuousAt.comp hz.continuousAt
    refine (hzt (fun i : I => p i) (hX _ hzw I hI)).isCrossingAt (fun i => contDiffAt_pi.1 hz _) ?_
    filter_upwards [hzX, hzp.eventually hIZ] with v hv hvI hvC
    obtain ⟨hvX, c, hc⟩ := hv hvC
    refine Iff.trans ?_ ((hvI (hpY _ hvX)).trans (by simp))
    constructor
    · rintro ⟨t, htZ, ht⟩
      obtain ⟨t', -, ht'⟩ := hsegre _ hvX
      obtain ⟨k, ⟨v₁, h₁⟩, v₂, h₂⟩ := hne v hvC
      have h := hmult _ hvX c t' ht' k
      rw [← hc] at h
      obtain rfl : t' = t := Prod.ext (h.1.eq (ht k).1 h₁) (h.2.eq (ht k).2 h₂)
      obtain ⟨_, rfl, hx⟩ := ht'
      exact ⟨_, htZ, hx⟩
    · rintro ⟨t, htZ, h⟩
      exact ⟨t, htZ, hc ▸ hmult _ hvX c t ⟨t, rfl, h⟩⟩
  refine ⟨⟨N, C, hcone, Set.union_singleton ▸ hC0, _, fun k => d k.1, F, F',
    fun k v => IsHomogeneous.sum _ _ _ fun K _ => hhom k _ _,
    fun k v => IsHomogeneous.sum _ _ _ fun K _ => hhom k _ _, hne, hT', hcross⟩,
    fun t y hy hyt => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hy
  rw [← hXY] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨((1 : ℂˣ) : ℂ) • q x, hC ▸ ⟨1, x, hx, rfl⟩, hmult x hx 1 t hyt⟩

end TorusVariety

end FurtherNotions.WeightFiltration
