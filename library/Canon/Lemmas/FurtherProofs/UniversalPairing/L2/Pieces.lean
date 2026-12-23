/-
The pairing of square summable cocycles of one piece over classes of the other side.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Near

/-!
# Square summable cocycles of a piece

A group `P` contains a finitely presented group `X` and has finite quotients `G k`.  Subspaces
`E k` of families of functions on the quotients are isotropic and local for a relation, and are
close to subspaces which contain the restrictions of the cocycles of `X`.  Then the pairing of two
square summable cocycles of `X` vanishes over every union of classes of the relation.

## Main results

* `Canon.ProfiniteBoundary.pairing_extend_eq_zero`: the pairing of cocycles.
-/

open Filter Function Module

noncomputable section

namespace Canon.ProfiniteBoundary

section Close

variable {N : Type*} {Q : ℕ → Type*} [∀ k, Fintype (Q k)] {π : ∀ k, N → Q k}
  {E E' : ∀ k, Submodule ℝ (EuclideanSpace ℝ (Q k))}

/-- Projections which are close on every basis vector are close on every finitely supported
function. -/
theorem eventually_norm_starProjection_sub_le
    (h : ∀ n : N, ∀ ε > 0, ∀ᶠ k in atTop, ‖(E k).starProjection (pushVec (π k) (.single n 1)) -
      (E' k).starProjection (pushVec (π k) (.single n 1))‖ ≤ ε) (y : N →₀ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖(E k).starProjection (pushVec (π k) y) -
      (E' k).starProjection (pushVec (π k) y)‖ ≤ ε := by
  set t : ℝ := ∑ n ∈ y.support, |y n|
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  filter_upwards [(Finset.eventually_all y.support).2 fun n _ => h n (ε / (t + 1))
    (by positivity)] with k hk
  have h1 := map_eq_sum_smul_single (((E k).starProjection.toLinearMap -
    (E' k).starProjection.toLinearMap) ∘ₗ pushVec (π k)) (subset_refl y.support)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h1
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ n ∈ y.support, |y n| * (ε / (t + 1)) := Finset.sum_le_sum fun n hn => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hk n hn) (abs_nonneg _)
    _ = t * (ε / (t + 1)) := by rw [← Finset.sum_mul]
    _ ≤ (t + 1) * (ε / (t + 1)) := by gcongr; linarith
    _ = ε := by field_simp

end Close

section Extend

variable {U V : Type*} {j : U → V}

theorem extend_sub_extend (hj : j.Injective) (a b : U → ℝ) :
    extend j a 0 - extend j b 0 = extend j (a - b) 0 := by
  ext x
  by_cases h : ∃ u, j u = x
  · obtain ⟨u, rfl⟩ := h
    simp [hj.extend_apply]
  · simp [extend_apply' _ _ _ h]

theorem extend_sq (hj : j.Injective) (a : U → ℝ) (x : V) :
    extend j a 0 x ^ 2 = extend j (fun u => a u ^ 2) 0 x := by
  by_cases h : ∃ u, j u = x
  · obtain ⟨u, rfl⟩ := h
    simp [hj.extend_apply]
  · simp [extend_apply' _ _ _ h]

theorem summable_sq_extend (hj : j.Injective) {a : U → ℝ} (ha : Summable fun x => a x ^ 2) :
    Summable fun x => extend j a 0 x ^ 2 := by
  simp_rw [extend_sq hj]
  exact (summable_extend_zero hj).2 ha

/-- Extension by zero keeps the length. -/
theorem length_extend (hj : j.Injective) (a : U → ℝ) : length (extend j a 0) = length a := by
  simp_rw [length, extend_sq hj]
  rw [tsum_extend_zero hj]

theorem coe_mapDomain_eq_extend (hj : j.Injective) (y : U →₀ ℝ) :
    ⇑(y.mapDomain j) = extend j y 0 := by
  ext x
  by_cases h : ∃ u, j u = x
  · obtain ⟨u, rfl⟩ := h
    rw [hj.extend_apply, Finsupp.mapDomain_apply hj]
  · rw [extend_apply' _ _ _ h, Finsupp.mapDomain_of_notMem_range _ _ h, Pi.zero_apply]

end Extend

section Piece

/-- The image of a function of a part of the coordinates. -/
theorem pushVec_mapDomain_ofLp {X P G κ M : Type*} [Group X] [Group P] [Group G] {u : X →* P}
    {m : κ → M} (hm : m.Injective) (f : P →* G) (y : κ × X →₀ ℝ) :
    (pushVec (Prod.map id f) (y.mapDomain (Prod.map m u))).ofLp =
      extend (Prod.map m id) (pushVec (Prod.map id (f.comp u)) y).ofLp 0 := by
  classical
  have hj : (Prod.map m id : κ × G → M × G).Injective := hm.prodMap injective_id
  induction y using Finsupp.induction_linear with
  | zero =>
    ext x
    simp [extend]
  | add y z hy hz =>
    rw [Finsupp.mapDomain_add, map_add, map_add, WithLp.ofLp_add, WithLp.ofLp_add, hy, hz]
    ext x
    by_cases h : ∃ a, Prod.map m id a = x
    · obtain ⟨a, rfl⟩ := h
      simp [hj.extend_apply]
    · simp [extend_apply' _ _ _ h]
  | single n r =>
    rw [Finsupp.mapDomain_single]
    ext x
    rw [pushVec_single_apply]
    by_cases h : ∃ a, Prod.map m id a = x
    · obtain ⟨a, rfl⟩ := h
      rw [hj.extend_apply, pushVec_single_apply]
      simp [Prod.ext_iff, hm.eq_iff]
    · rw [extend_apply' _ _ _ h, if_neg fun hx => h ⟨(n.1, f (u n.2)), hx.symm⟩, Pi.zero_apply]

variable {P M : Type*} [Group P] [Fintype M] {G : ℕ → Type} [∀ k, Group (G k)]
  [∀ k, Fintype (G k)] {π : ∀ k, P →* G k} {E E' : ∀ k, Submodule ℝ (EuclideanSpace ℝ (M × G k))}
  {r : Setoid (M × P)}

/-- **The pairing of square summable cocycles of a piece.** -/
theorem pairing_extend_eq_zero (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1)
    (hE : ∀ n : M × P, ∀ ε > 0, ∃ u : M × P →₀ ℝ, (∀ m ∈ u.support, r n m) ∧ ∀ᶠ k in atTop,
      ‖(E k).starProjection (pushVec (Prod.map id (π k)) (.single n 1)) -
        pushVec (Prod.map id (π k)) u‖ ≤ ε)
    {c : M × M × P →₀ ℝ} (hc : ∀ k, ∀ a ∈ E k, ∀ b ∈ E k, pairing (π k) c a b = 0)
    {H : Set (M × P)} (hH : ∀ m n, r m n → (m ∈ H ↔ n ∈ H))
    (hEE' : ∀ n : M × P, ∀ ε > 0, ∀ᶠ k in atTop,
      ‖(E k).starProjection (pushVec (Prod.map id (π k)) (.single n 1)) -
        (E' k).starProjection (pushVec (Prod.map id (π k)) (.single n 1))‖ ≤ ε)
    {X : Type} [Group X] [Group.IsFinitelyPresented X] {u : X →* P} (hu : Injective u)
    {κ I : Type} [Fintype κ] {b : κ → X} {i : κ → I} {m : κ → M} (hm : Injective m)
    (hX : ∀ k, ∀ e ∈ restrictions ((π k).comp u) b i,
      WithLp.toLp 2 (extend (Prod.map m id) e.ofLp 0) ∈ E' k)
    {z : Fin 2 → X → X → ℝ} (hz : ∀ i, IsCocycle (MonoidHom.id X) (z i))
    (hz2 : ∀ i g, Summable fun x => z i g x ^ 2) :
    pairing (MonoidHom.id P) c
      (H.indicator (extend (Prod.map m u) (fun a => z 0 (b a.1) a.2) 0))
      (H.indicator (extend (Prod.map m u) (fun a => z 1 (b a.1) a.2) 0)) = 0 := by
  have hj : (Prod.map m u : κ × X → M × P).Injective := hm.prodMap hu
  refine pairing_indicator_eq_zero hπ hE hc hH
    (z := fun i => extend (Prod.map m u) (fun a => z i (b a.1) a.2) 0)
    (fun i => summable_sq_extend hj (summable_sq_of_forall (c := fun a => z i (b a.1) a.2)
      fun k => hz2 i (b k))) fun l η hη => ?_
  obtain ⟨y, hy, hyk⟩ := exists_near_restrictions (φ := fun k => (π k).comp u)
    (fun x hx => hπ (u x) ((map_ne_one_iff u hu).2 hx)) b i (hz l) (hz2 l) (half_pos hη)
  refine ⟨y.mapDomain (Prod.map m u), ?_, ?_⟩
  · rw [coe_mapDomain_eq_extend hj, extend_sub_extend hj, length_extend hj]
    exact hy.trans (half_le_self hη.le)
  · filter_upwards [hyk, eventually_norm_starProjection_sub_le hEE' (y.mapDomain (Prod.map m u))
      (half_pos hη)] with k h1 h2
    set v := pushVec (Prod.map id (π k)) (y.mapDomain (Prod.map m u)) with hv
    set w := pushVec (Prod.map id ((π k).comp u)) y with hw
    set e := (restrictions ((π k).comp u) b i).starProjection w with he
    have h3 := norm_sub_starProjection_le v (hX k e (Submodule.starProjection_apply_mem _ _))
    have hj' : (Prod.map m id : κ × G k → M × G k).Injective := hm.prodMap injective_id
    have h5 : ‖v - WithLp.toLp 2 (extend (Prod.map m id) e.ofLp 0)‖ = ‖w - e‖ := by
      rw [norm_eq_length_ofLp, norm_eq_length_ofLp, WithLp.ofLp_sub, WithLp.ofLp_sub, hv,
        pushVec_mapDomain_ofLp hm, WithLp.ofLp_toLp, extend_sub_extend hj', length_extend hj']
    have h4 := norm_sub_le_norm_sub_add_norm_sub v ((E' k).starProjection v)
      ((E k).starProjection v)
    rw [norm_sub_rev ((E' k).starProjection v)] at h4
    linarith

end Piece

end Canon.ProfiniteBoundary
