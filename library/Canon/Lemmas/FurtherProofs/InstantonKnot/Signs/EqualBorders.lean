/-
Borders which are moved into each other have the same sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KeptSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns
import Canon.MonopoleFloer.Orientation.NormalBorder

/-!
# Borders which are moved into each other

A border of an operator consists of further unknowns and further equations which make it invertible.
The sign of the operator with its border stays the same if the further unknowns are moved without
meeting the image, and if the further equations change to others with the same orientation of the
solutions.  The operator may also be carried to another one by isometries which keep signs, such as
translations in time.

## Main results

* `FurtherProofs.InstantonKnot.Orients.eq_of_corner_eq`: operators with the same sign.
* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.eq_of_keepsSigns`: such borders have the same
  sign.
-/

open Set Filter Module
open MonopoleFloer (IsPositiveOn)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- Operators with further unknowns and equations are comparable if they have the same corner. -/
private theorem sub_mem_of_corner_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}
    {R S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (h : corner S = corner R) :
    S - R ∈ approximable (E × (Fin m → ℝ)) (F × (Fin n → ℝ)) := by
  refine mem_approximable_prod (mem_approximable_coprod ?_
    (mem_approximable_of_finiteDimensional _ (.inl inferInstance)))
    (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  convert zero_mem (approximable E F)
  exact sub_eq_zero.2 h

/-- **Borders which are moved into each other.**  Operators with the same corner have the same sign
if their further unknowns stay independent of the image while they are moved into each other, and
their further equations are positive on the same solutions. -/
private theorem relSign_eq_one_of_corner_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}
    {R S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hR : R.IsInvertible) (hS : S.IsInvertible)
    (h : corner S = corner R) (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x p,
      corner R x + ((1 - s) • (R (0, p)).1 + s • (S (0, p)).1) = 0 → p = 0)
    {x : Fin n → E} (hx : ∀ j, corner R (x j) = 0)
    (hRx : 0 < (Matrix.of fun i j => (R (x j, 0)).2 i).det)
    (hSx : 0 < (Matrix.of fun i j => (S (x j, 0)).2 i).det) : relSign R S = 1 := by
  have h1 (Z : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)) (x : E) (p : Fin m → ℝ) :
      (Z (x, p)).1 = corner Z x + (Z (0, p)).1 := by
    have h2 : ((x, p) : E × (Fin m → ℝ)) = (x, 0) + (0, p) := by simp
    rw [h2, map_add]
    rfl
  -- the further unknowns of `S` with the further equations of `R`
  set T : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ F (Fin n → ℝ) ∘L S).prod
      (ContinuousLinearMap.snd ℝ F (Fin n → ℝ) ∘L R)
  have hTR : T - R ∈ approximable _ _ := sub_mem_of_corner_eq h
  have h2 (s) (hs : s ∈ Icc (0 : ℝ) 1) : (R + s • (T - R)).IsInvertible := by
    have h3 (x : E) (p : Fin m → ℝ) : (R + s • (T - R)) (x, p) =
        (corner R x + ((1 - s) • (R (0, p)).1 + s • (S (0, p)).1), (R (x, p)).2) := by
      refine Prod.ext ?_ ?_
      · show (R (x, p)).1 + s • ((S (x, p)).1 - (R (x, p)).1) = _
        rw [h1 R, h1 S, h]
        module
      · show (R (x, p)).2 + s • ((R (x, p)).2 - (R (x, p)).2) = _
        module
    have h4 := id_add_inverse_comp hR (R + s • (T - R))
    have h5 : (.id ℝ _ + R.inverse ∘L (R + s • (T - R) - R) : _ →L[ℝ] _).IsInvertible := by
      refine isInvertible_id_add_of_injective (comp_mem_approximable _ ?_) fun z hz => ?_
      · rw [add_sub_cancel_left]
        exact Submodule.smul_mem _ _ hTR
      · have h6 : R (R.inverse ((R + s • (T - R)) z)) = 0 := by
          rw [show R.inverse ((R + s • (T - R)) z) = 0 from (DFunLike.congr_fun h4 z).symm.trans hz,
            map_zero]
        obtain ⟨y, p⟩ := z
        rw [hR.self_apply_inverse, h3] at h6
        obtain ⟨h7, h8⟩ := Prod.mk_eq_zero.1 h6
        obtain rfl := hp s hs _ _ h7
        refine hR.injective ((Prod.ext ?_ h8).trans (map_zero R).symm)
        simpa [Prod.mk_zero_zero] using h7
    rw [h4] at h5
    have h6 := hR.comp h5
    rwa [← ContinuousLinearMap.comp_assoc, hR.self_comp_inverse, ContinuousLinearMap.id_comp] at h6
  have hT : T.IsInvertible := by simpa using h2 1 (right_mem_Icc.2 zero_le_one)
  have h3 : relSign R T = 1 := by
    simpa using relSign_eq_one_of_path (T := fun s => R + s • (T - R)) (by fun_prop) h2
      fun s _ => by simpa using Submodule.smul_mem _ s hTR
  have h4 : relSign T S = 1 := by
    let A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ := .snd ℝ F (Fin n → ℝ) ∘L S ∘L T.inverse ∘L .inr ℝ F _
    have hA (z : E × (Fin m → ℝ)) (y : Fin n → ℝ) (hz : T z = (0, y)) : (S z).2 = A y := by
      show _ = (S (T.inverse (0, y))).2
      rw [← hz, hT.inverse_apply_self]
    rw [WeakSpaces.relSign_eq_sign_det hT hS (fun _ => rfl) hA]
    have h5 : (Matrix.of fun i j => (S (x j, 0)).2 i) =
        LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) *
          Matrix.of fun i j => (R (x j, 0)).2 i := by
      ext i j
      have h6 := hA (x j, 0) (R (x j, 0)).2
        (Prod.ext ((DFunLike.congr_fun h (x j)).trans (hx j)) rfl)
      exact (congrFun h6 i).trans
        (congrFun (LinearMap.toMatrix'_mulVec (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) _) i).symm
    rw [h5, Matrix.det_mul, LinearMap.det_toMatrix'] at hSx
    exact congrArg (fun s : SignType => (s : ℤ)) (sign_pos (pos_of_mul_pos_left hSx hRx.le))
  rw [← relSign_mul_relSign hR hT hS hTR (sub_mem_of_corner_eq rfl), h3, h4, one_mul]

/-- **Operators with the same corner** have the same sign if their further unknowns stay independent
of the image while they are moved into each other, and their further equations are positive on the
same solutions. -/
theorem Orients.eq_of_corner_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {𝒟 : Set (E →L[ℝ] F)}
    {σ : BorderFunction E F} (hσ : Orients 𝒟 σ) {m n : ℕ}
    {R S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hR : R.IsInvertible) (hS : S.IsInvertible)
    (h : corner S = corner R) (h𝒟 : corner R ∈ 𝒟) (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x p,
      corner R x + ((1 - s) • (R (0, p)).1 + s • (S (0, p)).1) = 0 → p = 0)
    {x : Fin n → E} (hx : ∀ j, corner R (x j) = 0)
    (hRx : 0 < (Matrix.of fun i j => (R (x j, 0)).2 i).det)
    (hSx : 0 < (Matrix.of fun i j => (S (x j, 0)).2 i).det) : σ S = σ R := by
  have h1 : σ R * σ S = 1 := by
    rw [hσ.mul_eq_sign h𝒟 (h.symm ▸ h𝒟) hR hS, sign_eq_relSign hR hS (sub_mem_of_corner_eq h),
      relSign_eq_one_of_corner_eq hR hS h hp hx hRx hSx]
  linear_combination σ R * h1 - σ S * hσ.mul_self h𝒟 hR

/-- The further equations of an operator which reads a border are positive on solutions on which the
functions of the border are. -/
theorem det_pos_of_reads {X E F : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Submodule ℝ X} {P : WeakSpaces U E F} {L : E →L[ℝ] F} {m n : ℕ} {ψ : Fin m → X}
    {Q : X → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {R : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hR : P.Reads L ψ Q M R) {x : Fin n → E}
    {u : Fin n → U} (hx : ∀ j, P.incl (x j) = P.value (u j)) (hx0 : ∀ j, L (x j) = 0)
    (h : 0 < (Matrix.of fun i j => Q (u j) i).det) :
    0 < (Matrix.of fun i j => (R (x j, 0)).2 i).det := by
  obtain ⟨A, hA, hAQ⟩ := hR.exists_lastMap
  have h1 : (Matrix.of fun i j => Q (u j) i) =
      LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) *
        Matrix.of fun i j => (R (x j, 0)).2 i := by
    ext i j
    have h2 := hAQ (x j, 0) (u j) (R (x j, 0)).2 (hx j) (Prod.ext (by
      rw [hR.fst_eq, hx0]
      simp) rfl)
    rw [Matrix.mulVec_zero, add_zero] at h2
    exact (congrFun h2 i).trans
      (congrFun (LinearMap.toMatrix'_mulVec (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) _) i).symm
  rw [h1, Matrix.det_mul, LinearMap.det_toMatrix'] at h
  exact (pos_iff_pos_of_mul_pos h).1 hA

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X}
  {W : WeakSpaces U E F} {P : X → X} {L L' : E →L[ℝ] F} {𝒟 : Set (E →L[ℝ] F)}
  {σ : BorderFunction E F} {a : E ≃ₗᵢ[ℝ] E} {d : F ≃ₗᵢ[ℝ] F} {τ τ' : X → X} {r : ℝ}

/-- Operators which read two borders have the same sign if one comes from the other. -/
private theorem sign_eq_of_reads {m n : ℕ} {ψ ψ' : Fin m → X} {Q Q' : X → Fin n → ℝ}
    {M M' : Matrix (Fin n) (Fin m) ℝ} {R R' : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}
    (hR : W.Reads L ψ Q M R) (hR' : W.Reads L' ψ' Q' M' R') (hP : W.Realises P L)
    (hσ : Orients 𝒟 σ) (hK : KeepsSigns a d 𝒟 σ) (hL : L ∈ 𝒟) (hL' : L' ∈ 𝒟)
    (had : ∀ x, W.incl (a x) = d (W.incl x)) (hLL' : ∀ x, L' (a x) = d (L x)) (hr : 0 < r)
    (hτ : ∀ u : U, ∃ v : U, v = τ u ∧ d (W.value v) = r • W.value u)
    (hτ' : ∀ u : U, ∃ v : U, v = τ' u ∧ d (W.value u) = r • W.value v)
    (hQ : IsLinearMap ℝ fun u : U => Q' u)
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U, ∀ p : Fin m → ℝ,
      P u + ∑ j, p j • ((1 - t) • ψ j + t • τ (ψ' j)) = 0 → p = 0)
    {w : Fin n → U} (hw : ∀ j, P (w j) = 0) (h : 0 < (Matrix.of fun i j => Q (w j) i).det)
    (h' : 0 < (Matrix.of fun i j => Q' (τ' (w j)) i).det) : σ R' = σ R := by
  have hRL := hR.toHasVectors.corner_eq
  have hRL' := hR'.toHasVectors.corner_eq
  set S := movedBy a d.symm R'
  have hSi : S.IsInvertible := isInvertible_movedBy hR'.isInvertible
  have hS : corner S = L := by
    refine ContinuousLinearMap.ext fun x => ?_
    show d.symm (corner R' (a x)) = L x
    rw [hRL', hLL', LinearIsometryEquiv.symm_apply_apply]
  have hσS : σ S = σ R' := hK.sign_eq (hRL'.symm ▸ hL') hR'.isInvertible
  choose x hx hx0 using fun j => hP.exists_weak (w j) 0 (hw j)
  have hx0' (j) : L (x j) = 0 := (hx0 j).trans (map_zero _)
  have h1 : σ S = σ R := by
    refine hσ.eq_of_corner_eq hR.isInvertible hSi (hS.trans hRL.symm) (hRL.symm ▸ hL) (x := x) ?_
      (fun j => by rw [hRL, hx0']) (det_pos_of_reads hR hx hx0' h) ?_
    · -- the further unknowns
      intro t ht y p hy
      choose v hv hv' using fun j => hτ ⟨ψ' j, hR'.mem j⟩
      have h2 : (R (0, p)).1 = ∑ j, p j • W.value ⟨ψ j, hR.mem j⟩ := by
        rw [hR.fst_eq, map_zero, zero_add]
      have h3 : (S (0, p)).1 = ∑ j, p j • r⁻¹ • W.value (v j) := by
        show d.symm (R' (a 0, p)).1 = _
        rw [hR'.fst_eq, map_zero, map_zero, zero_add, LinearIsometryEquiv.symm_apply_eq, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, hv', inv_smul_smul₀ hr.ne']
      set c := 1 - t + t * r⁻¹
      have hc : 0 < c := by
        have h4 := mul_nonneg ht.1 (inv_pos.2 hr).le
        rcases ht.2.eq_or_lt with rfl | h5
        · simpa [c] using hr
        · linarith
      set q := t * r⁻¹ / c
      have hq : 0 ≤ q := div_nonneg (mul_nonneg ht.1 (inv_pos.2 hr).le) hc.le
      have hq' : q ≤ 1 := (div_le_one hc).2 (by linarith [ht.2])
      have h4 : c * q = t * r⁻¹ := mul_div_cancel₀ _ hc.ne'
      set f : U := ∑ j, (c * p j) • ((1 - q) • ⟨ψ j, hR.mem j⟩ + q • v j)
      have h5 : L y = W.value (-f) := by
        rw [← hRL, map_neg, eq_neg_of_add_eq_zero_left hy, h2, h3, map_sum, Finset.smul_sum,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
        rw [map_smul, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, smul_smul,
          smul_smul, smul_smul]
        congr 2
        · linear_combination p j * h4
        · linear_combination -p j * h4
      obtain ⟨u, -, hu⟩ := hP.exists_good y _ h5
      have h6 : (f : X) = ∑ j, (c * p j) • ((1 - q) • ψ j + q • τ (ψ' j)) := by
        simp [f, hv]
      have h7 := hψ q ⟨hq, hq'⟩ u u.2 (fun j => c * p j) (by
        rw [← h6, hu, Submodule.coe_neg, neg_add_cancel])
      exact funext fun j => (mul_eq_zero.1 (congrFun h7 j)).resolve_left hc.ne'
    · -- the further equations
      choose v hv hv' using fun j => hτ' (w j)
      refine det_pos_of_reads hR' (x := fun j => a (x j)) (u := fun j => r • v j) (fun j => ?_)
        (fun j => ?_) ?_
      · rw [had, hx, hv', map_smul]
      · rw [hLL', hx0', map_zero]
      · have h2 : (Matrix.of fun i j => Q' (r • v j : U) i) =
            r • Matrix.of fun i j => Q' (τ' (w j)) i := by
          ext i j
          exact (congrFun (hQ.map_smul r (v j)) i).trans (congrArg (fun u => r * Q' u i) (hv j))
        rw [h2, Matrix.det_smul]
        positivity
  exact hσS.symm.trans h1

/-- **Borders with the same sign.**  Let isometries keep the signs of operators, and let the maps
`τ` and `τ'` of good sections, inverse to each other, be these isometries up to a positive factor.
Then two borders, of an operator and of the one to which it is carried, have the same sign if their
further unknowns stay independent of the image while they are moved into each other, and if their
further equations are positive on the same solutions. -/
theorem WeakSpaces.HasSign.eq_of_keepsSigns {b b' : Border X X} {s s' : ℤ}
    (hb : W.HasSign L σ b s) (hb' : W.HasSign L' σ b' s') (hP : W.Realises P L)
    (hσ : Orients 𝒟 σ) (hK : KeepsSigns a d 𝒟 σ) (hL : L ∈ 𝒟) (hL' : L' ∈ 𝒟)
    (had : ∀ x, W.incl (a x) = d (W.incl x)) (hLL' : ∀ x, L' (a x) = d (L x)) (hr : 0 < r)
    (hτ : ∀ u : U, ∃ v : U, v = τ u ∧ d (W.value v) = r • W.value u)
    (hτ' : ∀ u : U, ∃ v : U, v = τ' u ∧ d (W.value u) = r • W.value v) (hm : b'.m = b.m)
    (hQ : IsLinearMap ℝ fun u : U => b'.Q u)
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U, ∀ p : Fin b.m → ℝ,
      P u + ∑ j, p j • ((1 - t) • b.ψ j + t • τ (b'.ψ (Fin.cast hm.symm j))) = 0 → p = 0)
    {k : ℕ} {w : Fin k → U} (hw : ∀ j, P (w j) = 0) (h : IsPositiveOn b fun j => (w j : X))
    (h' : IsPositiveOn b' fun j => τ' (w j)) : s' = s := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := b'
  obtain rfl : m' = m := hm
  obtain ⟨hk, hdet⟩ := h
  obtain rfl : n = k := hk
  obtain ⟨hk, hdet'⟩ := h'
  obtain rfl : n' = n := hk
  obtain ⟨R, hR, rfl⟩ := hb
  obtain ⟨R', hR', rfl⟩ := hb'
  exact sign_eq_of_reads hR hR' hP hσ hK hL hL' had hLL' hr hτ hτ' hQ hψ hw hdet hdet'

end FurtherProofs.InstantonKnot
