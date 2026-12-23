import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.LinearForms
import Canon.Lemmas.FurtherNotions.FermionTwist.SignedMaps

/-!
# Dual bases of modules

If every linear endomorphism of a super algebra is a sum of multiplications from both sides, then
the algebra is separable, so that all its modules are projective and have dual bases.

## Main results

* `FurtherNotions.exists_dualBasis`
-/

open TensorProduct

noncomputable section

namespace FurtherNotions

variable {A M : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup M] [Module ℝ M]
  {μ : A →ₗ[ℝ] A →ₗ[ℝ] A} {l : A →ₗ[ℝ] M →ₗ[ℝ] M} {P : A →ₗ[ℝ] A} {e : A}

/-- There is an element of the tensor square on which the two multiplications agree, and whose
factors have the product one. -/
theorem exists_casimir (hP : ∀ a, P (P a) = a) (hμ : ∀ a b c, μ a (μ b c) = μ (μ a b) c)
    (hPμ : ∀ a b, P (μ a b) = μ (P a) (P b)) (he : P e = e) (h₁ : ∀ a, μ e a = a)
    (h₂ : ∀ a, μ a e = a)
    (h : IsTensorProduct ((LinearMap.mul ℝ (Module.End ℝ A)).compl₁₂ μ (signed P P μ.flip))) :
    ∃ c : A ⊗[ℝ] A, lift μ c = e ∧ ∀ b, map (μ b) .id c = map .id (μ.flip b) c := by
  rcases eq_or_ne e 0 with h₀ | h₀
  · exact ⟨0, (map_zero _).trans h₀.symm, fun b => (map_zero _).trans (map_zero _).symm⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ h₀
  let F := (LinearMap.mul ℝ (Module.End ℝ A)).compl₁₂ μ (signed P P μ.flip)
  have hF {p q : ℕ} {b x : A} (hb : P b = (-1 : ℤ) ^ p • b) (hx : P x = (-1 : ℤ) ^ q • x) (a : A) :
      F a b x = (-1 : ℤ) ^ (p * q) • μ a (μ x b) :=
    (congrArg (μ a) (signed_apply hb hx μ.flip)).trans (map_zsmul _ _ _)
  obtain ⟨g, hg, hgP⟩ : ∃ g : A →ₗ[ℝ] ℝ, g e = 1 ∧ ∀ x, g (P x) = g x := by
    refine ⟨(2⁻¹ : ℝ) • (f + f.comp P), ?_, fun x => congrArg ((2⁻¹ : ℝ) * ·) ?_⟩
    · change (2⁻¹ : ℝ) * (f e + f (P e)) = 1
      rw [he, hf]
      norm_num
    · exact (congrArg (f (P x) + f ·) (hP x)).trans (add_comm _ _)
  obtain ⟨c, hc⟩ := h.2 (g.smulRight e)
  refine ⟨c, ?_, fun b => h.1 ?_⟩
  · have he' : P e = (-1 : ℤ) ^ 0 • e := by rw [he, pow_zero, one_smul]
    have key : lift F c e = lift μ c := induction_tmul hP hP (C := fun z => lift F z e = lift μ z)
      (fun x y hx hy => by rw [map_add, LinearMap.add_apply, hx, hy, map_add])
      (fun p q a b _ hb => (hF hb he' a).trans
        (by rw [mul_zero, pow_zero, one_smul, h₁, lift.tmul])) c
    refine (key.symm.trans (LinearMap.congr_fun hc e)).trans ?_
    rw [LinearMap.smulRight_apply, hg, one_smul]
  · have key {p q : ℕ} {b x : A} (hb : P b = (-1 : ℤ) ^ p • b) (hx : P x = (-1 : ℤ) ^ q • x) z :
        lift F (map .id (μ.flip b) z) x = (-1 : ℤ) ^ (p * q) • μ (lift F z x) b := by
      refine induction_tmul hP hP (C := fun z => lift F (map .id (μ.flip b) z) x =
        (-1 : ℤ) ^ (p * q) • μ (lift F z x) b) (fun y z hy hz => ?_) (fun m n a a' _ ha => ?_) z
      · simp only [map_add, LinearMap.add_apply, hy, hz, smul_add]
      have hb' : P (μ a' b) = (-1 : ℤ) ^ (n + p) • μ a' b := by
        rw [hPμ, ha, hb, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]
      refine (hF hb' hx a).trans ?_
      rw [lift.tmul, hF ha hx, map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, hμ, hμ, hμ]
      congr 2
      ring
    have key' z x : lift F (map (μ b) .id z) x = μ b (lift F z x) := by
      induction z with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul a a' => exact (hμ _ _ _).symm
      | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
    have hc' x : lift F c x = g x • e := LinearMap.congr_fun hc x
    refine LinearMap.ext fun x => (key' c x).trans ?_
    clear key'
    induction b using induction_homogeneous hP with
    | hadd b b' hb hb' =>
      rw [map_add, LinearMap.add_apply, hb, hb', map_add, map_add_right, LinearMap.add_apply,
        map_add]
      rfl
    | h p b hb =>
    induction x using induction_homogeneous hP with
    | hadd x x' hx hx' => simp only [map_add, hx, hx']
    | h q x hx =>
    refine Eq.trans ?_ (key hb hx c).symm
    rw [hc', map_smul, map_smul, LinearMap.smul_apply, h₁, h₂]
    have hq : (-1 : ℤ) ^ q • g x = g x := by rw [← map_zsmul, ← hx, hgP]
    rcases p.even_or_odd with hp | hp
    · rw [(hp.mul_right q).neg_one_pow, one_smul]
    · rw [pow_mul, hp.neg_one_pow, ← smul_assoc, hq]

/-- A module over a separable algebra has a dual basis. -/
theorem exists_dualBasis_of_casimir [Module.Finite ℝ M] {c : A ⊗[ℝ] A} (hc : lift μ c = e)
    (hc' : ∀ b, map (μ b) .id c = map .id (μ.flip b) c)
    (hl : ∀ a b x, l a (l b x) = l (μ a b) x) (h₁ : ∀ x, l e x = x) :
    ∃ (n : ℕ) (φ : Fin n → linearForms l μ) (y : Fin n → M), ∀ x, ∑ j, l ((φ j).1 x) (y j) = x := by
  let m := Module.finBasis ℝ M
  let φ j : M →ₗ[ℝ] A :=
    { toFun x := TensorProduct.rid ℝ A ((m.coord j ∘ₗ l.flip x).lTensor A c)
      map_add' x y := by
        rw [map_add, LinearMap.comp_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
      map_smul' r x := by
        rw [map_smul, LinearMap.comp_smul, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  refine ⟨_, fun j => ⟨φ j, fun b x => ?_⟩, m, fun x => ?_⟩
  · have h : l.flip (l b x) = l.flip x ∘ₗ μ.flip b := LinearMap.ext fun a => hl a b x
    change TensorProduct.rid ℝ A ((m.coord j ∘ₗ l.flip (l b x)).lTensor A c) =
      μ b (TensorProduct.rid ℝ A ((m.coord j ∘ₗ l.flip x).lTensor A c))
    rw [h, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_apply]
    refine (congrArg (fun z => TensorProduct.rid ℝ A (LinearMap.lTensor A _ z))
      (hc' b).symm).trans ?_
    clear hc hc' h
    induction c with
    | zero => simp only [map_zero]
    | tmul a a' => exact (map_smul (μ b) _ a).symm
    | add y z hy hz => simp only [map_add, hy, hz]
  · have key z : ∑ j, l (TensorProduct.rid ℝ A ((m.coord j ∘ₗ l.flip x).lTensor A z)) (m j) =
        l (lift μ z) x := by
      induction z with
      | zero => simp only [map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
      | tmul a b =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.flip_apply, lift.tmul, ← hl]
        refine Eq.trans ?_ (congrArg (l a) (m.sum_repr (l b x)))
        simp only [map_sum, map_smul, Module.Basis.coord_apply]
      | add y z hy hz => simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, hy, hz]
    exact (key c).trans ((congrArg (l · x) hc).trans (h₁ x))

/-- The vectors of a dual basis and its linear forms may be taken homogeneous. -/
theorem exists_homogeneous_dualBasis {Q : M →ₗ[ℝ] M} {R : linearForms l μ →ₗ[ℝ] linearForms l μ}
    (hQ : ∀ x, Q (Q x) = x) (hR : ∀ φ, R (R φ) = φ) (hlQ : ∀ a x, Q (l a x) = l (P a) (Q x))
    (hRQ : ∀ φ x, (R φ).1 (Q x) = P (φ.1 x))
    (h : ∃ (n : ℕ) (φ : Fin n → linearForms l μ) (y : Fin n → M),
      ∀ x, ∑ j, l ((φ j).1 x) (y j) = x) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (φ : Fin n → linearForms l μ) (y : Fin n → M),
      (∀ j, R (φ j) = (-1 : ℤ) ^ d j • φ j) ∧ (∀ j, Q (y j) = (-1 : ℤ) ^ d j • y j) ∧
        ∀ x, ∑ j, l ((φ j).1 x) (y j) = x := by
  obtain ⟨n, φ, y, h⟩ := h
  have h' x : ∑ j, l ((R (φ j)).1 x) (Q (y j)) = x := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((map_sum Q _ _).symm.trans
      ((congrArg Q (h (Q x))).trans (hQ x)))
    rw [hlQ, ← hRQ, hQ]
  refine ⟨n + n, Fin.append (fun _ => 0) fun _ => 1,
    Fin.append (fun j => (2⁻¹ : ℝ) • (φ j + R (φ j))) fun j => (2⁻¹ : ℝ) • (φ j - R (φ j)),
    Fin.append (fun j => (2⁻¹ : ℝ) • (y j + Q (y j))) fun j => (2⁻¹ : ℝ) • (y j - Q (y j)),
    ?_, ?_, fun x => ?_⟩
  · refine Fin.addCases (fun j => ?_) fun j => ?_
    · simpa only [Fin.append_left] using map_half_add hR (φ j)
    · simpa only [Fin.append_right] using map_half_sub hR (φ j)
  · refine Fin.addCases (fun j => ?_) fun j => ?_
    · simpa only [Fin.append_left] using map_half_add hQ (y j)
    · simpa only [Fin.append_right] using map_half_sub hQ (y j)
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have e (a b : A) (u v : M) : l ((2⁻¹ : ℝ) • (a + b)) ((2⁻¹ : ℝ) • (u + v)) +
        l ((2⁻¹ : ℝ) • (a - b)) ((2⁻¹ : ℝ) • (u - v)) = (2⁻¹ : ℝ) • (l a u + l b v) := by
      simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sub_apply]
      module
    refine Finset.sum_add_distrib.symm.trans ((Finset.sum_congr rfl fun j _ => e _ _ _ _).trans ?_)
    rw [← Finset.smul_sum, Finset.sum_add_distrib, h, h', ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

end FurtherNotions

end
