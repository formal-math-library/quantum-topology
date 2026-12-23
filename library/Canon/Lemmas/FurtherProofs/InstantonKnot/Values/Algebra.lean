/-
Common eigenvalues of the operators of a surface and of a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Algebra

/-!
# Common eigenvalues of two operators

The operators of a surface and of a point on instanton homology commute, and their common
generalised eigenspaces pass through actions, exact triangles and tensor products.

## Main definitions

* `InstantonKnot.jointEigenspace R P z p`: the common generalised eigenspace.
* `InstantonKnot.HasValues R P g`: the values of a surface of genus `g` and of a point.

## Main results

* `InstantonKnot.jointEigenspace_ne_bot`: actions keep the values.
* `InstantonKnot.finrank_jointEigenspace_eq`: exact triangles.
* `InstantonKnot.exists_add_eq_of_bijOn`, `InstantonKnot.finrank_jointEigenspace_eq_one`: tensor
  products.
-/

open scoped TensorProduct
open Set Module InstantonFloer.Admissible
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {z p : ℂ}

/-- The common generalised eigenspace of two operators. -/
def jointEigenspace (R P : End ℂ V) (z p : ℂ) : Submodule ℂ V :=
  End.maxGenEigenspace R z ⊓ End.maxGenEigenspace P p

/-- The common eigenvalues of the operators of a surface of genus `g` and of a point are
`(2 k, 2)` and `(2 k i, -2)` with `|k| < g`. -/
def HasValues (R P : End ℂ V) (g : ℕ) : Prop :=
  ∀ z p, jointEigenspace R P z p ≠ ⊥ →
    ∃ k : ℤ, |k| < g ∧ (z = 2 * k ∧ p = 2 ∨ z = 2 * k * Complex.I ∧ p = -2)

/-- The last power of a nilpotent operator that does not kill a vector. -/
private theorem exists_pow_apply_ne_zero {T : End ℂ V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (h : (T ^ n) x = 0) : ∃ m, (T ^ m) x ≠ 0 ∧ T ((T ^ m) x) = 0 := by
  induction n with
  | zero => exact (hx h).elim
  | succ n ih =>
    by_cases h0 : (T ^ n) x = 0
    · exact ih h0
    · exact ⟨n, h0, by rwa [← Module.End.mul_apply, ← pow_succ']⟩

/-- Commuting operators have common eigenvectors in their common generalised eigenspaces. -/
theorem exists_eigenvector {R P : End ℂ V} (h : Commute R P) (h0 : jointEigenspace R P z p ≠ ⊥) :
    ∃ x ≠ 0, R x = z • x ∧ P x = p • x := by
  obtain ⟨x, ⟨hR, hP⟩, hx⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hR
  obtain ⟨m, hm⟩ := (End.mem_maxGenEigenspace _ _ _).1 hP
  have hc : Commute (R - z • (1 : End ℂ V)) (P - p • (1 : End ℂ V)) :=
    (h.sub_left ((Commute.one_left P).smul_left z)).sub_right ((Commute.one_right _).smul_right p)
  obtain ⟨n', hn', hn''⟩ := exists_pow_apply_ne_zero hx hn
  have hm' : ((P - p • (1 : End ℂ V)) ^ m) (((R - z • (1 : End ℂ V)) ^ n') x) = 0 := by
    rw [← Module.End.mul_apply, ← (hc.pow_pow n' m).eq, Module.End.mul_apply, hm, map_zero]
  obtain ⟨k, hk, hk'⟩ := exists_pow_apply_ne_zero hn' hm'
  refine ⟨_, hk, sub_eq_zero.1 ?_, sub_eq_zero.1 hk'⟩
  have h1 : (R - z • (1 : End ℂ V)) (((P - p • (1 : End ℂ V)) ^ k)
      (((R - z • (1 : End ℂ V)) ^ n') x)) = 0 := by
    rw [← Module.End.mul_apply, (hc.pow_right k).eq, Module.End.mul_apply, hn'', map_zero]
  exact h1

/-- An eigenvector of both operators gives a common eigenvalue. -/
theorem jointEigenspace_ne_bot_of_apply_eq {R P : End ℂ V} {x : V} (hx : x ≠ 0)
    (hR : R x = z • x) (hP : P x = p • x) : jointEigenspace R P z p ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2 ⟨x, ⟨?_, ?_⟩, hx⟩
  · exact (End.genEigenspace R z).monotone le_top (End.mem_eigenspace_iff.2 hR)
  · exact (End.genEigenspace P p).monotone le_top (End.mem_eigenspace_iff.2 hP)

/-- A map that turns operators into numbers vanishes on the other generalised eigenspaces. -/
private theorem apply_eq_zero_of_mem {R : End ℂ W} {φ : W →ₗ[ℂ] V} (hR : ∀ x, φ (R x) = z • φ x)
    {w : ℂ} (hw : w ≠ z) {x : W} (hx : x ∈ End.maxGenEigenspace R w) : φ x = 0 := by
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx
  have h (n : ℕ) : φ (((R - w • (1 : End ℂ W)) ^ n) x) = (z - w) ^ n • φ x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, map_sub, hR, LinearMap.smul_apply,
        Module.End.one_apply, map_smul, ← sub_smul, ih, smul_smul, pow_succ']
  have h1 := h n
  rw [hn, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero n (sub_ne_zero.2 hw.symm))

/-- **Actions keep the values.**  A map that turns two operators into numbers, and is not zero,
shows that the numbers are common eigenvalues. -/
theorem jointEigenspace_ne_bot [FiniteDimensional ℂ W] {R P : End ℂ W} (h : Commute R P)
    {φ : W →ₗ[ℂ] V} (h0 : φ ≠ 0) (hR : ∀ x, φ (R x) = z • φ x) (hP : ∀ x, φ (P x) = p • φ x) :
    jointEigenspace R P z p ≠ ⊥ := by
  intro hb
  refine h0 (LinearMap.ker_eq_top.1 (top_le_iff.1 ?_))
  rw [← End.iSup_maxGenEigenspace_eq_top P]
  refine iSup_le fun q => ?_
  by_cases hq : q = p
  · subst hq
    rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (End.mapsTo_maxGenEigenspace_of_comm h.symm q)
      (End.iSup_maxGenEigenspace_eq_top R)]
    refine iSup_le fun w => ?_
    by_cases hw : w = z
    · subst hw
      rw [inf_comm]
      exact hb.le.trans bot_le
    · exact fun x hx => apply_eq_zero_of_mem hR hw hx.2
  · exact fun x hx => apply_eq_zero_of_mem hP hq hx

section

variable {R P : End ℂ V} {R' P' : End ℂ W}

/-- An isomorphism carries the common generalised eigenspaces along. -/
theorem map_jointEigenspace (e : V ≃ₗ[ℂ] W) (hR : ∀ x, e (R x) = R' (e x))
    (hP : ∀ x, e (P x) = P' (e x)) (z p : ℂ) :
    (jointEigenspace R P z p).map (e : V →ₗ[ℂ] W) = jointEigenspace R' P' z p := by
  have hR' (x : W) : e.symm (R' x) = R (e.symm x) := by
    rw [e.symm_apply_eq, hR, e.apply_symm_apply]
  have hP' (x : W) : e.symm (P' x) = P (e.symm x) := by
    rw [e.symm_apply_eq, hP, e.apply_symm_apply]
  ext x
  rw [Submodule.mem_map_equiv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := And.intro (apply_mem_maxGenEigenspace (a := (e : V →ₗ[ℂ] W)) hR h.1)
      (apply_mem_maxGenEigenspace (a := (e : V →ₗ[ℂ] W)) hP h.2)
    rw [LinearEquiv.coe_coe, e.apply_symm_apply] at h1
    exact h1
  · exact ⟨apply_mem_maxGenEigenspace (a := (e.symm : W →ₗ[ℂ] V)) hR' h.1,
      apply_mem_maxGenEigenspace (a := (e.symm : W →ₗ[ℂ] V)) hP' h.2⟩

/-- The top part is a common generalised eigenspace. -/
theorem topEigenspace_natCast (R P : End ℂ V) (g : ℕ) :
    topEigenspace R P g = jointEigenspace R P (2 * g - 2) 2 := by
  rw [topEigenspace, jointEigenspace, Int.cast_natCast]

/-- The values of a surface where the point has the value `2`. -/
theorem HasValues.exists_eq_two_mul {g : ℕ} (h : HasValues R P g)
    (h0 : jointEigenspace R P z 2 ≠ ⊥) : ∃ k : ℤ, |k| < g ∧ z = 2 * k := by
  obtain ⟨k, hk, ⟨hz, -⟩ | ⟨-, h2⟩⟩ := h z 2 h0
  · exact ⟨k, hk, hz⟩
  · norm_num at h2

/-- An operator has a value on each generalised eigenspace of an operator that commutes with it. -/
theorem exists_jointEigenspace_ne_bot [FiniteDimensional ℂ V] (h : Commute R P)
    (h0 : End.maxGenEigenspace P p ≠ ⊥) : ∃ z, jointEigenspace R P z p ≠ ⊥ := by
  by_contra! hc
  refine h0 (le_bot_iff.1 ?_)
  rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (End.mapsTo_maxGenEigenspace_of_comm h.symm p)
    (End.iSup_maxGenEigenspace_eq_top R)]
  refine iSup_le fun w => ?_
  rw [inf_comm]
  exact (hc w).le

end

/-- **Exact triangles.**  If the second term has no such value, the others have it equally often. -/
theorem finrank_jointEigenspace_eq [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
    {R P : End ℂ V} {R' P' : End ℂ W} {R'' P'' : End ℂ U} (h' : Commute R' P')
    (h'' : Commute R'' P'') {f : V →ₗ[ℂ] W} {f' : W →ₗ[ℂ] U} {f'' : U →ₗ[ℂ] V}
    (e' : LinearMap.range f' = LinearMap.ker f'') (e'' : LinearMap.range f'' = LinearMap.ker f)
    (hR : ∀ x, f (R x) = R' (f x)) (hP : ∀ x, f (P x) = P' (f x))
    (hR' : ∀ x, f' (R' x) = R'' (f' x)) (hP' : ∀ x, f' (P' x) = P'' (f' x))
    (hR'' : ∀ x, f'' (R'' x) = R (f'' x)) (hP'' : ∀ x, f'' (P'' x) = P (f'' x))
    (h0 : jointEigenspace R' P' z p = ⊥) :
    finrank ℂ ↥(jointEigenspace R P z p) = finrank ℂ ↥(jointEigenspace R'' P'' z p) := by
  have h1 := map_inf_maxGenEigenspace_eq hR' (End.mapsTo_maxGenEigenspace_of_comm h'.symm p)
    (map_maxGenEigenspace_eq hP' e' p) z
  have h2 := map_inf_maxGenEigenspace_eq hR'' (End.mapsTo_maxGenEigenspace_of_comm h''.symm p)
    (map_maxGenEigenspace_eq hP'' e'' p) z
  have h3 : End.maxGenEigenspace P p ⊓ End.maxGenEigenspace R z ≤ LinearMap.ker f := fun x hx => by
    have h4 : f x ∈ jointEigenspace R' P' z p :=
      ⟨apply_mem_maxGenEigenspace hR hx.2, apply_mem_maxGenEigenspace hP hx.1⟩
    rwa [h0] at h4
  rw [inf_comm, ← jointEigenspace, h0, Submodule.map_bot] at h1
  rw [inf_eq_right.2 h3] at h2
  rw [jointEigenspace, jointEigenspace, inf_comm (End.maxGenEigenspace R z),
    inf_comm (End.maxGenEigenspace R'' z)]
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    (f''.restrict fun x hx => h2 ▸ ⟨x, hx, rfl⟩) ⟨?_, ?_⟩)).symm
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    have h4 : (x : U) ∈ LinearMap.ker f'' ⊓
      (End.maxGenEigenspace P'' p ⊓ End.maxGenEigenspace R'' z) := ⟨congrArg Subtype.val hx, x.2⟩
    rwa [← h1] at h4
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := h2.ge hy
    exact ⟨⟨x, hx⟩, rfl⟩

/-- If an operator has one value where the point has the value `2`, it differs there from a number
by a nilpotent operator. -/
theorem maxGenEigenspace_le_of_forall [FiniteDimensional ℂ V] {R P : End ℂ V} (h : Commute R P)
    {z : ℂ} (hz : ∀ w, jointEigenspace R P w p ≠ ⊥ → w = z) :
    End.maxGenEigenspace P p ≤ End.maxGenEigenspace R z := by
  rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (End.mapsTo_maxGenEigenspace_of_comm h.symm p)
    (End.iSup_maxGenEigenspace_eq_top R)]
  refine iSup_le fun w => ?_
  by_cases hw : w = z
  · exact hw ▸ inf_le_right
  · have h1 := not_not.1 (mt (hz w) hw)
    rw [jointEigenspace, inf_comm] at h1
    exact h1.le.trans bot_le

/-- A nilpotent operator does not change the common eigenvalues. -/
theorem jointEigenspace_add {R N P : End ℂ V} (h : Commute R N)
    (hN : End.maxGenEigenspace P p ≤ End.maxGenEigenspace N 0) (z : ℂ) :
    jointEigenspace (R + N) P z p = jointEigenspace R P z p := by
  ext x
  refine and_congr_left fun hP => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 := mem_maxGenEigenspace_add ((h.add_left (Commute.refl N)).smul_right (-1 : ℂ)) hx
      (mem_maxGenEigenspace_smul (-1) (hN hP))
    rwa [neg_one_smul, add_neg_cancel_right, mul_zero, add_zero] at h1
  · have h1 := mem_maxGenEigenspace_add h hx (hN hP)
    rwa [add_zero] at h1

section Gluing

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {R P : End ℂ V} {R' P' : End ℂ W}
  {R'' P'' : End ℂ U} (h : Commute R P) (h' : Commute R' P') {e : V →ₗ[ℂ] W →ₗ[ℂ] U}
  (he : ∀ x y, R'' (e x y) = e (R x) y + e x (R' y))
  (hb : BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ V W)
    (End.maxGenEigenspace P p) (End.maxGenEigenspace P' p)) (End.maxGenEigenspace P'' p))
include h h' he hb

/-- A value of a tensor product that is a sum of values in at most one way. -/
private theorem bijOn_jointEigenspace {w w' : ℂ} (hw : ∀ u u', u + u' = w + w' →
    jointEigenspace R P u p ≠ ⊥ → jointEigenspace R' P' u' p ≠ ⊥ → u = w ∧ u' = w') :
    BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ V W)
      (jointEigenspace R P w p) (jointEigenspace R' P' w' p))
      (jointEigenspace R'' P'' (w + w') p) := by
  have h1 := map₂_inf_maxGenEigenspace (End.mapsTo_maxGenEigenspace_of_comm h.symm p)
    (End.mapsTo_maxGenEigenspace_of_comm h'.symm p) (z₀ := w) (w₀ := w') fun u u' hu h0 h0' =>
      hw u u' hu (by rwa [jointEigenspace, inf_comm]) (by rwa [jointEigenspace, inf_comm])
  have h2 : (Submodule.map₂ (TensorProduct.mk ℂ V W) (End.maxGenEigenspace P p)
      (End.maxGenEigenspace P' p)).map (TensorProduct.lift e) =
        LinearMap.ker (0 : U →ₗ[ℂ] U) ⊓ End.maxGenEigenspace P'' p := by
    rw [LinearMap.ker_zero, top_inf_eq]
    exact SetLike.coe_injective hb.image_eq
  have h3 := map_inf_maxGenEigenspace_eq (X := tensorDerivation R R') (Y := R'') (fun t => ?_)
    (fun t ht => ?_) h2 (w + w')
  · rw [h1, LinearMap.ker_zero, top_inf_eq, inf_comm, inf_comm (End.maxGenEigenspace P' p),
      inf_comm (End.maxGenEigenspace P'' p)] at h3
    have h5 := hb.injOn.mono (s₁ := Submodule.map₂ (TensorProduct.mk ℂ V W)
      (jointEigenspace R P w p) (jointEigenspace R' P' w' p))
      (Submodule.map₂_le_map₂ inf_le_right inf_le_right)
    exact congrArg (fun S : Submodule ℂ U => (S : Set U)) h3 ▸ h5.bijOn_image
  · induction t with
    | zero => simp
    | tmul x y => simp [tensorDerivation, he]
    | add t t' ht ht' => rw [map_add, map_add, map_add, map_add, ht, ht']
  · exact tensorDerivation_mem (End.mapsTo_maxGenEigenspace_of_comm h.symm p)
      (End.mapsTo_maxGenEigenspace_of_comm h'.symm p) ht

/-- **Values of a gluing.**  The values of a tensor product are sums. -/
theorem exists_add_eq_of_bijOn (h0 : jointEigenspace R'' P'' z p ≠ ⊥) :
    ∃ w w', jointEigenspace R P w p ≠ ⊥ ∧ jointEigenspace R' P' w' p ≠ ⊥ ∧ w + w' = z := by
  by_contra! hc
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 h0
  have h1 := bijOn_jointEigenspace h h' he hb (w := z) (w' := 0) fun u u' hu hu' hu'' =>
    (hc u u' hu' hu'' (hu.trans (add_zero z))).elim
  rw [add_zero] at h1
  obtain ⟨t, ht, rfl⟩ := h1.surjOn hy
  refine hy0 ?_
  by_cases hz : jointEigenspace R P z p = ⊥
  · rw [hz, Submodule.map₂_bot_left] at ht
    rw [(Submodule.mem_bot ℂ).1 ht, map_zero]
  · rw [not_not.1 (mt (hc z 0 hz) (not_not.2 (add_zero z))), Submodule.map₂_bot_right] at ht
    rw [(Submodule.mem_bot ℂ).1 ht, map_zero]

/-- **Top parts of a gluing.**  If the top parts of both factors are lines, then so is that of the
tensor product. -/
theorem finrank_jointEigenspace_eq_one {g g' : ℕ}
    (hg : ∀ z, jointEigenspace R P z p ≠ ⊥ → ∃ k : ℤ, |k| < g ∧ z = 2 * k)
    (hg' : ∀ z, jointEigenspace R' P' z p ≠ ⊥ → ∃ k : ℤ, |k| < g' ∧ z = 2 * k)
    (h1 : finrank ℂ ↥(jointEigenspace R P (2 * g - 2) p) = 1)
    (h1' : finrank ℂ ↥(jointEigenspace R' P' (2 * g' - 2) p) = 1) :
    finrank ℂ ↥(jointEigenspace R'' P'' (2 * g - 2 + (2 * g' - 2)) p) = 1 := by
  have hB := bijOn_jointEigenspace h h' he hb (w := 2 * g - 2) (w' := 2 * g' - 2)
    fun u u' hu h0 h0' => by
    obtain ⟨k, hk, rfl⟩ := hg u h0
    obtain ⟨k', hk', rfl⟩ := hg' u' h0'
    have h2 : k + k' = g + g' - 2 := by
      have h3 : ((k + k' : ℤ) : ℂ) = ((g + g' - 2 : ℤ) : ℂ) := by
        push_cast
        linear_combination hu / 2
      exact_mod_cast h3
    have h4 := le_abs_self k
    have h5 := le_abs_self k'
    obtain rfl : k = g - 1 := by omega
    obtain rfl : k' = g' - 1 := by omega
    constructor <;> push_cast <;> ring
  obtain ⟨⟨y, hy⟩, hy0, hy'⟩ := finrank_eq_one_iff'.1 h1'
  have hs : jointEigenspace R' P' (2 * g' - 2) p = Submodule.span ℂ {y} := by
    refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hy)
    obtain ⟨c, hc⟩ := hy' ⟨x, hx⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  have hi := injOn_flip hB hy fun h0 => hy0 (Subtype.ext h0)
  rw [← map_flip hB hs, ← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ fun a b hab =>
    Subtype.ext (hi a.2 b.2 hab)).finrank_eq.symm.trans h1

end Gluing

end FurtherProofs.InstantonKnot
