/-
From the kernels of the powers of the variable to the whole complex.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedHomology

/-!
# From `HF^δ` to `HF⁺`

Two complexes over `F₂[U]` whose homology has the type of `HF⁺` and whose kernels of `U ^ n` have
isomorphic relatively graded homology for arbitrarily large `n` have isomorphic relatively graded
homology.  The shifts for the various `n` need not be given: both are read from the lowest class.

## Main results

* `SurgeryFormula.hasRelativelyGradedEquiv_of_delta`: the passage to the whole complex.
* `SurgeryFormula.isPlusType_of_bounded`: a complex bounded below whose kernel of `U` is bounded
  above has homology of the type of `HF⁺`.
* `SurgeryFormula.hasRelativelyGradedEquiv_delta_of_quasiIso`: quasi-isomorphisms restrict.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {B B' : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' : Module.End (ZMod 2) (B' →₀ ZMod 2)} {gr : B → ℤ} {gr' : B' → ℤ}

/-- The pieces of the homology of a graded complex decompose it. -/
theorem IsPlusComplex.isInternal (P : IsPlusComplex U δ gr) :
    DirectSum.IsInternal (homologyPiece U δ gr) :=
  isInternal_homologyPiece P.commute fun b b' hb =>
    (P.differential_homogeneous b b' (mem_support_iff.2 hb)).trans (sub_eq_add_neg _ _).symm

/-- An additive bijection between two subgroups given by a map of the modules. -/
def piecesEquiv {V W : Type*} [AddCommGroup V] [AddCommGroup W] {P : AddSubgroup V}
    {Q : AddSubgroup W} (f : V →+ W) (h : Set.BijOn f (P : Set V) (Q : Set W)) : P ≃+ Q :=
  { h.equiv with map_add' := fun a b => Subtype.ext (map_add f (a : V) b) }

/-- Its value is that of the map. -/
theorem coe_piecesEquiv {V W : Type*} [AddCommGroup V] [AddCommGroup W] {P : AddSubgroup V}
    {Q : AddSubgroup W} (f : V →+ W) (h : Set.BijOn f (P : Set V) (Q : Set W)) (a : P) :
    (piecesEquiv f h a : W) = f a :=
  rfl

/-- If no piece of the homology is non-zero, neither is one of the kernel of `U ^ n`. -/
theorem deltaPiece_eq_bot (P : IsPlusComplex U δ gr) {n : ℕ} {m : ℤ}
    (hm : ∀ i < m, homologyPiece U δ gr i = ⊥) {k : ℤ} (hk : k < m) (hk' : k + 1 - 2 * n < m) :
    deltaPiece P.commute gr n k = ⊥ := by
  obtain ⟨j, hj⟩ := exists_deltaInclusion P n
  have h := bijOn_deltaPiece P j hj hm hk'
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
    h.injOn hx (zero_mem _) ((map_zero j).symm ▸ ?_)
  have := h.mapsTo hx
  rwa [hm k hk, SetLike.mem_coe, AddSubgroup.mem_bot] at this

/-- A non-zero piece of the homology gives one of the kernel of a high power of the variable. -/
theorem exists_ne_zero_deltaPiece (P : IsPlusComplex U δ gr) {n : ℕ} {m : ℤ}
    (hm : ∀ i < m, homologyPiece U δ gr i = ⊥) {k : ℤ} (hk : k + 1 - 2 * n < m)
    (hne : homologyPiece U δ gr k ≠ ⊥) :
    ∃ x ∈ deltaPiece P.commute gr n k, x ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_deltaInclusion P n
  rw [Ne, AddSubgroup.eq_bot_iff_forall] at hne
  push Not at hne
  obtain ⟨y, hy, hy0⟩ := hne
  obtain ⟨x, hx, rfl⟩ := (bijOn_deltaPiece P j hj hm hk).surjOn hy
  exact ⟨x, hx, fun h => hy0 (by rw [h, map_zero])⟩

/-- A lowest non-zero piece, if any piece is non-zero. -/
theorem exists_lowest_piece {V : Type*} [AddCommGroup V] {P : ℤ → AddSubgroup V} {m : ℤ}
    (hm : ∀ k < m, P k = ⊥) (h : ∃ k, P k ≠ ⊥) :
    ∃ a, P a ≠ ⊥ ∧ ∀ k < a, P k = ⊥ := by
  classical
  obtain ⟨a, ha, hmin⟩ := Int.exists_least_of_bdd (P := fun k => P k ≠ ⊥)
    ⟨m, fun z hz => le_of_not_gt fun hlt => hz (hm z hlt)⟩ h
  exact ⟨a, ha, fun k hk => by_contra fun hne => absurd (hmin k hne) (not_le.2 hk)⟩

/-- **From the kernels of the powers of `U` to the whole complex.**  If the homologies of two
complexes have the type of `HF⁺` and for arbitrarily large `n` those of the kernels of `U ^ n` are
isomorphic as relatively graded modules, so are the homologies of the complexes. -/
theorem hasRelativelyGradedEquiv_of_delta (P : IsPlusComplex U δ gr)
    (P' : IsPlusComplex U' δ' gr') (hP : IsPlusType (homologyPiece U δ gr))
    (hP' : IsPlusType (homologyPiece U' δ' gr'))
    (h : ∀ N : ℕ, ∃ n ≥ N, HasRelativelyGradedEquiv (R := ZMod 2)
      (deltaPiece P.commute gr n) (deltaPiece P'.commute gr' n)) :
    HasRelativelyGradedEquiv (R := ZMod 2) (homologyPiece U δ gr) (homologyPiece U' δ' gr') := by
  obtain ⟨m₀, hm₀⟩ := hP.exists_bot
  obtain ⟨m₀', hm₀'⟩ := hP'.exists_bot
  by_cases hz : (∀ k, homologyPiece U δ gr k = ⊥) ∧ ∀ k, homologyPiece U' δ' gr' k = ⊥
  · refine hasRelativelyGradedEquiv_of_forall_le hP.isInternal hP'.isInternal hP.X_smul_mem 0 0
      (fun k _ => piecesEquiv 0 ?_) (fun k hk a => ?_) (fun k _ => ?_) fun k _ => ?_
    · rw [hz.1, hz.2]
      simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
    · simp [coe_piecesEquiv]
    all_goals simp [hz.1, hz.2, Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
  have hP0 : ∃ k, homologyPiece U δ gr k ≠ ⊥ := by
    by_contra hall
    push Not at hall
    obtain ⟨b, hb, hb'⟩ := exists_lowest_piece hm₀' (by
      by_contra hall'
      push Not at hall'
      exact hz ⟨hall, hall'⟩)
    obtain ⟨n, hn, ψ, c, hψ⟩ := h 1
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_deltaPiece P' hb' (k := b) (n := n) (by omega) hb
    have h1 := (hψ (b - c) (ψ.symm x)).2 (by rwa [LinearEquiv.apply_symm_apply, sub_add_cancel])
    rw [deltaPiece_eq_bot P (m := b - c + 1) (fun i _ => hall i) (by omega) (by omega),
      AddSubgroup.mem_bot] at h1
    exact hx0 (by simpa using congrArg ψ h1)
  obtain ⟨a, ha, hma⟩ := exists_lowest_piece hm₀ hP0
  have hP0' : ∃ k, homologyPiece U' δ' gr' k ≠ ⊥ := by
    by_contra hall
    push Not at hall
    obtain ⟨n, hn, ψ, c, hψ⟩ := h 1
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_deltaPiece P hma (k := a) (n := n) (by omega) ha
    have h1 := (hψ a x).1 hx
    rw [deltaPiece_eq_bot P' (m := a + c + 1) (fun i _ => hall i) (by omega) (by omega),
      AddSubgroup.mem_bot] at h1
    exact hx0 (ψ.injective (h1.trans (map_zero ψ).symm))
  obtain ⟨b, hb, hmb⟩ := exists_lowest_piece hm₀' hP0'
  obtain ⟨ℓ, hℓ⟩ := hP.exists_bijOn
  obtain ⟨ℓ', hℓ'⟩ := hP'.exists_bijOn
  obtain ⟨n, hn, ψ, c, hψ⟩ := h ((ℓ - a + 2).toNat + (ℓ' - b + 2).toNat + 1)
  -- the shift is the difference of the lowest degrees
  obtain rfl : c = b - a := by
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_deltaPiece P hma (k := a) (n := n) (by omega) ha
    obtain ⟨y, hy, hy0⟩ := exists_ne_zero_deltaPiece P' hmb (k := b) (n := n) (by omega) hb
    rcases lt_trichotomy c (b - a) with hc | hc | hc
    · have h1 := (hψ a x).1 hx
      rw [deltaPiece_eq_bot P' hmb (by omega) (by omega), AddSubgroup.mem_bot] at h1
      exact absurd (ψ.injective (h1.trans (map_zero ψ).symm)) hx0
    · exact hc
    · have h1 := (hψ (b - c) (ψ.symm y)).2 (by rwa [LinearEquiv.apply_symm_apply, sub_add_cancel])
      rw [deltaPiece_eq_bot P hma (by omega) (by omega), AddSubgroup.mem_bot] at h1
      exact absurd (by simpa using congrArg ψ h1) hy0
  obtain ⟨i, hi⟩ := exists_deltaInclusion P n
  obtain ⟨i', hi'⟩ := exists_deltaInclusion P' n
  have hA : ∀ k ≤ a + 2 * n - 2, Set.BijOn i.toAddMonoidHom
      (deltaPiece P.commute gr n k : Set _) (homologyPiece U δ gr k : Set _) :=
    fun k hk => bijOn_deltaPiece P i hi hma (by omega)
  have hB : ∀ k ≤ a + 2 * n - 2, Set.BijOn i'.toAddMonoidHom
      (deltaPiece P'.commute gr' n (k + (b - a)) : Set _)
      (homologyPiece U' δ' gr' (k + (b - a)) : Set _) :=
    fun k hk => bijOn_deltaPiece P' i' hi' hmb (by omega)
  have hψ' : ∀ k, Set.BijOn ψ.toLinearMap.toAddMonoidHom (deltaPiece P.commute gr n k : Set _)
      (deltaPiece P'.commute gr' n (k + (b - a)) : Set _) :=
    fun k => ⟨fun x hx => (hψ k x).1 hx, ψ.injective.injOn,
      fun y hy => ⟨ψ.symm y, (hψ k _).2 (by rwa [LinearEquiv.apply_symm_apply]),
        ψ.apply_symm_apply y⟩⟩
  refine hasRelativelyGradedEquiv_of_forall_le hP.isInternal hP'.isInternal hP.X_smul_mem (b - a)
    (a + 2 * n - 2)
    (fun k hk => (piecesEquiv _ (hA k hk)).symm.trans
      ((piecesEquiv _ (hψ' k)).trans (piecesEquiv _ (hB k hk))))
    (fun k hk x => ?_) (fun k hk => hℓ k (by omega)) fun k hk => hℓ' k (by omega)
  obtain ⟨y, rfl⟩ := (piecesEquiv _ (hA k hk)).surjective x
  have hy : (piecesEquiv _ (hA (k - 2) (by omega))).symm
      ⟨_, hP.X_smul_mem k _ (piecesEquiv _ (hA k hk) y).2⟩ =
        ⟨_, X_smul_mem_deltaPiece P y.2⟩ := by
    rw [AddEquiv.symm_apply_eq]
    exact Subtype.ext (map_smul i (Polynomial.X : (ZMod 2)[X]) (y : deltaHomology P.commute n)).symm
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rw [hy]
  exact (congrArg i' (map_smul ψ (Polynomial.X : (ZMod 2)[X]) _)).trans
    (map_smul i' (Polynomial.X : (ZMod 2)[X]) _)

/-- **The type of a finite complex of `+`.**  If the degrees are bounded below and those of the
chains killed by `U` are bounded above, the homology has the type of `HF⁺`. -/
theorem isPlusType_of_bounded (P : IsPlusComplex U δ gr) {m ℓ : ℤ} (hlow : ∀ b, m ≤ gr b)
    (hker : ∀ k ≥ ℓ, ∀ v ∈ supported (ZMod 2) (ZMod 2) {b | gr b = k}, U v = 0 → v = 0) :
    IsPlusType (homologyPiece U δ gr) := by
  refine ⟨P.isInternal, fun k x hx => X_smul_mem_piece P hx, ⟨m, fun k hk => ?_⟩,
    ⟨ℓ + 1, fun k hk => ⟨fun x hx => X_smul_mem_piece P hx, ?_, ?_⟩⟩⟩
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
      eq_zero_of_mem_piece P.commute (fun b => ?_) hx
    have := hlow b
    omega
  · intro x hx y hy hxy
    rw [← sub_eq_zero]
    obtain ⟨v, hv, hs, hvx⟩ := exists_of_mem_piece P.commute (sub_mem hx hy)
    have h0 : (Polynomial.X : (ZMod 2)[X]) • (x - y) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.2 hxy
    rw [← hvx, FloerAnalysis.PolynomialHomology.X_smul_cycleClass, cycleClass_eq_zero] at h0
    obtain ⟨w, hw, hdw⟩ := exists_homogeneous_preimage (e := k - 1) P.differential_homogeneous
      (apply_mem_supported P.U_homogeneous hs) (by ring) h0
    obtain ⟨w', hw', rfl⟩ := exists_homogeneous_preimage (e := k + 1) P.U_homogeneous hw (by ring)
      (P.surjective w)
    rw [← hvx]
    refine (cycleClass_eq_zero P.commute).2 ⟨w', sub_eq_zero.1 (hker k (by omega) _ ?_ ?_)⟩
    · refine sub_mem ?_ hs
      simpa using apply_mem_supported P.differential_homogeneous hw'
    · rw [map_sub, ← Module.End.mul_apply, P.commute.eq, Module.End.mul_apply, hdw, sub_self]
  · intro x hx
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece P.commute hx
    obtain ⟨u, hu, rfl⟩ := exists_homogeneous_preimage (e := k) P.U_homogeneous hs (by ring)
      (P.surjective v)
    have hdu : δ u = 0 := hker (k - 1) (by omega) _
      (by simpa [sub_eq_add_neg] using apply_mem_supported P.differential_homogeneous hu)
      (by rw [← Module.End.mul_apply, P.commute.eq, Module.End.mul_apply, hv])
    exact ⟨cycleClass P.commute u hdu, cycleClass_mem_piece P.commute hu,
      FloerAnalysis.PolynomialHomology.X_smul_cycleClass _ _ _⟩

/-- **Quasi-isomorphisms restrict to the kernels.**  A homogeneous chain map commuting with `U`
that is bijective on homology gives graded isomorphisms of the homologies of the kernels. -/
theorem hasRelativelyGradedEquiv_delta_of_quasiIso (P : IsPlusComplex U δ gr)
    (P' : IsPlusComplex U' δ' gr') {c : ℤ} (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2))
    (hfd : ∀ v, f (δ v) = δ' (f v)) (hfU : ∀ v, f (U v) = U' (f v))
    (hf : IsHomogeneous gr gr' c f)
    (hinj : ∀ v, δ v = 0 → f v ∈ LinearMap.range δ' → v ∈ LinearMap.range δ)
    (hsurj : ∀ w, δ' w = 0 → ∃ v, δ v = 0 ∧ f v - w ∈ LinearMap.range δ') (n : ℕ) :
    HasRelativelyGradedEquiv (R := ZMod 2) (deltaPiece P.commute gr n)
      (deltaPiece P'.commute gr' n) := by
  obtain ⟨h₁, h₂⟩ := delta_quasiIso P P' f hfd hfU hinj hsurj n
  refine hasRelativelyGradedEquiv_deltaPiece P P' n c f (fun v hv => ?_) (fun v _ => hfd v)
    (fun v _ => hfU v) (fun k v _ hv => apply_mem_supported hf hv) h₁ h₂
  have hfn : ∀ m v, f ((U ^ m) v) = (U' ^ m) (f v) := by
    intro m
    induction m with
    | zero => exact fun v => rfl
    | succ m ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, hfU, pow_succ, Module.End.mul_apply]
  rw [← hfn, hv, map_zero]

end KnotFloer.SurgeryFormula
