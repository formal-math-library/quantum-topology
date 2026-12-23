import Canon.Lemmas.Lie.ClassicalRMatrix.CayleyPairs
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopLevels

/-!
# The Cayley pairs of a graded family

In a degree `n` the family gives the pairs `(F n y, F n y - y)`. They form a subalgebra of the
pairs of loops, isotropic for the difference of the forms, and on `one` the first entry determines
the second. For a framed family the Cartan subalgebra is invariant in degree zero; so the partner
of a root vector in `one` is zero or a root vector, and the partner of an element of the Cartan
subalgebra in positive degree is zero.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.IsLoopPair`: the pairs of a degree.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.map_cartan`: the Cartan subalgebra is invariant.
* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.exists_root`: root vectors go to root vectors.
* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.map_cartan_of_pos`: the family is one on the Cartan
  subalgebra in positive degree.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

section Pairs

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {B : LinearMap.BilinForm K L}
  {N : ℕ} {V : ℤ → Submodule K L} {F : ℤ → Module.End K L}

variable (V F) in
/-- The pairs `(F n y, F n y - y)` for `y` of degree `n`. -/
def IsLoopPair (n : ℤ) (u v : L) : Prop := u - v ∈ V n ∧ F n (u - v) = u

namespace IsLoopPair

variable {n m : ℤ} {u v u' v' : L}

theorem zero (n : ℤ) : IsLoopPair V F n 0 0 := ⟨by simp, by simp⟩

theorem add (h : IsLoopPair V F n u v) (h' : IsLoopPair V F n u' v') :
    IsLoopPair V F n (u + u') (v + v') := by
  rw [IsLoopPair, add_sub_add_comm]
  exact ⟨add_mem h.1 h'.1, by rw [map_add, h.2, h'.2]⟩

theorem smul (c : K) (h : IsLoopPair V F n u v) : IsLoopPair V F n (c • u) (c • v) := by
  rw [IsLoopPair, ← smul_sub]
  exact ⟨(V n).smul_mem c h.1, by rw [map_smul, h.2]⟩

theorem mem_left (hF : IsLoopCayley B N V F) (h : IsLoopPair V F n u v) : u ∈ V n :=
  h.2 ▸ hF.map_mem h.1

theorem dual_iff :
    IsLoopPair (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) (-n) v u ↔ IsLoopPair V F n u v := by
  simp only [IsLoopPair, neg_neg, ← neg_sub u v, neg_mem_iff, LinearMap.sub_apply,
    Module.End.one_apply, map_neg]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; abel⟩
  have h1 : F n (u - v) = v + (u - v) := by
    rw [neg_sub] at h
    exact sub_eq_iff_eq_add.mp h
  rw [h1]; abel

theorem lie (hF : IsLoopCayley B N V F) (h : IsLoopPair V F m u v)
    (h' : IsLoopPair V F n u' v') : IsLoopPair V F (m + n) ⁅u, u'⁆ ⁅v, v'⁆ := by
  set y := u - v with hy
  set y' := u' - v' with hy'
  have hv : v = u - y := by rw [hy]; abel
  have hv' : v' = u' - y' := by rw [hy']; abel
  have heq : ⁅u, u'⁆ - ⁅v, v'⁆ = ⁅u, y'⁆ + ⁅y, u'⁆ - ⁅y, y'⁆ := by
    rw [hv, hv']
    simp only [sub_lie, lie_sub]
    abel
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact sub_mem (add_mem (hF.grading.lie_mem (h.mem_left hF) h'.1)
      (hF.grading.lie_mem h.1 (h'.mem_left hF))) (hF.grading.lie_mem h.1 h'.1)
  · rw [heq]
    have := hF.lie_map h.1 h'.1
    rw [h.2, h'.2] at this
    exact this.symm

theorem form (hF : IsLoopCayley B N V F) (h : IsLoopPair V F n u v)
    (h' : IsLoopPair V F (-n) u' v') : B u u' = B v v' := by
  have := hF.form_map h.1 h'.1
  rw [h.2, h'.2] at this
  simp only [map_sub, LinearMap.sub_apply] at this
  linear_combination this

variable [FiniteDimensional K L]

theorem exists_mem_one [IsAlgClosed K] (hF : IsLoopCayley B N V F) (hu : u ∈ loopOne V F n) :
    ∃ v ∈ loopOne V F n, IsLoopPair V F n u v := by
  obtain ⟨y, hy, rfl⟩ := hF.exists_map_eq_of_mem_one hu
  exact ⟨F n y - y, sub_mem (hF.map_mem_eigen hy) hy, by simpa using hy.1, by simp⟩

omit [FiniteDimensional K L] in
theorem unique (hv : v ∈ loopOne V F n) (hv' : v' ∈ loopOne V F n)
    (h : IsLoopPair V F n u v) (h' : IsLoopPair V F n u v') : v = v' := by
  refine sub_eq_zero.mp (IsLoopCayley.upper_inf_ker n
    (IsLoopCayley.one_le_upper n (sub_mem hv hv')) ?_)
  have h1 : F n (u - v' - (u - v)) = 0 := by rw [map_sub, h.2, h'.2, sub_self]
  rwa [sub_sub_sub_cancel_left] at h1

end IsLoopPair

end Pairs

variable {K g : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  {N : ℕ} {V : ℤ → Submodule K g} {F : ℤ → Module.End K g} {deg q : H.root → ℤ}

omit [CharZero K] in
/-- A vector orthogonal to all root spaces lies in the Cartan subalgebra. -/
theorem mem_cartan_of_forall_killingForm [CharZero K] {x : g}
    (h : ∀ β : H.root, ∀ y ∈ rootSpace H β.1, killingForm K g x y = 0) : x ∈ H := by
  classical
  have htop : ∀ z : g, z ∈ H.toSubmodule ⊔ rootsSpan (H := H) Set.univ := fun z ↦ by
    have hz : z ∈ ⨆ χ : Weight K H g, (rootSpace H χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
    refine (iSup_le fun χ ↦ ?_ : (⨆ χ : Weight K H g, (rootSpace H χ).toSubmodule) ≤ _) hz
    by_cases hχ : χ.IsZero
    · refine le_sup_of_le_left fun w hw ↦ ?_
      have : w ∈ H.toLieSubmodule := by rwa [hχ.eq, rootSpace_zero_eq] at hw
      exact this
    · exact le_sup_of_le_right (rootSpace_le_rootsSpan
        (β := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩) trivial)
  obtain ⟨t, ht, r, hr, rfl⟩ := Submodule.mem_sup.mp (htop x)
  have hzero : ∀ t' ∈ H, ∀ r' ∈ rootsSpan (H := H) Set.univ, killingForm K g r' t' = 0 := by
    intro t' ht' r' hr'
    induction hr' using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | mem β v hv =>
      refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H hv
        (show t' ∈ rootSpace H (0 : H → K) by rw [rootSpace_zero_eq]; exact ht') ?_
      simp
  suffices r = 0 by rwa [this, add_zero]
  refine (killingForm_nondegenerate K g).1 r fun z ↦ ?_
  obtain ⟨t', ht', r', hr', rfl⟩ := Submodule.mem_sup.mp (htop z)
  rw [map_add, hzero t' ht' r hr, zero_add]
  clear htop
  induction hr' using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | mem β v hv =>
    have := h β.1 v hv
    rwa [map_add, LinearMap.add_apply, LieModule.traceForm_comm K g g t v,
      hzero t ht v (rootSpace_le_rootsSpan (β := β.1) (Set.mem_univ _) hv), zero_add] at this

namespace IsLevelFrame

variable (hL : IsLevelFrame H N V F deg q) (hF : IsLoopCayley (killingForm K g) N V F)
include hL hF

omit hL in
theorem exists_mem_one_neg {α β : H.root} (h : (rootSystem H).root β = -(rootSystem H).root α)
    {n : ℤ} (h1 : (rootSpace H α.1).toSubmodule ≤ loopOne V F n) :
    ¬(rootSpace H β.1).toSubmodule ≤ loopOne V F (-n) := by
  intro h2
  obtain ⟨x, hx, hx0⟩ := α.1.exists_ne_zero
  obtain ⟨y, hy, hxy⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hx hx0
  have hy' : y ∈ rootSpace H β.1 := by
    rwa [show (β.1 : H → K) = -(α.1 : H → K) from funext fun k ↦ LinearMap.congr_fun h k]
  have := hF.form_one_upper (h1 hx) (IsLoopCayley.one_le_upper _ (h2 hy'))
  exact one_ne_zero (hxy.symm.trans this)

/-- The image of a root vector of `one` in degree zero is orthogonal to the Cartan subalgebra. -/
theorem form_cartan_map_eq_zero {β : H.root}
    (h : (rootSpace H β.1).toSubmodule ≤ loopOne V F 0) {e : g} (he : e ∈ rootSpace H β.1)
    (t : H) : killingForm K g (t : g) (F 0 e) = 0 := by
  classical
  have hst := hL.framed
  set S : Submodule K g := Submodule.span K
    {z | ∃ x ∈ loopUpper V F 0, ∃ y ∈ loopOne V F 0, ⁅x, y⁆ = z}
  have hSorth : ∀ z ∈ S, killingForm K g (t : g) z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      have hx' := mem_iSup_inf_rootSpace (hst.lie_upper · · 0) hx
      have hy' := mem_iSup_inf_rootSpace (hst.lie_one · · 0) hy
      clear hx hy
      induction hx' using Submodule.iSup_induction' with
      | zero => simp
      | add a b _ _ ha hb => rw [add_lie, map_add, ha, hb, add_zero]
      | mem χ u hu =>
        induction hy' using Submodule.iSup_induction' with
        | zero => simp
        | add a b _ _ ha hb => rw [lie_add, map_add, ha, hb, add_zero]
        | mem ψ v hv =>
          by_contra hne
          have ht : (t : g) ∈ rootSpace H (0 : H → K) := by rw [rootSpace_zero_eq]; exact t.2
          have hsum : χ + ψ = 0 := by
            by_contra h0
            exact hne (killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H ht
              (lie_mem_genWeightSpace_of_mem_genWeightSpace hu.2 hv.2) (by simpa using h0))
          by_cases hχ : χ = 0
          · subst hχ
            obtain rfl : ψ = 0 := by simpa using hsum
            have huH : u ∈ H.toLieSubmodule := by simpa [rootSpace_zero_eq] using hu.2
            have hvH : v ∈ H.toLieSubmodule := by simpa [rootSpace_zero_eq] using hv.2
            refine hne ?_
            rw [show ⁅u, v⁆ = 0 from
              congrArg Subtype.val (trivial_lie_zero H H ⟨u, huH⟩ ⟨v, hvH⟩), map_zero]
          · have hu0 : u ≠ 0 := fun h ↦ hne (by simp [h])
            have hv0 : v ≠ 0 := fun h ↦ hne (by simp [h])
            let w : Weight K H g := ⟨χ, fun h ↦ hu0 (by simpa [rootSpace, h] using hu.2)⟩
            let a : H.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
            let := (rootSystem H).indexNeg
            have hneg : ψ = ((-a).1 : H → K) := by
              rw [show ((-a).1 : H → K) = -(a.1 : H → K) from
                congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg a)]
              exact eq_neg_of_add_eq_zero_right hsum
            have h1 := hst.rootSpace_le_one_of_le_upper hF
              (rootSpace_le_of_mem_submodule (β := a) hu.2 hu0 hu.1)
            have h2 := rootSpace_le_of_mem_submodule (β := -a) (hneg ▸ hv.2) hv0 hv.1
            exact exists_mem_one_neg hF (BelavinDrinfeldTriple.root_neg a) h1 (by simpa using h2)
  -- every line of `one` is in `S`
  obtain ⟨s, hs, hβs⟩ : ∃ s : H, (s : g) ∈ loopUpper V F 0 ∧ β.1 s ≠ 0 := by
    by_contra! hall
    set b := (cartanEquivDual H).symm ((rootSystem H).root β)
    refine root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root β) (hall b
      (IsLoopCayley.one_le_upper 0 (hF.mem_one_of_orthogonal (killingForm_nondegenerate K g)
        (hst.le_zero b.2) fun u hu ↦ ?_)))
    rw [neg_zero] at hu
    have hu' := mem_iSup_inf_rootSpace (hst.lie_upper · · 0) hu
    clear hu
    induction hu' using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | mem χ v hv =>
      by_cases hχ : χ = 0
      · subst hχ
        have hvH : v ∈ H.toLieSubmodule := by simpa [rootSpace_zero_eq] using hv.2
        exact (killingForm_cartanEquivDual_symm _ ⟨v, hvH⟩).trans (hall ⟨v, hvH⟩ hv.1)
      · exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H
          (show (b : g) ∈ rootSpace H (0 : H → K) by rw [rootSpace_zero_eq]; exact b.2) hv.2
          (by simpa using hχ)
  have heS : e ∈ S := by
    rw [show e = (β.1 s)⁻¹ • ⁅(s : g), e⁆ by
      rw [show ⁅(s : g), e⁆ = β.1 s • e from lie_eq_smul_of_mem_rootSpace he s,
        inv_smul_smul₀ hβs]]
    exact S.smul_mem _ (Submodule.subset_span ⟨s, hs, e, h he, rfl⟩)
  -- `S` is invariant
  have hle : S ≤ S.map (F 0) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨x', hx', rfl⟩ := hF.exists_map_eq_of_mem_upper hx
    obtain ⟨y', hy', rfl⟩ := hF.exists_map_eq_of_mem_one hy
    refine ⟨⁅F 0 x', y'⁆ + ⁅x', F 0 y'⁆ - ⁅x', y'⁆, ?_, ?_⟩
    · exact sub_mem (add_mem (Submodule.subset_span ⟨_, hF.map_mem_upper hx', y', hy', rfl⟩)
        (Submodule.subset_span ⟨x', hx', _, hF.map_mem_eigen hy', rfl⟩))
        (Submodule.subset_span ⟨x', hx', y', hy', rfl⟩)
    · have := hF.lie_map (IsLoopCayley.upper_le 0 hx') hy'.1
      rw [add_zero] at this
      exact this.symm
  have hmap : S.map (F 0) = S :=
    (Submodule.eq_of_le_of_finrank_le hle (Submodule.finrank_map_le _ _)).symm
  exact hSorth _ (hmap ▸ Submodule.mem_map_of_mem heS)

/-- The Cartan subalgebra is invariant in degree zero. -/
theorem map_cartan (t : H) : F 0 (t : g) ∈ H := by
  refine mem_cartan_of_forall_killingForm fun β y hy ↦ ?_
  have hV0 := hL.framed.le_zero t.2
  by_cases hy0 : y = 0
  · simp [hy0]
  by_cases hd : (N : ℤ) ∣ deg β
  · have hβ0 : (rootSpace H β.1).toSubmodule ≤ V 0 := by
      rw [← hF.grading.eq_of_dvd (m := deg β) (n := 0) (by simpa using hd)]; exact hL.mem β
    have ht : killingForm K g (t : g) y = 0 :=
      killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero
      K g H (show (t : g) ∈ rootSpace H (0 : H → K) by rw [rootSpace_zero_eq]; exact t.2) hy
      (by simp)
    have h1 := hF.form_map hV0 (y := y) (by rw [neg_zero]; exact hβ0 hy)
    rw [ht, neg_zero] at h1
    suffices h2 : killingForm K g (t : g) (F 0 y) = 0 by rwa [h2, add_zero] at h1
    rcases hL.framed.rootSpace_le_one_or_zero hF hβ0 with hb | hb
    · exact hL.form_cartan_map_eq_zero hF hb hy t
    · have := (hL.dual hF).form_cartan_map_eq_zero hF.dual (β := β)
        (by rw [loopOne, IsLoopCayley.eigen_dual, sub_self, neg_zero]; exact hb) hy t
      simp only [neg_zero, LinearMap.sub_apply, Module.End.one_apply, map_sub, ht] at this
      simpa using this
  · exact hF.grading.form_eq_zero (by simpa using hd) (hF.map_mem hV0) (hL.mem β hy)

omit hF in
/-- The pair of an element of the Cartan subalgebra in degree zero. -/
theorem cartan_pair (t : H) : IsLoopPair V F 0 (F 0 t) (F 0 t - t) := by
  simpa [IsLoopPair] using And.intro (hL.framed.le_zero t.2) (Eq.refl (F 0 (t : g)))

/-- A partner of a vector on which the Cartan subalgebra acts by a linear form is a sum of weight
vectors on which it acts by the same values. -/
theorem exists_weights {μ : Dual K H} {n : ℤ} {u v : g}
    (hu : ∀ k : H, ⁅(k : g), u⁆ = μ k • u) (hv : v ∈ loopOne V F n)
    (h : IsLoopPair V F n u v) :
    ∃ w : (H → K) →₀ g, (w.sum fun _ x ↦ x) = v ∧
      (∀ χ, w χ ∈ loopOne V F n ⊓ (rootSpace H χ).toSubmodule) ∧
      ∀ χ ∈ w.support, ∀ t : H,
        χ ⟨F 0 (t : g) - t, sub_mem (hL.map_cartan hF t) t.2⟩ =
          μ ⟨F 0 (t : g), hL.map_cartan hF t⟩ := by
  classical
  let s : H → H := fun t ↦ ⟨F 0 (t : g) - t, sub_mem (hL.map_cartan hF t) t.2⟩
  have hact : ∀ t : H, ⁅(s t : g), v⁆ = μ ⟨F 0 (t : g), hL.map_cartan hF t⟩ • v := by
    intro t
    have h1 := (hL.cartan_pair t).lie hF h
    rw [zero_add, show ⁅F 0 (t : g), u⁆ = μ ⟨F 0 (t : g), hL.map_cartan hF t⟩ • u from
      hu ⟨F 0 (t : g), hL.map_cartan hF t⟩] at h1
    exact IsLoopPair.unique (hL.framed.lie_one _ (s t).2 n v hv)
      ((loopOne V F n).smul_mem _ hv) h1 (h.smul _)
  obtain ⟨w, hw, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (mem_iSup_inf_rootSpace (hL.framed.lie_one · · n) hv)
  refine ⟨w, hsum, hw, fun χ hχ t ↦ ?_⟩
  have hind : iSupIndep fun χ : H → K ↦ (rootSpace H χ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace K H g)
  have hact' : ∀ γ ∈ w.support, ⁅(s t : g), w γ⁆ = γ (s t) • w γ := by
    intro γ hγ
    let χ' : Weight K H g := ⟨γ, fun hbot ↦ Finsupp.mem_support_iff.mp hγ
      (by simpa [rootSpace, hbot] using (hw γ).2)⟩
    exact lie_eq_smul_of_mem_rootSpace (α := χ') (hw γ).2 (s t)
  have h1 := hact t
  rw [← hsum, Finsupp.sum, lie_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun γ hγ ↦ by rw [hact' γ hγ, ← sub_smul])] at h1
  have h2 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind w.support _
    (fun γ _ ↦ Submodule.smul_mem _ _ (hw γ).2) h1 χ hχ
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (Finsupp.mem_support_iff.mp hχ))

/-- A root vector of `one` goes to zero or to a root vector, and the elements of the two roots in
the Cartan subalgebra form a pair. -/
theorem exists_root {α : H.root} {n : ℤ} {u v : g} (hu : u ∈ rootSpace H α.1)
    (hv : v ∈ loopOne V F n) (h : IsLoopPair V F n u v) (hv0 : v ≠ 0) :
    ∃ β : H.root, v ∈ rootSpace H β.1 ∧
      IsLoopPair V F 0 ((cartanEquivDual H).symm ((rootSystem H).root α) : g)
        ((cartanEquivDual H).symm ((rootSystem H).root β) : g) := by
  classical
  obtain ⟨w, hsum, hw, hweight⟩ := hL.exists_weights hF (μ := (rootSystem H).root α)
    (fun k ↦ lie_eq_smul_of_mem_rootSpace hu k) hv h
  set a := (cartanEquivDual H).symm ((rootSystem H).root α)
  have hd : ∀ (χ : Dual K H), (χ : H → K) ∈ w.support →
      IsLoopPair V F 0 (a : g) ((cartanEquivDual H).symm χ : g) := by
    intro χ hχ
    set b := (cartanEquivDual H).symm χ
    let d : H := a - b
    have hFd : F 0 (d : g) = a := by
      suffices (⟨F 0 (d : g), hL.map_cartan hF d⟩ : H) = a from congrArg Subtype.val this
      refine (cartanEquivDual H).injective (LinearMap.ext fun t ↦ ?_)
      change killingForm K g (F 0 ((a : g) - b)) t = killingForm K g (a : g) t
      have h1 :
          killingForm K g (b : g) (F 0 (t : g) - t) = killingForm K g (a : g) (F 0 (t : g)) := by
        rw [killingForm_cartanEquivDual_symm _
          ⟨F 0 (t : g) - t, sub_mem (hL.map_cartan hF t) t.2⟩,
          killingForm_cartanEquivDual_symm _ ⟨F 0 (t : g), hL.map_cartan hF t⟩]
        exact hweight _ hχ t
      rw [map_sub] at h1
      rw [map_sub, map_sub, LinearMap.sub_apply]
      have hV := fun s : H ↦ hL.framed.le_zero s.2
      have e1 := hF.form_map (hV a) (y := (t : g)) (by rw [neg_zero]; exact hV t)
      have e2 := hF.form_map (hV b) (y := (t : g)) (by rw [neg_zero]; exact hV t)
      rw [neg_zero] at e1 e2
      linear_combination h1 + e1 - e2
    refine ⟨?_, ?_⟩
    · exact hL.framed.le_zero d.2
    · exact hFd
  have hroot : ∀ χ ∈ w.support, ∃ β : H.root, (β.1 : H → K) = χ := by
    intro χ hχ
    have hne : genWeightSpace g χ ≠ ⊥ := fun hbot ↦ Finsupp.mem_support_iff.mp hχ
      (by simpa [rootSpace, hbot] using (hw χ).2)
    refine ⟨⟨⟨χ, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hz ↦ ?_⟩⟩, rfl⟩
    have h0 : χ = ((0 : Dual K H) : H → K) := by funext k; exact congrFun hz k
    have hp := hd 0 (h0 ▸ hχ)
    have := hp.form hF (n := 0) (u' := (a : g)) (v' := 0) (by simpa using hp)
    rw [map_zero, killingForm_cartanEquivDual_symm] at this
    exact root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root α) this
  have hpair : ∀ β : H.root, (β.1 : H → K) ∈ w.support → IsLoopPair V F 0 (a : g)
      ((cartanEquivDual H).symm ((rootSystem H).root β) : g) := fun β hβ ↦ hd _ hβ
  have hsub : ∀ χ ∈ w.support, ∀ ψ ∈ w.support, χ = ψ := by
    intro χ hχ ψ hψ
    obtain ⟨β, rfl⟩ := hroot χ hχ
    obtain ⟨γ, rfl⟩ := hroot ψ hψ
    have e1 := (hpair β hχ).form hF (by rw [neg_zero]; exact hpair β hχ)
    have e2 := (hpair β hχ).form hF (by rw [neg_zero]; exact hpair γ hψ)
    have e3 := (hpair γ hψ).form hF (by rw [neg_zero]; exact hpair γ hψ)
    have e4 := (hpair γ hψ).form hF (by rw [neg_zero]; exact hpair β hχ)
    simp only [killingForm_cartanEquivDual_symm] at e1 e2 e3 e4
    rw [root_eq_of_inner_eq (e4.symm.trans e1) (e2.symm.trans e3)]
  obtain ⟨χ, hχ⟩ : w.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
    rintro rfl
    exact hv0 (by rw [← hsum, Finsupp.sum_zero_index])
  obtain ⟨β, hβ⟩ := hroot χ hχ
  have hv' : v = w χ := by
    rw [← hsum, Finsupp.sum, Finset.sum_eq_single χ
      (fun ψ hψ hne ↦ absurd (hsub ψ hψ χ hχ) hne) (fun h ↦ absurd hχ h)]
  exact ⟨β, by rw [hv', hβ]; exact (hw χ).2, hpair β (hβ ▸ hχ)⟩

/-- An element of the Cartan subalgebra in negative degree is no first entry of a pair. -/
theorem eq_zero_of_pair {n : ℤ} (hn : n < 0) {t : H} {v : g}
    (h : IsLoopPair V F n (t : g) v) : t = 0 := by
  obtain ⟨D, hD⟩ := hF.eventually
  suffices hall : ∀ χ : Weight K H g, χ t = 0 by
    have : t ∈ ⨅ χ : Weight K H g, χ.ker := (Submodule.mem_iInf _).mpr fun χ ↦ hall χ
    rwa [iInf_ker_weight_eq_bot, Submodule.mem_bot] at this
  intro χ
  by_cases hχ : χ.IsZero
  · exact congrFun hχ t
  let β : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
  obtain ⟨e, he, he0⟩ := β.1.exists_ne_zero
  have hN : (0 : ℤ) < N := by have := hF.grading.ne_zero; omega
  set j : ℤ := (D : ℤ) + |deg β| + 1
  set d := deg β + N * j
  have hd : (D : ℤ) < d := by
    have : (1 : ℤ) * j ≤ N * j := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have := neg_abs_le (deg β)
    omega
  have he' : e ∈ V d := hL.mem_add hF β j he
  have hpe : IsLoopPair V F d e 0 := ⟨by simpa using he', by simpa using (hD d e he').1 hd⟩
  have hk : ∀ k : ℕ, IsLoopPair V F (d + n * k) ((χ t) ^ k • e) 0 := by
    intro k
    induction k with
    | zero => simpa using hpe
    | succ k ih =>
      have h1 := h.lie hF ih
      rw [lie_zero, show ⁅(t : g), (χ t) ^ k • e⁆ = (χ t) ^ (k + 1) • e by
        rw [lie_smul, show ⁅(t : g), e⁆ = χ t • e from lie_eq_smul_of_mem_rootSpace he t,
          smul_smul, pow_succ]] at h1
      push_cast
      rwa [show d + n * ((k : ℤ) + 1) = n + (d + n * k) by ring]
  set k : ℕ := D + d.natAbs + 1
  obtain ⟨h1, h2⟩ := hk k
  rw [sub_zero] at h1 h2
  rw [(hD _ _ h1).2 (by
    have h1 : n * k ≤ -1 * (k : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega)] at h2
  exact pow_eq_zero_iff (by omega) |>.mp ((smul_eq_zero.mp h2.symm).resolve_right he0)

/-- In positive degrees divisible by the period the family is one on the Cartan subalgebra. -/
theorem map_cartan_of_pos {n : ℤ} (hd : (N : ℤ) ∣ n) (hn : 0 < n) (t : H) :
    F n (t : g) = t := by
  classical
  have hnH := hL.framed.mem_one_of_pos hF hd hn t
  obtain ⟨v, hv, hp⟩ := IsLoopPair.exists_mem_one hF hnH
  have hvH : v ∈ H := by
    obtain ⟨w, hsum, hw, hweight⟩ := hL.exists_weights hF (μ := 0)
      (fun k ↦ by rw [LinearMap.zero_apply, zero_smul]
                  exact congrArg Subtype.val (trivial_lie_zero H H k t)) hv hp
    rw [← hsum]
    refine sum_mem fun χ hχ ↦ ?_
    by_cases hz : χ = 0
    · have : w χ ∈ H.toLieSubmodule := by simpa [hz, rootSpace_zero_eq] using (hw χ).2
      exact this
    · exfalso
      have hne : genWeightSpace g χ ≠ ⊥ := fun hbot ↦ Finsupp.mem_support_iff.mp hχ
        (by simpa [rootSpace, hbot] using (hw χ).2)
      let β : H.root := ⟨⟨χ, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
      set b := (cartanEquivDual H).symm ((rootSystem H).root β)
      have hb : F 0 (b : g) = 0 := by
        suffices (⟨F 0 (b : g), hL.map_cartan hF b⟩ : H) = 0 from congrArg Subtype.val this
        refine (cartanEquivDual H).injective (LinearMap.ext fun s ↦ ?_)
        rw [map_zero, LinearMap.zero_apply]
        change killingForm K g (F 0 (b : g)) s = 0
        have hV := fun r : H ↦ hL.framed.le_zero r.2
        have e1 := hF.form_map (hV b) (y := (s : g)) (by rw [neg_zero]; exact hV s)
        have h1 : killingForm K g (b : g) (F 0 (s : g) - s) = 0 := by
          rw [killingForm_cartanEquivDual_symm _
            ⟨F 0 (s : g) - s, sub_mem (hL.map_cartan hF s) s.2⟩]
          exact hweight χ hχ s
        rw [map_sub] at h1
        rw [neg_zero] at e1
        linear_combination e1 - h1
      have hp0 : IsLoopPair V F 0 0 (-(b : g)) :=
        ⟨by simpa using hL.framed.le_zero b.2, by simpa using hb⟩
      have := hp0.form hF (n := 0) (by simpa using hp0)
      simp only [map_zero, map_neg, LinearMap.neg_apply, neg_neg] at this
      rw [killingForm_cartanEquivDual_symm] at this
      exact root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root β) this.symm
  have h0 := (hL.dual hF).eq_zero_of_pair hF.dual (n := -n) (by omega) (t := ⟨v, hvH⟩)
    (IsLoopPair.dual_iff.mpr hp)
  have hv0 : v = 0 := congrArg Subtype.val h0
  simpa [hv0] using hp.2

end IsLevelFrame

end LieAlgebra.BelavinDrinfeld

end
