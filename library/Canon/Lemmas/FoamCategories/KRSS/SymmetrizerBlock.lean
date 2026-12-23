import Canon.KnotsQuivers.SymmetrizerFamily
import Canon.Lemmas.FoamCategories.KRSS.KilledVariables
import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.Symmetrizer.ConeCalculus
import Canon.Lemmas.Soergel.Yified.ReducedFinite

/-!
# The symmetrizer on the first strands

Every member of a family of symmetrizers is homotopy equivalent to a complex that is finitely
generated on the right. The differences of the right actions of two variables of a complex that
kills all crossings from the right stay null-homotopic when variables are added.

## Main results

* `FoamCat.exists_htpyEquiv_isRightFinite`.
* `FoamCat.isNullHtpy_xr_sub_xr_extendTo`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers

variable {k : Type} [CommRing k] {n : ℕ}

/-- A twisted direct sum of finitely generated complexes is finitely generated. -/
theorem isRightFinite_twist {A B : BimoduleComplex k n} (hA : A.IsRightFinite)
    (hB : B.IsRightFinite) (φ : TwistMap A B) : (twist A B φ).IsRightFinite := by
  obtain ⟨GA, hGA, hgA⟩ := hA
  obtain ⟨GB, hGB, hgB⟩ := hB
  refine ⟨(twist.inl : A.carrier →ₗ[k] (twist A B φ).carrier) '' GA ∪
    (twist.inr : B.carrier →ₗ[k] (twist A B φ).carrier) '' GB, (hGA.image _).union (hGB.image _),
    fun P hP hx => eq_top_iff.mpr fun m _ => ?_⟩
  have h1 : P.comap (twist.inl : A.carrier →ₗ[k] (twist A B φ).carrier) = ⊤ :=
    hgA _ (fun g hg => hP (Or.inl ⟨g, hg, rfl⟩)) fun i v hv => by
      rw [Submodule.mem_comap, (twist.inl_isBimodHom (φ := φ)).xr]
      exact hx i _ hv
  have h2 : P.comap (twist.inr : B.carrier →ₗ[k] (twist A B φ).carrier) = ⊤ :=
    hgB _ (fun g hg => hP (Or.inr ⟨g, hg, rfl⟩)) fun i v hv => by
      rw [Submodule.mem_comap, (twist.inr_isBimodHom (φ := φ)).xr]
      exact hx i _ hv
  rw [← twist.inl_fst_add_inr_snd m]
  exact add_mem (h1.ge (Submodule.mem_top (x := twist.fst m)))
    (h2.ge (Submodule.mem_top (x := twist.snd m)))

/-- An extension by one variable of a finitely generated complex is finitely generated. -/
theorem isRightFinite_extend {M : BimoduleComplex k n} (hM : M.IsRightFinite) :
    M.extend.IsRightFinite := by
  obtain ⟨G, hG, hgen⟩ := hM
  refine ⟨(fun g => Finsupp.single 0 g) '' G, hG.image _, fun P hP hx => eq_top_iff.mpr ?_⟩
  have h0 : ∀ v : M.carrier, (Finsupp.single 0 v : ℕ →₀ M.carrier) ∈ P := fun v => by
    have h : P.comap (Finsupp.lsingle 0 : M.carrier →ₗ[k] (ℕ →₀ M.carrier)) = ⊤ := by
      refine hgen _ (fun g hg => hP ⟨g, hg, rfl⟩) fun i v hv => ?_
      have h := hx i.castSucc _ hv
      rw [extend_xr_castSucc] at h
      change Finsupp.mapRange.linearMap (M.xr i) (Finsupp.single 0 v : ℕ →₀ M.carrier) ∈ P at h
      rwa [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single] at h
    exact h.ge (Submodule.mem_top (x := v))
  have hm : ∀ (m : ℕ) (v : M.carrier), (Finsupp.single m v : ℕ →₀ M.carrier) ∈ P := fun m => by
    induction m with
    | zero => exact h0
    | succ m ih =>
      intro v
      have h := hx (Fin.last n) _ (ih v)
      rw [extend_xr_last] at h
      change mulVar (k := k) M.carrier (Finsupp.single m v) ∈ P at h
      rwa [mulVar_single] at h
  rintro (u : ℕ →₀ M.carrier) -
  induction u using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single m v => exact hm m v

/-- An extension to more variables of a finitely generated complex is finitely generated. -/
theorem isRightFinite_extendTo {l : ℕ} {M : BimoduleComplex k l} (hM : M.IsRightFinite) {N : ℕ}
    (hN : l ≤ N) : (M.extendTo N).IsRightFinite := by
  induction N, hN using Nat.le_induction with
  | base => rwa [extendTo_self]
  | succ N hN ih =>
    rw [extendTo_succ M hN]
    exact isRightFinite_extend ih

/-- Each member of a family of symmetrizers is homotopy equivalent to a complex that is finitely
generated on the right. -/
theorem exists_htpyEquiv_isRightFinite {K : (l : ℕ) → BimoduleComplex k l}
    (hK : IsSymmetrizerFamily K) :
    ∀ l : ℕ, 1 ≤ l → ∃ X : BimoduleComplex k l, HtpyEquiv (K l) X ∧ X.IsRightFinite
  | 1, _ => ⟨_, hK.1, isRightFinite_regular⟩
  | m + 2, _ => by
    obtain ⟨X, e, hX⟩ := exists_htpyEquiv_isRightFinite hK (m + 1) (by omega)
    have hw : ∀ b, HtpyEquiv
        ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) b)).tensor (K (m + 1)).extend)
        ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) b)).tensor X.extend) := fun b =>
      (HtpyEquiv.refl _).tensor e.extend
    obtain ⟨φ, hφ⟩ := IsCone.congr (hK.2.2 (m + 1) (by omega)) ((hw false).shift 2 0) (hw true)
    have hfin : ∀ b, ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) b)).tensor
        X.extend).IsRightFinite := fun b =>
      (isRightFinite_rouquierEH _).tensor (isRightFinite_extend hX)
    refine ⟨_, ?_, (isRightFinite_twist (((hfin false).shift 2 0).shift 0 (-1)) (hfin true) φ).shift
      (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ)⟩
    exact ((HtpyEquiv.shift_shift _ _ _ _ _ (add_neg_cancel _) (neg_add_cancel _)).trans
      (HtpyEquiv.shift_zero _)).symm.trans (hφ.shift _ _)

/-- The difference of the right actions of two variables of the first block of an extension of a
complex that kills all crossings from the right is null-homotopic. -/
theorem isNullHtpy_xr_sub_xr_extendTo {l : ℕ} {K : BimoduleComplex k l}
    (hK : ∀ i : Fin (l - 1), Contractible (K.tensor (soergel k l i))) {N : ℕ} (hN : l ≤ N)
    (i j : Fin N) (hi : i.val < l) (hj : j.val < l) :
    IsNullHtpy (K.extendTo N) (K.extendTo N) 2 0
      ((K.extendTo N).xr i - (K.extendTo N).xr j) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [extendTo_self]
    have h0 : IsNullHtpy K K 2 0 (0 : Module.End k K.carrier) :=
      ⟨0, IsBimodHom.zero K K 2 _, fun m => by simp⟩
    suffices h : ∀ a : Fin l, IsNullHtpy K K 2 0 (K.xr ⟨0, by omega⟩ - K.xr a) by
      have h' := (h i).neg.add (h j)
      rwa [show -(K.xr ⟨0, by omega⟩ - K.xr i) + (K.xr ⟨0, by omega⟩ - K.xr j) =
        K.xr i - K.xr j by abel] at h'
    rintro ⟨a, ha⟩
    induction a with
    | zero => rwa [sub_self]
    | succ a ih =>
      have h := (ih (by omega)).add (isNullHtpy_xr_lo_sub_xr_hi ⟨a, by omega⟩ (hK _))
      rwa [show (lo l ⟨a, by omega⟩) = ⟨a, by omega⟩ from rfl,
        show (Soergel.hi l ⟨a, by omega⟩) = ⟨a + 1, ha⟩ from rfl, sub_add_sub_cancel] at h
  | succ N hN ih =>
    rw [extendTo_succ K hN]
    obtain ⟨i, rfl⟩ : ∃ i' : Fin N, i'.castSucc = i := ⟨⟨i.val, by omega⟩, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j' : Fin N, j'.castSucc = j := ⟨⟨j.val, by omega⟩, rfl⟩
    obtain ⟨h, hh, heq⟩ := ih i j hi hj
    refine ⟨Finsupp.mapRange.linearMap h, hh.extend, fun u => ?_⟩
    rw [extend_xr_castSucc, extend_xr_castSucc]
    exact Finsupp.ext fun m => heq ((show ℕ →₀ (K.extendTo N).carrier from u) m)

end FoamCat
