import Canon.Bridge.Proofs.Subfactor.ModelAlgebra
import Canon.Lemmas.Links.Proofs.Subfactor.ExtremeTrace

/-!
# The second row of relative commutants of a strongly amenable subfactor

Let `N ⊆ M` be an amenable subfactor of hyperfinite factors. If the trace is an extreme tracial
state of the row `N′ ∩ M_k`, then it is one of the row `M′ ∩ M_k`: the relative commutants of a
tunnel are dense in `M` after a change by unitaries, and they are the algebras `M′ ∩ M_k` with
the order of products reversed.

## Main results

* `Published.Links.SubfactorIsStronglyAmenable.isExtremeTracialState_oddRow`
-/

noncomputable section

open scoped ComplexOrder

universe u

namespace Published.Links.SubfactorIsStronglyAmenable

open Canon Canon.FiniteVonNeumannAlgebra Canon.Subfactor Canon.Subfactor.PopaClassification

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {N : Canon.Subfactor M}

/-- In index `1` the algebras `M′ ∩ M_k` and `N′ ∩ M_k` are equal, so an extreme trace on the row
`N′ ∩ M_k` is one on the row `M′ ∩ M_k`. -/
theorem isExtremeTracialState_oddRow_of_index_eq_one (T : N.JonesTower) (h1 : N.index = 1)
    (hext : IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      fun k => T.commutantTr (Nat.zero_le k)) :
    IsExtremeTracialState (A := T.oddRow) (fun k => T.commutantIncl (Nat.le_add_left 1 k))
      fun k => T.commutantTr (Nat.le_add_left 1 k) := by
  have hsurj : Function.Surjective (T.incl 0) := fun y => by
    obtain ⟨m, rfl⟩ := EquivLike.surjective T.iso₁ y
    exact ⟨T.iso₀ ⟨m, (index_eq_one_iff N).1 h1 m⟩, T.incl_iso₀ _⟩
  have hmem : ∀ k (x : T.obj (k + 1)), x ∈ T.higherRelativeCommutant (Nat.zero_le (k + 1)) ↔
      x ∈ T.higherRelativeCommutant (Nat.le_add_left 1 k) := fun k x => by
    have hincl : ∀ a, T.inclLE (Nat.zero_le (k + 1)) a =
        T.inclLE (Nat.le_add_left 1 k) (T.incl 0 a) := fun a => by
      rw [← T.inclLE_trans (Nat.zero_le 1) (Nat.le_add_left 1 k), T.inclLE_succ le_rfl,
        T.inclLE_self]
      rfl
    rw [T.mem_higherRelativeCommutant_iff, T.mem_higherRelativeCommutant_iff, hsurj.forall]
    simp only [hincl]
  let j : ∀ k, T.evenRow k →ₗ[ℂ] T.oddRow k := fun k =>
    ((T.incl k).toAlgHom.toLinearMap.comp
      (T.higherRelativeCommutant (Nat.zero_le k)).toSubalgebra.val.toLinearMap).codRestrict
        (T.higherRelativeCommutant (Nat.le_add_left 1 k)).toSubalgebra.toSubmodule fun X =>
          (hmem k _).1 (T.incl_mem_higherRelativeCommutant _ X.2)
  have hj : ∀ φ, IsTracialStateOnTower (A := T.oddRow)
      (fun k => T.commutantIncl (Nat.le_add_left 1 k)) φ → IsTracialStateOnTower (A := T.evenRow)
        (fun k => T.commutantIncl (Nat.zero_le k)) fun k => (φ k).comp (j k) := fun φ hφ =>
    ⟨fun k X => hφ.1 k (j k X), fun k => ?_, fun k X Y => ?_, fun k X => ?_⟩
  · refine isExtremeTracialState_iff.2 ⟨⟨fun k X => T.tr_incl (k + 1) X, fun k => tr_one,
      fun k X Y => tr_mul_comm X.1 Y.1, fun k X => tr_star_mul_self_nonneg X.1⟩,
      fun ψ χ hψ hχ t h0 h1 heq => ?_⟩
    have key := (isExtremeTracialState_iff.1 hext).2 _ _ (hj ψ hψ) (hj χ hχ) t h0 h1 fun k X =>
      (T.tr_incl k X).symm.trans (heq k (j k X))
    funext k
    ext X
    exact (hψ.1 k X).symm.trans
      (LinearMap.congr_fun (congrFun key (k + 1)) ⟨X, (hmem k X).2 X.2⟩)
  · refine (congrArg (φ k) (Subtype.ext ?_)).trans (hφ.2.1 k)
    exact map_one (T.incl k)
  · refine ((congrArg (φ k) (Subtype.ext ?_)).trans (hφ.2.2.1 k (j k X) (j k Y))).trans
      (congrArg (φ k) (Subtype.ext ?_))
    · exact map_mul (T.incl k) X.1 Y.1
    · exact (map_mul (T.incl k) Y.1 X.1).symm
  · refine (hφ.2.2.2 k (j k X)).trans_eq (congrArg (φ k) (Subtype.ext ?_))
    change star (T.incl k X) * T.incl k X = T.incl k (star X.1 * X.1)
    rw [map_mul, map_star]

/-- **The second row of a strongly amenable subfactor.** If the trace of an amenable subfactor of
hyperfinite factors is an extreme tracial state of the row `N′ ∩ M_k`, it is one of the row
`M′ ∩ M_k`. -/
theorem isExtremeTracialState_oddRow (hM : IsHyperfinite M) (hN : IsHyperfinite N)
    (T : N.JonesTower) (hnorm : T.principalGraph.graphNorm ^ 2 = N.index)
    (hext : IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      fun k => T.commutantTr (Nat.zero_le k)) :
    IsExtremeTracialState (A := T.oddRow) (fun k => T.commutantIncl (Nat.le_add_left 1 k))
      fun k => T.commutantTr (Nat.le_add_left 1 k) := by
  by_cases h1 : N.index = 1
  · exact isExtremeTracialState_oddRow_of_index_eq_one T h1 hext
  have hf := T.hasFiniteIndex
  obtain ⟨S, e, lam, h, rfl⟩ := exists_isAmenableTunnel_of_extreme N hM hN hf T hnorm hext h1
  obtain ⟨f, hfi, hf1, hfm, hfs, hft, hfc, hfr, -⟩ :=
    h.toIsTunnel.exists_regionMap hf (IsAmenable.isExtremal ⟨hf, T, hnorm⟩) T
  obtain ⟨n, U, hn, hU, hstab, hdense⟩ := h.exists_generating hM
  have hA : Monotone fun m => relComm S 0 m := fun a b hab =>
    relComm_le_relComm h.antitone le_rfl hab
  -- the element of the tunnel that corresponds to one of the row
  have hrow : ∀ k (X : T.oddRow k), ∃ a : relComm S 0 k, f k a = T.toUnion (k + 1) X :=
    fun k X => by
      obtain ⟨a, -, ha⟩ := (hfr k 0 k (Nat.zero_le k) le_rfl).superset
        ((T.toUnion_mem_commutantRegion_iff (Nat.le_add_left 1 k)).2 X.2)
      exact ⟨a, ha⟩
  choose r hr using hrow
  let ρ : ∀ k, T.oddRow k →ₗ[ℂ] relComm S 0 k := fun k =>
    { toFun := r k
      map_add' := fun X Y => hfi k (by rw [map_add, hr, hr, hr, AddMemClass.coe_add, map_add])
      map_smul' := fun c X => hfi k (by
        rw [map_smul, hr, hr, SetLike.val_smul, map_smul, RingHom.id_apply]) }
  let π : ∀ k, T.oddRow k →ₗ[ℂ] M := fun k =>
    ((LinearMap.mulLeft ℂ (star (U k))).comp (LinearMap.mulRight ℂ (U k))).comp
      ((relComm S 0 k).toSubalgebra.val.toLinearMap.comp (ρ k))
  have hπ : ∀ k X, π k X = star (U k) * (r k X * U k) := fun k X => rfl
  have hr' : ∀ k (X : T.oddRow k) (a : relComm S 0 k), f k a = T.toUnion (k + 1) X → r k X = a :=
    fun k X a ha => hfi k ((hr k X).trans ha.symm)
  have hu := fun k => Unitary.mul_star_self_of_mem (hU k).2
  have htr : (fun k => T.commutantTr (Nat.le_add_left 1 k)) = fun k => (tr (M := M)).comp (π k) :=
    funext fun k => LinearMap.ext fun X => by
      change tr (X : T.obj (k + 1)) = tr (π k X)
      rw [hπ, tr_mul_comm, mul_assoc, hu, mul_one, ← hft, hr, T.unionTr_toUnion]
  rw [htr]
  refine isExtremeTracialState_of_dense (A := T.oddRow) _ π (fun k => ?_) (fun k X Y => ?_)
    (fun k X => ?_) (fun k X => ?_) fun x ε hε => ?_
  · rw [hπ, hr' k 1 1 (by rw [hf1, OneMemClass.coe_one, map_one]), OneMemClass.coe_one, one_mul,
      Unitary.star_mul_self_of_mem (hU k).2]
  · rw [hπ, hπ, hπ, hr' k (X * Y) (r k Y * r k X)
      (by rw [hfm, hr, hr, MulMemClass.coe_mul, map_mul]), MulMemClass.coe_mul]
    simp only [mul_assoc, ← mul_assoc (U k) (star (U k)), hu, one_mul]
  · rw [hπ, hπ, hr' k (star X) (star (r k X)) (by rw [hfs, hr, StarMemClass.coe_star, map_star]),
      StarMemClass.coe_star, star_mul, star_mul, star_star, mul_assoc]
  · have hmem := hA k.le_succ (r k X).2
    rw [hπ, hπ, hr' (k + 1) _ ⟨_, hmem⟩ ((hfc k (r k X) ⟨_, hmem⟩ rfl).trans
      ((hr k X).trans (T.toUnion_incl (k + 1) X).symm)), ← mul_assoc, ← mul_assoc]
    exact hstab k _ (hA hn.le_apply (r k X).2)
  · obtain ⟨k, a, ha, hlt⟩ := hdense x ε hε
    -- moving by a later unitary changes nothing
    have hlater : ∀ l, k ≤ l → star (U l) * a * U l = star (U k) * a * U k := fun l hkl => by
      induction l, hkl using Nat.le_induction with
      | base => rfl
      | succ l hkl ih => exact (hstab l a (hA (hn.monotone hkl) ha)).trans ih
    obtain ⟨X, hX, hXa⟩ := (T.mem_commutantRegion (Nat.le_add_left 1 (n k))).1
      ((hfr (n k) 0 (n k) (Nat.zero_le _) le_rfl).subset ⟨⟨a, ha⟩, ha, rfl⟩)
    refine ⟨n k, ⟨X, hX⟩, ?_⟩
    rwa [hπ, hr' (n k) ⟨X, hX⟩ ⟨a, ha⟩ hXa.symm, ← mul_assoc, hlater _ hn.le_apply, norm_toL2]

end Published.Links.SubfactorIsStronglyAmenable
