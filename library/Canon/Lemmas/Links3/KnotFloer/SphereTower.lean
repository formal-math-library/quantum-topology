/-
The numbers Vₛ and the towers of complexes over the three-sphere, in both versions.
-/
import Canon.Lemmas.KnotFloer.PlusCone.TowerLift
import Canon.Lemmas.Links3.KnotFloer.LaurentTower
import Canon.Published3.KnotFloer.TowerMap

/-!
# Towers in knot Floer homology

* `Published3.Links.hasTowerHomology_of_isSphereSeq`: a complex with a representing family of cycles
  over the class of the sphere has the homology `T⁺`.
* `Published3.Links.knotV_eq_vee`: the two versions of the numbers `Vₛ` agree.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
  KnotFloer.PlusCone FurtherTheory.SurgeryCone Polynomial
open scoped Polynomial LaurentPolynomial

noncomputable section

namespace Published3.Links

open LaurentTower

variable {R : Type*} [CommRing R]

/-- The exponent of a map of towers is unique. -/
theorem isTowerPower_unique [Nontrivial R] {V W : Type*} [AddCommGroup V] [Module R[X] V]
    [AddCommGroup W] [Module R[X] W] {f : V →ₗ[R[X]] W} {n n' : ℕ} (h : IsTowerPower f n)
    (h' : IsTowerPower f n') : n = n' := by
  suffices ∀ {n n' : ℕ}, IsTowerPower f n → IsTowerPower f n' → n' ≤ n from
    le_antisymm (this h' h) (this h h')
  clear h h' n n'
  rintro n n' ⟨e, e', h⟩ ⟨d, d', h'⟩
  by_contra hlt
  obtain ⟨u, hu⟩ := d.surjective (e (cls (-n)))
  have h1 : (X ^ (n + 1) : R[X]) • u = 0 := d.injective <| by
    rw [map_smul, hu, ← map_smul, X_pow_smul_cls, cls_eq_zero (by push_cast; omega),
      map_zero, map_zero]
  have h2 : f (e (cls (-n))) = 0 := by
    rw [← hu, h', show n' = (n' - (n + 1)) + (n + 1) by omega, pow_add, mul_smul, h1, smul_zero,
      map_zero]
    rfl
  rw [h, X_pow_smul_cls, neg_add_cancel, ZeroMemClass.coe_eq_zero,
    LinearEquiv.map_eq_zero_iff] at h2
  exact cls_zero_ne_zero h2

/-- The elements of degree `k` of the tower with the bottom in degree `d`, in its basis. -/
theorem mem_piece_iff {E : Module.AEval' (lowering below) ≃ₗ[(ZMod 2)[X]] PlusTower (ZMod 2)}
    (hE : ∀ v, E (Module.AEval'.of _ v) =
      v.sum fun n c => c • (cls (-n) : PlusTower (ZMod 2))) (d k : ℚ)
    (v : ℕ →₀ ZMod 2) : E (Module.AEval'.of _ v) ∈ PlusTower.piece d k ↔
      v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {n : ℕ | d + 2 * n = k} := by
  constructor
  · have key : ∀ t ∈ (PlusTower.piece d k : AddSubgroup (PlusTower (ZMod 2))),
        (Module.AEval'.of _).symm (E.symm t) ∈
          Finsupp.supported (ZMod 2) (ZMod 2) {n : ℕ | d + 2 * n = k} := fun t ht => by
      induction ht using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨m, r, hm, rfl⟩ := hx
        rw [← smul_cls]
        rcases lt_or_ge 0 m with h | h
        · simp [cls_eq_zero h]
        · have e : E (Module.AEval'.of _ (Finsupp.single m.natAbs r)) = r • cls m := by
            rw [hE, Finsupp.sum_single_index (by simp), show -(m.natAbs : ℤ) = m by omega]
          rw [← e, E.symm_apply_apply, LinearEquiv.symm_apply_apply]
          refine Finsupp.single_mem_supported _ _ ?_
          have hm' : (m.natAbs : ℚ) = -m := by rw [Nat.cast_natAbs, abs_of_nonpos h, Int.cast_neg]
          rw [Set.mem_ofPred_eq, hm', hm]
          ring
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
      | neg x _ hx => rw [map_neg, map_neg]; exact neg_mem hx
    intro h
    simpa using key _ h
  · intro h
    rw [hE]
    refine sum_mem fun n hn => AddSubgroup.subset_closure ⟨-n, v n, ?_, smul_cls _ _⟩
    have : d + 2 * (n : ℚ) = k := h hn
    rw [← this]
    push_cast
    ring

/-- **The homology of a tower over the sphere is `T⁺`**, with its bottom in degree zero. -/
theorem hasTowerHomology_of_isSphereSeq {B : Type*} {T : Tower B} {b : ℤ → B →₀ ZMod 2}
    (hb : T.IsSphereSeq b) : HasTowerHomology T.U T.d T.gr 0 0 := by
  have h : Commute T.U T.d := LinearMap.ext T.U_d
  have hU : ∀ n : ℕ, T.U (b n) - (below n).elim 0 (fun n : ℕ => b n) ∈ LinearMap.range T.d := by
    intro n
    suffices T.U (b n) = (below n).elim 0 fun n : ℕ => b n by
      rw [this, sub_self]
      exact zero_mem _
    cases n with
    | zero => exact (hb.U_eq (-1)).trans (hb.eq_zero _ (by simp))
    | succ n => exact_mod_cast hb.U_eq n
  have hind : ∀ k, ∀ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {n : ℕ | 2 * (n : ℤ) = k},
      Finsupp.linearCombination (ZMod 2) (fun n : ℕ => b n) a ∈ LinearMap.range T.d → a = 0 := by
    intro k a ha hab
    by_contra hne
    obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.2 hne
    have hk : 2 * (n : ℤ) = k := ha hn
    obtain rfl : a = Finsupp.single n 1 := by
      refine Finsupp.ext fun m => ?_
      rcases eq_or_ne m n with rfl | hm
      · rw [Finsupp.single_eq_same]
        exact Fin.eq_one_of_ne_zero _ (Finsupp.mem_support_iff.1 hn)
      · rw [Finsupp.single_eq_of_ne hm]
        by_contra h0
        have : 2 * (m : ℤ) = k := ha (Finsupp.mem_support_iff.2 h0)
        omega
    simp only [Finsupp.linearCombination_single, one_smul] at hab
    exact hb.notMem_range n (by simp) hab
  have hspan : ∀ k, ∀ v ∈ T.deg k, T.d v = 0 →
      ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {n : ℕ | 2 * (n : ℤ) = k},
        v - Finsupp.linearCombination (ZMod 2) (fun n : ℕ => b n) a ∈ LinearMap.range T.d := by
    intro k v hv hd
    rcases hb.span k v hv hd with h0 | ⟨m, hm, h0⟩
    · exact ⟨0, zero_mem _, by simpa using h0⟩
    rcases lt_or_ge m 0 with hneg | hpos
    · rw [hb.eq_zero m hneg, sub_zero] at h0
      exact ⟨0, zero_mem _, by simpa using h0⟩
    lift m to ℕ using hpos
    exact ⟨Finsupp.single m 1, Finsupp.single_mem_supported _ _ hm.symm, by simpa using h0⟩
  obtain ⟨E, hE⟩ := exists_lowering_equiv
  obtain ⟨Φ, -, hΦ⟩ := exists_equiv_lowering h T.d_hom below (fun n => 2 * n) (fun n => b n)
    (fun n => hb.d_eq n) (fun n => hb.mem_deg n) hU hind hspan
  refine ⟨Φ.trans E, fun q c => ?_⟩
  have h1 := mem_piece_iff hE 0 q ((Module.AEval'.of (lowering below)).symm (Φ c))
  rw [LinearEquiv.apply_symm_apply] at h1
  refine Iff.trans ?_ h1.symm
  simp only [add_zero, zero_add]
  by_cases hq : ∃ k : ℤ, (k : ℚ) = q
  · obtain ⟨k, rfl⟩ := hq
    have h2 : {n : ℕ | 2 * (n : ℚ) = k} = {n : ℕ | 2 * (n : ℤ) = k} := Set.ext fun n => by
      rw [Set.mem_ofPred_eq]
      exact_mod_cast Iff.rfl
    simp only [Int.cast_inj, iSup_iSup_eq_left]
    rw [h2]
    exact hΦ k c
  · have h2 : {n : ℕ | 2 * (n : ℚ) = q} = ∅ := Set.eq_empty_of_forall_notMem fun n hn =>
      hq ⟨2 * n, by exact_mod_cast hn⟩
    have h3 : ∀ k : ℤ, (k : ℚ) ≠ q := fun k hk => hq ⟨k, hk⟩
    simp [h2, h3]

variable {G : Type*} {C : KnotComplex G}

/-- On the towers, `vₛ` is multiplication by the power of `U` with exponent
`KnotFloer.PlusCone.vee`. -/
theorem isTowerPower_vee (hcol : HasSphereColumn C) (s : ℤ) :
    IsTowerPower (verticalHomologyMap C s) (vee C s).toNat := by
  have hv := vee_nonneg hcol s
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb s
  have hA : IsTowerFamily (aTower C s) t (-vee C s) :=
    { mem_deg := ht.mem_deg
      d_eq := ht.d_eq
      U_eq := ht.U_eq
      mem_range_iff := fun k => ⟨fun h => by
          by_contra hle
          exact (ht.isLeast_vee hb).1 (ht.mem_range_of_le (by omega) h), fun h => by
          by_contra hn
          exact absurd ((ht.isLeast_vee hb).2 hn) (by omega)⟩
      span_high := by
        obtain ⟨K, hK⟩ := exists_degreeBound C
        exact ⟨K + 2 * max 0 s, fun e he z hz hd => ht.span_high hb hK he hz hd⟩ }
  have hB : IsTowerFamily (columnTower C) b 0 :=
    { mem_deg := hb.mem_deg
      d_eq := hb.d_eq
      U_eq := hb.U_eq
      mem_range_iff := fun k => ⟨fun h => by
          by_contra hle
          exact hb.notMem_range k (by omega) h, fun h => by
          rw [hb.eq_zero k h]
          exact zero_mem _⟩
      span_high := ⟨0, fun e _ z hz hd => hb.span e z hz hd⟩ }
  have hcA : Commute (aComplex C s).U (aComplex C s).differential :=
    (aComplex C s).U_comp_differential
  have hcB : Commute (bComplex C).U (bComplex C).differential := (bComplex C).U_comp_differential
  obtain ⟨e, he⟩ : ∃ e : PlusTower (ZMod 2) ≃ₗ[(ZMod 2)[X]]
      towerPart (ZMod 2) (polynomialHomology (aComplex C s).U (aComplex C s).differential),
      ∀ n : ℤ, (e (cls n) :
        polynomialHomology (aComplex C s).U (aComplex C s).differential) =
          cycleClass hcA (t (-vee C s - n)) (ht.d_eq _) := hA.exists_equiv hcA
  obtain ⟨e', he'⟩ : ∃ e : PlusTower (ZMod 2) ≃ₗ[(ZMod 2)[X]]
      towerPart (ZMod 2) (polynomialHomology (bComplex C).U (bComplex C).differential),
      ∀ n : ℤ, (e (cls n) :
        polynomialHomology (bComplex C).U (bComplex C).differential) =
          cycleClass hcB (b (0 - n)) (hb.d_eq _) := hB.exists_equiv hcB
  refine ⟨e, e', LaurentTower.induction (by simp) (fun x y hx hy => ?_) fun n => ?_⟩
  · rw [smul_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, hx, hy]
  · rw [X_pow_smul_cls, he, he']
    have h1 : verticalHomologyMap C s (cycleClass hcA (t (-vee C s - n)) (ht.d_eq _)) =
      cycleClass hcB ((verticalMap C s).1 (t (-vee C s - n)))
        (by rw [ht.map_v]; exact hb.d_eq _) := rfl
    rw [h1]
    refine cycleClass_eq hcB ?_
    rw [ht.map_v, show 0 - (n + ((vee C s).toNat : ℤ)) = -vee C s - n by omega, sub_self]
    exact zero_mem _

/-- **The two versions of the number `Vₛ` agree** for a knot complex over the three-sphere. -/
theorem knotV_eq_vee (hcol : HasSphereColumn C) (s : ℤ) : (knotV C s : ℤ) = vee C s := by
  have h := isTowerPower_vee hcol s
  have e : {n | IsTowerPower (verticalHomologyMap C s) n} = {(vee C s).toNat} :=
    Set.Subset.antisymm (fun n hn => isTowerPower_unique hn h) (Set.singleton_subset_iff.2 h)
  rw [knotV, e, csInf_singleton, Int.toNat_of_nonneg (vee_nonneg hcol s)]

end Published3.Links
