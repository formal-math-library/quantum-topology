/-
Highest weight states of the exterior algebra model of webs.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.Exists
import Canon.Lemmas.FoamCategories.SkewHowe.WeightFamilies
import Canon.Lemmas.WebCategory.CKM.ModelDescent
import Canon.Lemmas.WebCategory.CKM.ModelWebs

/-!
# Skew Howe duality detects every module with bounded weights

The states of the exterior algebra model at the bounded weights form a module with bounded
weights, and at a dominant weight the state of the initial subsets is a highest weight vector. So
a combination of words whose ladders vanish in the spider kills every module with bounded weights.

* `FoamCat.weightStateMap`: the operator of a morphism of webs between states of weights.
* `FoamCat.highState`: the state of the initial subsets.
* `FoamCat.letterEval_eq_zero_of_ladderRep`: the consequence.
-/

open CategoryTheory PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs Skein Skein.CKM
  Skein.PlanarWebSignature Skein.PlanarWebCategory

noncomputable section

namespace FoamCat

variable {m : ℕ} {n : ℕ}

/-- The indeterminate of `ℚ(q)` is not a root of unity. -/
theorem indeterminate_pow_ne_one (j : ℕ) (hj : j ≠ 0) : Udot.indeterminate ^ j ≠ 1 := by
  intro h
  have h1 : Udot.indeterminate ^ (j : ℤ) = 1 := by rw [zpow_natCast, h]
  have := ratFuncX_zpow_eq_one (j : ℤ) h1
  omega

/-- The quantum integers of `ℚ(q)` are regular. -/
theorem indeterminate_qInt_regular (j : ℕ) :
    IsSMulRegular (RatFunc ℚ) (qInt Udot.indeterminate ((j : ℤ) + 1)) :=
  (isUnit_iff_ne_zero.2 (qInt_ne_zero _ (fun i hi => ratFuncX_zpow_eq_one i hi)
    (by omega))).isSMulRegular _

variable (n) in
/-- The combinations of states of a weight. -/
abbrev WeightStates (ν : Fin m → ℤ) : Type :=
  Finsupp.supported (RatFunc ℚ) (RatFunc ℚ)
    ((model n Udot.indeterminate).states (weightObj n ν).word)

/-- The states of a weight are finitely many. -/
theorem finite_states (ν : Fin m → ℤ) :
    ((model n (Udot.indeterminate)).states (weightObj n ν).word).Finite :=
  (List.finite_length_eq (Finset (Fin n)) _).subset fun _ hs =>
    (model n Udot.indeterminate).length_eq hs

/-- The span of the states of one weight is finite dimensional. -/
instance (ν : Fin m → ℤ) : FiniteDimensional (RatFunc ℚ) (WeightStates n ν) :=
  have := (finite_states (n := n) ν).to_subtype
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm

/-- A morphism of webs sends states to combinations of states. -/
theorem modelHom_mem {ν μ : Fin m → ℤ} (f : weightObj n ν ⟶ weightObj n μ)
    (z : WeightStates n ν) :
    modelHom Udot.indeterminate indeterminate_qInt_regular f z ∈
      Finsupp.supported (RatFunc ℚ) (RatFunc ℚ)
        ((model n Udot.indeterminate).states (weightObj n μ).word) := by
  obtain ⟨d, hd, rfl⟩ := Hom₂.exists_mk f
  exact (model n Udot.indeterminate).stateOp_mem hd z.2

/-- The operator of a morphism of webs between the states of two weights. -/
def weightStateMap {ν μ : Fin m → ℤ} :
    (weightObj n ν ⟶ weightObj n μ) →ₗ[RatFunc ℚ]
      WeightStates n ν →ₗ[RatFunc ℚ] WeightStates n μ where
  toFun f := (modelHom Udot.indeterminate indeterminate_qInt_regular f).codRestrict _
    (modelHom_mem f)
  map_add' f f' := LinearMap.ext fun z => Subtype.ext (by simp)
  map_smul' c f := LinearMap.ext fun z => Subtype.ext (by simp)

/-- The operator of a morphism given by a combination of webs. -/
theorem weightStateMap_homMk {ν μ : Fin m → ℤ} (d : (signature n).Diagram (RatFunc ℚ))
    (hd : d ∈ webSpan (RatFunc ℚ) (weightObj n ν).word (weightObj n μ).word)
    (z : WeightStates n ν) :
    (weightStateMap (homMk d hd : weightObj n ν ⟶ weightObj n μ) z :
      List (Finset (Fin n)) →₀ RatFunc ℚ) =
      modelOp Udot.indeterminate d z :=
  rfl

/-- The operator of a composite. -/
theorem weightStateMap_comp {ν μ ξ : Fin m → ℤ} (f : weightObj n ν ⟶ weightObj n μ)
    (f' : weightObj n μ ⟶ weightObj n ξ) (z : WeightStates n ν) :
    weightStateMap (f ≫ f') z = weightStateMap f' (weightStateMap f z) := by
  obtain ⟨d, hd, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨d', hd', rfl⟩ := Hom₂.exists_mk f'
  exact Subtype.ext (modelOp_mul _ d d' _)

/-- The operator of the identity. -/
theorem weightStateMap_id (ν : Fin m → ℤ) (z : WeightStates n ν) :
    weightStateMap (𝟙 (weightObj n ν)) z = z := by
  refine Subtype.ext ?_
  show modelOp Udot.indeterminate (1 : (signature n).Diagram (RatFunc ℚ)) z.1 = z.1
  rw [modelOp, stateOp_one, LinearMap.id_apply]

variable (n) in
/-- The operator of a letter on states. -/
def stateRung (e : ℤˣ) (i : Fin (m - 1)) (ν μ : Fin m → ℤ) (h : ν + signedRoot e i = μ) :
    WeightStates n ν →ₗ[RatFunc ℚ] WeightStates n μ :=
  weightStateMap (ladderRung n e i ν μ h)

/-- A letter at an unbounded weight kills all states. -/
theorem stateRung_eq_zero (e : ℤˣ) (i : Fin (m - 1)) (ν μ : Fin m → ℤ)
    (h : ν + signedRoot e i = μ) (hb : ¬ (IsBounded n ν ∧ IsBounded n μ)) :
    stateRung n e i ν μ h = 0 := by
  rw [stateRung, ladderRung, ladderPower, dif_neg hb, map_zero]

/-- The states form a module with bounded weights. -/
theorem isBoundedModule_states :
    IsBoundedModule n Udot.indeterminate (familyOp n (stateRung (m := m) n) 1)
      (familyOp n (stateRung n) (-1))
      (familyTorus (RatFunc ℚ) n (fun ν => WeightStates n ν) Udot.indeterminate)
      (familyWeight (RatFunc ℚ) n fun ν => WeightStates n ν) := by
  refine isBoundedModule_family stateRung_eq_zero indeterminate_pow_ne_one
    (fun i ν μ μ' h₁ h₁' h₂ h₂' x hν => ?_) fun i j hij ν μ μ' ξ h₁ h₁' h₂ h₂' x hν => ?_
  · have key := congrArg (fun F => weightStateMap F x)
      (sub_eq_iff_eq_add.1 (ladderRung_commutator n hν i h₁ h₁' h₂ h₂'))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, weightStateMap_id,
      weightStateMap_comp] at key
    exact sub_eq_iff_eq_add.2 key
  · rw [stateRung, stateRung, stateRung, stateRung, ← weightStateMap_comp, ← weightStateMap_comp]
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [ladderRung_commute_of_lt n hν hlt (e := 1) (e' := -1) (fun _ => rfl) h₂ h₂' h₁ h₁']
    · rw [ladderRung_commute_of_lt n hν hlt (e := -1) (e' := 1) (fun _ => rfl) h₁ h₁' h₂ h₂']

/-- The first `a` letters. -/
def topSubset (n a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => (j : ℕ) < a

/-- The first `a` letters are `a` in number. -/
theorem card_topSubset {a : ℕ} (ha : a ≤ n) : (topSubset n a).card = a := by
  rw [topSubset, Fin.card_filter_val_lt, min_eq_right ha]

/-- The first letters increase with their number. -/
theorem topSubset_mono {a b : ℕ} (h : b ≤ a) : topSubset n b ⊆ topSubset n a := fun j hj => by
  simp only [topSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

/-- The state of the first letters on every strand of a list of labels. -/
def highWord (n : ℕ) (l : List ℕ) : List (Finset (Fin n)) :=
  (l.map fun a => strandState n a (topSubset n a)).flatten

/-- The state of the first letters is a state. -/
theorem highWord_mem {l : List ℕ} (hl : ∀ a ∈ l, a ≤ n) :
    highWord n l ∈ (model n Udot.indeterminate).states (labelWord n l) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    simp only [highWord, labelWord, List.map_cons, List.flatten_cons]
    refine List.rel_append ?_ (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
    unfold strandState strand
    split_ifs
    · exact List.Forall₂.cons (card_topSubset (hl a List.mem_cons_self)) List.Forall₂.nil
    · exact List.Forall₂.nil

/-- The state of the first letters of a concatenation. -/
theorem highWord_append (l l' : List ℕ) : highWord n (l ++ l') = highWord n l ++ highWord n l' := by
  simp [highWord]

/-- The labels of a bounded weight are at most `n`. -/
theorem labels_le {ν : Fin m → ℤ} (hν : IsBounded n ν) : ∀ a ∈ labels ν, a ≤ n := by
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
  have := hν j
  omega

/-- The state of the first letters at a bounded weight. -/
def highState {ν : Fin m → ℤ} (hν : IsBounded n ν) : WeightStates n ν :=
  ⟨Finsupp.single (highWord n (labels ν)) 1,
    Finsupp.single_mem_supported _ _ (highWord_mem (labels_le hν))⟩

/-- A raising rung kills nested first letters. -/
theorem rungE_bas_of_subset {S T : Finset (Fin n)} (h : T ⊆ S) :
    ExteriorWebs.rungE Udot.indeterminate 1
      ((bas S : Finset (Fin n) →₀ RatFunc ℚ) ⊗ₜ[RatFunc ℚ] bas T) = 0 := by
  rw [ExteriorWebs.rungE, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    split_bas, splitBas, TensorProduct.tmul_smul, TensorProduct.tmul_sum, map_smul, map_smul,
    map_sum, map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun U hU => ?_)
  obtain ⟨hUT, hU1⟩ := Finset.mem_powersetCard.1 hU
  rw [TensorProduct.tmul_smul, map_smul, map_smul, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, mul_bas, mulBas, if_neg,
    TensorProduct.zero_tmul,
    smul_zero]
  intro hd
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hU1
  have hxU : x ∈ U := hx ▸ Finset.mem_singleton_self x
  exact Finset.disjoint_left.1 hd (h (hUT hxU)) hxU

/-- A raising letter kills the state of the first letters at a dominant weight. -/
theorem stateRung_highState {ν μ : Fin m → ℤ} (hν : IsBounded n ν)
    (hdom : ∀ j, 0 ≤ (ReductiveDatum.gl m).coroot j ν) (i : Fin (m - 1))
    (h : ν + signedRoot 1 i = μ) : stateRung n 1 i ν μ h (highState hν) = 0 := by
  by_cases hb : IsBounded n ν ∧ IsBounded n μ
  swap
  · rw [stateRung_eq_zero 1 i ν μ h hb, LinearMap.zero_apply]
  refine Subtype.ext ?_
  rw [stateRung, ladderRung, ladderPower, dif_pos hb, weightStateMap_homMk]
  have hi : (rightUpright i : ℕ) = leftUpright i + 1 := rfl
  set a := (ν (leftUpright i)).toNat with ha
  set b := (ν (rightUpright i)).toNat with hb'
  have hab : b ≤ a := by
    have h1 := hdom i
    simp only [ReductiveDatum.gl, AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply] at h1
    simp only [ha, hb', leftUpright, rightUpright]
    omega
  have hae : a ≤ n := by have := hν (leftUpright i); omega
  have hbe : b ≤ n := by have := hν (rightUpright i); omega
  have hl : labels ν = (labels ν).take i ++ [a, b] ++ (labels ν).drop (i + 2) :=
    labels_eq_cut ν hi
  have hstate : ((highState hν : WeightStates n ν) : List (Finset (Fin n)) →₀ RatFunc ℚ) =
      embed (RatFunc ℚ) (highWord n ((labels ν).take i)) (highWord n ((labels ν).drop (i + 2)))
        (pairState n a b (bas (topSubset n a) ⊗ₜ[RatFunc ℚ] bas (topSubset n b))) := by
    rw [pairState_bas, embed_single]
    show Finsupp.single (highWord n (labels ν)) 1 = _
    conv_lhs => rw [hl]
    rw [highWord_append, highWord_append]
    simp [highWord, List.append_assoc]
  have hlen : ∀ l : List ℕ, (highWord n l).length = (labelWord n l).length := fun l => by
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [highWord, labelWord, List.map_cons, List.flatten_cons, List.length_append,
        length_strandState] at ih ⊢
      rw [ih]
  rw [hstate, rungDiagram, if_pos rfl, modelOp_whisk _ _ (hlen _) (hlen _)]
  rw [modelOp_rungE _ hbe
    (bas_tmul_mem_pairSpan (card_topSubset hae) (card_topSubset hbe)),
    rungE_bas_of_subset (topSubset_mono hab), map_zero, map_zero]
  rfl

/-- At every bounded dominant weight the states have a highest weight vector. -/
theorem exists_highest_state (ν : Fin m → ℤ) (hν : IsBounded n ν)
    (hdom : ∀ i, 0 ≤ (ReductiveDatum.gl m).coroot i ν) :
    ∃ p, p ≠ 0 ∧ IsHighest (familyOp n (stateRung n) 1)
      (familyWeight (RatFunc ℚ) n fun ν => WeightStates n ν) ν p := by
  refine ⟨familyAt (RatFunc ℚ) n (fun ν => WeightStates n ν) ν (highState hν), fun h0 => ?_,
    ⟨_, rfl⟩, fun i => ?_⟩
  · have h1 := congrFun h0 ⟨ν, hν⟩
    rw [familyAt_same hν] at h1
    have h2 := congrArg (fun z : WeightStates n ν => z.1 (highWord n (labels ν))) h1
    simp [highState] at h2
  · rw [familyOp_familyAt stateRung_eq_zero 1 i rfl, stateRung_highState hν hdom i rfl, map_zero]

/-- A combination of words whose ladders out of a weight vanish kills that weight space of every
module with bounded weights. -/
theorem letterEval_eq_zero_of_ladderRep {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    {e f : Fin (m - 1) → Module.End (RatFunc ℚ) V}
    {g : ((Fin m → ℤ) →+ ℤ) → Module.End (RatFunc ℚ) V}
    {W : (Fin m → ℤ) → Submodule (RatFunc ℚ) V}
    (h : IsBoundedModule n Udot.indeterminate e f g W) {lam : Fin m → ℤ}
    {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (m - 1))}
    (ha : ladderRep n lam a (idFamily n lam) = 0) {z : V} (hz : z ∈ W lam) :
    letterEval e f a z = 0 := by
  classical
  have : Fintype {ν : Fin m → ℤ // IsBounded n ν} := Fintype.ofFinite _
  have hS := isBoundedModule_states (m := m) (n := n)
  refine h.letterEval_eq_zero indeterminate_pow_ne_one hS exists_highest_state a ?_ hz
  rintro _ ⟨x, rfl⟩
  let φ : SkewHoweTarget n lam →ₗ[RatFunc ℚ] BoundedFamily n (fun ν => WeightStates n ν) :=
    LinearMap.pi fun μ => (LinearMap.flip weightStateMap x).comp (LinearMap.proj μ.1)
  have hlift : letterEval (fun i => ladderOp n lam (1, i)) (fun i => ladderOp n lam (-1, i)) =
      ladderRep n lam := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    obtain ⟨e', i⟩ := s
    simp only [Function.comp_apply, letterEval, ladderRep, FreeAlgebra.lift_ι_apply]
    rcases Int.units_eq_one_or e' with rfl | rfl
    · rw [if_pos rfl]
    · rw [if_neg (by decide)]
  have hop : ∀ (e' : ℤˣ) (i : Fin (m - 1)) (F : SkewHoweTarget n lam),
      φ (ladderOp n lam (e', i) F) = familyOp n (stateRung n) e' i (φ F) := by
    intro e' i F
    funext μ
    simp only [φ, familyOp, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.flip_apply, ladderOp]
    split_ifs with hb
    · exact weightStateMap_comp _ _ x
    · show weightStateMap (F (μ.1 - signedRoot e' i) ≫ ladderRung n e' i _ μ.1 _) x = 0
      rw [ladderRung, ladderPower, dif_neg fun h' => hb h'.1, Limits.comp_zero, map_zero,
        LinearMap.zero_apply]
  have hid : φ (idFamily n lam) = familyAt (RatFunc ℚ) n (fun ν => WeightStates n ν) lam x := by
    funext μ
    simp only [φ, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.flip_apply]
    by_cases hl : IsBounded n lam
    · rw [idFamily, if_pos hl]
      obtain ⟨μ, hμ⟩ := μ
      by_cases he : μ = lam
      · subst he
        rw [famAt_same, weightStateMap_id, familyAt_same hμ]
      · rw [famAt_of_ne n lam he, map_zero, LinearMap.zero_apply,
          familyAt_of_ne (by exact he)]
    · rw [idFamily, if_neg hl, Pi.zero_apply, map_zero, LinearMap.zero_apply,
        familyAt, dif_neg hl]
      rfl
  have key := letterEval_map (e := fun i => ladderOp n lam (1, i))
    (f := fun i => ladderOp n lam (-1, i)) φ (fun i F => hop 1 i F) (fun i F => hop (-1) i F) a
    (idFamily n lam)
  rw [hlift, ha, map_zero, hid] at key
  exact key.symm

end FoamCat
