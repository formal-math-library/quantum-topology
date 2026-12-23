import Canon.Lemmas.Lie.ClassicalRMatrix.CayleyPairs
import Canon.Lemmas.Lie.ClassicalRMatrix.Transport

/-!
# The operator of a Belavin-Drinfeld triple

The operator of a triple and adapted root vectors is described by its Cayley pairs: the graph of
the isomorphism of the triple, the root vectors outside it paired with zero, and a part on the
Cartan subalgebra. Such an operator is determined by its values on the Cartan subalgebra, and it
satisfies the Cayley equations as soon as it has the right symmetric part.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsTripleOperator.eq_of_eq_on_cartan`: uniqueness.
* `LieAlgebra.BelavinDrinfeld.IsTripleOperator.isCayley`: the Cayley equations.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g] {base : (rootSystem H).Base}
  {Φ : LinearMap.BilinForm K (Dual K H)}

/-- The pairs of the operator of a triple and root vectors. -/
structure IsTripleOperator (T : BelavinDrinfeldTriple Φ (simpleRoot base)) (e : Dual K H → g)
    (f : Module.End K g) : Prop where
  map_cartan : ∀ x ∈ H, f x ∈ H
  pair_maps : ∀ (k : H.root) (y : Dual K H), T.Maps ((rootSystem H).root k) y →
    IsPair f (e ((rootSystem H).root k)) (e y)
  pair_source : ∀ k : H.root, base.IsPos k → (∀ y, ¬ T.Maps ((rootSystem H).root k) y) →
    IsPair f (e ((rootSystem H).root k)) 0
  pair_target : ∀ k : H.root, ¬ base.IsPos k → (∀ x, ¬ T.Maps x ((rootSystem H).root k)) →
    IsPair f 0 (e ((rootSystem H).root k))
  pair_cartan : ∀ γ : T.source, IsPair f ((cartanEquivDual H).symm (simpleRoot base γ) : g)
    ((cartanEquivDual H).symm (simpleRoot base (T.map γ)) : g)

variable {T : BelavinDrinfeldTriple Φ (simpleRoot base)}
  {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆ rootSubalgebra (simpleRoot base) T.target}

/-- A root that is positive with a nonzero coordinate off a set keeps both properties when a root
with a natural coordinate there is added. -/
theorem isPos_repr_ne_zero_of_add {i j k : H.root} (hi : base.IsPos i) {γ : base.support}
    (hγ : base.toWeightBasis.repr ((rootSystem H).root i) γ ≠ 0)
    (hj : ∃ n : ℕ, base.toWeightBasis.repr ((rootSystem H).root j) γ = n)
    (hk : (rootSystem H).root k = (rootSystem H).root i + (rootSystem H).root j) :
    base.IsPos k ∧ base.toWeightBasis.repr ((rootSystem H).root k) γ ≠ 0 := by
  let := (rootSystem H).indexNeg
  obtain ⟨n, hn⟩ := BelavinDrinfeldTriple.exists_nat_repr hi γ
  obtain ⟨m, hm⟩ := hj
  have hne : base.toWeightBasis.repr ((rootSystem H).root k) γ = ((n + m : ℕ) : K) := by
    rw [hk, map_add, Finsupp.add_apply, hn, hm, Nat.cast_add]
  have hpos : n + m ≠ 0 := by
    have : n ≠ 0 := fun h ↦ hγ (by rw [hn, h, Nat.cast_zero])
    omega
  refine ⟨by_contra fun hk' ↦ ?_, by rw [hne]; exact_mod_cast hpos⟩
  obtain ⟨l, hl⟩ := BelavinDrinfeldTriple.exists_nat_repr
    ((RootPairing.Base.IsPos.neg_iff_not base k).mpr hk') γ
  rw [BelavinDrinfeldTriple.root_neg, map_neg, Finsupp.neg_apply, hne] at hl
  have : ((n + m + l : ℕ) : K) = 0 := by rw [Nat.cast_add, ← hl, add_neg_cancel]
  exact hpos (by rw [Nat.cast_eq_zero] at this; omega)

/-- A positive root outside the domain stays one when a root of the domain or a positive root is
added. -/
theorem source_out_add {i j k : H.root} (hi : base.IsPos i)
    (hout : ∀ y, ¬ T.Maps ((rootSystem H).root i) y)
    (hj : base.IsPos j ∨ ∃ y, T.Maps ((rootSystem H).root j) y)
    (hk : (rootSystem H).root k = (rootSystem H).root i + (rootSystem H).root j) :
    base.IsPos k ∧ ∀ y, ¬ T.Maps ((rootSystem H).root k) y := by
  obtain ⟨γ, hγs, hγ⟩ : ∃ γ, γ ∉ T.source ∧
      base.toWeightBasis.repr ((rootSystem H).root i) γ ≠ 0 := by
    by_contra! h
    exact (T.exists_maps_of_repr i h).elim hout
  obtain ⟨hk1, hk2⟩ := isPos_repr_ne_zero_of_add hi hγ (hj.elim
    (fun hj ↦ BelavinDrinfeldTriple.exists_nat_repr hj γ) fun ⟨y, hy⟩ ↦ by
      obtain ⟨-, -, -, -, -, h, -⟩ := T.maps_repr hy
      exact ⟨0, by rw [h γ hγs, Nat.cast_zero]⟩) hk
  refine ⟨hk1, fun y hy ↦ hk2 ?_⟩
  obtain ⟨-, -, -, -, -, h, -⟩ := T.maps_repr hy
  exact h γ hγs

/-- A negative root outside the range stays one when a root of the range or a negative root is
added. -/
theorem target_out_add {i j k : H.root} (hi : ¬ base.IsPos i)
    (hout : ∀ x, ¬ T.Maps x ((rootSystem H).root i))
    (hj : ¬ base.IsPos j ∨ ∃ x, T.Maps x ((rootSystem H).root j))
    (hk : (rootSystem H).root k = (rootSystem H).root i + (rootSystem H).root j) :
    ¬ base.IsPos k ∧ ∀ x, ¬ T.Maps x ((rootSystem H).root k) := by
  let := (rootSystem H).indexNeg
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ, γ ∉ T.target ∧
      base.toWeightBasis.repr ((rootSystem H).root i) γ ≠ 0 := by
    by_contra! h
    exact (T.exists_maps_to_of_repr i h).elim hout
  have hi' := (RootPairing.Base.IsPos.neg_iff_not base i).mpr hi
  obtain ⟨hk1, hk2⟩ := isPos_repr_ne_zero_of_add (i := -i) (j := -j) (k := -k) hi' (γ := γ)
    (by rwa [BelavinDrinfeldTriple.root_neg, map_neg, Finsupp.neg_apply, neg_ne_zero])
    (hj.elim (fun hj ↦ BelavinDrinfeldTriple.exists_nat_repr
      ((RootPairing.Base.IsPos.neg_iff_not base j).mpr hj) γ) fun ⟨x, hx⟩ ↦ by
      obtain ⟨-, -, -, -, -, -, h⟩ := T.maps_repr (T.maps_neg hx)
      exact ⟨0, by rw [BelavinDrinfeldTriple.root_neg, h γ hγt, Nat.cast_zero]⟩)
    (by simp only [BelavinDrinfeldTriple.root_neg, hk, neg_add])
  refine ⟨(RootPairing.Base.IsPos.neg_iff_not base k).mp hk1, fun x hx ↦ hk2 ?_⟩
  obtain ⟨-, -, -, -, -, -, h⟩ := T.maps_repr (T.maps_neg hx)
  rw [BelavinDrinfeldTriple.root_neg]
  exact h γ hγt

/-- Induction along the orbits, which are finite. -/
theorem root_induction (hθ : T.IsTransport θ) {Q : H.root → Prop}
    (hpo : ∀ k, base.IsPos k → (∀ y, ¬ T.Maps ((rootSystem H).root k) y) → Q k)
    (hps : ∀ k k', base.IsPos k → T.Maps ((rootSystem H).root k) ((rootSystem H).root k') →
      Q k' → Q k)
    (hno : ∀ k, ¬ base.IsPos k → (∀ x, ¬ T.Maps x ((rootSystem H).root k)) → Q k)
    (hns : ∀ k k', ¬ base.IsPos k' → T.Maps ((rootSystem H).root k) ((rootSystem H).root k') →
      Q k → Q k') (k : H.root) : Q k := by
  obtain ⟨N, hN⟩ := T.exists_mapsPow_bound
  by_cases hk : base.IsPos k
  · have key : ∀ n, ∀ k : H.root, base.IsPos k →
        (∀ k' : H.root, ¬ T.MapsPow n ((rootSystem H).root k) ((rootSystem H).root k')) → Q k := by
      intro n
      induction n with
      | zero => exact fun k _ h ↦ absurd rfl (h k)
      | succ n ih =>
        intro k hk h
        by_cases hd : ∃ y, T.Maps ((rootSystem H).root k) y
        · obtain ⟨y, hy⟩ := hd
          obtain ⟨k', rfl, hpos⟩ := hθ.exists_root hy
          exact hps k k' hk hy (ih k' (hpos.mp hk) fun k'' hk'' ↦
            h k'' (T.mapsPow_succ_iff.mpr ⟨_, hy, hk''⟩))
        · exact hpo k hk fun y hy ↦ hd ⟨y, hy⟩
    exact key N k hk fun k' h ↦ (rootSystem H).ne_zero k' (hN N _ _ h le_rfl)
  · have key : ∀ n, ∀ k : H.root, ¬ base.IsPos k →
        (∀ x, ¬ T.MapsPow n x ((rootSystem H).root k)) → Q k := by
      intro n
      induction n with
      | zero => exact fun k _ h ↦ absurd rfl (h ((rootSystem H).root k))
      | succ n ih =>
        intro k hk h
        by_cases hd : ∃ k₀ : H.root, T.Maps ((rootSystem H).root k₀) ((rootSystem H).root k)
        · obtain ⟨k₀, hy⟩ := hd
          exact hns k₀ k hk hy (ih k₀ (fun h₀ ↦ hk (T.isPos_of_maps h₀ hy)) fun x hx ↦
            h x ⟨_, hx, hy⟩)
        · refine hno k hk fun x hx ↦ hd ?_
          obtain ⟨k₀, rfl⟩ := hθ.exists_root_to hx
          exact ⟨k₀, hx⟩
    exact key N k hk fun x h ↦ (rootSystem H).ne_zero k (hN N _ _ h le_rfl)

/-- The pairs that determine the operator of a triple. -/
inductive IsBasicPair (T : BelavinDrinfeldTriple Φ (simpleRoot base)) (e : Dual K H → g)
    (f : Module.End K g) : g → g → Prop
  | cartan (t : H) : IsBasicPair T e f (f t) (f t - t)
  | maps (k : H.root) (y : Dual K H) (h : T.Maps ((rootSystem H).root k) y) :
    IsBasicPair T e f (e ((rootSystem H).root k)) (e y)
  | source (k : H.root) (hk : base.IsPos k) (h : ∀ y, ¬ T.Maps ((rootSystem H).root k) y) :
    IsBasicPair T e f (e ((rootSystem H).root k)) 0
  | target (k : H.root) (hk : ¬ base.IsPos k) (h : ∀ x, ¬ T.Maps x ((rootSystem H).root k)) :
    IsBasicPair T e f 0 (e ((rootSystem H).root k))

namespace IsTripleOperator

variable {e : Dual K H → g} {f : Module.End K g}

theorem isPair (hF : IsTripleOperator T e f) {u v : g} (h : IsBasicPair T e f u v) :
    IsPair f u v := by
  cases h with
  | cartan t => exact ⟨t, rfl, rfl⟩
  | maps k y h => exact hF.pair_maps k y h
  | source k hk h => exact hF.pair_source k hk h
  | target k hk h => exact hF.pair_target k hk h

/-- The differences of the basic pairs span. -/
theorem span_basicPair (hθ : T.IsTransport θ)
    (he : ∀ k : H.root, e ((rootSystem H).root k) ∈ rootSpace H k.1 ∧
      e ((rootSystem H).root k) ≠ 0) :
    Submodule.span K {z | ∃ u v, IsBasicPair T e f u v ∧ z = u - v} = ⊤ := by
  set S := Submodule.span K {z | ∃ u v, IsBasicPair T e f u v ∧ z = u - v}
  have hmem : ∀ u v, IsBasicPair T e f u v → u - v ∈ S := fun u v h ↦
    Submodule.subset_span ⟨u, v, h, rfl⟩
  have hroot : ∀ k : H.root, e ((rootSystem H).root k) ∈ S := by
    intro k
    refine root_induction hθ (Q := fun k ↦ e ((rootSystem H).root k) ∈ S)
      (fun k hk h ↦ by simpa using hmem _ _ (.source k hk h))
      (fun k k' _ h hk' ↦ ?_)
      (fun k hk h ↦ by simpa using S.neg_mem (hmem _ _ (.target k hk h)))
      (fun k k' _ h hk ↦ ?_) k
    · have := S.add_mem (hmem _ _ (.maps k _ h)) hk'
      rwa [sub_add_cancel] at this
    · have := S.sub_mem hk (hmem _ _ (.maps k _ h))
      rwa [sub_sub_cancel] at this
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : x ∈ ⨆ χ : Weight K H g, (rootSpace H χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem (hy trivial) (hz trivial)
  | mem χ y hy =>
    by_cases hχ : χ.IsZero
    · rw [LieSubmodule.mem_toSubmodule, show (χ : H → K) = 0 from hχ] at hy
      have := hmem _ _ (IsBasicPair.cartan (T := T) (e := e) (f := f)
        ⟨y, (rootSpace_zero_eq K g H).le hy⟩)
      rwa [sub_sub_cancel] at this
    · let k : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) (he k).1 (he k).2
        hy
      exact S.smul_mem c (hroot k)

/-- The operator of a triple is determined by its values on the Cartan subalgebra. -/
theorem eq_of_eq_on_cartan {f' : Module.End K g} (hθ : T.IsTransport θ)
    (he : ∀ k : H.root, e ((rootSystem H).root k) ∈ rootSpace H k.1 ∧
      e ((rootSystem H).root k) ≠ 0)
    (hF : IsTripleOperator T e f) (hF' : IsTripleOperator T e f')
    (hcartan : ∀ x ∈ H, f x = f' x) : f = f' := by
  refine LinearMap.ext_on (span_basicPair (f := f) hθ he) ?_
  rintro _ ⟨u, v, h, rfl⟩
  have h' : IsBasicPair T e f' u v := by
    cases h with
    | cartan t => rw [hcartan t t.2]; exact .cartan t
    | maps k y h => exact .maps k y h
    | source k hk h => exact .source k hk h
    | target k hk h => exact .target k hk h
  obtain ⟨y, hy, hyv⟩ := hF.isPair h
  obtain ⟨y', hy', hyv'⟩ := hF'.isPair h'
  have hyu : u - v = y := by rw [← hyv, hy, sub_sub_cancel]
  have hyu' : u - v = y' := by rw [← hyv', hy', sub_sub_cancel]
  rw [hyu, hy, ← hyu, hyu', hy']

/-- The pairs of elements of forms in the domain. -/
theorem pair_maps_cartan (hF : IsTripleOperator T e f) {μ ν : Dual K H} (h : T.Maps μ ν) :
    IsPair f ((cartanEquivDual H).symm μ : g) ((cartanEquivDual H).symm ν : g) := by
  classical
  obtain ⟨c, rfl, rfl⟩ := h
  induction (Finset.univ : Finset T.source) using Finset.induction_on with
  | empty => simpa using IsPair.zero f
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, map_add, ← Int.cast_smul_eq_zsmul K (c a), map_smul]
    exact ((hF.pair_cartan a).smul _).add ih

/-- The values of a root and of its image on a pair of the Cartan subalgebra agree. -/
theorem apply_eq_of_maps (hF : IsTripleOperator T e f)
    (hsym : ∀ x y, killingForm K g (f x) y + killingForm K g x (f y) = killingForm K g x y)
    {μ ν : Dual K H} (h : T.Maps μ ν) (t : H) :
    ν ⟨f (t : g) - t, sub_mem (hF.map_cartan t t.2) t.2⟩ =
      μ ⟨f (t : g), hF.map_cartan t t.2⟩ := by
  obtain ⟨y, hy, hy'⟩ := hF.pair_maps_cartan h
  rw [← killingForm_cartanEquivDual_symm ν, ← killingForm_cartanEquivDual_symm μ, ← hy, ← hy']
  change killingForm K g (f y - y) (f t - t) = killingForm K g (f y) (f t)
  simp only [map_sub, LinearMap.sub_apply]
  linear_combination -hsym y t

/-- Brackets of two basic pairs of roots in the domain. -/
theorem lie_maps_maps (hθ : T.IsTransport θ)
    (he : ∀ k : H.root, e ((rootSystem H).root k) ∈ rootSpace H k.1 ∧
      e ((rootSystem H).root k) ≠ 0)
    (hadapt : ∀ (k : H.root) (y : Dual K H), T.Maps ((rootSystem H).root k) y →
      ∃ hk : e ((rootSystem H).root k) ∈ rootSubalgebra (simpleRoot base) T.source,
        (θ ⟨_, hk⟩ : g) = e y)
    (hF : IsTripleOperator T e f) {k l : H.root} {y z : Dual K H}
    (hk : T.Maps ((rootSystem H).root k) y) (hl : T.Maps ((rootSystem H).root l) z) :
    IsPair f ⁅e ((rootSystem H).root k), e ((rootSystem H).root l)⁆ ⁅e y, e z⁆ := by
  obtain ⟨hkS, hky⟩ := hadapt k y hk
  obtain ⟨hlS, hlz⟩ := hadapt l z hl
  rw [← hky, ← hlz, ← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie]
  have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace (he k).1 (he l).1
  have hbot_pair : ⁅e ((rootSystem H).root k), e ((rootSystem H).root l)⁆ = 0 →
      IsPair f ⁅e ((rootSystem H).root k), e ((rootSystem H).root l)⁆
        (θ ⁅(⟨_, hkS⟩ : rootSubalgebra (simpleRoot base) T.source),
          (⟨_, hlS⟩ : rootSubalgebra (simpleRoot base) T.source)⁆ : g) := fun h0 ↦ by
    rw [h0, show ⁅(⟨_, hkS⟩ : rootSubalgebra (simpleRoot base) T.source),
      (⟨_, hlS⟩ : rootSubalgebra (simpleRoot base) T.source)⁆ = 0 from Subtype.ext h0]
    have : (θ (0 : rootSubalgebra (simpleRoot base) T.source) : g) = 0 :=
      congrArg Subtype.val θ.toLinearEquiv.map_zero
    rw [this]
    exact IsPair.zero f
  by_cases hbot : LieModule.genWeightSpace g ((k.1 : H → K) + (l.1 : H → K)) = ⊥
  · exact hbot_pair (by rw [hbot] at hmem; simpa using hmem)
  · let χ : Weight K H g := ⟨_, hbot⟩
    have hχ : (χ : H → K) = (k.1 : H → K) + (l.1 : H → K) := rfl
    have hsum := T.maps_add hk hl
    by_cases hχ0 : χ.IsZero
    · -- opposite roots
      have hlk : (l.1 : H → K) = -(k.1 : H → K) :=
        eq_neg_of_add_eq_zero_right (hχ.symm.trans hχ0)
      have hl' : e ((rootSystem H).root l) ∈ rootSpace H (-(k.1 : H → K)) := hlk ▸ (he l).1
      have hbr := lie_root_root_neg (k := k) (he k).1 hl'
      have hbrS : ⁅(⟨_, hkS⟩ : rootSubalgebra (simpleRoot base) T.source),
          (⟨_, hlS⟩ : rootSubalgebra (simpleRoot base) T.source)⁆ =
          killingForm K g (e ((rootSystem H).root k)) (e ((rootSystem H).root l)) •
            (⟨_, T.cartanEquivDual_symm_mem hk⟩ : rootSubalgebra (simpleRoot base) T.source) :=
        Subtype.ext hbr
      rw [hbr, hbrS, map_smul, SetLike.val_smul,
        hθ.map_cartan _ _ hk ⟨_, T.cartanEquivDual_symm_mem hk⟩ rfl]
      exact (hF.pair_maps_cartan hk).smul _
    · let m : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ0⟩
      have hm : (rootSystem H).root m = (rootSystem H).root k + (rootSystem H).root l :=
        DFunLike.coe_injective hχ
      rw [← hm] at hsum
      obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root m) (he m).1 (he m).2
        (y := ⁅e ((rootSystem H).root k), e ((rootSystem H).root l)⁆) hmem
      obtain ⟨hmS, hmy⟩ := hadapt m _ hsum
      rw [← hc, show ⁅(⟨_, hkS⟩ : rootSubalgebra (simpleRoot base) T.source),
          (⟨_, hlS⟩ : rootSubalgebra (simpleRoot base) T.source)⁆ = c • ⟨_, hmS⟩ from
          Subtype.ext hc.symm,
        map_smul, SetLike.val_smul, hmy]
      exact (hF.pair_maps m _ hsum).smul c

/-- Brackets of root vectors outside the domain with root vectors in it or outside it. -/
theorem lie_source (he : ∀ k : H.root, e ((rootSystem H).root k) ∈ rootSpace H k.1 ∧
      e ((rootSystem H).root k) ≠ 0)
    (hF : IsTripleOperator T e f) {i j : H.root} (hi : base.IsPos i)
    (hout : ∀ y, ¬ T.Maps ((rootSystem H).root i) y)
    (hj : base.IsPos j ∨ ∃ y, T.Maps ((rootSystem H).root j) y) :
    IsPair f ⁅e ((rootSystem H).root i), e ((rootSystem H).root j)⁆ 0 := by
  let := (rootSystem H).indexNeg
  have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace (he i).1 (he j).1
  by_cases hbot : LieModule.genWeightSpace g ((i.1 : H → K) + (j.1 : H → K)) = ⊥
  · rw [show ⁅e ((rootSystem H).root i), e ((rootSystem H).root j)⁆ = 0 by
      rw [hbot] at hmem; simpa using hmem]
    exact IsPair.zero f
  · let χ : Weight K H g := ⟨_, hbot⟩
    have hχ : (χ : H → K) = (i.1 : H → K) + (j.1 : H → K) := rfl
    by_cases hχ0 : χ.IsZero
    · exfalso
      have hji : (rootSystem H).root j = -(rootSystem H).root i :=
        DFunLike.coe_injective (eq_neg_of_add_eq_zero_right (hχ.symm.trans hχ0))
      rcases hj with hj | ⟨y, hy⟩
      · rw [← BelavinDrinfeldTriple.root_neg] at hji
        exact (RootPairing.Base.IsPos.neg_iff_not base i).mp
          ((rootSystem H).root.injective hji ▸ hj) hi
      · have := T.maps_neg hy
        rw [hji, neg_neg] at this
        exact hout _ this
    · let k : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ0⟩
      obtain ⟨hk1, hk2⟩ := source_out_add hi hout hj (k := k) (DFunLike.coe_injective hχ)
      obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) (he k).1 (he k).2
        (y := ⁅e ((rootSystem H).root i), e ((rootSystem H).root j)⁆) hmem
      rw [← hc]
      simpa using (hF.pair_source k hk1 hk2).smul c

/-- Brackets of root vectors outside the range with root vectors in it or outside it. -/
theorem lie_target (he : ∀ k : H.root, e ((rootSystem H).root k) ∈ rootSpace H k.1 ∧
      e ((rootSystem H).root k) ≠ 0)
    (hF : IsTripleOperator T e f) {i j : H.root} (hi : ¬ base.IsPos i)
    (hout : ∀ x, ¬ T.Maps x ((rootSystem H).root i))
    (hj : ¬ base.IsPos j ∨ ∃ x, T.Maps x ((rootSystem H).root j)) :
    IsPair f 0 ⁅e ((rootSystem H).root i), e ((rootSystem H).root j)⁆ := by
  let := (rootSystem H).indexNeg
  have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace (he i).1 (he j).1
  by_cases hbot : LieModule.genWeightSpace g ((i.1 : H → K) + (j.1 : H → K)) = ⊥
  · rw [show ⁅e ((rootSystem H).root i), e ((rootSystem H).root j)⁆ = 0 by
      rw [hbot] at hmem; simpa using hmem]
    exact IsPair.zero f
  · let χ : Weight K H g := ⟨_, hbot⟩
    have hχ : (χ : H → K) = (i.1 : H → K) + (j.1 : H → K) := rfl
    by_cases hχ0 : χ.IsZero
    · exfalso
      have hji : (rootSystem H).root j = -(rootSystem H).root i :=
        DFunLike.coe_injective (eq_neg_of_add_eq_zero_right (hχ.symm.trans hχ0))
      rcases hj with hj | ⟨y, hy⟩
      · rw [← BelavinDrinfeldTriple.root_neg] at hji
        exact hj ((rootSystem H).root.injective hji ▸
          (RootPairing.Base.IsPos.neg_iff_not base i).mpr hi)
      · have := T.maps_neg hy
        rw [hji, neg_neg] at this
        exact hout _ this
    · let k : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ0⟩
      obtain ⟨hk1, hk2⟩ := target_out_add hi hout hj (k := k) (DFunLike.coe_injective hχ)
      obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) (he k).1 (he k).2
        (y := ⁅e ((rootSystem H).root i), e ((rootSystem H).root j)⁆) hmem
      rw [← hc]
      simpa using (hF.pair_target k hk1 hk2).smul c

/-- The operator of a triple with the right symmetric part satisfies the Cayley equations. -/
theorem isCayley (hθ : T.IsTransport θ)
    (he : ∀ k : H.root, e ((rootSystem H).root k) ∈ rootSpace H k.1 ∧
      e ((rootSystem H).root k) ≠ 0)
    (hadapt : ∀ (k : H.root) (y : Dual K H), T.Maps ((rootSystem H).root k) y →
      ∃ hk : e ((rootSystem H).root k) ∈ rootSubalgebra (simpleRoot base) T.source,
        (θ ⟨_, hk⟩ : g) = e y)
    (hF : IsTripleOperator T e f)
    (hsym : ∀ x y, killingForm K g (f x) y + killingForm K g x (f y) = killingForm K g x y) :
    IsCayley (killingForm K g) f := by
  have hskew : ∀ {u v u' v' : g}, IsPair f ⁅u, u'⁆ ⁅v, v'⁆ → IsPair f ⁅u', u⁆ ⁅v', v⁆ := by
    intro u v u' v' h
    rw [← lie_skew u', ← lie_skew v']
    exact h.neg
  -- brackets with the Cartan subalgebra
  have hcartan : ∀ (t : H) {u' v' : g}, IsBasicPair T e f u' v' →
      IsPair f ⁅f (t : g), u'⁆ ⁅f (t : g) - t, v'⁆ := by
    intro t u' v' h
    have hact : ∀ (a : H) (k : H.root), ⁅(a : g), e ((rootSystem H).root k)⁆ =
        k.1 a • e ((rootSystem H).root k) := fun a k ↦ lie_eq_smul_of_mem_rootSpace (he k).1 a
    let a : H := ⟨f (t : g), hF.map_cartan t t.2⟩
    let b : H := ⟨f (t : g) - t, sub_mem (hF.map_cartan t t.2) t.2⟩
    cases h with
    | cartan t' =>
      have hab : ∀ x y : H, ⁅(x : g), (y : g)⁆ = 0 := fun x y ↦ by
        rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
      rw [hab a ⟨_, hF.map_cartan t' t'.2⟩, hab b ⟨_, sub_mem (hF.map_cartan t' t'.2) t'.2⟩]
      exact IsPair.zero f
    | maps k y h =>
      obtain ⟨k', rfl, -⟩ := hθ.exists_root h
      have := hF.apply_eq_of_maps hsym h t
      rw [show ⁅f (t : g), e ((rootSystem H).root k)⁆ = _ from hact a k,
        show ⁅f (t : g) - t, e ((rootSystem H).root k')⁆ = _ from hact b k',
        show k'.1 b = k.1 a from this]
      exact (hF.pair_maps k _ h).smul _
    | source k hk h =>
      rw [show ⁅f (t : g), e ((rootSystem H).root k)⁆ = _ from hact a k, lie_zero]
      simpa using (hF.pair_source k hk h).smul (k.1 a)
    | target k hk h =>
      rw [show ⁅f (t : g) - t, e ((rootSystem H).root k)⁆ = _ from hact b k, lie_zero]
      simpa using (hF.pair_target k hk h).smul (k.1 b)
  have hbasic : ∀ {u v u' v' : g}, IsBasicPair T e f u v → IsBasicPair T e f u' v' →
      IsPair f ⁅u, u'⁆ ⁅v, v'⁆ := by
    intro u v u' v' h h'
    cases h with
    | cartan t => exact hcartan t h'
    | maps k y h =>
      cases h' with
      | cartan t => exact hskew (hcartan t (.maps k y h))
      | maps k' y' h' => exact lie_maps_maps hθ he hadapt hF h h'
      | source k' hk' h' =>
        refine hskew ?_
        rw [zero_lie]
        exact lie_source he hF hk' h' (Or.inr ⟨y, h⟩)
      | target k' hk' h' =>
        refine hskew ?_
        rw [zero_lie]
        obtain ⟨l, rfl, -⟩ := hθ.exists_root h
        exact lie_target he hF hk' h' (Or.inr ⟨_, h⟩)
    | source k hk h =>
      cases h' with
      | cartan t => exact hskew (hcartan t (.source k hk h))
      | maps k' y' h' => rw [zero_lie]; exact lie_source he hF hk h (Or.inr ⟨y', h'⟩)
      | source k' hk' h' => rw [zero_lie]; exact lie_source he hF hk h (Or.inl hk')
      | target k' hk' h' => rw [zero_lie, lie_zero]; exact IsPair.zero f
    | target k hk h =>
      cases h' with
      | cartan t => exact hskew (hcartan t (.target k hk h))
      | maps k' y' h' =>
        rw [zero_lie]
        obtain ⟨l, rfl, -⟩ := hθ.exists_root h'
        exact lie_target he hF hk h (Or.inr ⟨_, h'⟩)
      | source k' hk' h' => rw [zero_lie, lie_zero]; exact IsPair.zero f
      | target k' hk' h' => rw [zero_lie]; exact lie_target he hF hk h (Or.inl hk')
  have hall : ∀ y y' : g, IsPair f ⁅f y, f y'⁆ ⁅f y - y, f y' - y'⁆ := by
    intro y y'
    have htop := span_basicPair (f := f) hθ he
    have hy : y ∈ Submodule.span K {z | ∃ u v, IsBasicPair T e f u v ∧ z = u - v} :=
      htop ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | zero => simpa using IsPair.zero f
    | add a b _ _ ha hb => simpa [add_sub_add_comm, add_lie] using ha.add hb
    | smul c a _ ha => simpa [← smul_sub, smul_lie] using ha.smul c
    | mem z hz =>
      obtain ⟨u, v, huv, rfl⟩ := hz
      obtain ⟨z, hz, hzv⟩ := hF.isPair huv
      have hz' : u - v = z := by rw [← hzv, hz, sub_sub_cancel]
      rw [show f (u - v) = u by rw [hz', hz], show u - (u - v) = v from sub_sub_cancel u v]
      have hy' : y' ∈ Submodule.span K {z | ∃ u v, IsBasicPair T e f u v ∧ z = u - v} :=
        htop ▸ Submodule.mem_top
      induction hy' using Submodule.span_induction with
      | zero => simpa using IsPair.zero f
      | add a b _ _ ha hb => simpa [add_sub_add_comm, lie_add] using ha.add hb
      | smul c a _ ha => simpa [← smul_sub, lie_smul] using ha.smul c
      | mem z' hz'' =>
        obtain ⟨u', v', huv', rfl⟩ := hz''
        obtain ⟨w, hw, hwv⟩ := hF.isPair huv'
        have hw' : u' - v' = w := by rw [← hwv, hw, sub_sub_cancel]
        rw [show f (u' - v') = u' by rw [hw', hw],
          show u' - (u' - v') = v' from sub_sub_cancel u' v']
        exact hbasic huv huv'
  refine ⟨fun x y ↦ ?_, hsym⟩
  obtain ⟨z, hz, hz'⟩ := hall x y
  rw [← hz]
  congr 1
  rw [show z = f z - (f z - z) by abel, hz', hz]
  simp only [sub_lie, lie_sub]
  abel

end IsTripleOperator

end LieAlgebra.BelavinDrinfeld
