import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Value
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.EquationCorrections
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.RootValues

/-!
# The corrections of the extension from the upper space

The extension of `π_y^* E` from the upper space to `𝒳_2` is the product of `π̄^* E` with a Koszul
factorization, up to corrections.  Those of the second copy of the Borel subgroup are the
corrections of `E`.  Those of the first copy differ from them by terms with generators of the Koszul
factorization, and along no root do they vanish.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_rightAdjoint_corrections`: the values of the right adjoint of
  the restriction to the upper space, with their corrections.
* `FurtherNotions.OblomkovRozansky.diff_root_ne_zero`: the corrections of the first copy.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory
open FurtherTheory.UpperPart (part)
open LinearAlgebraicGroup (regularFunctions)
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

section

variable {G₀ : Type} [Group G₀] {R₀ : Subalgebra ℂ (G₀ → ℂ)} {Z : BorelSpace G₀ R₀ n 2}
  [UpperPart Z] {F₀ : Z.Point → ℂ} {E : MixedFactorization Z F₀}

/-- The corrections of a factorization that has the form of a Koszul product. -/
structure HasCorrections {B : Finset (Root n 1)}
    {S : BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n 2} {F : S.Point → ℂ}
    {pt : S.Point → ConfigPoint n 2} {P : MixedFactorization S F}
    (f : KoszulForm E B pt P) : Prop where
  /-- Without the terms with generators the corrections are those of `E`. -/
  scalar : ∃ q : P.carrier →ₗ[ℂ] E.carrier, (∀ w, q (f.incl w) = w) ∧
    (∀ x v, q (f.pair (x, 0) v) = 0) ∧
      ∀ T ≠ ∅, ∀ s v, q (P.diff T s v) = E.diff T (part (pt s)) (q v)
  /-- The corrections of the second copy are those of `E`. -/
  second : ∀ T ≠ ∅, (∀ a ∈ T, a.copy = 1) → ∃ C : Z.Point → Module.End ℂ P.carrier,
    (∀ s v, P.diff T s v = C (part (pt s)) v) ∧
      (∀ x u v, C x (f.pair u v) = (-1 : ℂ) ^ (T.card + 1) • f.pair u (C x v)) ∧
      (∀ x v, C x (P.sign v) = (-1 : ℂ) ^ (T.card + 1) • P.sign (C x v)) ∧
        ∀ x w, C x (f.incl w) = f.incl (E.diff T x w)

/-- A power of `-1`, applied twice, gives the vector back. -/
theorem neg_one_pow_smul_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (k : ℕ) (v : V) :
    (-1 : ℂ) ^ k • (-1 : ℂ) ^ k • v = v := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The part of the differential on a set `T` of roots commutes with the parity up to the sign
`(-1) ^ (|T| + 1)`. -/
theorem diff_sign {ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (X : MixedFactorization S F)
    (T : Finset (Root n ℓ)) (z : S.Point) (v : X.carrier) :
    X.diff T z (X.sign v) = (-1 : ℂ) ^ (T.card + 1) • X.sign (X.diff T z v) := by
  rw [X.isTorusHomogeneous.2.1, add_comm (1 : ℤ), ← Nat.cast_add_one, zpow_natCast,
    neg_one_pow_smul_smul]

/-- A factorization with the operators of `E` has the corrections of `E`. -/
theorem HasCorrections.ofEquiv {S : BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n 2}
    {F : S.Point → ℂ} {pt : S.Point → ConfigPoint n 2} {P : MixedFactorization S F}
    (e : E.carrier ≃ₗ[ℂ] P.carrier) (hs : ∀ w, P.sign (e w) = e (E.sign w))
    (hd : ∀ T s w, P.diff T s (e w) = e (E.diff T (part (pt s)) w))
    (hr : ∀ h w, P.rep h (e w) = e (E.rep (UpperPart.hom Z h) w)) :
    HasCorrections (KoszulForm.ofEquiv e hs (hd ∅) hr) where
  scalar := ⟨e.symm.toLinearMap, e.symm_apply_apply, fun _ _ => map_zero e.symm, fun T _ s v => by
    obtain ⟨w, rfl⟩ := e.surjective v
    simp [hd]⟩
  second T _ _ := ⟨fun x => e.conj (E.diff T x), fun s v => by
    obtain ⟨w, rfl⟩ := e.surjective v
    simp [hd, LinearEquiv.conj_apply], fun x _ _ => (map_zero (e.conj (E.diff T x))).trans
      (smul_zero _).symm, fun x v => by
    obtain ⟨w, rfl⟩ := e.surjective v
    simp [hs, diff_sign, LinearEquiv.conj_apply], fun x w => by
    simp [KoszulForm.ofEquiv, LinearEquiv.conj_apply]⟩

/-- The pullback of `E` to the upper space has the corrections of `E`. -/
theorem hasCorrections_upperForm
    (E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z) :
    HasCorrections (upperForm E) :=
  HasCorrections.ofEquiv (P := upperPullbackObj E) (LinearEquiv.refl ℂ E.carrier) (fun _ => rfl)
    (fun T s v => congrArg (fun x => E.diff T x v) (reducedPart_eq_reducedPoint s).symm)
    fun _ _ => rfl

/-- The projection to the zeros of an entry of `Ad_{g₁}⁻¹ X` commutes with the root subgroups of the
second copy. -/
theorem dropEntry_rootSubgroup_smul (a : Root n 1) {b : Root n 2} (hb : b.copy = 1) (t : ℂ)
    (z : ConfigPoint n 2) : dropEntry a (rootSubgroup (G := GL (Fin n) ℂ) b t • z) =
      rootSubgroup (G := GL (Fin n) ℂ) b t • dropEntry a z := by
  have h : (rootSubgroup (G := GL (Fin n) ℂ) b t).2.1 0 = 1 :=
    Function.update_of_ne (by rw [hb]; exact zero_ne_one) _ _
  have e (z : ConfigPoint n 2) :
      slicedMatrix (rootSubgroup (G := GL (Fin n) ℂ) b t • z) = slicedMatrix z := by
    rw [slicedMatrix_smul, h]
    simp [rootSubgroup]
  refine eq_of_slicedMatrix ?_ rfl rfl
  rw [e, slicedMatrix_dropEntry, slicedMatrix_dropEntry, slicedEntry, slicedEntry, e]

section Step

variable {A : Finset (Root n 1)} {hA : IsWideClosed A} {a : Root n 1} (ha : a ∈ A)
  (hB : IsWideClosed (A.erase a))
  {M : MixedFactorization (entrySpace A hA) fun z => potential n z.1}
  {f : KoszulForm E Aᶜ Subtype.val M}

/-- If a factorization has these corrections, so has its push-forward to the points where one entry
less vanishes. -/
theorem HasCorrections.step (hf : HasCorrections f)
    (hF : (fun z : (entrySpace (A.erase a) hB).Point => potential n z.1) ∈
      (entrySpace (A.erase a) hB).ring)
    (hF' : ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (entrySpace (A.erase a) hB).Point),
      potential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * potential n z.1) :
    HasCorrections (f.step ha hB hF hF') where
  scalar := by
    obtain ⟨q, hq, hq', hd⟩ := hf.scalar
    refine ⟨q ∘ₗ LinearMap.fst ℂ M.carrier M.carrier, hq, fun x v => ?_, fun T hT s v => ?_⟩
    · refine (congrArg (fun w : M.carrier × M.carrier => q w.1)
        (f.stepPair_apply (x, 0) v)).trans ?_
      show q (f.pair (x, 0) _ + (0 : ℂ) • _) = 0
      rw [zero_smul, add_zero, hq']
    · refine (congrArg q (fst_koszul_diff (entryStep (hA := hA) ha hB)
        (F := fun z => potential n z.1) M hF hF' hT s v)).trans ((hd T hT _ _).trans ?_)
      exact congrArg (fun x => E.diff T x _) (UpperPart.part_dropEntry a s.1)
  second T hT h := by
    obtain ⟨C, hC, hp, hs, hi⟩ := hf.second T hT h
    refine ⟨fun x => (C x).prodMap (C x), fun s v => ?_, fun x u v => ?_, fun x v => ?_,
      fun x w => Prod.ext (hi x w) (map_zero (C x))⟩
    · have e (v : M.carrier) : M.diff T ((entryStep (hA := hA) ha hB).retract s) v =
          C (part s.1) v :=
        (hC _ v).trans (congrArg (fun x => C x v) (UpperPart.part_dropEntry a s.1))
      exact (koszul_diff (entryStep (hA := hA) ha hB) (F := fun z => potential n z.1) M hF hF' hT
        (fun b hb t s => Subtype.ext (dropEntry_rootSubgroup_smul a (h b hb) t s.1)) s v).trans
          (Prod.ext (e _) (e _))
    · have h₁ (r : ℂ) (v w : M.carrier) : C x (f.pair u v + r • M.sign w) =
          (-1 : ℂ) ^ (T.card + 1) • (f.pair u (C x v) + r • M.sign (C x w)) := by
        rw [map_add, map_smul, hp, hs, smul_add, smul_comm r]
      have h₂ (v : M.carrier × M.carrier) : (C x).prodMap (C x) (f.stepPair a u v) =
          (-1 : ℂ) ^ (T.card + 1) • f.stepPair a u ((C x).prodMap (C x) v) := by
        rw [f.stepPair_apply, f.stepPair_apply]
        exact Prod.ext (h₁ _ _ _) (h₁ _ _ _)
      exact h₂ v
    · refine Prod.ext (hs x _) ?_
      show C x (-M.sign _) = (-1 : ℂ) ^ (T.card + 1) • -M.sign (C x _)
      rw [map_neg, hs, smul_neg]

end Step

/-- If a factorization on a subspace that contains all points has these corrections, so has the
corresponding one on the whole space. -/
theorem HasCorrections.whole
    {V : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    [Fact ((configurationSpace n 2).IsClosedLocus V)] (hV : ∀ z, z ∈ V)
    {M : MixedFactorization ((configurationSpace n 2).restrictSpace V)
      fun z => potential n z.1} {B : Finset (Root n 1)} {f : KoszulForm E B Subtype.val M}
    (hf : HasCorrections f) : HasCorrections (f.whole hV) := by
  have e (T : Finset (Root n 2)) (s : ConfigPoint n 2) (v : M.carrier) :
      ((toWhole (configurationSpace n 2) hV).pullbackObj M).diff T s v = M.diff T ⟨s, hV s⟩ v :=
    congrArg (fun k : M.carrier →ₗ[ℂ] M.carrier => k v)
      (comap_apply (toWhole (configurationSpace n 2) hV) M.diff T s)
  obtain ⟨q, hq, hq', hd⟩ := hf.scalar
  refine ⟨⟨q, hq, hq', fun T hT s v => (congrArg q (e T s v)).trans (hd T hT _ v)⟩,
    fun T hT h => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.second T hT h
  exact ⟨C, fun s v => (e T s v).trans (hC _ v), h⟩

/-- The extension to `𝒳_2` of a factorization with the rows away from `A` has all rows, and the
corrections stay the same. -/
theorem exists_hasCorrections (A : Finset (Root n 1)) (hA : IsWideClosed A)
    {V : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    [Fact ((configurationSpace n 2).IsClosedLocus V)] (hV : V = entryLocus A hA)
    {M : MixedFactorization ((configurationSpace n 2).restrictSpace V)
      fun z => potential n z.1} {f : KoszulForm E Aᶜ Subtype.val M} (hf : HasCorrections f)
    {R : LargeHomotopyCategory ((configurationSpace n 2).restrictSpace V)
        (fun z => potential n z.1) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}
    (adj : ((configurationSpace n 2).inclusion V).pullbackHomotopy ⊣ R) :
    ∃ P : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (R.obj ((CategoryTheory.Quotient.functor _).obj M) ≅
        (CategoryTheory.Quotient.functor _).obj P) ∧
      ∃ f : KoszulForm E Finset.univ id P, HasCorrections f := by
  induction A using Finset.strongInduction generalizing V with
  | _ A ih =>
    subst hV
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hV : ∀ z, z ∈ entryLocus (n := n) ∅ hA := fun z a ha => absurd ha (Finset.notMem_empty a)
      refine ⟨_, ⟨(adj.rightAdjointUniq (wholeEquivalence _ hV (potential n)).toAdjunction).app _⟩,
        ?_⟩
      have h : ∃ f : KoszulForm E ∅ᶜ id ((toWhole (configurationSpace n 2) hV).pullbackObj M),
          HasCorrections f := ⟨f.whole hV, hf.whole hV⟩
      rwa [Finset.compl_empty] at h
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      let e := entryStep (hA := hA) ha hB
      let i := (configurationSpace n 2).inclusion (entryLocus (A.erase a) hB)
      have hF : (fun z : (entrySpace (A.erase a) hB).Point => potential n z.1) ∈
          (entrySpace (A.erase a) hB).ring := ⟨_, potential_mem n, rfl⟩
      have hF' : ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (entrySpace (A.erase a) hB).Point),
          potential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * potential n z.1 := fun h z =>
        potential_smul h z.1
      obtain ⟨J, ⟨aJ⟩, -⟩ := e.exists_adjoints hF hF'
      obtain ⟨_, h⟩ := hasTwistedAdjoints_entryLocus (A.erase a) hB
      obtain ⟨R', ⟨a'⟩, -⟩ := h (potential n) (potential_mem n) potential_smul
      obtain ⟨P, ⟨p⟩, hP⟩ := ih _ (Finset.erase_ssubset ha) hB rfl (hf.step ha hB hF hF') a'
      obtain ⟨q⟩ := e.nonempty_rightAdjoint_iso M hF hF' aJ
      exact ⟨P, ⟨(adj.rightAdjointUniq ((a'.comp aJ).ofNatIsoLeft
        (pullbackHomotopyComp e.incl i))).app _ ≪≫ R'.mapIso q ≪≫ p⟩, hP⟩

/-- The `k`-th power of the grade involution multiplies a vector by `(-1) ^ k`. -/
theorem involute_pow_ι {V : Type*} [AddCommGroup V] [Module ℂ V] (k : ℕ) (x : V) :
    ((CliffordAlgebra.involute : ExteriorAlgebra ℂ V →ₐ[ℂ] _) ^ k) (ExteriorAlgebra.ι ℂ x) =
      ExteriorAlgebra.ι ℂ ((-1 : ℂ) ^ k • x) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [pow_succ', AlgHom.mul_apply, h, pow_succ', neg_one_mul, neg_smul, map_neg]
    exact CliffordAlgebra.involute_ι _

/-- The part without generators of an element of the product with an exterior algebra. -/
def scalarPart (V W : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    ExteriorAlgebra ℂ V ⊗[ℂ] W →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap ∘ₗ ExteriorAlgebra.algebraMapInv.toLinearMap.rTensor W

/-- The part without generators of `ω ⊗ w` is the scalar part of `ω` times `w`. -/
theorem scalarPart_tmul {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ω : ExteriorAlgebra ℂ V) (w : W) :
    scalarPart V W (ω ⊗ₜ w) = ExteriorAlgebra.algebraMapInv ω • w :=
  rfl

/-- A factorization with these corrections is the product of the pullback of `E` with an exterior
algebra.  The corrections of the second copy of the Borel subgroup are those of `E`.  Without the
terms with generators of the exterior algebra, all are. -/
theorem HasCorrections.exists_gens
    {P : MixedFactorization (configurationSpace n 2) (potential n)}
    {f : KoszulForm E Finset.univ id P} (hf : HasCorrections f) :
    ∃ gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier,
      (∀ z ω w, P.diff ∅ z (gens (ω ⊗ₜ w)) = gens (exteriorPair (knorrerColumns z) ω ⊗ₜ w +
        CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ (part z) w)) ∧
      (∀ ω w, P.sign (gens (ω ⊗ₜ w)) = gens (CliffordAlgebra.involute ω ⊗ₜ E.sign w)) ∧
      (∀ h ω w, P.rep h (gens (ω ⊗ₜ w)) = gens (ExteriorAlgebra.map (LinearMap.mulLeft ℂ
        fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ)) ω ⊗ₜ E.rep (UpperPart.hom Z h) w)) ∧
      (∀ T ≠ ∅, ∀ z, (∀ v, scalarPart _ _ (gens.symm (P.diff T z v)) =
          E.diff T (part z) (scalarPart _ _ (gens.symm v))) ∧
        ((∀ a ∈ T, a.copy = 1) → ∀ ω w, P.diff T z (gens (ω ⊗ₜ w)) =
          gens (CliffordAlgebra.involute^[T.card + 1] ω ⊗ₜ E.diff T (part z) w))) ∧
      ∀ q : P.carrier →ₗ[ℂ] E.carrier, (∀ w, q (f.incl w) = w) →
        (∀ x v, q (f.pair (x, 0) v) = 0) → ∀ v, q v = scalarPart _ _ (gens.symm v) := by
  obtain ⟨gens, h1, hmul⟩ := exists_exterior_equiv f.pair_pair f.incl_injective f.mem_range_incl
  have hinv : ∀ x : Root n 1 → ℂ, CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ x) =
      ExteriorAlgebra.ι ℂ (-x) := fun x => (CliffordAlgebra.involute_ι x).trans (map_neg _ x).symm
  have hsmul (c : ℂ) (x : Root n 1 → ℂ) (v) : c • f.pair (x, 0) v = f.pair (c • x, 0) v := by
    rw [← LinearMap.smul_apply, ← map_smul, Prod.smul_mk, smul_zero]
  have hneg (x : Root n 1 → ℂ) (v) : -f.pair (x, 0) v = f.pair (-x, 0) v := by
    rw [← neg_one_smul ℂ, hsmul, neg_one_smul]
  have hscalar (q : P.carrier →ₗ[ℂ] E.carrier) (hq : ∀ w, q (f.incl w) = w)
      (hq' : ∀ x v, q (f.pair (x, 0) v) = 0) (v) : q v = scalarPart _ _ (gens.symm v) := by
    have key : q ∘ₗ gens.toLinearMap = scalarPart _ _ := TensorProduct.ext' fun ω w => by
      show q (gens (ω ⊗ₜ w)) = _
      rw [scalarPart_tmul]
      induction ω using CliffordAlgebra.left_induction with
      | algebraMap r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
          map_smul, h1, hq]
        rfl
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add, add_smul]
      | ι_mul ω x _ =>
        have e := hmul (x, 0) ω w
        rw [exteriorPair_apply] at e
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, LinearMap.zero_apply,
          add_zero] at e
        rw [show CliffordAlgebra.ι _ x = ExteriorAlgebra.ι ℂ x from rfl, e, hq', map_mul,
          ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply,
          zero_mul, zero_smul]
    rw [← key]
    exact congrArg q (gens.apply_symm_apply v).symm
  refine ⟨gens, fun z ω w => ?_, fun ω w => ?_, fun h ω w => ?_, fun T hT z => ⟨?_, ?_⟩, hscalar⟩
  · rw [map_add, hmul, f.diff_empty, add_comm]
    exact congrArg (f.pair _ _ + ·) (apply_exterior_tmul h1 hmul (θ := fun x => -x)
      (s := CliffordAlgebra.involute) hinv
      (fun x v => (f.base_pair _ (x, 0) v).trans (hneg x _)) (f.base_incl _) ω w)
  · exact apply_exterior_tmul h1 hmul (θ := fun x => -x) hinv
      (fun x v => (f.sign_pair (x, 0) v).trans (hneg x _)) f.sign_incl ω w
  · refine apply_exterior_tmul h1 hmul (fun x => ExteriorAlgebra.map_apply_ι _ x)
      (fun x v => (f.rep_pair h (x, 0) v).trans ?_) (f.rep_incl h) ω w
    simp only [Pi.zero_apply, mul_zero]
    rfl
  · obtain ⟨q, hq, hq', hd⟩ := hf.scalar
    intro v
    rw [← hscalar q hq hq', ← hscalar q hq hq']
    exact hd T hT z v
  · intro h ω w
    obtain ⟨C, hC, hp, -, hi⟩ := hf.second T hT h
    rw [hC, ← AlgHom.coe_pow]
    exact apply_exterior_tmul h1 hmul (θ := fun x => (-1 : ℂ) ^ (T.card + 1) • x)
      (s := CliffordAlgebra.involute ^ (T.card + 1)) (involute_pow_ι _)
      (fun x v => (hp _ (x, 0) v).trans (hsmul _ x _)) (hi _) ω w

end

variable (E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z) in
/-- The value of a right adjoint of the restriction to the upper space: the product of `π̄^* E` with
an exterior algebra.  The corrections of the second copy of the Borel subgroup are those of `E`.
Without the terms with generators of the exterior algebra, all are. -/
theorem exists_rightAdjoint_corrections
    {R : LargeHomotopyCategory (upperSpace n)
        (fun z => potential n ((upperInclusion n).toFun z)) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}
    (adj : (upperInclusion n).pullbackHomotopy ⊣ R) :
    ∃ P : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (R.obj ((CategoryTheory.Quotient.functor _).obj (upperPullbackObj E)) ≅
        (CategoryTheory.Quotient.functor _).obj P) ∧
      ∃ gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier,
        (∀ z ω w, P.diff ∅ z (gens (ω ⊗ₜ w)) = gens (exteriorPair (knorrerColumns z) ω ⊗ₜ w +
          CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ (reducedPart z) w)) ∧
        (∀ ω w, P.sign (gens (ω ⊗ₜ w)) = gens (CliffordAlgebra.involute ω ⊗ₜ E.sign w)) ∧
        (∀ h ω w, P.rep h (gens (ω ⊗ₜ w)) = gens (ExteriorAlgebra.map (LinearMap.mulLeft ℂ
          fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ)) ω ⊗ₜ E.rep ((), h.2) w)) ∧
        ∀ T ≠ ∅, ∀ z, (∀ v, scalarPart _ _ (gens.symm (P.diff T z v)) =
            E.diff T (reducedPart z) (scalarPart _ _ (gens.symm v))) ∧
          ((∀ a ∈ T, a.copy = 1) → ∀ ω w, P.diff T z (gens (ω ⊗ₜ w)) =
            gens (CliffordAlgebra.involute^[T.card + 1] ω ⊗ₜ E.diff T (reducedPart z) w)) := by
  have h₀ : ∃ f : KoszulForm E Finset.univᶜ Subtype.val (upperPullbackObj E),
      HasCorrections f := by
    rw [Finset.compl_univ]
    exact ⟨_, hasCorrections_upperForm E⟩
  obtain ⟨f₀, hf₀⟩ := h₀
  obtain ⟨P, hP, f, hf⟩ := exists_hasCorrections Finset.univ isWideClosed_univ
    entryLocus_univ.symm hf₀ adj
  obtain ⟨gens, hd, hs, hr, hc, -⟩ := hf.exists_gens
  exact ⟨P, hP, gens, hd, hs, hr, hc⟩

/-! ### The corrections of the first copy -/

section

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- Without corrections along a root the differential is invariant along it. -/
theorem lie_diff_of_diff_eq_zero {X : MixedFactorization S F} {a : Root n ℓ}
    (ha : X.diff {a} = 0) (v : X.carrier) (z : S.Point) :
    S.lie X.rep a (fun y => X.diff ∅ y v) z = X.diff ∅ z (S.lie X.rep a (fun _ => v) z) := by
  let m : Finset (Root n ℓ) → S.Point → X.carrier := Forms.single ∅ fun _ => v
  have hm : m ∅ = fun _ => v := Forms.single_apply_self _ _
  have hm' : m {a} = 0 := Forms.single_apply_ne (Finset.singleton_ne_empty a) _
  have hact (u : Finset (Root n ℓ) → S.Point → X.carrier) (y : S.Point) :
      S.act X.sign X.sign X.diff u {a} y = -X.diff ∅ y (u {a} y) := by
    have hp : ({a} : Finset (Root n ℓ)).powerset = {∅, {a}} := by
      ext T
      simp [Finset.subset_singleton_iff]
    simp [BorelSpace.act, Forms.mul, hp, conjParity, ha, sign_diff_empty, X.sign_sign]
  have h₀ : X.total m ∅ = fun y => X.diff ∅ y v := funext fun y => by
    rw [total_apply_empty, hm]
  have h₁ : X.total m {a} = S.lie X.rep a fun _ => v := funext fun y => by
    show S.ce X.rep m {a} y + S.act X.sign X.sign X.diff m {a} y = _
    rw [ce_root, hact, hm, hm', Pi.zero_apply, map_zero, neg_zero, add_zero]
  have h₂ := congrFun (congrFun (X.total_total m (single_mem_cochains ∅ (const_mem_regularMaps v)))
    {a}) z
  replace h₂ : S.ce X.rep (X.total m) {a} z + S.act X.sign X.sign X.diff (X.total m) {a} z = _ := h₂
  rw [ce_root, hact, h₀, h₁, ← sub_eq_add_neg] at h₂
  exact sub_eq_zero.1 (h₂.trans (by rw [potentialMul, hm', Pi.zero_apply, smul_zero]))

end

/-- The inverse of an element of a root subgroup of the first copy conjugates `Y₁ - Ad_{g₁⁻¹ g₂} Y₂`
by the inverse transvection. -/
theorem dualMatrix_smul {a : Root n 2} (ha : a.copy = 0) (t : ℂ) (z : ConfigPoint n 2) :
    dualMatrix ((rootSubgroup a t : EquivGroup (GL (Fin n) ℂ) n 2)⁻¹ • z) =
      Matrix.transvection a.row a.col (-t) * dualMatrix z *
        Matrix.transvection a.row a.col t := by
  set h : EquivGroup (GL (Fin n) ℂ) n 2 := (rootSubgroup a t)⁻¹ with hh
  let b : GL (Fin n) ℂ := borelTransvection a.row a.col a.row_lt_col t
  have h0 : (h.2.1 0 : GL (Fin n) ℂ) = b⁻¹ := by
    simp [hh, rootSubgroup, ha, b]
  have h1 : (h.2.1 1 : GL (Fin n) ℂ) = 1 := by
    simp [hh, rootSubgroup, ha]
  have hG : h.1 = 1 := inv_one
  have hs : h.2.2 = 1 := inv_one
  have hg : ((h • z).g 0)⁻¹ * (h • z).g 1 = b⁻¹ * ((z.g 0)⁻¹ * z.g 1) := by
    simp [smul_g, h0, h1, hG, mul_assoc]
  have hY : (h • z).Y 0 = (b⁻¹).val * z.Y 0 * b.val := by
    simp [smul_Y, h0, hs]
  have hY' : (h • z).Y 1 = z.Y 1 := by
    simp [smul_Y, h1, hs]
  rw [dualMatrix, dualMatrix, hg, hY, hY']
  show _ = (b⁻¹).val * _ * b.val
  simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- If a matrix `M` is conjugated by the transvections at `(i, j)`, the derivative of the entry
`(i, j)` at zero is `M i i - M j j`. -/
theorem hasDerivAt_conj_transvection {i j : Fin n} (M : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℂ => (Matrix.transvection i j (-t) * M * Matrix.transvection i j t) i j)
      (M i i - M j j) 0 := by
  simp only [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same]
  have h := hasDerivAt_id (0 : ℂ)
  have e := ((h.neg.mul_const (M j j)).const_add (M i j)).add
    (h.mul ((h.neg.mul_const (M j i)).const_add (M i i)))
  refine e.congr_deriv ?_
  simp
  ring

/-- A point where the matrix `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` has different diagonal entries. -/
theorem exists_dualMatrix_ne {i j : Fin n} (hij : i < j) :
    ∃ z : ConfigPoint n 2, dualMatrix z i i ≠ dualMatrix z j j := by
  let g : GL (Fin n) ℂ := ⟨Matrix.transvection j i 1, Matrix.transvection j i (-1),
    by rw [Matrix.transvection_mul_transvection_same _ _ hij.ne']; simp,
    by rw [Matrix.transvection_mul_transvection_same _ _ hij.ne']; simp⟩
  let z : ConfigPoint n 2 :=
    { X := 0, g := ![1, g], Y := ![0, Matrix.single i j 1],
      Y_strict := fun k p q h => by
        fin_cases k
        · rfl
        · exact Matrix.single_apply_of_ne _ _ _ _ _ fun e => h.not_gt (e.1 ▸ e.2 ▸ hij) }
  refine ⟨z, ?_⟩
  have h : dualMatrix z = -(Matrix.transvection j i 1 * Matrix.single i j 1 *
      Matrix.transvection j i (-1)) := by
    simp [dualMatrix, z, g]
  rw [h, Matrix.neg_apply, Matrix.neg_apply, Matrix.mul_transvection_apply_same,
    Matrix.mul_transvection_apply_of_ne _ _ _ _ hij.ne', Matrix.transvection_mul_apply_same,
    Matrix.transvection_mul_apply_of_ne _ _ _ _ hij.ne,
    Matrix.transvection_mul_apply_of_ne _ _ _ _ hij.ne]
  simp [hij.ne, hij.ne']
  norm_num

/-- In the product of `π̄^* E` with the Koszul factorization no correction along a root of the first
copy vanishes. -/
theorem diff_root_ne_zero {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
    [Nontrivial E.carrier] {P : MixedFactorization (configurationSpace n 2) (potential n)}
    (gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier) {a : Root n 2}
    (ha : a.copy = 0)
    (hr : ∀ t ω w, P.rep (rootSubgroup a t) (gens (ω ⊗ₜ w)) =
      gens (ω ⊗ₜ E.rep (rootSubgroup a t) w))
    (hd : ∀ z w, ∃ u, P.diff ∅ z (gens (1 ⊗ₜ w)) =
      gens (ExteriorAlgebra.ι ℂ (knorrerColumns z).1 ⊗ₜ w + 1 ⊗ₜ u)) : P.diff {a} ≠ 0 := by
  intro h0
  obtain ⟨z, hz⟩ := exists_dualMatrix_ne a.row_lt_col
  obtain ⟨w, hw⟩ := exists_ne (0 : E.carrier)
  let c : ExteriorAlgebra ℂ (Root n 1 → ℂ) →ₗ[ℂ] ℂ :=
    ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
      CliffordAlgebra.contractLeft (LinearMap.proj (a.moveTo 0))
  let q : P.carrier →ₗ[ℂ] E.carrier :=
    (TensorProduct.lid ℂ E.carrier).toLinearMap ∘ₗ c.rTensor E.carrier ∘ₗ gens.symm.toLinearMap
  have hq (ω w) : q (gens (ω ⊗ₜ w)) = c ω • w := by
    simp [q]
  have hc : c 1 = 0 := by
    simp [c]
  have hcι (x) : c (ExteriorAlgebra.ι ℂ x) = x (a.moveTo 0) := by
    have h : CliffordAlgebra.contractLeft (LinearMap.proj (a.moveTo 0)) (ExteriorAlgebra.ι ℂ x) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Root n 1 → ℂ)) (x (a.moveTo 0)) :=
        CliffordAlgebra.contractLeft_ι _ _ _
    simp [c, h]
  let y (s : ConfigPoint n 2) : ℂ := dualMatrix s a.row a.col
  have hqd (s : ConfigPoint n 2) (w) : q (P.diff ∅ s (gens (1 ⊗ₜ w))) = y s • w := by
    obtain ⟨u, hu⟩ := hd s w
    rw [hu, map_add, map_add, hq, hq, hc, zero_smul, add_zero, hcι]
    rfl
  have hqr (t v) : q (P.rep (rootSubgroup a t) v) = E.rep (rootSubgroup a t) (q v) := by
    obtain ⟨v, rfl⟩ := gens.surjective v
    induction v with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | tmul ω w => rw [hr, hq, hq, map_smul]
  let d (t : ℂ) : E.carrier := E.rep (rootSubgroup a t) w
  have hd' : d ∈ regularMaps polyRing E.carrier := by
    simpa using comp_mem_regularMaps (R' := polyRing)
      (fun t => (rootSubgroup a ((1 : ℂ) * t) : EquivGroup Unit n 2))
      (fun f hf => comp_rootSubgroup_mem_polyRing a 1 hf) (E.rational w)
  have hd0 : d 0 = w := by
    simp [d, rootSubgroup_zero]
  have h₁ : q ((configurationSpace n 2).lie P.rep a
      (fun s => P.diff ∅ s (gens (1 ⊗ₜ w))) z) =
        (dualMatrix z a.row a.row - dualMatrix z a.col a.col) • w + y z • curveDeriv d := by
    have e := curveDeriv_linearMap (q ∘ₗ LinearMap.proj (z : (configurationSpace n 2).Point))
      (curve_mem P.rational a (P.homogeneous.regular ∅ (gens (1 ⊗ₜ w))))
    refine e.symm.trans (curveDeriv_eq fun φ => ?_)
    have hy : HasDerivAt
        (fun t => y ((rootSubgroup a t : EquivGroup (GL (Fin n) ℂ) n 2)⁻¹ • z))
        (dualMatrix z a.row a.row - dualMatrix z a.col a.col) 0 := by
      simp only [y, dualMatrix_smul ha]
      exact hasDerivAt_conj_transvection _
    refine ((hy.mul (hasDerivAt_curveDeriv hd' φ)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    · rw [map_add, map_smul, map_smul, hd0, rootSubgroup_zero, inv_one, one_smul]
      rfl
    · exact (congrArg φ ((hqr t _).trans ((congrArg _ (hqd _ w)).trans (map_smul _ _ _)))).trans
        (map_smul φ _ _)
  have h₂ : (configurationSpace n 2).lie P.rep a (fun _ => gens (1 ⊗ₜ w)) z =
      gens (1 ⊗ₜ curveDeriv d) := by
    have e := curveDeriv_linearMap (LinearMap.proj (z : (configurationSpace n 2).Point))
      (curve_mem P.rational a (const_mem_regularMaps (R := (configurationSpace n 2).ring)
        (gens (1 ⊗ₜ w))))
    refine e.symm.trans (Eq.trans ?_ (curveDeriv_linearMap
      (gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ E.carrier 1) hd'))
    exact congrArg curveDeriv (funext fun t => hr t 1 w)
  have key := congrArg q (lie_diff_of_diff_eq_zero h0 (gens (1 ⊗ₜ w)) z)
  rw [h₁, h₂, hqd, add_eq_right] at key
  exact hw ((smul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hz))

end FurtherNotions.OblomkovRozansky

end
