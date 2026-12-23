import Canon.Lemmas.Cluster.SemifieldSeed.RankTwo
import Canon.Lemmas.Links.Proofs.Cluster.ExchangeBinomial

/-!
# Seeds with frozen variables as seeds with coefficients

A seed in the proof of the Laurent phenomenon (`Cluster.LaurentPhenomenon.Seed`) has a variable for
every exchangeable and every frozen label, and its coefficients lie in an abelian group `P`. For a
semifield `P` let `F` be a field that is an algebra over the group ring of `P × Trop(m)`, where `m`
is the type of frozen labels. The seeds whose frozen variables are the generators of the tropical
semifield, whose variables are algebraically independent over `ℤP` and generate `F` with it, are the
labelled seeds `(x, y, B)` in `F` with coefficients in `P × Trop(m)`.

## Main results

* `Published.Links.LaurentSeed.seedEquiv`: the two kinds of seeds.
* `Published.Links.LaurentSeed.newVar_eq`: the new variables agree.
* `Published.Links.LaurentSeed.isStep_iff`: the mutations agree.
* `Published.Links.LaurentSeed.seedEquiv_op`: the opposite seeds agree.
-/

namespace Published.Links.LaurentSeed

open ClusterAlgebra _root_.Cluster _root_.Cluster.LaurentPhenomenon AddMonoidAlgebra
open Published.Cluster

attribute [local instance] prodSemifield

variable (P : Type*) [CoefficientSemifield P] {n : Type*} (m : Type*) (F : Type*) [Field F]
  [Algebra (MonoidAlgebra ℤ (P × TropicalSemifield m)) F]

/-- The map from the group ring of `P` to a field over the group ring of `P × Trop(m)`. -/
noncomputable def scalars : MonoidAlgebra ℤ P →+* F :=
  (algebraMap (MonoidAlgebra ℤ (P × TropicalSemifield m)) F).comp
    (MonoidAlgebra.mapDomainRingHom ℤ (MonoidHom.inl P (TropicalSemifield m)))

variable {P m F}

/-- The image of an element of the group ring with one term. -/
theorem algebraMap_single (q : P × TropicalSemifield m) (c : ℤ) :
    algebraMap (MonoidAlgebra ℤ (P × TropicalSemifield m)) F (MonoidAlgebra.single q c) =
      c * SemifieldSeed.coeff q := by
  rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single, zsmul_eq_mul, map_mul,
    map_intCast]
  simp [SemifieldSeed.coeff]

variable [DecidableEq m]

/-- The frozen variables of the seed are the generators of the tropical semifield. -/
def HasFrozenVariables (S : Seed n m P F) : Prop :=
  ∀ l, (S.X (Sum.inr l) : F) =
    SemifieldSeed.coeff ((1, TropicalSemifield.gen l) : P × TropicalSemifield m)

variable [Fintype m]

/-- An element of the tropical semifield is a monomial in the generators. -/
theorem prod_gen (a : TropicalSemifield m) :
    ∏ l, TropicalSemifield.gen l ^ Tropical.untrop (a l) = a := by
  conv_rhs => rw [← Finset.univ_prod_mulSingle a]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [TropicalSemifield.gen, ← Pi.mulSingle_zpow]
  congr 1
  apply Tropical.untrop_injective
  simp

/-- A coefficient in `P × Trop(m)` is a coefficient in `P` times a monomial in the frozen
variables. -/
theorem coeff_eq {S : Seed n m P F} (hS : HasFrozenVariables S) (q : P × TropicalSemifield m) :
    (SemifieldSeed.coeff q : F) = scalars P m F (MonoidAlgebra.of ℤ P q.1) *
      ((∏ l, S.X (Sum.inr l) ^ Tropical.untrop (q.2 l) : Fˣ) : F) := by
  have h : q = (q.1, 1) * ∏ l, ((1, TropicalSemifield.gen l) : P × TropicalSemifield m) ^
      Tropical.untrop (q.2 l) :=
    Prod.ext (by simp [Prod.fst_prod]) (by simp [Prod.snd_prod, prod_gen])
  conv_lhs => rw [h, map_mul, map_prod]
  congr 1
  · simp [scalars, SemifieldSeed.coeff]
  · simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, hS _, map_zpow]

variable [Fintype n] [DecidableEq n]

/-- The value of a polynomial in the exchangeable variables is the value of its Laurent
polynomial. -/
theorem ev_toLaurent {S : Seed n m P F} (hS : HasFrozenVariables S)
    (q : MvPolynomial n (MonoidAlgebra ℤ (P × TropicalSemifield m))) :
    S.ev (scalars P m F) (toLaurent (SemifieldSeed.semifieldRule P).ψ q) =
      MvPolynomial.aeval (fun i => (S.X (Sum.inl i) : F)) q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [toLaurent, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.aeval_C]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs => rw [map_add, map_add, map_add, hr, hs]
    | single q c =>
      have h' : (MonoidAlgebra.lift ℤ _ _ (coeffMono (n := n) (m := m)
          (SemifieldSeed.semifieldRule P).ψ)).toRingHom (MonoidAlgebra.single q c) =
          (c : AddMonoidAlgebra (MonoidAlgebra ℤ P) (n ⊕ m → ℤ)) *
            coeffMono (SemifieldSeed.semifieldRule P).ψ q := by
        simp
      refine (congrArg (S.ev _) h').trans ?_
      rw [algebraMap_single, coeff_eq hS q, map_mul, map_intCast]
      congr 1
      simp only [coeffMono, MonoidHom.coe_mk, OneHom.coe_mk, S.ev_single, Fintype.prod_sum_type]
      simp [SemifieldSeed.semifieldRule]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, toLaurent, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X, S.ev_single_single]

/-- The variables of a seed satisfy no Laurent relation over `ℤP` exactly when the exchangeable ones
are algebraically independent over the group ring of `P × Trop(m)`. -/
theorem injective_ev_iff {S : Seed n m P F} (hS : HasFrozenVariables S) :
    Function.Injective (S.ev (scalars P m F)) ↔
      AlgebraicIndependent (MonoidAlgebra ℤ (P × TropicalSemifield m))
        fun i => (S.X (Sum.inl i) : F) := by
  constructor
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    rw [← ev_toLaurent hS] at hq
    exact toLaurent_injective (h (hq.trans (map_zero _).symm) |>.trans (map_zero _).symm)
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
    obtain ⟨N, q, hq⟩ := exists_toLaurent r
    have h1 : q = 0 := by
      refine (injective_iff_map_eq_zero _).1 h q ?_
      have h2 := ev_toLaurent hS q
      rw [hq, map_mul, hr, mul_zero] at h2
      exact h2.symm
    rw [h1, map_zero] at hq
    have h3 := congrArg (fun z => single (-Sum.elim (fun _ => (N : ℤ)) 0) 1 * z) hq
    simpa [← mul_assoc, single_mul_single, ← one_def] using h3.symm

omit [Fintype n] [DecidableEq n] in
/-- All variables and `ℤP` generate the same subfield as the exchangeable variables and the group
ring of `P × Trop(m)`. -/
theorem closure_eq {S : Seed n m P F} (hS : HasFrozenVariables S) :
    Subfield.closure (Set.range (scalars P m F) ∪ Set.range fun l => (S.X l : F)) =
      Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ (P × TropicalSemifield m)) F) ∪
        Set.range fun i => (S.X (Sum.inl i) : F)) := by
  apply le_antisymm <;> rw [Subfield.closure_le]
  · rintro z (⟨r, rfl⟩ | ⟨l | l, rfl⟩)
    · exact Subfield.subset_closure (.inl ⟨_, rfl⟩)
    · exact Subfield.subset_closure (.inr ⟨l, rfl⟩)
    · refine Subfield.subset_closure (.inl ?_)
      dsimp only
      rw [hS]
      exact ⟨_, rfl⟩
  · rintro z (⟨r, rfl⟩ | ⟨l, rfl⟩)
    · induction r using MonoidAlgebra.induction_linear with
      | zero => simp [zero_mem]
      | add r s hr hs => rw [map_add]; exact add_mem hr hs
      | single q c =>
        rw [algebraMap_single, coeff_eq hS, Units.coe_prod, SetLike.mem_coe]
        refine mul_mem (intCast_mem _ c) (mul_mem (Subfield.subset_closure (.inl ⟨_, rfl⟩))
          (prod_mem fun l _ => ?_))
        rw [Units.val_zpow_eq_zpow_val]
        exact zpow_mem (Subfield.subset_closure (.inr ⟨Sum.inr l, rfl⟩)) _
    · exact Subfield.subset_closure (.inr ⟨Sum.inl l, rfl⟩)

/-- The conditions on a seed with frozen variables: the exchange matrix is skew-symmetrizable, the
frozen variables are the generators of the tropical semifield, the variables satisfy no
Laurent relation over `ℤP`, and they generate the field together with `ℤP`. -/
structure IsClusterSeed (S : Seed n m P F) : Prop where
  /-- The exchange matrix is skew-symmetrizable. -/
  skewSymmetrizable : (exchangeMatrix S.D).IsSkewSymmetrizable
  /-- The frozen variables are the generators of the tropical semifield. -/
  frozen : HasFrozenVariables S
  /-- The variables satisfy no Laurent relation. -/
  injective : Function.Injective (S.ev (scalars P m F))
  /-- The variables and the scalars generate the field. -/
  generates : Subfield.closure (Set.range (scalars P m F) ∪ Set.range fun l => (S.X l : F)) = ⊤

/-- The seeds `Cluster.LaurentPhenomenon.Seed` with coefficients in a semifield `P` and frozen
labels `m` whose variables are algebraically independent and generate the field `F` are the labelled
seeds `Cluster.SemifieldSeed` in `F` with coefficients in `P × Trop(m)`. The cluster is the family
of exchangeable variables; coefficients and exchange matrix correspond as in
`Published.Links.LaurentSeed.dataEquiv`. -/
noncomputable def seedEquiv : {S : Seed n m P F // IsClusterSeed S} ≃
    SemifieldSeed (P × TropicalSemifield m) F n where
  toFun S :=
    { x := fun i => S.1.X (Sum.inl i)
      y := (dataEquiv ⟨S.1.D, S.2.skewSymmetrizable⟩).y
      B := (dataEquiv ⟨S.1.D, S.2.skewSymmetrizable⟩).B
      algebraicIndependent := (injective_ev_iff S.2.frozen).1 S.2.injective
      generates := (closure_eq S.2.frozen).symm.trans S.2.generates
      skewSymmetrizable := (dataEquiv ⟨S.1.D, S.2.skewSymmetrizable⟩).skewSymmetrizable }
  invFun T :=
    ⟨{ D := (dataEquiv.symm ⟨T.y, T.B, T.skewSymmetrizable⟩).1
       X := Sum.elim (fun i => Units.mk0 (T.x i) (T.algebraicIndependent.ne_zero i)) fun l =>
          Units.mk0 (SemifieldSeed.coeff ((1, TropicalSemifield.gen l) : P × TropicalSemifield m))
            ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero },
      { skewSymmetrizable := (dataEquiv.symm ⟨T.y, T.B, T.skewSymmetrizable⟩).2
        frozen := fun _ => rfl
        injective := (injective_ev_iff fun _ => rfl).2 T.algebraicIndependent
        generates := (closure_eq fun _ => rfl).trans T.generates }⟩
  left_inv S := by
    obtain ⟨⟨D, X⟩, hS⟩ := S
    refine Subtype.ext (congrArg₂ Seed.mk
      (congrArg Subtype.val (dataEquiv.symm_apply_apply ⟨D, hS.skewSymmetrizable⟩)) (funext fun l => ?_))
    rcases l with l | l
    · exact Units.ext rfl
    · exact Units.ext (hS.frozen l).symm
  right_inv T := by
    ext <;> rfl

/-- The value of the Laurent polynomial `Cluster.LaurentPhenomenon.newVar` is the cluster variable
`Cluster.SemifieldSeed.exchangeVariable`, the new variable of the mutated seed
`Cluster.SemifieldSeed.mutate`. -/
theorem newVar_eq (S : {S : Seed n m P F // IsClusterSeed S}) (k : n) :
    S.1.ev (scalars P m F) (newVar (SemifieldSeed.semifieldRule P) S.1.D k) =
      ((seedEquiv S).mutate k).x k := by
  obtain ⟨S, hS⟩ := S
  set T := seedEquiv ⟨S, hS⟩ with hT
  have hx : ∀ i, (S.X (Sum.inl i) : F) = T.x i := fun _ => rfl
  have hB : ∀ i j, T.B i j = S.D.col j (Sum.inl i) := fun _ _ => rfl
  set v := S.D.col k with hv
  -- the two coefficients in terms of the frozen variables
  have h1 : (SemifieldSeed.coeff (T.y k) : F) = scalars P m F (MonoidAlgebra.of ℤ P (S.D.y k)) *
      ((∏ l, S.X (Sum.inr l) ^ v (Sum.inr l) : Fˣ) : F) :=
    coeff_eq hS.frozen _
  have h2 : (SemifieldSeed.coeff (T.y k + 1) : F) =
      scalars P m F (MonoidAlgebra.of ℤ P (S.D.y k + 1)) *
        ((∏ l, S.X (Sum.inr l) ^ min (v (Sum.inr l)) 0 : Fˣ) : F) :=
    coeff_eq hS.frozen _
  -- the two monomials
  have hn : ∀ i (z : ℤ), (((S.X (Sum.inl i)) ^ max z 0 : Fˣ) : F) = T.x i ^ z.toNat := by
    intro i z
    rw [← Int.toNat_eq_max, zpow_natCast, Units.val_pow_eq_pow_val, hx]
  have h3 : ((∏ l, S.X l ^ posPart' v l : Fˣ) : F) = (∏ i, T.x i ^ (T.B i k).toNat) *
      ((∏ l, S.X (Sum.inr l) ^ v (Sum.inr l) : Fˣ) *
        ((∏ l, S.X (Sum.inr l) ^ min (v (Sum.inr l)) 0 : Fˣ) : F)⁻¹) := by
    rw [Fintype.prod_sum_type, Units.val_mul, Units.coe_prod, ← Units.val_inv_eq_inv_val,
      ← Units.val_mul, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [posPart', hn, hB]
    · congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_neg, ← zpow_add, posPart']
      congr 1
      omega
  have h4 : ((∏ l, S.X l ^ posPart' (-v) l : Fˣ) : F) = (∏ i, T.x i ^ (-T.B i k).toNat) *
      ((∏ l, S.X (Sum.inr l) ^ min (v (Sum.inr l)) 0 : Fˣ) : F)⁻¹ := by
    rw [Fintype.prod_sum_type, Units.val_mul, Units.coe_prod, ← Units.val_inv_eq_inv_val,
      ← Finset.prod_inv_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [posPart', hn, hB]; rfl
    · congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_neg, posPart', Pi.neg_apply]
      congr 1
      omega
  have hk : (T.mutate k).x k = T.exchangeVariable k := Function.update_self k _ _
  rw [hk, newVar, map_mul, S.ev_single_neg_single, binom, map_add, S.ev_single, S.ev_single,
    SemifieldSeed.exchangeVariable, h1, h2, h3, h4, Units.val_inv_eq_inv_val, hx]
  let ρ : P →* F := (scalars P m F).toMonoidHom.comp (MonoidAlgebra.of ℤ P)
  have h5 : scalars P m F (MonoidAlgebra.of ℤ P (S.D.y k + 1)) ≠ 0 :=
    ((Group.isUnit _).map ρ).ne_zero
  have h6 : scalars P m F ((SemifieldSeed.semifieldRule P).ψ
      (S.D.y k * ((SemifieldSeed.semifieldRule P).h (S.D.y k))⁻¹) : (MonoidAlgebra ℤ P)ˣ) =
        scalars P m F (MonoidAlgebra.of ℤ P (S.D.y k)) *
          (scalars P m F (MonoidAlgebra.of ℤ P (S.D.y k + 1)))⁻¹ :=
    (map_mul ρ _ _).trans (congrArg _ (map_inv ρ _))
  have h7 : scalars P m F ((SemifieldSeed.semifieldRule P).ψ
      ((SemifieldSeed.semifieldRule P).h (S.D.y k))⁻¹ : (MonoidAlgebra ℤ P)ˣ) =
          (scalars P m F (MonoidAlgebra.of ℤ P (S.D.y k + 1)))⁻¹ := map_inv ρ _
  rw [h6, h7]
  have h8 := T.algebraicIndependent.ne_zero k
  field_simp

/-- The relation `Cluster.LaurentPhenomenon.Seed.IsStep`, by the rule `p ↦ p ⊕ 1` of the semifield,
is the seed mutation `Cluster.SemifieldSeed.mutate`. -/
theorem isStep_iff (S S' : {S : Seed n m P F // IsClusterSeed S}) (k : n) :
    S.1.IsStep (SemifieldSeed.semifieldRule P) (scalars P m F) k S'.1 ↔
      seedEquiv S' = (seedEquiv S).mutate k := by
  have hmut := dataEquiv_mut (SemifieldSeed.semifieldRule P) (fun _ => rfl) ⟨S.1.D, S.2.skewSymmetrizable⟩ k
  constructor
  · intro h
    have hD : dataEquiv ⟨S'.1.D, S'.2.skewSymmetrizable⟩ = (dataEquiv ⟨S.1.D, S.2.skewSymmetrizable⟩).mutate k := by
      rw [← hmut]
      exact congrArg dataEquiv (Subtype.ext h.data)
    refine SemifieldSeed.ext (funext fun i => ?_) (congrArg YSeed.y hD) (congrArg YSeed.B hD)
    by_cases hi : i = k
    · subst hi
      exact h.new.trans (newVar_eq S i)
    · rw [SemifieldSeed.mutate_x_of_ne _ hi]
      exact congrArg Units.val (h.others (Sum.inl i) (by simpa using hi))
  · intro h
    have hx := congrArg SemifieldSeed.x h
    refine ⟨?_, fun l hl => Units.ext ?_, ?_⟩
    · have hD : dataEquiv ⟨S'.1.D, S'.2.skewSymmetrizable⟩ = (dataEquiv ⟨S.1.D, S.2.skewSymmetrizable⟩).mutate k :=
        YSeed.ext (congrArg SemifieldSeed.y h) (congrArg SemifieldSeed.B h)
      rw [← hmut] at hD
      exact congrArg Subtype.val (dataEquiv.injective hD)
    · rcases l with i | l
      · exact (congrFun hx i).trans (SemifieldSeed.mutate_x_of_ne _ (by simpa using hl))
      · rw [S'.2.frozen, S.2.frozen]
    · exact (congrFun hx k).trans (newVar_eq S k).symm

omit [DecidableEq n] in
/-- The opposite seed satisfies the same conditions. -/
theorem isClusterSeed_op {S : Seed n m P F} (hS : IsClusterSeed S) : IsClusterSeed S.op where
  skewSymmetrizable := isSkewSymmetrizable_op hS.skewSymmetrizable
  frozen := hS.frozen
  injective := hS.injective
  generates := hS.generates

/-- The seed with the opposite data `Cluster.LaurentPhenomenon.Data.op` and the same variables is
the opposite seed `Published.Cluster.oppositeSeed`. -/
theorem seedEquiv_op (S : {S : Seed n m P F // IsClusterSeed S}) :
    seedEquiv ⟨S.1.op, isClusterSeed_op S.2⟩ = oppositeSeed (seedEquiv S) := by
  ext <;> rfl

end Published.Links.LaurentSeed
