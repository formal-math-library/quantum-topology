/-
Elements of the enveloping algebra with equal traces along cycles of tensor powers.
-/
import Canon.Lemmas.Lie.Cabling
import Canon.Lemmas.Lie.EnvelopingPowerSpan
import Canon.Lemmas.StrandChord.LieWeight.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Series in the enveloping algebra with equal traces

An element of an algebra whose trace vanishes in every irreducible representation has vanishing
trace, also after composition with an endomorphism commuting with the representation
(`LinearMap.trace_mul_eq_zero_of_forall_irreducible`).

Let `g` be perfect and let `u`, `v` be series with coefficients in `U(g)`, constant term `1` and
counit `1`.  Suppose that for a family `X` of invariant series on the tensor powers the trace of
`Δ^(m) u ⋅ X_m` followed by the cyclic move is, in every irreducible representation, `a ^ m` times
the trace of `u`, and likewise for `v` with a scalar series `θ`.  Then `u` and `v` have the same
traces (`UniversalEnvelopingAlgebra.trace_coeff_eq_of_cycle`): at the lowest failing degree the
trace of the cyclic image of the difference on `n` factors is affine in `n`, while it is a
polynomial in `n` without constant and linear terms, as the powers `x ^ j` span.
-/

open scoped TensorProduct

noncomputable section

namespace LinearMap

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]

/-- The trace is additive along an invariant subspace. -/
theorem trace_restrict_add_trace_mapQ [FiniteDimensional k W] (f : W →ₗ[k] W)
    {S : Submodule k W} (hf : ∀ x ∈ S, f x ∈ S) :
    LinearMap.trace k S (f.restrict hf) + LinearMap.trace k (W ⧸ S) (S.mapQ S f hf) =
      LinearMap.trace k W f := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  set p : W →ₗ[k] S := S.projectionOnto C hC
  set s : (W ⧸ S) →ₗ[k] W := C.subtype ∘ₗ (S.quotientEquivOfIsCompl C hC).toLinearMap
  have h1 : f.restrict hf = p ∘ₗ (f ∘ₗ S.subtype) := by
    ext x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨f x, hf x x.2⟩).symm
  have hs : ∀ z, S.mkQ (s z) = z := fun z =>
    S.mk_quotientEquivOfIsCompl_apply hC z
  have h2 : S.mapQ S f hf = S.mkQ ∘ₗ (f ∘ₗ s) := by
    refine LinearMap.ext fun z => ?_
    conv_lhs => rw [← hs z]
    rfl
  have h3 : S.subtype ∘ₗ p + s ∘ₗ S.mkQ = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp
      (hC.sup_eq_top ▸ Submodule.mem_top : x ∈ S ⊔ C)
    have hy0 : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hy
    have hzs : (S.quotientEquivOfIsCompl C hC) (S.mkQ z) = ⟨z, hz⟩ :=
      S.quotientEquivOfIsCompl_apply_mk_right hC ⟨z, hz⟩
    simp only [p, s, LinearMap.add_apply, LinearMap.comp_apply, map_add, hy0, map_zero, zero_add,
      LinearEquiv.coe_coe, hzs, Submodule.projectionOnto_apply_left hC ⟨y, hy⟩,
      Submodule.projectionOnto_apply_right hC ⟨z, hz⟩]
    simp
  rw [h1, h2, trace_comp_comm', trace_comp_comm' (f ∘ₗ s) S.mkQ, ← map_add,
    LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, h3, LinearMap.comp_id]

variable [IsAlgClosed k] {A : Type*} [Ring A] [Algebra k A]

/-- An element whose trace vanishes in every irreducible representation has vanishing trace after
composition with an endomorphism commuting with the representation. -/
theorem trace_mul_eq_zero_of_forall_irreducible (y : A)
    (h : ∀ (d : ℕ) (η : A →ₐ[k] Module.End k (Fin d → k)),
      (∀ S : Submodule k (Fin d → k), (∀ a, ∀ v ∈ S, η a v ∈ S) → S = ⊥ ∨ S = ⊤) →
      LinearMap.trace k _ (η y) = 0)
    [FiniteDimensional k W] (η : A →ₐ[k] Module.End k W) (b : Module.End k W)
    (hb : ∀ a, Commute (η a) b) : LinearMap.trace k W (η y * b) = 0 := by
  induction hn : Module.finrank k W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    have split : ∀ S : Submodule k W, S ≠ ⊥ → S ≠ ⊤ → (∀ a, ∀ v ∈ S, η a v ∈ S) →
        (∀ v ∈ S, b v ∈ S) → LinearMap.trace k W (η y * b) = 0 := by
      intro S hS0 hS1 hηS hbS
      let ηS : A →ₐ[k] Module.End k S :=
        AlgHom.ofLinearMap
          { toFun := fun a => (η a).restrict (hηS a)
            map_add' := fun a a' => LinearMap.ext fun v => Subtype.ext (by simp)
            map_smul' := fun r a => LinearMap.ext fun v => Subtype.ext (by simp) }
          (LinearMap.ext fun v => Subtype.ext (by simp))
          (fun a a' => LinearMap.ext fun v => Subtype.ext (by simp))
      let ηQ : A →ₐ[k] Module.End k (W ⧸ S) :=
        AlgHom.ofLinearMap
          { toFun := fun a => S.mapQ S (η a) (hηS a)
            map_add' := fun a a' => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp)
            map_smul' := fun r a => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp) }
          (Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp))
          (fun a a' => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp))
      have hlt : Module.finrank k S < n := hn ▸ Submodule.finrank_lt hS1
      have hlt' : Module.finrank k (W ⧸ S) < n := by
        have := Submodule.finrank_quotient_add_finrank S
        have : 0 < Module.finrank k S :=
          Nat.pos_of_ne_zero fun e => hS0 (Submodule.finrank_eq_zero.mp e)
        omega
      rw [← trace_restrict_add_trace_mapQ (η y * b) (fun v hv => hηS y _ (hbS v hv))]
      have e1 := ih _ hlt ηS (b.restrict hbS)
        (fun a => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (hb a).eq v.1)) rfl
      have e2 := ih _ hlt' ηQ (S.mapQ S b hbS) (fun a => Submodule.linearMap_qext _
        (LinearMap.ext fun v => congrArg S.mkQ (LinearMap.congr_fun (hb a).eq v))) rfl
      have e3 : LinearMap.trace k S ((η y * b).restrict fun v hv => hηS y _ (hbS v hv)) = 0 := e1
      have e4 :
          LinearMap.trace k (W ⧸ S) (S.mapQ S (η y * b) fun v hv => hηS y _ (hbS v hv)) = 0 := by
        rw [← e2]
        congr 1
        exact Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl)
      rw [e3, e4, add_zero]
    rcases subsingleton_or_nontrivial W with hW | hW
    · rw [Subsingleton.elim (η y * b) 0, map_zero]
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue b
    by_cases hK : b.eigenspace c = ⊤
    · have hbc : b = c • 1 := LinearMap.ext fun v => by
        simpa using Module.End.mem_eigenspace_iff.mp (hK ▸ Submodule.mem_top : v ∈ b.eigenspace c)
      by_cases hirr : ∀ S : Submodule k W, (∀ a, ∀ v ∈ S, η a v ∈ S) → S = ⊥ ∨ S = ⊤
      · set e := (Module.finBasis k W).equivFun
        have := h _ ((e.conjAlgEquiv k).toAlgHom.comp η) fun S hS => by
          rcases hirr (S.comap e.toLinearMap) (fun a v hv => by
            have := hS a _ hv
            simpa [LinearEquiv.conjAlgEquiv_apply] using this) with h0 | h0
          · left
            rw [← Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective S, h0,
              Submodule.map_bot]
          · right
            rw [← Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective S, h0,
              Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
        rw [hbc, mul_smul_comm, mul_one, map_smul, ← trace_conj' (η y) e]
        exact smul_eq_zero_of_right c this
      · simp only [not_forall, not_or] at hirr
        obtain ⟨S, hS, hS0, hS1⟩ := hirr
        exact split S hS0 hS1 hS fun v hv => by simpa [hbc] using S.smul_mem c hv
    · refine split _ hc hK (fun a v hv => ?_) fun v hv => ?_
      · rw [Module.End.mem_eigenspace_iff] at hv ⊢
        rw [← Module.End.mul_apply, ← (hb a).eq, Module.End.mul_apply, hv, map_smul]
      · rw [Module.End.mem_eigenspace_iff] at hv ⊢
        rw [hv, map_smul, hv]

end LinearMap

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

open StrandChord LinearMap

variable {k : Type*} [Field k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The reversed list of all indices runs along the cyclic move. -/
theorem map_symm_finRotate_reverse_finRange (m : ℕ) :
    (List.finRange (m + 1)).reverse.map (finRotate (m + 1)).symm =
      (List.finRange (m + 1)).reverse.rotate 1 := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_map, List.length_reverse, List.length_finRange] at h₁
  rw [List.getElem_map, List.getElem_rotate, Equiv.symm_apply_eq]
  simp only [List.getElem_reverse, List.getElem_finRange, List.length_reverse,
    List.length_finRange]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ h₁) with rfl | hi
  · ext
    simp [Fin.val_add]
  · ext
    rw [coe_finRotate_of_ne_last (fun e => by
      have := congrArg Fin.val e
      simp [Nat.mod_eq_of_lt (show i + 1 < m + 1 by omega)] at this; omega)]
    simp [Nat.mod_eq_of_lt (show i + 1 < m + 1 by omega)]
    omega

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The trace of the diagonal image of a power of an element of the Lie algebra followed by the
cyclic move of `m + 1` factors. -/
theorem trace_lift_legSumOn_pow_mul_permEnd
    (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V) (m j : ℕ) (x : g) :
    LinearMap.trace k _ (tensorEnd η (lift k (legSumOn k g (Fin (m + 1)) Finset.univ) (ι k x ^ j)) *
        permEnd (finRotate (m + 1))) =
      ((m + 1 : ℕ) : k) ^ j * LinearMap.trace k V (η (ι k x ^ j)) := by
  have key : ∀ (j : ℕ) (e : Fin (m + 1) → ℕ),
      LinearMap.trace k _ (tensorEnd η ((∑ i, legAt k g (Fin (m + 1)) i x) ^ j *
          PiTensorProduct.tprod k fun i => ι k x ^ e i) * permEnd (finRotate (m + 1))) =
        ((m + 1 : ℕ) : k) ^ j * LinearMap.trace k V (η (ι k x ^ (j + ∑ i, e i))) := by
    intro j
    induction j with
    | zero =>
      intro e
      rw [pow_zero, one_mul, pow_zero, one_mul, zero_add,
        trace_tensorEnd_tprod_mul_permEnd η _ _ (k := 1) (comp := fun _ => 0)
          (o := fun _ => (List.finRange (m + 1)).reverse)
          (fun a i => by simp [Subsingleton.elim i 0])
          (fun _ => List.nodup_reverse.mpr (List.nodup_finRange _)) (fun _ => by simp)
          (fun _ => map_symm_finRotate_reverse_finRange m),
        Fin.prod_univ_one]
      refine congrArg (LinearMap.trace k V) ?_
      have hl : ∀ l : List (Fin (m + 1)), (l.map fun a => η (ι k x ^ e a)).prod =
          η (ι k x ^ (l.map e).sum) := by
        intro l
        induction l with
        | nil => simp
        | cons a l hl => rw [List.map_cons, List.prod_cons, hl, List.map_cons, List.sum_cons,
            pow_add, map_mul]
      rw [hl, List.map_reverse, List.sum_reverse, Fin.sum_univ_def]
    | succ j ih =>
      intro e
      rw [pow_succ, mul_assoc, Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_mul, map_sum]
      have h1 : ∀ i, legAt k g (Fin (m + 1)) i x *
          (PiTensorProduct.tprod k fun i => ι k x ^ e i) =
          PiTensorProduct.tprod k fun a => ι k x ^ (e + Pi.single i 1 : Fin (m + 1) → ℕ) a := by
        intro i
        rw [legAt_apply, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
          PiTensorProduct.tprod_mul_tprod]
        refine congrArg _ (funext fun a => ?_)
        rw [Pi.mul_apply, Pi.add_apply]
        by_cases ha : a = i
        · subst ha; simp [pow_succ']
        · simp [ha]
      simp only [h1, ih, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring_nf
  have h := key j fun _ => 0
  simpa [map_pow, lift_ι_apply, legSumOn_apply, ← Pi.one_def, ← PiTensorProduct.one_def] using h

/-- An element that commutes with the images of the elements of the Lie algebra commutes with
the image of the enveloping algebra. -/
theorem commute_algHom_of_forall [CharZero k] {S : Type*} [Semiring S] [Algebra k S]
    (f : UniversalEnvelopingAlgebra k g →ₐ[k] S) {b : S} (h : ∀ x, Commute (f (ι k x)) b)
    (a : UniversalEnvelopingAlgebra k g) : Commute (f a) b := by
  have ha : a ∈ Submodule.span k (Set.range fun p : g × ℕ => ι k p.1 ^ p.2) :=
    span_range_ι_pow k g ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨p, rfl⟩ := ha
    simpa [map_pow] using (h p.1).pow_left p.2
  | zero => simp
  | add a a' _ _ ha ha' => rw [map_add]; exact ha.add_left ha'
  | smul c a _ ha => rw [map_smul]; exact ha.smul_left c

/-- A move of the factors commutes with the diagonal action. -/
theorem commute_permEnd_legSumOn {W : Type*} [AddCommGroup W] [Module k W]
    (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k W) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (σ : Equiv.Perm κ) (x : g) :
    Commute (tensorEnd η (legSumOn k g κ Finset.univ x)) (permEnd σ) := by
  refine Commute.symm ?_
  show _ * tensorEnd η _ = tensorEnd η _ * _
  rw [permEnd_mul_tensorEnd, legSumOn_apply, map_sum]
  congr 2
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  rw [legAt_apply, legAt_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
    MonoidHom.mulSingle_apply, PiTensorProduct.reindex_tprod]
  refine congrArg _ (funext fun a => ?_)
  simp only [Pi.mulSingle_apply, Equiv.symm_apply_eq]

variable [CharZero k] [IsAlgClosed k]

/-- **Equal traces from the traces along cycles.**  See the module docstring. -/
theorem trace_coeff_eq_of_cycle
    (hperf : Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆) = ⊤)
    (u v : PowerSeries (UniversalEnvelopingAlgebra k g))
    (hu0 : PowerSeries.coeff 0 u = 1) (hv0 : PowerSeries.coeff 0 v = 1)
    (hεu : ∀ i, lift k (0 : g →ₗ⁅k⁆ k) (PowerSeries.coeff (i + 1) u) = 0)
    (hεv : ∀ i, lift k (0 : g →ₗ⁅k⁆ k) (PowerSeries.coeff (i + 1) v) = 0)
    (X : ∀ m, PowerSeries (⨂[k] _ : Fin (m + 1), UniversalEnvelopingAlgebra k g))
    (hX0 : ∀ m, PowerSeries.coeff 0 (X m) = 1)
    (hXinv : ∀ m i x, Commute (legSumOn k g (Fin (m + 1)) Finset.univ x)
      (PowerSeries.coeff i (X m)))
    (hu : ∀ (d : ℕ) (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k (Fin d → k)),
      (∀ S : Submodule k (Fin d → k), (∀ a, ∀ w ∈ S, η a w ∈ S) → S = ⊥ ∨ S = ⊤) →
      ∃ a : PowerSeries k, ∀ m i, LinearMap.trace k _ (tensorEnd η (PowerSeries.coeff i
          (PowerSeries.map (lift k (legSumOn k g (Fin (m + 1)) Finset.univ)).toRingHom u * X m)) *
            permEnd (finRotate (m + 1))) =
        PowerSeries.coeff i
          (a ^ m * PowerSeries.mk fun j => LinearMap.trace k _ (η (PowerSeries.coeff j u))))
    (hv : ∀ (d : ℕ) (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k (Fin d → k)),
      (∀ S : Submodule k (Fin d → k), (∀ a, ∀ w ∈ S, η a w ∈ S) → S = ⊥ ∨ S = ⊤) →
      ∃ a : PowerSeries k, ∀ m i, LinearMap.trace k _ (tensorEnd η (PowerSeries.coeff i
          (PowerSeries.map (lift k (legSumOn k g (Fin (m + 1)) Finset.univ)).toRingHom v * X m)) *
            permEnd (finRotate (m + 1))) =
        PowerSeries.coeff i
          (a ^ m * PowerSeries.mk fun j => LinearMap.trace k _ (η (PowerSeries.coeff j v))))
    (i : ℕ) {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k W) (b : Module.End k W)
    (hb : ∀ a, Commute (η a) b) :
    LinearMap.trace k W (η (PowerSeries.coeff i u) * b) =
      LinearMap.trace k W (η (PowerSeries.coeff i v) * b) := by
  suffices key : ∀ i (d : ℕ) (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k (Fin d → k)),
      (∀ S : Submodule k (Fin d → k), (∀ a, ∀ w ∈ S, η a w ∈ S) → S = ⊥ ∨ S = ⊤) →
      LinearMap.trace k _ (η (PowerSeries.coeff i u - PowerSeries.coeff i v)) = 0 by
    rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← map_sub]
    exact trace_mul_eq_zero_of_forall_irreducible _ (key i) η b hb
  clear hb b η i
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro d η hη
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hu0, hv0]
    have hfd : ∀ m, FiniteDimensional k (⨂[k] _ : Fin (m + 1), (Fin d → k)) := fun m =>
      Module.Finite.of_basis (Basis.piTensorProduct fun _ => Pi.basisFun k (Fin d))
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Subsingleton.elim (η _) 0, map_zero]
    obtain ⟨a, ha⟩ := hu d η hη
    obtain ⟨θ, hθ⟩ := hv d η hη
    set L := fun (m : ℕ) y => LinearMap.trace k _ (tensorEnd η
      (lift k (legSumOn k g (Fin (m + 1)) Finset.univ) y) * permEnd (finRotate (m + 1))) with hL
    set y := PowerSeries.coeff i u - PowerSeries.coeff i v with hy
    set T := PowerSeries.mk fun j => LinearMap.trace k _ (η (PowerSeries.coeff j u)) with hT
    set T' := PowerSeries.mk fun j => LinearMap.trace k _ (η (PowerSeries.coeff j v)) with hT'
    have hinv : ∀ m q (w : UniversalEnvelopingAlgebra k g), Commute
        (((tensorEnd η).comp (lift k (legSumOn k g (Fin (m + 1)) Finset.univ))) w)
        (tensorEnd η (PowerSeries.coeff q (X m)) * permEnd (finRotate (m + 1))) := by
      intro m q
      refine commute_algHom_of_forall
        ((tensorEnd η).comp (lift k (legSumOn k g (Fin (m + 1)) Finset.univ))) fun x => ?_
      rw [AlgHom.comp_apply, lift_ι_apply]
      exact Commute.mul_right ((hXinv m q x).map (tensorEnd η)) (commute_permEnd_legSumOn η _ x)
    -- below degree `i` nothing distinguishes `u` from `v`
    have hdiff : ∀ m j, j ≤ i →
        PowerSeries.coeff j (a ^ m * T) - PowerSeries.coeff j (θ ^ m * T') =
          L m (PowerSeries.coeff j u - PowerSeries.coeff j v) := by
      intro m j hj
      have hsub : ∀ p q : ⨂[k] _ : Fin (m + 1), UniversalEnvelopingAlgebra k g,
          LinearMap.trace k _ (tensorEnd η p * permEnd (finRotate (m + 1))) -
            LinearMap.trace k _ (tensorEnd η q * permEnd (finRotate (m + 1))) =
          LinearMap.trace k _ (tensorEnd η (p - q) * permEnd (finRotate (m + 1))) := fun p q => by
        rw [map_sub (tensorEnd η), sub_mul (tensorEnd η p) (tensorEnd η q), map_sub]
      rw [← ha, ← hθ, hsub, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul, ← Finset.sum_sub_distrib, map_sum, Finset.sum_mul, map_sum,
        Finset.sum_eq_single (j, 0)]
      · simp [hL, hX0]
      · intro p hp hp0
        have hp1 : p.1 < i := by
          rw [Finset.mem_antidiagonal] at hp
          rcases lt_or_eq_of_le (show p.1 ≤ j by omega) with h | h
          · omega
          · exact absurd (Prod.ext h (by omega)) hp0
        rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_mul]
        show LinearMap.trace k _ (tensorEnd η ((lift k _ _ - lift k _ _) * _) * _) = 0
        rw [← map_sub, map_mul (tensorEnd η), mul_assoc]
        exact trace_mul_eq_zero_of_forall_irreducible _ (ih _ hp1) _ _ (hinv m p.2)
      · simp
    have hL0 : ∀ m j, j < i → L m (PowerSeries.coeff j u - PowerSeries.coeff j v) = 0 := by
      intro m j hj
      refine trace_mul_eq_zero_of_forall_irreducible _ (ih _ hj)
        ((tensorEnd η).comp (lift k (legSumOn k g (Fin (m + 1)) Finset.univ))) _ fun w => ?_
      have := hinv m 0 w
      rwa [hX0, map_one, one_mul] at this
    have hTd : PowerSeries.coeff 0 T = (d : k) := by
      simp [hT, hu0]
    have hd' : (d : k) ≠ 0 := by exact_mod_cast hd.ne'
    have hTj : ∀ j < i, PowerSeries.coeff j T = PowerSeries.coeff j T' := by
      intro j hj
      have := ih j hj d η hη
      rw [map_sub, map_sub, sub_eq_zero] at this
      simpa [hT, hT'] using this
    have hpow : ∀ (m : ℕ) (j : ℕ), j < i →
        PowerSeries.coeff j (a ^ m * T) = PowerSeries.coeff j (θ ^ m * T') := fun m j hj =>
      sub_eq_zero.mp ((hdiff m j hj.le).trans (hL0 m j hj))
    have ha0 : PowerSeries.coeff 0 a = 1 := by
      have h1 := ha 1 0
      rw [pow_one, PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h1
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_map,
        hu0, hX0, mul_one, hTd] at h1
      have h2 := trace_lift_legSumOn_pow_mul_permEnd η 1 0 (0 : g)
      simp only [pow_zero, map_one, one_mul] at h2
      rw [map_one, map_one, one_mul, h2] at h1
      have h3 : LinearMap.trace k _ (1 : Module.End k (Fin d → k)) = (d : k) := by simp
      rw [h3] at h1
      exact (mul_left_eq_self₀.mp h1.symm).resolve_right hd'
    have haθ : ∀ j < i, PowerSeries.coeff j a = PowerSeries.coeff j θ := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        have h1 := sub_eq_zero.mpr (hpow 1 j hj)
        rw [pow_one, pow_one, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          ← Finset.sum_sub_distrib, Finset.sum_eq_single (j, 0)] at h1
        · rw [← hTj 0 hi, hTd, ← sub_mul] at h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd')
        · intro p hp hp0
          rw [Finset.mem_antidiagonal] at hp
          have : p.1 < j := by
            rcases lt_or_eq_of_le (show p.1 ≤ j by omega) with h | h
            · exact h
            · exact absurd (Prod.ext h (by omega)) hp0
          rw [ihj p.1 this (by omega), hTj p.2 (by omega), sub_self]
        · simp
    set δ := (PowerSeries.coeff i a - PowerSeries.coeff i θ) * d with hδ
    have hstep : ∀ m : ℕ, PowerSeries.coeff i (a ^ m * T) - PowerSeries.coeff i (θ ^ m * T') =
        LinearMap.trace k _ (η y) + (m : k) * δ := by
      intro m
      induction m with
      | zero => simp [hT, hT', hy]
      | succ m ihm =>
        have hA0 : PowerSeries.coeff 0 (θ ^ m * T') = (d : k) := by
          rw [← hpow m 0 hi]
          simp [PowerSeries.coeff_zero_eq_constantCoeff] at ha0 hTd ⊢
          simp [ha0, hTd]
        rw [pow_succ', mul_assoc, pow_succ', mul_assoc, PowerSeries.coeff_mul,
          PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
        have hpair : ({(0, i), (i, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal i := fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp
        rw [← Finset.sum_subset hpair ?_,
          Finset.sum_pair (by simp; omega)]
        · have hθ0 : PowerSeries.coeff 0 θ = 1 := (haθ 0 hi).symm.trans ha0
          rw [ha0, hθ0, one_mul, one_mul, ihm, hpow m 0 hi, hA0, ← sub_mul]
          push_cast
          ring
        · intro p hp hp'
          rw [Finset.mem_antidiagonal] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or] at hp'
          rw [haθ p.1 (by omega), hpow m p.2 (by omega), sub_self]
    have hfin : ∀ m : ℕ, L m y = LinearMap.trace k _ (η y) + (m : k) * δ := fun m =>
      ((hdiff m i le_rfl).symm).trans (hstep m)
    -- the polynomial in the number of factors
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (span_range_ι_pow k g ▸ Submodule.mem_top : y ∈ Submodule.span k
        (Set.range fun p : g × ℕ => ι k p.1 ^ p.2))
    let P : Polynomial k := c.sum fun p r =>
      Polynomial.C (r * LinearMap.trace k _ (η (ι k p.1 ^ p.2))) * Polynomial.X ^ p.2
    have heval : ∀ m : ℕ, P.eval ((m + 1 : ℕ) : k) = L m y := by
      intro m
      simp only [P, hL, ← hc, Finsupp.sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum, Finset.sum_mul,
        map_smul, smul_mul_assoc, trace_lift_legSumOn_pow_mul_permEnd, smul_eq_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hP : P = Polynomial.C (LinearMap.trace k _ (η y) - δ) + Polynomial.C δ * Polynomial.X := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
        (f := fun m : ℕ => ((m + 1 : ℕ) : k)) (fun p q h => by simpa using h) fun m => ?_)
      show P.eval _ = _
      rw [heval, hfin]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      push_cast
      ring
    have hcoeff : ∀ n, P.coeff n =
        c.sum fun p r => if n = p.2 then r * LinearMap.trace k _ (η (ι k p.1 ^ p.2)) else 0 := by
      intro n
      simp only [P, Finsupp.sum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hP1 : P.coeff 1 = 0 := by
      rw [hcoeff]
      refine Finset.sum_eq_zero fun p _ => ?_
      dsimp only
      split_ifs with hp
      · have hx : ∀ z : g, LinearMap.trace k _ (η (ι k z)) = 0 := by
          intro z
          have hz : z ∈ Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆) :=
            hperf ▸ Submodule.mem_top
          induction hz using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨q, rfl⟩ := hz
            rw [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, map_mul, map_sub,
              trace_mul_comm, sub_self]
          | zero => simp
          | add z z' _ _ hz hz' => rw [map_add, map_add, map_add, hz, hz', add_zero]
          | smul r z _ hz => rw [map_smul, map_smul, map_smul, hz, smul_zero]
        rw [← hp, pow_one, hx, mul_zero]
      · rfl
    have hP0 : P.coeff 0 = 0 := by
      have hε : lift k (0 : g →ₗ⁅k⁆ k) y = 0 := by
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        rw [hy, map_sub, hεu, hεv, sub_self]
      rw [← hc, Finsupp.sum, map_sum] at hε
      rw [hcoeff]
      refine Eq.trans ?_ ((congrArg ((d : k) * ·) hε).trans (mul_zero _))
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨x, _ | j⟩
      · simp [mul_comm]
      · simp [lift_ι_apply, map_pow, -UniversalEnvelopingAlgebra.ι_apply]
    have e0 := congrArg (fun q => Polynomial.coeff q 0) hP
    have e1 := congrArg (fun q => Polynomial.coeff q 1) hP
    simp [hP0, hP1] at e0 e1
    rw [← e1, sub_zero] at e0
    exact e0.symm

end UniversalEnvelopingAlgebra

end
