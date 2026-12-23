/-
Factors whose bases split by states.
-/
import Canon.Lemmas.FoamCategories.Comparison.FactorMap
import Canon.Lemmas.FoamCategories.Comparison.StateReindex

/-!
# Factors split by states

A splitting of a factor by states says that `d` keeps the states of the basis, that they give the
homological degree, and that the factor at a state is another one, shifted.  The homology of the
terms of a tuple of states then gives the terms of a complex with the homology of the tensor
product, `δ` giving the differential.

* `FoamCat.ColouredKR.StateSplit`: a splitting.
* `FoamCat.ColouredKR.StateSplit.single`: a factor of degree zero has one state.
* `FoamCat.ColouredKR.StateSplit.map`: a splitting carried along a homomorphism.
* `FoamCat.ColouredKR.splitStep`: `δ` between the terms of two tuples.
* `FoamCat.ColouredKR.nonempty_splitTerms_equiv_totalHomology`: **the homology by the terms**.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial CategoryTheory

variable {k σ τ : Type} [CommRing k]

/-- A splitting of a factor by states: `d` keeps them, they give the homological degree and the
factor at a state is a term, shifted. -/
structure StateSplit (G : Factor k σ) (S : Type) where
  /-- The state of a member of the basis. -/
  state : G.Gen → S
  /-- The homological degree of a state. -/
  degree : S → ℤ
  /-- The shift of parity. -/
  parityShift : ZMod 2
  /-- The shift of the quantum degree at a state. -/
  qShift : S → ℤ
  /-- The factor of a state. -/
  term : S → Factor k σ
  /-- The basis at a state is that of its term. -/
  equiv : ∀ t, (G.restrict fun g => state g = t).Gen ≃ (term t).Gen
  /-- The state gives the degree. -/
  homDegree_eq : ∀ g, G.homDegree g = degree (state g)
  /-- `d` keeps the states. -/
  state_d : ∀ g h, G.d g h ≠ 0 → state h = state g
  /-- The factor at a state is the term, shifted. -/
  equiv_spec : ∀ t g,
    (term t).d (equiv t g) = ((G.restrict fun g => state g = t).d g).mapDomain (equiv t) ∧
      (term t).parity (equiv t g) =
        (G.restrict fun g => state g = t).parity g + parityShift ∧
      (term t).homDegree (equiv t g) =
        (G.restrict fun g => state g = t).homDegree g + -degree t ∧
      (term t).qDegree (equiv t g) =
        (G.restrict fun g => state g = t).qDegree g + -qShift t

namespace StateSplit

/-- A factor of degree zero has one state, and is its term. -/
abbrev single (G : Factor k σ) (h0 : ∀ g, G.homDegree g = 0) : StateSplit G Unit where
  state _ := ()
  degree _ := 0
  parityShift := 0
  qShift _ := 0
  term _ := G
  equiv _ := Equiv.subtypeUnivEquiv fun _ => rfl
  homDegree_eq := h0
  state_d _ _ _ := rfl
  equiv_spec t g := by
    refine ⟨Finsupp.ext fun h => ?_, (add_zero _).symm, (add_zero _).symm, (add_zero _).symm⟩
    exact (Finsupp.mapDomain_apply
      (f := (Equiv.subtypeUnivEquiv (p := fun _ : G.Gen => () = t) fun _ => rfl))
      (Equiv.injective _) ((G.d g.1).subtypeDomain fun _ => () = t) ⟨h, rfl⟩).symm

/-- A splitting carried along a homomorphism of the coefficients. -/
abbrev map {G : Factor k σ} {S : Type} (P : StateSplit G S)
    (ψ : MvPolynomial σ k →+* MvPolynomial τ k) : StateSplit (G.map ψ) S where
  state := P.state
  degree := P.degree
  parityShift := P.parityShift
  qShift := P.qShift
  term t := (P.term t).map ψ
  equiv t := P.equiv t
  homDegree_eq := P.homDegree_eq
  state_d g h hne := P.state_d g h fun e => hne ((congrArg ψ e).trans (map_zero ψ))
  equiv_spec t g := by
    classical
    refine ⟨?_, (P.equiv_spec t g).2⟩
    refine Eq.trans (congrArg (Finsupp.mapRange ψ (map_zero ψ)) (P.equiv_spec t g).1) ?_
    refine (Finsupp.mapDomain_mapRange _ _ ψ (map_zero ψ) (map_add ψ)).symm.trans ?_
    exact congrArg (Finsupp.mapDomain (P.equiv t)) (Finsupp.ext fun h => rfl)

end StateSplit

variable {wt : σ → ℤ} {m : ℕ} {F : Fin m → Factor k σ} {S : Fin m → Type}
  (P : ∀ l, StateSplit (F l) (S l))

/-- The terms of a tuple of states. -/
abbrev splitTerms (s : ∀ l, S l) : Fin m → Factor k σ :=
  fun l => (P l).term (s l)

/-- The tuple of the basis of a tuple of terms among those of the factors. -/
def splitGen (s : ∀ l, S l) (g : ∀ l, (splitTerms P s l).Gen) : ∀ l, (F l).Gen :=
  fun l => (((P l).equiv (s l)).symm (g l)).1

/-- `δ` between the terms of two tuples of states. -/
def splitStep (s s' : ∀ l, S l) :
    Total (splitTerms P s) →ₗ[MvPolynomial σ k] Total (splitTerms P s') :=
  totalReindex (fun l => (P l).equiv (s' l)) (fun l => (P l).parityShift) ∘ₗ
    stateProj F (fun l => (P l).state) s' ∘ₗ totalDelta F ∘ₗ
    stateIncl F (fun l => (P l).state) s ∘ₗ
    (LinearEquiv.ofBijective _ (totalReindex_bijective
      (F := stateFamily F (fun l => (P l).state) s) (F' := splitTerms P s)
      (fun l => (P l).equiv (s l)) fun l => (P l).parityShift)).symm.toLinearMap

variable {P}

/-- **The coefficients of a step are those of `δ`**, as `δ` keeps parities. -/
theorem splitStep_single_apply (hG : ∀ l, (F l).IsDeltaGraded wt) (s s' : ∀ l, S l)
    (g : ∀ l, (splitTerms P s l).Gen) (g' : ∀ l, (splitTerms P s' l).Gen) :
    splitStep P s s' (Finsupp.single g 1) g' =
      totalDelta F (Finsupp.single (splitGen P s g) 1) (splitGen P s' g') := by
  classical
  let p : Fin m → ZMod 2 := fun l => (P l).parityShift
  let e := fun l => (P l).equiv (s l)
  let e' := fun l => (P l).equiv (s' l)
  let u : ∀ l, (stateFamily F (fun l => (P l).state) s l).Gen := fun l => (e l).symm (g l)
  let u' : ∀ l, (stateFamily F (fun l => (P l).state) s' l).Gen :=
    fun l => (e' l).symm (g' l)
  let T := LinearEquiv.ofBijective _ (totalReindex_bijective
    (F := stateFamily F (fun l => (P l).state) s) (F' := splitTerms P s) e p)
  have hT : T.symm (Finsupp.single g 1) = reindexSign p u • Finsupp.single u 1 := by
    refine T.symm_apply_eq.2 ?_
    rw [map_zsmul, LinearEquiv.ofBijective_apply, totalReindex,
      Finsupp.linearCombination_single, one_smul, smul_smul, reindexSign_mul_self, one_smul]
    simp [u]
  have hg' : g' = fun l => e' l (u' l) := funext fun l => ((e' l).apply_symm_apply (g' l)).symm
  show totalReindex e' p (stateProj F _ s' (totalDelta F
    (stateIncl F _ s (T.symm (Finsupp.single g 1))))) g' = _
  rw [hT, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hg', Finsupp.smul_apply,
    totalReindex_apply, stateIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, smul_smul]
  by_cases h0 : totalDelta F (Finsupp.single (splitGen P s g) 1)
      (stateGen F (fun l => (P l).state) s' u') = 0
  · refine (smul_eq_zero_of_right _ h0).trans (h0.symm.trans ?_)
    exact congrArg (totalDelta F (Finsupp.single (splitGen P s g) 1))
      (funext fun l => by simp [splitGen, stateGen, u', e'])
  · have hpar : ∀ l, (F l).parity (u' l).1 = (F l).parity (u l).1 := by
      intro l
      have h := h0
      rw [totalDelta_single, Finsupp.finsetSum_apply] at h
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Finsupp.smul_apply, slotMap, Finsupp.linearCombination_single, one_smul] at hi
      obtain ⟨v, hv, ev⟩ := Finset.mem_image.1
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 (right_ne_zero_of_smul hi)))
      rw [show (u' l).1 = Function.update (splitGen P s g) i v l from (congrFun ev l).symm]
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self]
        have hne : (F l).δ (splitGen P s g l) v ≠ 0 := Finsupp.mem_support_iff.1 hv
        by_contra hp
        exact hne (((hG l (splitGen P s g l)) v).1 fun e => hp (congrArg Prod.fst e :))
      · rw [Function.update_of_ne hl]
        rfl
    have hs : reindexSign p u' = reindexSign p u := by
      refine congrArg (fun z : ℤ => (z.negOnePow : ℤ)) (Finset.sum_congr rfl fun l _ => ?_)
      show (((F l).parity (u' l).1).val : ℤ) * _ = (((F l).parity (u l).1).val : ℤ) * _
      rw [hpar]
    rw [hs, reindexSign_mul_self, one_smul, ← hg']
    rfl

/-- Tuples that do not differ at exactly one place, by one degree, are not joined. -/
theorem splitStep_eq_zero (hG : ∀ l, (F l).IsDeltaGraded wt) {s s' : ∀ l, S l}
    (h : ¬ ∃ i, (∀ l ≠ i, s' l = s l) ∧ (P i).degree (s' i) = (P i).degree (s i) + 1) :
    splitStep P s s' = 0 := by
  refine LinearMap.ext fun x => ?_
  refine (congrArg (totalReindex (fun l => (P l).equiv (s' l))
      fun l => (P l).parityShift)
    (stateProj_totalDelta_stateIncl_eq_zero
      (fun l => (P l).homDegree_eq) (fun l g u hne => ?_) h _)).trans (map_zero _)
  exact congrArg Prod.snd (not_imp_comm.1 ((hG l g) u).1 hne)

/-- The members of the basis at a tuple of states have the degrees of the states. -/
theorem homDegree_splitGen (s : ∀ l, S l) (g : ∀ l, (splitTerms P s l).Gen) (l : Fin m) :
    (F l).homDegree (splitGen P s g l) = (P l).degree (s l) :=
  ((P l).homDegree_eq _).trans (congrArg (P l).degree (((P l).equiv (s l)).symm (g l)).2)

/-- **The coefficients of a step at one place.** -/
theorem splitStep_single_apply_of_step (hG : ∀ l, (F l).IsDeltaGraded wt)
    {s s' : ∀ l, S l} {i : Fin m} (hi : (P i).degree (s' i) = (P i).degree (s i) + 1)
    (g : ∀ l, (splitTerms P s l).Gen) (g' : ∀ l, (splitTerms P s' l).Gen)
    [Decidable (∀ l ≠ i, splitGen P s' g' l = splitGen P s g l)] :
    splitStep P s s' (Finsupp.single g 1) g' =
      if ∀ l ≠ i, splitGen P s' g' l = splitGen P s g l then
        ((∑ l ∈ Finset.univ.filter (· < i), (P l).degree (s l)).negOnePow : ℤ) •
          (F i).δ (splitGen P s g i) (splitGen P s' g' i)
      else 0 := by
  classical
  have hne : splitGen P s' g' i ≠ splitGen P s g i := fun e => by
    have := congrArg (F i).homDegree e
    rw [homDegree_splitGen, homDegree_splitGen, hi] at this
    omega
  rw [splitStep_single_apply hG, totalDelta_single, Finsupp.finsetSum_apply,
    Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)]
  · rw [Finsupp.smul_apply, slotMap, Finsupp.linearCombination_single, one_smul,
      show homDegreeBefore F (splitGen P s g) i =
        ∑ l ∈ Finset.univ.filter (· < i), (P l).degree (s l) from
          Finset.sum_congr rfl fun l _ => homDegree_splitGen s g l]
    split_ifs with h
    · refine congrArg _ ?_
      conv_lhs => rw [show splitGen P s' g' =
        Function.update (splitGen P s g) i (splitGen P s' g' i) from
          funext fun l => by
            rcases eq_or_ne l i with rfl | hl
            · simp
            · simp [hl, h l hl]]
      exact Finsupp.mapDomain_apply (Function.update_injective _ i) _ _
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => h fun l hl => by
        rw [← hx, Function.update_of_ne hl], smul_zero]
  · rw [Finsupp.smul_apply, slotMap, Finsupp.linearCombination_single, one_smul,
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => hne (by
        rw [← hx, Function.update_of_ne (Ne.symm hl)]), smul_zero]

/-- **A complex with the homology of the terms, shifted, and the differential induced by `δ` has
the homology of the tensor product.** -/
theorem nonempty_splitTerms_equiv_totalHomology [∀ l, Fintype (S l)]
    {γ : ℤ} (hT : IsTotalComplex F wt γ)
    (hflip : ∀ l g h, (F l).d g h ≠ 0 → (F l).parity h = (F l).parity g + 1)
    (hG : ∀ l, (F l).IsDeltaGraded wt)
    (K : CochainComplex (ModuleCat.{0} k) ℤ) (ε : ZMod 2) (j : ℤ)
    (e : ∀ i, K.X i ≃ₗ[k] ∀ s, homologyPart (splitTerms P s) wt
      (ε + ∑ l, (P l).parityShift) (i + ∑ l, -(P l).degree (s l))
      (j + ∑ l, -(P l).qShift (s l)))
    (he : ∀ i i', i + 1 = i' → ∀ (y : K.X i) (x : ∀ s, Total (splitTerms P s)),
      (∀ s, (e i y s : Total (splitTerms P s) ⧸ boundaryPart (splitTerms P s)) =
        Submodule.Quotient.mk (x s)) →
      ∀ s', (e i' (K.d i i' y) s' : Total (splitTerms P s') ⧸ boundaryPart (splitTerms P s')) =
        Submodule.Quotient.mk (∑ s, splitStep P s s' (x s)))
    (i : ℤ) :
    Nonempty (K.homology i ≃ₗ[k] totalHomology F wt ε i j) := by
  classical
  let st := fun l => (P l).state
  have hst : ∀ l g h, (F l).d g h ≠ 0 → st l h = st l g := fun l => (P l).state_d
  have hflip' : ∀ s l (g h : (stateFamily F st s l).Gen),
      (stateFamily F st s l).d g h ≠ 0 →
        (stateFamily F st s l).parity h = (stateFamily F st s l).parity g + 1 :=
    fun s l g h hne => hflip l g.1 h.1 hne
  let E : ∀ s i, _ := fun s (i : ℤ) => homologyPartReindex (wt := wt)
    (F := stateFamily F st s) (F' := splitTerms P s)
    (fun l => (P l).equiv (s l)) (fun l => (P l).parityShift)
    (fun l g => ((P l).equiv_spec (s l) g).1)
    (fun l g => ((P l).equiv_spec (s l) g).2.1) (hflip' s)
    (fun l => -(P l).degree (s l)) (fun l => -(P l).qShift (s l))
    (fun l g => ((P l).equiv_spec (s l) g).2.2.1)
    (fun l g => ((P l).equiv_spec (s l) g).2.2.2) ε i j
  refine nonempty_stateHomology_equiv_totalHomology hst K ε j
    (fun i => (e i).trans (LinearEquiv.piCongrRight fun s => (E s i).symm))
    ?_ (fun i x hx => totalDelta_mem_cyclePart hT hG hx) i
  intro i i' hii' y x hx hy s'
  let T := fun s => totalReindex (F := stateFamily F st s) (F' := splitTerms P s)
    (fun l => (P l).equiv (s l)) (fun l => (P l).parityShift)
  have hx' : ∀ s, (e i y s : Total (splitTerms P s) ⧸ boundaryPart (splitTerms P s)) =
      Submodule.Quotient.mk (T s (x s)) := fun s => by
    have h := homologyPartReindex_apply (fun l => (P l).equiv (s l))
      (fun l => (P l).parityShift) (fun l g => ((P l).equiv_spec (s l) g).1)
      (fun l g => ((P l).equiv_spec (s l) g).2.1) (hflip' s) _ _
      (fun l g => ((P l).equiv_spec (s l) g).2.2.1)
      (fun l g => ((P l).equiv_spec (s l) g).2.2.2) ((E s i).symm (e i y s)) (hy s)
    exact (congrArg Subtype.val ((E s i).apply_symm_apply (e i y s))).symm.trans h
  have h := he i i' hii' y (fun s => T s (x s)) hx' s'
  let z := ∑ s, stateProj F st s' (totalDelta F (stateIncl F st s (x s)))
  have hz : T s' z = ∑ s, splitStep P s s' (T s (x s)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrArg (fun v => T s' (stateProj F st s' (totalDelta F (stateIncl F st s v))))
      ((LinearEquiv.ofBijective (T s) (totalReindex_bijective _ _)).symm_apply_apply (x s)).symm
  have hzc : z ∈ cyclePart (stateFamily F st s') wt ε i' j := by
    subst hii'
    exact sum_mem fun s _ => stateProj_mem_cyclePart hst s'
      (totalDelta_mem_cyclePart hT hG (stateIncl_mem_cyclePart hst s (hx s)))
  let c : homologyPart (stateFamily F st s') wt ε i' j :=
    ⟨Submodule.Quotient.mk z, z, hzc, rfl⟩
  refine congrArg Subtype.val ((E s' i').symm_apply_eq.2 (Subtype.ext ?_) : _ = c)
  refine h.trans (Eq.symm ((homologyPartReindex_apply _ _ _ _ (hflip' s') _ _ _ _ c
    (x := z) rfl).trans ?_))
  exact congrArg Submodule.Quotient.mk hz

end FoamCat.ColouredKR

end
