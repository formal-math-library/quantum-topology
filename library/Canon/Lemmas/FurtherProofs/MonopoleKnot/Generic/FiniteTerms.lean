/-
Finitely many further perturbations make a compact set of monopoles regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Persistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearOnto
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.UniversalSurjective

/-!
# Finitely many further perturbations

A sequence of perturbations with compact support is given which detects the cokernel of the
linearised Seiberg-Witten equations at the monopoles of a path of equations.  If these monopoles are
compact, finitely many of the perturbations are enough to make the linearised equations onto.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.withTerms`: the path with further perturbations,
  whose coefficients are parameters.

## Main result

* `SpincBundle.Family.HasRegularSlices.exists_surjective_withTerms_of_set`: finitely many
  perturbations.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

/-- Finitely many members of a sequence are enough to generate a complement of a subspace. -/
private theorem exists_sup_span_eq_top {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {D : Submodule ℝ Y} [FiniteDimensional ℝ (Y ⧸ D)] (hD : IsClosed (D : Set Y))
    {τ : ℕ → Y} (h : ∀ p : Y, (∀ y ∈ D, ⟪p, y⟫ = 0) → (∀ j, ⟪p, τ j⟫ = 0) → p = 0) :
    ∃ n, D ⊔ Submodule.span ℝ (range fun j : Fin n => τ j) = ⊤ := by
  have h1 {m n : ℕ} (hmn : m ≤ n) : (range fun j : Fin m => τ j) ⊆ range fun j : Fin n => τ j := by
    rintro _ ⟨j, rfl⟩
    exact ⟨Fin.castLE hmn j, rfl⟩
  let f : ℕ →o Submodule ℝ (Y ⧸ D) :=
    ⟨fun n => (Submodule.span ℝ (range fun j : Fin n => τ j)).map D.mkQ,
      fun m n hmn => Submodule.map_mono (Submodule.span_mono (h1 hmn))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance f
  refine ⟨n, ?_⟩
  set V := D ⊔ Submodule.span ℝ (range fun j : Fin n => τ j)
  have : CompleteSpace V :=
    (Submodule.isClosed_mono_of_finiteDimensional_quotient hD le_sup_left).completeSpace_coe
  refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun p hp =>
    h p (fun y hy => (Submodule.mem_orthogonal' _ p).1 hp y (Submodule.mem_sup_left hy)) fun j =>
      (Submodule.mem_orthogonal' _ p).1 hp _ ?_)
  have h2 : D.mkQ (τ j) ∈ f n := by
    rw [hn _ (le_max_left n (j + 1))]
    exact ⟨τ j, Submodule.subset_span ⟨⟨j, (Nat.lt_succ_self j).trans_le (le_max_right n _)⟩, rfl⟩,
      rfl⟩
  have h3 : (f n).comap D.mkQ = V := Submodule.comap_map_mkQ D _
  exact h3 ▸ h2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  (P : S.Family (Unit × ℝ)) (hP : ∀ l, P.metric l = 1) {R : ℕ → S.NeckTerm}
  (hR : ∀ j, HasCompactSupport (R j).weight) {η : ℕ → M → PairSpace} (hη : ∀ j, S.IsForm (η j))

/-- The path with the perturbations `R j` of slices and the self-dual forms `η j` for `j < n`, whose
coefficients are further parameters. -/
def withTerms (n : ℕ) : S.Family (Unit × ℝ × (Fin n → ℝ)) :=
  (P.comp (f := fun p : Unit × ℝ × (Fin n → ℝ) => (p.1, p.2.1)) (by fun_prop)).addTerms (J := Fin n)
    (fun _ => hP _) (fun j => hR j) (fun j => hη j) (b := fun j p => p.2.2 j) fun j => by fun_prop

theorem withTerms_term (n : ℕ) (p : Unit × ℝ × (Fin n → ℝ)) (v : M → PairSpace) (x : M) :
    (P.withTerms hP hR hη n).term p v x = P.term (p.1, p.2.1) v x +
      ∑ j, p.2.2 j • (η j x + (R j).term (R j).weight v x) :=
  addTerms_term ..

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

section Linearization

variable {P hP hR hη} {n : ℕ} {l : Unit × ℝ} {u : M → PairSpace}
  {L : (Unit × ℝ × (Fin n → ℝ)) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
  (hL : ((P.withTerms hP hR hη n).problem fun _ _ => ()).IsLinearization ((l.1, l.2, 0), u) L)
include hL

/-- The linearised problem in the direction of the further parameters. -/
private theorem linearization_withTerms (a : Fin n → ℝ) : (L ((0, 0, a), 0)).1 =ᵐ[T.volume]
    fun x => ∑ j, a j • (η j x + (R j).term (R j).weight u x) := by
  filter_upwards [(hL (0, 0, a) 0 0 MetricBundle.IsJet.zero).1] with x hx
  refine hx.unique ?_
  set c := S.theory.equation (P.metric l) u x + P.term l u x + S.theory.fixing (P.metric l) u 0 x
  set b := ∑ j, a j • (η j x + (R j).term (R j).weight u x)
  have h1 : HasDerivAt (fun s : ℝ => c + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add c
  refine h1.congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h2 : s • (fun x => S.theory.inclusion ((0 : M → PairSpace) x)) = 0 := by
    funext x
    exact (congrArg (s • ·) (map_zero S.theory.inclusion)).trans (smul_zero s)
  have h3 : ((l.1, l.2, (0 : Fin n → ℝ)), u) +
      s • (((), (0 : ℝ), a), fun x => S.theory.inclusion ((0 : M → PairSpace) x)) =
        ((l.1, l.2, s • a), u) :=
    Prod.ext (Prod.ext rfl (Prod.ext (by simp) (by simp)))
      ((congrArg (u + ·) h2).trans (add_zero u))
  refine (congrArg₂ (· + ·) (congrArg (Problem.equation _ · x) h3)
    (congrArg (S.theory.fixing (P.metric l) u · x) h2)).trans ?_
  refine (congrArg (S.theory.equation (P.metric l) u x + · + S.theory.fixing (P.metric l) u 0 x)
    (P.withTerms_term hP hR hη n (l.1, l.2, s • a) u x)).trans ?_
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, c, b]
  abel

/-- The linearised problem in the other directions. -/
private theorem linearization_withTerms_zero
    {L₀ : (Unit × ℝ) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
    (hL₀ : (P.problem fun _ _ => ()).IsLinearization (l, u) L₀) (m : Unit × ℝ) (J : S.pairs.jets) :
    L ((m.1, m.2, 0), J) = L₀ (m, J) := by
  have h1 := hL.comp (f := fun p : Unit × ℝ => (p.1, p.2, (0 : Fin n → ℝ))) (l' := l)
    (π := (ContinuousLinearMap.id ℝ Unit).prodMap (.inl ℝ ℝ (Fin n → ℝ))) fun m =>
      Prod.ext rfl (Prod.ext rfl (add_zero _).symm)
  have h2 : (((P.withTerms hP hR hη n).problem fun _ _ => ()).comp
      fun p : Unit × ℝ => (p.1, p.2, (0 : Fin n → ℝ))).AgreesNear (P.problem fun _ _ => ()) l :=
    .of_forall fun m => ⟨rfl, funext₂ fun v x => (P.withTerms_term hP hR hη n _ v x).trans
      (by simp), rfl⟩
  exact congrArg (· (m, J)) ((h2.isLinearization h1).eq hL₀)

/-- The linearised problem is onto if the values of the perturbations complement its range. -/
private theorem surjective_withTerms_iff
    {L₀ : (Unit × ℝ) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
    (hL₀ : (P.problem fun _ _ => ()).IsLinearization (l, u) L₀) {τ : ℕ → Lp PairSpace 2 T.volume}
    (hτ : ∀ j, τ j =ᵐ[T.volume] fun x => η j x + (R j).term (R j).weight u x) :
    Function.Surjective L ↔ (ContinuousLinearMap.fst ℝ _ Unit ∘L L₀).range ⊔
      Submodule.span ℝ (range fun j : Fin n => τ j) = ⊤ := by
  have h1 (a : Fin n → ℝ) : (L ((0, 0, a), 0)).1 = ∑ j, a j • τ j := by
    refine Lp.ext ?_
    filter_upwards [linearization_withTerms hL a, Lp.coeFn_finsetSum Finset.univ fun j => a j • τ j,
      ae_all_iff.2 fun j : Fin n => Lp.coeFn_smul (a j) (τ j), ae_all_iff.2 fun j : Fin n => hτ j]
      with x h1 h2 h3 h4
    rw [h1, h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [h3, Pi.smul_apply, h4]
  have h2 (m : Unit × ℝ) (a : Fin n → ℝ) (J : S.pairs.jets) :
      (L ((m.1, m.2, a), J)).1 = (L₀ (m, J)).1 + ∑ j, a j • τ j := by
    rw [← h1, ← linearization_withTerms_zero hL hL₀, ← Prod.fst_add, ← map_add]
    simp
  rw [Submodule.eq_top_iff']
  constructor
  · intro h y
    obtain ⟨⟨⟨l, s, a⟩, J⟩, hy⟩ := h (y, ())
    obtain rfl : _ = y := congrArg Prod.fst hy
    rw [h2 (l, s)]
    exact Submodule.add_mem_sup ⟨_, rfl⟩
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · rintro h ⟨y, ⟨⟩⟩
    obtain ⟨_, ⟨⟨m, J⟩, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (h y)
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
    exact ⟨((m.1, m.2, a), J), Prod.ext (h2 m a J) rfl⟩

end Linearization

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {κ : Type*} [Finite κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {P}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
/-- The equations for which the further parameters are zero. -/
theorem agreesAt_withTerms (n : ℕ) (l : Unit × ℝ) :
    (P.withTerms hP hR hη n).AgreesAt (l.1, l.2, 0) P l :=
  ⟨rfl, funext₂ fun v x => (P.withTerms_term hP hR hη n _ v x).trans (by simp)⟩

section Solution

variable {hP hR hη} (hPW : P.HasRegularSlices W fun _ _ => ())
  (hQ : ∀ n, (P.withTerms hP hR hη n).HasRegularSlices W fun _ _ => ())
  {l : Unit × ℝ} {u : M → PairSpace} (hz : (P.problem fun _ _ => ()).IsSolution (l, u))
include hQ hz

/-- The linearised problems at a monopole for which the further parameters are zero. -/
private theorem exists_isLinearization_withTerms (n : ℕ) :
    ∃ L : (Unit × ℝ × (Fin n → ℝ)) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit,
      ((P.withTerms hP hR hη n).problem fun _ _ => ()).IsLinearization ((l.1, l.2, 0), u) L := by
  refine W.exists_isLinearization (hQ n).isRegular (hQ n).hasEnds ⟨hz.isField, ?_, rfl⟩
    (hQ n).isCondition
  rw [← hz.equation_eq_zero]
  funext x
  have h := agreesAt_withTerms (P := P) hP hR hη n l
  exact congrArg₂ (fun m t => S.theory.equation m u x + t u x) h.1 h.2

private theorem exists_ae_eq : ∃ τ : ℕ → Lp PairSpace 2 T.volume,
    ∀ j, τ j =ᵐ[T.volume] fun x => η j x + (R j).term (R j).weight u x := by
  choose L hL using exists_isLinearization_withTerms hQ hz
  refine ⟨fun j => (L (j + 1) ((0, 0, Pi.single (Fin.last j) 1), 0)).1, fun j => ?_⟩
  filter_upwards [linearization_withTerms (hL (j + 1)) (Pi.single (Fin.last j) 1)] with x hx
  rw [hx, Finset.sum_eq_single (Fin.last j) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
  rfl

include hPW

/-- More perturbations are at least as good. -/
theorem surjective_withTerms_mono {m n : ℕ} (hmn : m ≤ n)
    (h : Function.Surjective (((P.withTerms hP hR hη m).problem fun _ _ => ()).linearization
      ((l.1, l.2, 0), u))) :
    Function.Surjective (((P.withTerms hP hR hη n).problem fun _ _ => ()).linearization
      ((l.1, l.2, 0), u)) := by
  obtain ⟨L₀, hL₀⟩ := W.exists_isLinearization hPW.isRegular hPW.hasEnds hz hPW.isCondition
  obtain ⟨τ, hτ⟩ := exists_ae_eq hQ hz
  obtain ⟨L, hL⟩ := exists_isLinearization_withTerms hQ hz m
  obtain ⟨L', hL'⟩ := exists_isLinearization_withTerms hQ hz n
  rw [hL.linearization_eq] at h
  rw [hL'.linearization_eq]
  refine (surjective_withTerms_iff hL' hL₀ hτ).2 (top_unique ?_)
  rw [← (surjective_withTerms_iff hL hL₀ hτ).1 h]
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE hmn j, rfl⟩

/-- No perturbations are needed where the linearised equations are onto. -/
theorem surjective_withTerms (h : Function.Surjective
    ((P.problem fun _ _ => ()).linearization (l, u))) (n : ℕ) :
    Function.Surjective (((P.withTerms hP hR hη n).problem fun _ _ => ()).linearization
      ((l.1, l.2, 0), u)) := by
  obtain ⟨L₀, hL₀⟩ := W.exists_isLinearization hPW.isRegular hPW.hasEnds hz hPW.isCondition
  obtain ⟨τ, hτ⟩ := exists_ae_eq hQ hz
  obtain ⟨L, hL⟩ := exists_isLinearization_withTerms hQ hz n
  rw [hL₀.linearization_eq] at h
  rw [hL.linearization_eq]
  exact (surjective_withTerms_iff hL hL₀ hτ).2 (top_unique (le_sup_of_le_left
    (LinearMap.range_eq_top.2 (Prod.fst_surjective.comp h)).ge))

end Solution

variable {x : ∀ k, (N k).CriticalClass}

/-- **Finitely many further perturbations** are enough to make the linearised equations onto at the
monopoles in a set, if they are compact there and the whole sequence detects the cokernel. -/
theorem HasRegularSlices.exists_surjective_withTerms_of_set (hE : finrank ℝ E = 4)
    (hPW : P.HasRegularSlices W fun _ _ => ())
    (hQ : ∀ n, (P.withTerms hP hR hη n).HasRegularSlices W fun _ _ => ()) {d : ℤ}
    {K : Set ((Unit × ℝ) × (M → PairSpace))}
    (hcompact : ∀ z : ℕ → (Unit × ℝ) × (M → PairSpace), (∀ n, z n ∈
        (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) x d) ∧
          z n ∈ K) → ∃ z' ∈ (P.problem fun _ _ => ()).solutions
        (W.ofDimension (P.problem fun _ _ => ()) x d),
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z')
    (hdetect : ∀ l, ∀ u ∈ withLimits W.toEnd x, P.IsCentre u →
      (P.problem fun _ _ => ()).IsSolution (l, u) → ∀ L : (Unit × ℝ) × S.pairs.jets →L[ℝ] _,
        (P.problem fun _ _ => ()).IsLinearization (l, u) L → ∀ p : Lp PairSpace 2 T.volume,
          (∀ J, ⟪p, (L (0, J)).1⟫ = 0) →
            (∀ j, ∫ x, ⟪p x, η j x + (R j).term (R j).weight u x⟫ ∂T.volume = 0) → p = 0) :
    ∃ n, ∀ z ∈ ((P.withTerms hP hR hη n).problem fun _ _ => ()).solutions
      (W.ofDimension ((P.withTerms hP hR hη n).problem fun _ _ => ()) x (n + d)), z.1.2.2 = 0 →
        ((z.1.1, z.1.2.1), z.2) ∈ K → Function.Surjective
          (((P.withTerms hP hR hη n).problem fun _ _ => ()).linearization z) := by
  have := Fintype.ofFinite κ
  by_contra! h
  choose z hz h0 hK h using h
  have hd (n : ℕ) :
      (n + d : ℤ) - finrank ℝ (Unit × ℝ × (Fin n → ℝ)) = d - finrank ℝ (Unit × ℝ) := by
    simp [finrank_zero_of_subsingleton (M := Unit)]
    ring
  have hz0 (n : ℕ) : (z n).1 = ((z n).1.1, (z n).1.2.1, 0) := Prod.ext rfl (Prod.ext rfl (h0 n))
  have h1 (n : ℕ) : (((z n).1.1, (z n).1.2.1), (z n).2) ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x d) :=
    Ends.mem_solutions_of_agreesAt (hQ n) hPW
      (hz0 n ▸ agreesAt_withTerms hP hR hη n ((z n).1.1, (z n).1.2.1)) (hz n) (hd n)
  obtain ⟨z', hz', φ, hφ, hφz⟩ := hcompact (fun n => (((z n).1.1, (z n).1.2.1), (z n).2))
    fun n => ⟨h1 n, hK n⟩
  -- finitely many perturbations at the limit
  obtain ⟨m, hm⟩ : ∃ m, Function.Surjective (((P.withTerms hP hR hη m).problem
      fun _ _ => ()).linearization ((z'.1.1, z'.1.2, 0), z'.2)) := by
    obtain ⟨V, -, -, hV⟩ := exists_countable_isConstantAfter (e := W.toEnd) W.isEndSystem
      hPW.isRegular (Unit × ℝ)
    obtain ⟨v, -, w, hw, hc, -⟩ := hV P hPW.hasEnds z'.1 z'.2 hz'.1.isField.1 _ hz'.2.1
      hz'.1.equation_eq_zero
    have hx := hw.mem_withLimits hz'.2.1
    have hf : S.theory.IsField (v + w) := ⟨hc.isSmooth, hc.exists_norm_le.elim fun C h => ⟨C, h⟩⟩
    have hz := (((P.isGaugeInvariant_problem hPW.isCondition).isInvariant (K := univ)
      fun _ _ _ _ => trivial).mem_solutions ⟨hz'.1, trivial⟩ hf hw).1
    obtain ⟨L₀, hL₀⟩ := W.exists_isLinearization hPW.isRegular hPW.hasEnds hz hPW.isCondition
    obtain ⟨τ, hτ⟩ := exists_ae_eq hQ hz
    have hF : (ContinuousLinearMap.fst ℝ _ Unit ∘L L₀).IsFredholm :=
      (FloerAnalysis.isFredholm_equiv_comp (hPW.isFredholm hPW.isRegular hPW.isCondition hz hx hL₀)
        (.refl ℝ _) (ContinuousLinearEquiv.prodUnique ℝ _ Unit)).1
    have := hF.finite_coker
    obtain ⟨m, hm⟩ := exists_sup_span_eq_top hF.isClosed_range (τ := τ) fun p hp hpτ =>
      hdetect _ _ hx hc hz L₀ hL₀ p (fun J => hp _ ⟨(0, J), rfl⟩) fun j => by
        rw [← hpτ j, L2.inner_def]
        exact integral_congr_ae ((hτ j).mono fun x hx => congrArg (⟪p x, ·⟫) hx.symm)
    obtain ⟨L, hL⟩ := exists_isLinearization_withTerms hQ hz m
    exact ⟨m, ((P.withTerms hP hR hη m).isGaugeInvariant_problem
      (hQ m).isCondition).surjective_linearization hf hz'.1.isField
        ((equivalence_isGaugeEquivalent T).symm hw) hL ((surjective_withTerms_iff hL hL₀ hτ).2 hm)⟩
  have hm' (z) (hz : z ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x d)) : ((z.1.1, z.1.2, 0), z.2) ∈
        ((P.withTerms hP hR hη m).problem fun _ _ => ()).solutions
          (W.ofDimension ((P.withTerms hP hR hη m).problem fun _ _ => ()) x (m + d)) :=
    Ends.mem_solutions_of_agreesAt hPW (hQ m) (agreesAt_withTerms hP hR hη m z.1).symm hz
      (hd m).symm
  have hc : Continuous fun p : Unit × ℝ => (p.1, p.2, (0 : Fin m → ℝ)) := by fun_prop
  obtain ⟨n, hn, hmn⟩ := (((hQ m).eventually_surjective hE (fun n => hm' _ (h1 (φ n))) (hm' _ hz')
    ⟨(hc.tendsto _).comp hφz.1, hφz.2⟩ hm).and (hφ.tendsto_atTop.eventually_ge_atTop m)).exists
  have h2 := surjective_withTerms_mono hPW hQ (h1 (φ n)).1 hmn hn
  rw [← hz0] at h2
  exact h (φ n) h2

end FurtherProofs.MonopoleKnot.SpincBundle.Family
