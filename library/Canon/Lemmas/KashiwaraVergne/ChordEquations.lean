import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.ChordFaithful
import Canon.Lemmas.KashiwaraVergne.GroupLike
import Canon.Lemmas.KashiwaraVergne.Subst

/-!
# The equations of a Drinfeld associator in the algebra of horizontal chord diagrams

Alekseev and Torossian read the equations of a Drinfeld associator in the groups of tangential
automorphisms, `KV.IsDrinfeldAssociator`; Drinfeld reads them in the algebras of horizontal chord
diagrams, `Associator.IsDrinfeldAssociator`.  Since chord diagrams act faithfully by derivations,
each equation holds in the one sense exactly when it holds in the other.

## Main results

* `KV.pentagonDefect_eq_zero_iff`, `KV.hexagonDefect_eq_zero_iff`: the equations between operators
  are equations between series of chord diagrams.
* `KV.isDrinfeldAssociator_iff_subst_swap`: the two notions of a Drinfeld associator agree.
-/

open ChordDiagram
open Associator (eval expSeries)
open HorizontalAlgebra (chord chord_mem_gradedPart_one)
open Published2.KashiwaraVergne

namespace KV

variable {K : Type*} [Field K] {n : ℕ}

/-- A homogeneous polynomial of degree `d` has a value of degree `d` at elements of degree one. -/
private theorem lift_mem_gradedPart_of_pair {a b : HorizontalAlgebra K n}
    (ha : a ∈ HorizontalAlgebra.gradedPart K n 1) (hb : b ∈ HorizontalAlgebra.gradedPart K n 1)
    {d : ℕ} {P : FreeAlgebra K (Fin 2)} (hP : P ∈ FreeAlgebra.gradedPart K (Fin 2) d) :
    FreeAlgebra.lift K ![a, b] P ∈ HorizontalAlgebra.gradedPart K n d := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hP
  induction hP using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf
  | mem P hP =>
    obtain ⟨w, rfl, rfl⟩ := hP
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [FreeAlgebra.basisFreeMonoid_apply, map_one, map_one]
      exact SetLike.GradedOne.one_mem
    | of_mul y w ih =>
      rw [← FreeAlgebra.basisFreeMonoid_mul, map_mul,
        FreeAlgebra.basisFreeMonoid_apply K (Fin 2) (FreeMonoid.of y), FreeMonoid.lift_eval_of,
        FreeAlgebra.lift_ι_apply, FreeMonoid.length_mul, FreeMonoid.length_of]
      refine SetLike.mul_mem_graded ?_ ih
      match y with
      | 0 => exact ha
      | 1 => exact hb

/-- The series `Φ(a, b)` of chord diagrams, for combinations `a`, `b` of single chords. -/
private noncomputable def chordEval (Φ : Ass K (Fin 2)) (a b : HorizontalAlgebra.gradedPart K n 1) :
    GradedCompletion (HorizontalAlgebra.gradedPart K n) :=
  ⟨eval Φ (a : HorizontalAlgebra K n) b, fun d => by
    rw [coeff_eval]
    exact lift_mem_gradedPart_of_pair a.2 b.2 (Ass.component_mem d Φ)⟩

/-- The operators of combinations of single chords raise degrees. -/
private theorem raisesDegree_chordAction (a : HorizontalAlgebra.gradedPart K n 1) :
    Ass.RaisesDegree (chordAction K n a) :=
  Ass.raisesDegreeBy_one_iff_raisesDegree.1 (raisesDegreeBy_chordAction a.2)

/-- The series `Φ(a, b)` acts as the value of `Φ` at the operators of `a` and `b`. -/
private theorem chordSeriesAction_chordEval (Φ : Ass K (Fin 2))
    (a b : HorizontalAlgebra.gradedPart K n 1) :
    chordSeriesAction n (chordEval Φ a b) =
      Ass.opEval Φ ![chordAction K n a, chordAction K n b] := by
  rw [← Ass.opSum_eval Φ (raisesDegree_chordAction a) (raisesDegree_chordAction b), ← map_eval]
  rfl

/-- The chord joining two strands, in degree one. -/
private noncomputable def single (i j : Fin n) (h : i ≠ j) : HorizontalAlgebra.gradedPart K n 1 :=
  ⟨chord K i j h, chord_mem_gradedPart_one i j h⟩

/-- The operator of a chord. -/
private theorem chordAction_single (i j : Fin n) (h : i ≠ j) :
    chordAction K n (single i j h : HorizontalAlgebra.gradedPart K n 1) =
      tupleDer (infBraid K n i j) :=
  HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h

/-- The operator of the sum of two chords. -/
private theorem chordAction_single_add (i j l m : Fin n) (h : i ≠ j) (h' : l ≠ m) :
    chordAction K n (single i j h + single l m h' : HorizontalAlgebra.gradedPart K n 1) =
      tupleDer (infBraid K n i j + infBraid K n l m) := by
  rw [Submodule.coe_add, map_add, chordAction_single, chordAction_single, tupleDer_add]

/-- **The pentagon equation between chord diagrams.** The pentagon equation of Alekseev and
Torossian between operators on noncommutative series holds exactly when it holds in the algebra of
horizontal chord diagrams on four strands. -/
theorem pentagonDefect_eq_zero_iff (Φ : Ass K (Fin 2)) :
    IsDrinfeldAssociator.pentagonDefect Φ = 0 ↔
      eval Φ (chord K (0 : Fin 4) 2 (by decide) + chord K (1 : Fin 4) 2 (by decide))
          (chord K (2 : Fin 4) 3 (by decide)) *
        eval Φ (chord K (0 : Fin 4) 1 (by decide))
          (chord K (1 : Fin 4) 2 (by decide) + chord K (1 : Fin 4) 3 (by decide)) =
      eval Φ (chord K (0 : Fin 4) 1 (by decide)) (chord K (1 : Fin 4) 2 (by decide)) *
        eval Φ (chord K (0 : Fin 4) 1 (by decide) + chord K (0 : Fin 4) 2 (by decide))
          (chord K (1 : Fin 4) 3 (by decide) + chord K (2 : Fin 4) 3 (by decide)) *
        eval Φ (chord K (1 : Fin 4) 2 (by decide)) (chord K (2 : Fin 4) 3 (by decide)) := by
  have h : chordSeriesAction 4 (chordEval Φ
        (single 0 2 (by decide) + single 1 2 (by decide)) (single 2 3 (by decide)) *
      chordEval Φ (single 0 1 (by decide)) (single 1 2 (by decide) + single 1 3 (by decide))) =
      chordSeriesAction 4 (chordEval Φ (single 0 1 (by decide)) (single 1 2 (by decide)) *
        chordEval Φ (single 0 1 (by decide) + single 0 2 (by decide))
          (single 1 3 (by decide) + single 2 3 (by decide)) *
        chordEval Φ (single 1 2 (by decide)) (single 2 3 (by decide))) ↔
      IsDrinfeldAssociator.pentagonDefect Φ = 0 := by
    simp only [map_mul, chordSeriesAction_chordEval, chordAction_single, chordAction_single_add]
    exact (sub_eq_zero (G := Module.End K (Ass K (Fin 4)))).symm
  rw [← h, chordSeriesAction_injective.eq_iff, Subtype.ext_iff]
  rfl

/-- The pentagon equation of a series `Φ` gives the pentagon relation of `Φ(B, A)` in the order of
Drinfeld. -/
private theorem pentagon_swap {Φ Ψ : Ass K (Fin 2)}
    (hΨ : ∀ a b : HorizontalAlgebra K 4, eval Ψ a b = eval Φ b a)
    (h : IsDrinfeldAssociator.pentagonDefect Φ = 0) :
    eval Ψ (chord K (0 : Fin 4) 1 (by decide))
        (chord K (1 : Fin 4) 2 (by decide) + chord K (1 : Fin 4) 3 (by decide)) *
      eval Ψ (chord K (0 : Fin 4) 2 (by decide) + chord K (1 : Fin 4) 2 (by decide))
        (chord K (2 : Fin 4) 3 (by decide)) =
    eval Ψ (chord K (1 : Fin 4) 2 (by decide)) (chord K (2 : Fin 4) 3 (by decide)) *
      eval Ψ (chord K (0 : Fin 4) 1 (by decide) + chord K (0 : Fin 4) 2 (by decide))
        (chord K (1 : Fin 4) 3 (by decide) + chord K (2 : Fin 4) 3 (by decide)) *
      eval Ψ (chord K (0 : Fin 4) 1 (by decide)) (chord K (1 : Fin 4) 2 (by decide)) := by
  have e := congrArg (PowerSeries.map (HorizontalAlgebra.restrict K (Fin.rev : Fin 4 → Fin 4)
    Fin.rev_injective).toRingHom) ((pentagonDefect_eq_zero_iff Φ).1 h)
  have c : ∀ (i j : Fin 4) (hij : i ≠ j), HorizontalAlgebra.restrict K (Fin.rev : Fin 4 → Fin 4)
      Fin.rev_injective (chord K i j hij) =
        chord K (Fin.rev i) (Fin.rev j) fun h => hij (Fin.rev_injective h) := by
    intro i j hij
    have h' := HorizontalAlgebra.restrict_chord (k := K) (Fin.rev : Fin 4 → Fin 4)
      Fin.rev_injective (Fin.rev i) (Fin.rev j) (by simpa using hij)
    simpa using h'
  have c' : ∀ (i j l m : Fin 4) (hij : i ≠ j) (h1 : Fin.rev j = l) (h2 : Fin.rev i = m),
      HorizontalAlgebra.restrict K (Fin.rev : Fin 4 → Fin 4) Fin.rev_injective (chord K i j hij) =
        chord K l m (by rw [← h1, ← h2]; exact fun h => hij (Fin.rev_injective h).symm) := by
    rintro i j _ _ hij rfl rfl
    rw [c, HorizontalAlgebra.chord_comm]
  simp only [map_mul, map_eval, map_add, c' 0 1 2 3 (by decide) rfl rfl,
    c' 0 2 1 3 (by decide) rfl rfl, c' 1 2 1 2 (by decide) rfl rfl, c' 1 3 0 2 (by decide) rfl rfl,
    c' 2 3 0 1 (by decide) rfl rfl] at e
  rw [hΨ, hΨ, hΨ, hΨ, hΨ, add_comm (chord K (1 : Fin 4) 2 _), add_comm (chord K (0 : Fin 4) 2 _),
    add_comm (chord K (1 : Fin 4) 3 _) (chord K 2 3 _), add_comm (chord K (0 : Fin 4) 1 _)]
  exact e

section Exp

variable [Algebra ℚ K]

/-- The exponential series of a combination of single chords. -/
private noncomputable def chordExp (c : K) (a : HorizontalAlgebra.gradedPart K n 1) :
    GradedCompletion (HorizontalAlgebra.gradedPart K n) :=
  ⟨expSeries c (a : HorizontalAlgebra K n), fun d => by
    rw [coeff_expSeries]
    refine Submodule.smul_mem _ _ ?_
    have h := SetLike.pow_mem_graded d a.2
    rwa [smul_eq_mul, mul_one] at h⟩

/-- The exponential series acts as the tangential automorphism. -/
private theorem chordSeriesAction_chordExp (c : K) {a : HorizontalAlgebra.gradedPart K n 1}
    {u : Fin n → Ass K (Fin n)} (h : chordAction K n a = tupleDer u) :
    chordSeriesAction n (chordExp c a) = tanExp (c • u) := by
  rw [← Ass.opSum_expSeries_tupleDer, ← h, ← map_expSeries]
  rfl

/-- **The hexagon equation between chord diagrams.** The hexagon equation of Alekseev and Torossian
between operators on noncommutative series holds exactly when it holds in the algebra of horizontal
chord diagrams. -/
theorem hexagonDefect_eq_zero_iff (Φ : Ass K (Fin 2)) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    IsDrinfeldAssociator.hexagonDefect Φ ![i, j, l] = 0 ↔
      expSeries (1 / 2 : K) (chord K i l hil + chord K j l hjl) =
        eval Φ (chord K j i hij.symm) (chord K i l hil) * expSeries (1 / 2 : K) (chord K i l hil) *
          eval Φ (chord K i l hil) (chord K l j hjl.symm) *
          expSeries (1 / 2 : K) (chord K j l hjl) *
          eval Φ (chord K l j hjl.symm) (chord K j i hij.symm) := by
  have h : chordSeriesAction n (chordExp (1 / 2 : K) (single i l hil + single j l hjl)) =
      chordSeriesAction n (chordEval Φ (single j i hij.symm) (single i l hil) *
        chordExp (1 / 2 : K) (single i l hil) *
        chordEval Φ (single i l hil) (single l j hjl.symm) *
        chordExp (1 / 2 : K) (single j l hjl) *
        chordEval Φ (single l j hjl.symm) (single j i hij.symm)) ↔
      IsDrinfeldAssociator.hexagonDefect Φ ![i, j, l] = 0 := by
    simp only [map_mul, chordSeriesAction_chordEval, chordAction_single,
      chordSeriesAction_chordExp _ (chordAction_single _ _ _),
      chordSeriesAction_chordExp _ (chordAction_single_add _ _ _ _ _ _)]
    exact (sub_eq_zero (G := Module.End K (Ass K (Fin n)))).symm
  rw [← h, chordSeriesAction_injective.eq_iff, Subtype.ext_iff]
  rfl

/-- The hexagon equation of a series `Φ` gives the hexagon relation of `Φ(B, A)`. -/
private theorem hexagon_swap {Φ Ψ : Ass K (Fin 2)}
    (hΨ : ∀ a b : FreeAlgebra K (Fin 2), eval Ψ a b = eval Φ b a)
    (h : IsDrinfeldAssociator.hexagonDefect (n := 3) Φ ![0, 1, 2] = 0) :
    expSeries ((2⁻¹ : ℚ) • (1 : K)) (FreeAlgebra.ι K (0 : Fin 2)) *
      eval Ψ (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2))
        (FreeAlgebra.ι K (0 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • (1 : K)) (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2)) *
      eval Ψ (FreeAlgebra.ι K (1 : Fin 2))
        (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • (1 : K)) (FreeAlgebra.ι K (1 : Fin 2)) *
      eval Ψ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) = 1 := by
  set A : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
  set B : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
  set C : FreeAlgebra K (Fin 2) := -A - B with hC
  let f : Fin 3 → Fin 3 → FreeAlgebra K (Fin 2) := ![![0, A, C], ![A, 0, B], ![C, B, 0]]
  let g : HorizontalAlgebra K 3 →ₐ[K] FreeAlgebra K (Fin 2) := HorizontalAlgebra.liftFamily f
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
    (by
      intro i j l hij hil hjl
      have e : f i l + f j l = -f i j := by
        fin_cases i <;> fin_cases j <;> fin_cases l <;>
          first | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl |
            (simp [f, hC]; try abel)
      rw [e, mul_neg, neg_mul])
    (fun i j l m hij hlm h1 h2 h3 h4 => absurd h4 (by revert hij hlm h1 h2 h3; decide +revert))
  have hg : ∀ (i j : Fin 3) (hij : i ≠ j), g (chord K i j hij) = f i j := fun i j hij =>
    HorizontalAlgebra.liftFamily_chord _ _ _ _ i j hij
  have e := congrArg (PowerSeries.map g.toRingHom)
    ((hexagonDefect_eq_zero_iff Φ (i := (0 : Fin 3)) (j := 1) (l := 2) (by decide) (by decide)
      (by decide)).1 h)
  simp only [map_mul, map_eval, map_expSeries, map_add, hg] at e
  have hν : (2⁻¹ : ℚ) • (1 : K) = 1 / 2 := by
    rw [Algebra.smul_def, map_inv₀, map_ofNat, mul_one, one_div]
  have hCB : C + B = -A := by rw [hC]; abel
  have eA : expSeries (1 / 2 : K) A * expSeries (1 / 2 : K) (-A) = 1 := by
    have := expSeries_neg_mul_expSeries (1 / 2 : K) (-A)
    rwa [neg_neg] at this
  have e' : expSeries (1 / 2 : K) (C + B) = eval Φ A C * expSeries (1 / 2 : K) C * eval Φ C B *
      expSeries (1 / 2 : K) B * eval Φ B A := e
  rw [hν, hΨ, hΨ, hΨ, ← eA, ← hCB, e']
  simp only [mul_assoc]

end Exp

/-- **The two notions of a Drinfeld associator agree.** A series `Φ(A, B)` is a Drinfeld associator
in the sense of Alekseev and Torossian, whose equations hold between operators on noncommutative
series, exactly when `Φ(B, A)` is a Drinfeld associator with parameter `1` in the sense of Drinfeld,
whose equations hold between chord diagrams. -/
theorem isDrinfeldAssociator_iff_subst_swap [CharZero K] (Φ : Ass K (Fin 2)) :
    IsDrinfeldAssociator Φ ↔
      Associator.IsDrinfeldAssociator (1 : K) (Ass.subst ![Ass.gen 1, Ass.gen 0] Φ) := by
  let σ : Ass K (Fin 2) →ₗ[K] Ass K (Fin 2) := Ass.subst ![Ass.gen 1, Ass.gen 0]
  have hσ : Ass.subst ![(1 : K) • Ass.gen 1, (1 : K) • Ass.gen 0] = σ := by
    rw [one_smul, one_smul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : ∀ {S : Type _} [Ring S] [Algebra K S] (a b : S), eval (σ Φ) a b = eval Φ b a :=
      fun a b => by rw [← hσ, eval_subst_swap_smul, one_smul, one_smul]
    refine ⟨hexagon_swap e h.2.2.2.1, pentagon_swap e h.2.2.1, ?_, ?_⟩
    · have := isGroupLike_subst_swap_smul 1 ((Ass.isGroupLike_iff_comul Φ).1 h.1)
      rwa [hσ] at this
    · have := subst_swap_mul_subst_swap_smul 1 ((Ass.subst_swap_mul_eq_one_iff Φ).1 h.2.1)
      rw [hσ] at this
      exact (Ass.subst_swap_mul_eq_one_iff _).1 this
  · have h0 : ∀ x : Fin 2, Ass.coeff [] ((![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) x) = 0 :=
      Fin.forall_fin_two.2 ⟨Ass.mem_degreeGE_one_iff.1 (Ass.gen_mem_degreeGE_one 1),
        Ass.mem_degreeGE_one_iff.1 (Ass.gen_mem_degreeGE_one 0)⟩
    have hg : (fun x => σ ((![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) x)) = Ass.gen :=
      funext (Fin.forall_fin_two.2 ⟨Ass.subst_gen_of_coeff_nil (h0 1),
        Ass.subst_gen_of_coeff_nil (h0 0)⟩)
    have hσσ : σ (σ Φ) = Φ := by
      rw [Ass.subst_subst _ _ h0, hg, Ass.subst_gen_self]
    have := isDrinfeldAssociator_subst_swap_smul one_ne_zero h
    rwa [inv_one, hσ, hσσ] at this

end KV
