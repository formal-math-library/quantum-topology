/-
Symbols of operators on fields.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Calculus

/-!
# Symbols of operators on fields

For an operator of order at most `r` the `r`-fold commutator with a function has order zero, so
its value at a point is a linear function of the value of the argument there, the symbol.  The
symbol of a composite is a binomial coefficient times the composite of the symbols.

## Main results

* `FurtherTheory.BV.iteratedCommutator_apply_eq_symbol`
* `FurtherTheory.BV.symbol_comp`
-/

open scoped Manifold ContDiff Matrix
open BVTheory

noncomputable section

namespace FurtherTheory.BV

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {r : ℕ}

omit [TopologicalSpace X] in
/-- The innermost commutator can be taken first. -/
theorem iteratedCommutator_replicate_succ (A : (X → V) → X → W) (f : X → ℝ) (m : ℕ) :
    iteratedCommutator (List.replicate (m + 1) f) A =
      iteratedCommutator (List.replicate m f) (BVTheory.commutator f A) := by
  rw [List.replicate_succ']
  simp [iteratedCommutator]

/-- The `r`-fold commutator of an operator of order at most `r` has order zero. -/
theorem isDiffOpOfOrder_iteratedCommutator {A : (X → V) → X → W} (hA : IsDiffOpOfOrder IX r A)
    {f : X → ℝ} (hf : ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) :
    IsDiffOpOfOrder IX 0 (iteratedCommutator (List.replicate r f) A) := by
  induction r generalizing A with
  | zero => exact hA
  | succ r ih =>
    rw [iteratedCommutator_replicate_succ]
    exact ih (hA.commutator_right hf)

/-- An operator of order zero depends on the value of its argument at the point alone. -/
theorem apply_eq_apply_const {N : ℕ} {A : (X → Fin N → ℝ) → X → W}
    (hA : IsDiffOpOfOrder IX 0 A) {u : X → Fin N → ℝ}
    (hu : ContMDiff IX 𝓘(ℝ, Fin N → ℝ) ∞ u) (x : X) : A u x = A (fun _ => u x) x := by
  have key : ∀ w : X → Fin N → ℝ, ContMDiff IX 𝓘(ℝ, Fin N → ℝ) ∞ w →
      A w x = ∑ a, w x a • A (fun _ => Pi.single a (1 : ℝ)) x := fun w hw => by
    have e : w = ∑ a, (fun y => w y a) • fun _ : X => (Pi.single a (1 : ℝ) : Fin N → ℝ) := by
      funext y b
      simp [Finset.sum_apply, Pi.single_apply]
    have hc : ∀ a, ContMDiff IX 𝓘(ℝ, ℝ) ∞ fun y => w y a := contMDiff_pi_space.1 hw
    conv_lhs => rw [e]
    rw [hA.map_sum _ fun a _ => (hc a).smul contMDiff_const, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := congrFun (hA.commutator_eq_zero (hc a)
      (contMDiff_const (c := (Pi.single a (1 : ℝ) : Fin N → ℝ)))) x
    simpa [BVTheory.commutator, sub_eq_zero] using h
  rw [key u hu, key _ contMDiff_const]

/-- **The top commutator of a composite.** -/
theorem iteratedCommutator_comp {A : (X → W) → X → Z} {B : (X → V) → X → W} {s : ℕ}
    (hA : IsDiffOpOfOrder IX r A) (hB : IsDiffOpOfOrder IX s B) {f : X → ℝ}
    (hf : ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) {u : X → V} (hu : ContMDiff IX 𝓘(ℝ, V) ∞ u) :
    iteratedCommutator (List.replicate (r + s) f) (fun v => A (B v)) u =
      ((r + s).choose r : ℝ) • iteratedCommutator (List.replicate r f) A
        (iteratedCommutator (List.replicate s f) B u) := by
  obtain ⟨m, hm⟩ : ∃ m, r + s = m := ⟨_, rfl⟩
  induction m generalizing r s A B u with
  | zero =>
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
    simp [iteratedCommutator]
  | succ m ih =>
    have hfs : ∀ g ∈ List.replicate m f, ContMDiff IX 𝓘(ℝ, ℝ) ∞ g := fun g hg =>
      List.eq_of_mem_replicate hg ▸ hf
    have split : iteratedCommutator (List.replicate (r + s) f) (fun v => A (B v)) u =
        iteratedCommutator (List.replicate m f) (fun v => A (BVTheory.commutator f B v)) u +
          iteratedCommutator (List.replicate m f)
            (fun v => BVTheory.commutator f A (B v)) u := by
      rw [hm, iteratedCommutator_replicate_succ, ← iteratedCommutator_add]
      refine iteratedCommutator_congr (fun v hv => ?_) _ hfs u hu
      have hBv := hB.contMDiff_apply v hv
      have e : A (B (f • v)) = A (BVTheory.commutator f B v) + A (f • B v) := by
        have hfB : ContMDiff IX 𝓘(ℝ, W) ∞ (BVTheory.commutator f B v) :=
          (hB.contMDiff_apply _ (hf.smul hv)).sub (hf.smul hBv)
        rw [← hA.map_add _ _ hfB (hf.smul hBv)]
        simp [BVTheory.commutator]
      show A (B (f • v)) - f • A (B v) = _
      rw [e]
      simp only [BVTheory.commutator]
      abel
    rw [split]
    obtain _ | r := r <;> obtain _ | s := s
    · omega
    · have hz : iteratedCommutator (List.replicate m f)
          (fun v => BVTheory.commutator f A (B v)) u = 0 := by
        rw [iteratedCommutator_congr (B := fun _ => 0) (fun v hv =>
          hA.commutator_eq_zero hf (hB.contMDiff_apply v hv)) _ hfs u hu,
          iteratedCommutator_zero_op]
      have hs' : s = m := by omega
      subst hs'
      rw [hz, add_zero]
      refine ((congrArg (fun k => iteratedCommutator (List.replicate k f)
        (fun v => A (BVTheory.commutator f B v)) u) (Nat.zero_add s)).symm.trans
        (ih hA (hB.commutator_right hf) hu (Nat.zero_add s))).trans ?_
      rw [iteratedCommutator_replicate_succ B f s]
      simp
    · have hz : iteratedCommutator (List.replicate m f)
          (fun v => A (BVTheory.commutator f B v)) u = 0 := by
        rw [iteratedCommutator_congr (B := fun _ => 0) (fun v hv => by
          rw [hB.commutator_eq_zero hf hv, hA.map_zero]) _ hfs u hu,
          iteratedCommutator_zero_op]
      have hr' : r = m := by omega
      subst hr'
      rw [hz, zero_add]
      refine ((congrArg (fun k => iteratedCommutator (List.replicate k f)
        (fun v => BVTheory.commutator f A (B v)) u) (Nat.add_zero r)).symm.trans
        (ih (hA.commutator_right hf) hB hu (Nat.add_zero r))).trans ?_
      rw [iteratedCommutator_replicate_succ A f r]
      simp
    · have h1 := ih hA (hB.commutator_right hf) hu (by omega)
      have h2 := ih (hA.commutator_right hf) hB hu (by omega)
      rw [show r + 1 + s = m by omega] at h1
      rw [show r + (s + 1) = m by omega] at h2
      rw [h1, h2, ← iteratedCommutator_replicate_succ B f s,
        ← iteratedCommutator_replicate_succ A f r,
        show r + 1 + (s + 1) = m + 1 by omega, Nat.choose_succ_succ', Nat.cast_add, add_smul]
      exact add_comm _ _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : BVTheory.FieldBundle n M} {A B : BVTheory.FieldOp E} {f : M → ℝ}

/-- **The top commutator is the symbol of the value at the point.** -/
theorem iteratedCommutator_apply_eq_symbol (hA : IsDiffOpOfOrder (𝓡 n) r A)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (x : M) :
    iteratedCommutator (List.replicate r f) A u x = A.symbol r f x (u x) :=
  apply_eq_apply_const (isDiffOpOfOrder_iteratedCommutator hA hf) hu x

/-- **The symbol of a composite.** -/
theorem symbol_comp {s : ℕ} (hA : IsDiffOpOfOrder (𝓡 n) r A) (hB : IsDiffOpOfOrder (𝓡 n) s B)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) (v : Fin E.size → ℝ) :
    FieldOp.symbol (E := E) (fun u => A (B u)) (r + s) f x v =
      ((r + s).choose r : ℝ) • A.symbol r f x (B.symbol s f x v) := by
  show iteratedCommutator _ (fun u => A (B u)) (fun _ => v) x = _
  rw [iteratedCommutator_comp hA hB hf contMDiff_const, Pi.smul_apply,
    iteratedCommutator_apply_eq_symbol hA hf
      ((isDiffOpOfOrder_iteratedCommutator hB hf).contMDiff_apply _ contMDiff_const)]
  rfl

/-- The symbol is additive in the vector. -/
theorem symbol_add (hA : IsDiffOpOfOrder (𝓡 n) r A) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (v w : Fin E.size → ℝ) :
    A.symbol r f x (v + w) = A.symbol r f x v + A.symbol r f x w :=
  congrFun ((isDiffOpOfOrder_iteratedCommutator hA hf).map_add (fun _ => v) (fun _ => w)
    contMDiff_const contMDiff_const) x

/-- The symbol commutes with scalars. -/
theorem symbol_smul (hA : IsDiffOpOfOrder (𝓡 n) r A) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (c : ℝ) (v : Fin E.size → ℝ) : A.symbol r f x (c • v) = c • A.symbol r f x v :=
  congrFun ((isDiffOpOfOrder_iteratedCommutator hA hf).map_smul c (fun _ => v) contMDiff_const) x

/-- The projection to the fields commutes with multiplying by a function. -/
theorem projectField_smul_fun (g : M → ℝ) (u : M → Fin E.size → ℝ) :
    E.projectField (g • u) = g • E.projectField u := by
  funext x
  exact Matrix.mulVec_smul (E.proj x) (g x) (u x)

/-- The projection to the fields is smooth. -/
theorem contMDiff_projectField {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (E.projectField u) :=
  contMDiff_pi_space.2 fun a => (contMDiff_finsetSum (t := Finset.univ) fun b _ =>
    (E.contMDiff_proj a b).mul (contMDiff_pi_space.1 hu b)).congr fun _ => rfl

/-- Iterated commutators of an operator that sees only the fields see only the fields. -/
theorem iteratedCommutator_projectField
    (hA : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (E.projectField u) = A u) :
    ∀ fs : List (M → ℝ), (∀ g ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) →
      ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        iteratedCommutator fs A (E.projectField u) = iteratedCommutator fs A u := by
  intro fs
  induction fs with
  | nil => exact fun _ u hu => hA u hu
  | cons g fs ih =>
    intro hfs u hu
    have ih' := ih fun k hk => hfs k (List.mem_cons_of_mem _ hk)
    show iteratedCommutator fs A (g • E.projectField u) -
      g • iteratedCommutator fs A (E.projectField u) = _
    rw [← projectField_smul_fun, ih' _ ((hfs g List.mem_cons_self).smul hu), ih' u hu]
    rfl

/-- Iterated commutators of an operator with values in the fields have values in the fields. -/
theorem projectField_iteratedCommutator
    (hA : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → E.projectField (A u) = A u) :
    ∀ fs : List (M → ℝ), (∀ g ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) →
      ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        E.projectField (iteratedCommutator fs A u) = iteratedCommutator fs A u := by
  intro fs
  induction fs with
  | nil => exact fun _ u hu => hA u hu
  | cons g fs ih =>
    intro hfs u hu
    have ih' := ih fun k hk => hfs k (List.mem_cons_of_mem _ hk)
    show E.projectField (iteratedCommutator fs A (g • u) - g • iteratedCommutator fs A u) = _
    rw [show E.projectField (iteratedCommutator fs A (g • u) - g • iteratedCommutator fs A u) =
        E.projectField (iteratedCommutator fs A (g • u)) -
          E.projectField (g • iteratedCommutator fs A u) from
      funext fun x => Matrix.mulVec_sub (E.proj x) _ _, projectField_smul_fun,
      ih' _ ((hfs g List.mem_cons_self).smul hu), ih' u hu]
    rfl

/-- A symbol that sees only the fields. -/
theorem symbol_mulVec (hA : IsDiffOpOfOrder (𝓡 n) r A)
    (hp : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (E.projectField u) = A u)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) (v : Fin E.size → ℝ) :
    A.symbol r f x (E.proj x *ᵥ v) = A.symbol r f x v := by
  have h := iteratedCommutator_apply_eq_symbol hA hf
    (contMDiff_projectField (E := E) (contMDiff_const (c := v))) x
  rw [iteratedCommutator_projectField hp _ (fun g hg => List.eq_of_mem_replicate hg ▸ hf) _
    contMDiff_const] at h
  exact h.symm

end FurtherTheory.BV
