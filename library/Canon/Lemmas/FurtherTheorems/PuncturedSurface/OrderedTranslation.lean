/-
The translations of the entries of each loop in the order of the loops.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LoopTranslation
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Spanning

/-!
# The translations of the entries of each loop

In the order `b 0, a 0, b 1, a 1, …` each loop has a matrix that translates its entries, for the
products of entries of the earlier loops: the matrix `A` of `a i` for the loop `b i`, and
`A⁻¹ B⁻¹ A` for the loop `a i`.

* `FurtherTheorems.PuncturedSurface.earlierEntries`: the products of entries of the first loops.
* `FurtherTheorems.PuncturedSurface.exists_isTranslating`: the translating matrices.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Vacuum ShortProofs.CharacterVariety.Model
open ChainFactorization.ModuliGenerators (positiveLoops)

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {V : FreeLusztigRep G ℂ q}
  {D : RibbonDatum G ℂ q} {g : ℕ} {hq : G.IsFrobeniusOrder q} {hD : D.qRoot ^ orderOf q = 1}

variable (D g) in
/-- The combinations of the ordered products of entries of the first `k` loops. -/
def earlierEntries (k : ℕ) (hk : k ≤ 2 * g) : Submodule ℂ (moduliAlgebra D g) :=
  (List.ofFn fun p : Fin k => loopEntries D g (orderedLoop ⟨p, p.2.trans_le hk⟩)).prod

/-- A matrix that commutes with `R X_W R⁻¹` for the matrices of a loop commutes with the braidings
of its entries. -/
theorem commute_braidHom_of_mem_loopEntries
    {w : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g} {l : SurfaceLoop g}
    (hw : ∀ W : FreeLusztigRep G ℂ q, Commute (leftFactor W.obj.V w) (pushed D V W l))
    {b : moduliAlgebra D g} (hb : b ∈ loopEntries D g l) :
    Commute w (braidHom V D hq hD true g b) := by
  let C : Subalgebra ℂ (moduliAlgebra D g) :=
    (Subalgebra.centralizer ℂ {w}).comap (braidHom V D hq hD true g)
  suffices h : loopEntries D g l ≤ Subalgebra.toSubmodule C from (h hb) w rfl
  refine iSup_le fun W => ?_
  rintro _ ⟨ξ, rfl⟩ w' hw'
  rw [Set.mem_singleton_iff.1 hw']
  have h := congrArg (contractRight V.obj.V (moduliAlgebra D g) ξ) (hw W).eq
  rw [(contractRight_leftFactor_mul ξ _ _).1, (contractRight_leftFactor_mul ξ _ _).2] at h
  have e : braidHom V D hq hD true g (entriesOf (loopMatrix D g l W) ξ) =
      contractRight V.obj.V (moduliAlgebra D g) ξ (pushed D V W l) :=
    braidHom_entriesOf V D hq hD true l W ξ
  exact (congrArg (w * ·) e).trans (h.trans (congrArg (· * w) e.symm))

/-- A matrix that commutes with `R X_W R⁻¹` for the matrices of the first loops commutes with the
braidings of the products of their entries. -/
theorem commute_braidHom_of_mem_earlierEntries
    {w : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g} {k : ℕ} {hk : k ≤ 2 * g}
    (hw : ∀ p : Fin (2 * g), p.val < k → ∀ W : FreeLusztigRep G ℂ q,
      Commute (leftFactor W.obj.V w) (pushed D V W (orderedLoop p)))
    {b : moduliAlgebra D g} (hb : b ∈ earlierEntries D g k hk) :
    Commute w (braidHom V D hq hD true g b) := by
  let C : Subalgebra ℂ (moduliAlgebra D g) :=
    (Subalgebra.centralizer ℂ {w}).comap (braidHom V D hq hD true g)
  have hle : ∀ L : List (Submodule ℂ (moduliAlgebra D g)),
      (∀ N ∈ L, N ≤ Subalgebra.toSubmodule C) → L.prod ≤ Subalgebra.toSubmodule C := by
    intro L hL
    induction L with
    | nil => exact Submodule.one_le.2 C.one_mem
    | cons N L ih =>
      rw [List.prod_cons]
      refine (mul_le_mul' (hL N List.mem_cons_self)
        (ih fun N h => hL N (List.mem_cons_of_mem _ h))).trans ?_
      exact Submodule.mul_le.2 fun x hx y hy => C.mul_mem hx hy
  refine (hle _ (fun N hN => ?_) hb) w rfl
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hN
  rintro x hx _ rfl
  exact commute_braidHom_of_mem_loopEntries (hw _ p.2) hx

variable (V hq hD) in
/-- **Each loop has a translating matrix** for the products of entries of the earlier loops. -/
theorem exists_isTranslating (k : ℕ) (hk : k < 2 * g) : ∃ w, IsUnit w ∧
    IsTranslating V D hq hD (earlierEntries D g k hk.le) (orderedLoop ⟨k, hk⟩) w := by
  let u : SurfaceLoop g → (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ := fun l =>
    ⟨loopMatrix D g l V, loopMatrix D g l.inv V, loopMatrix_mul_loopMatrix_inv (D := D) l V,
      loopMatrix_inv_mul_loopMatrix (D := D) l V⟩
  have hpos := fun p : Fin (2 * g) => orderedLoop_mem_positiveLoops p
  have ha : ∀ i, SurfaceLoop.a i ∈ positiveLoops g := fun i => ⟨i, .inl rfl⟩
  have hb : ∀ i, SurfaceLoop.b i ∈ positiveLoops g := fun i => ⟨i, .inr rfl⟩
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · have hi : i < g := by omega
    have hl : orderedLoop (⟨2 * i, hk⟩ : Fin (2 * g)) = .b ⟨i, hi⟩ := by simp [orderedLoop]
    refine ⟨u (.a ⟨i, hi⟩), Units.isUnit _, fun b hb => ?_, fun W => ?_⟩
    · refine commute_braidHom_of_mem_earlierEntries (fun p hp W => ?_) hb
      have h : p < ⟨2 * i, hk⟩ := hp
      rcases orderedLoop_lt h with h | ⟨j, -, h⟩
      · rw [hl] at h
        exact (handles_commute D V W (hpos p) (ha ⟨i, hi⟩) h).1
      · rw [hl] at h
        cases h
    · rw [hl]
      exact (handle_semiconjBy D V W ⟨i, hi⟩).2
  · have hi : i < g := by omega
    have hl : orderedLoop (⟨2 * i + 1, hk⟩ : Fin (2 * g)) = .a ⟨i, hi⟩ := by
      rw [orderedLoop, if_neg (by simp)]
      exact congrArg SurfaceLoop.a (Fin.ext (by simp only; omega))
    have hw : ∀ W : FreeLusztigRep G ℂ q, leftFactor W.obj.V
        ((u (.a ⟨i, hi⟩))⁻¹ * (u (.b ⟨i, hi⟩))⁻¹ * u (.a ⟨i, hi⟩)).val =
        (loopUnit D V W (.a ⟨i, hi⟩))⁻¹.val * (loopUnit D V W (.b ⟨i, hi⟩))⁻¹.val *
          (loopUnit D V W (.a ⟨i, hi⟩)).val := fun W => by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
      rfl
    have h3 := fun W => handle_semiconjBy D V W ⟨i, hi⟩
    refine ⟨_, Units.isUnit ((u (.a ⟨i, hi⟩))⁻¹ * (u (.b ⟨i, hi⟩))⁻¹ * u (.a ⟨i, hi⟩)),
      fun b hb' => ?_, fun W => ?_⟩
    · refine commute_braidHom_of_mem_earlierEntries (fun p hp W => ?_) hb'
      have h : p < ⟨2 * i + 1, hk⟩ := hp
      rw [hw]
      rcases orderedLoop_lt h with h | ⟨j, h, h'⟩
      · rw [hl] at h
        have h1 : Commute (loopUnit D V W (.a ⟨i, hi⟩)).val _ :=
          (handles_commute D V W (hpos p) (ha ⟨i, hi⟩) h).1
        have h2 : Commute (loopUnit D V W (.b ⟨i, hi⟩)).val _ :=
          (handles_commute D V W (hpos p) (hb ⟨i, hi⟩) h).1
        exact (h1.units_inv_left.mul_left h2.units_inv_left).mul_left h1
      · rw [hl] at h'
        cases h'
        rw [h]
        have h1 : SemiconjBy (loopUnit D V W (.a ⟨i, hi⟩)).val _ _ := (h3 W).2
        have h2 : Commute (loopUnit D V W (.b ⟨i, hi⟩)).val _ :=
          commute_loopMatrix_left D V W (.b ⟨i, hi⟩) (hb _)
        exact ((SemiconjBy.units_inv_symm_left h1).mul_left h2.units_inv_left).mul_left h1
    · rw [hl, hw]
      have h1 : Commute (loopUnit D V W (.a ⟨i, hi⟩)).val _ :=
        commute_loopMatrix_left D V W (.a ⟨i, hi⟩) (ha _)
      have h2 : SemiconjBy (loopUnit D V W (.b ⟨i, hi⟩)).val _ _ := (h3 W).1
      have h4 : SemiconjBy (loopUnit D V W (.a ⟨i, hi⟩)).val _ _ :=
        loopMatrix_reflection_left D V W (.a ⟨i, hi⟩) (ha _)
      exact (SemiconjBy.mul_left h1.units_inv_left (SemiconjBy.units_inv_symm_left h2)).mul_left h4

end FurtherTheorems.PuncturedSurface

end
