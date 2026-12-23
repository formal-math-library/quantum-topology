import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Braid.Magnus.Combing
import Canon.Lemmas.Links3.Proofs.Braid.HorizontalChords
import Canon.Lemmas.Links3.Proofs.Braid.LastLoop
import Canon.Other.Proofs.FiniteType.Magnus

/-!
# The Magnus expansions of free groups and of pure braids

The proofs about finite type invariants expand free groups and pure braids by `Canon.freeMagnus`
and `Canon.magnus`. Here the two are compared with the official expansions `FreeGroup.magnus` and
`Braid.magnus`.

## Main results

* `Published3.Links.freeMagnus_eq_magnus`: an element of a free group has the same series.
* `Published3.Links.component_magnus_pureEquiv`: a pure braid has the same series of chord
  diagrams.
-/

noncomputable section

open ChordDiagram (HorizontalAlgebra)

namespace Published3.Links

section Free

variable (R : Type*) [CommRing R] (X : Type*)

/-- The two Magnus expansions of an element of a free group are the same power series, with
coefficients in the free algebra. -/
theorem freeMagnus_eq_magnus (x : FreeGroup X) :
    ((Canon.freeMagnus R X x).val : PowerSeries (FreeAlgebra R X)) =
      ((FreeGroup.magnus R X x).val : PowerSeries (FreeAlgebra R X)) := by
  have h : (Units.map ((Canon.gradedCompletion (Canon.freeGrading R X)).val :
        _ →* PowerSeries (FreeAlgebra R X))).comp (Canon.freeMagnus R X) =
      (Units.map ((GradedCompletion (FreeAlgebra.gradedPart R X)).val :
        _ →* PowerSeries (FreeAlgebra R X))).comp (FreeGroup.magnus R X) := by
    refine FreeGroup.ext_hom _ _ fun i => Units.ext (PowerSeries.ext fun d => ?_)
    have h₁ : Canon.GradedCompletion.component d
        (Canon.freeMagnus R X (FreeGroup.of i)).val =
          if d = 0 then 1 else if d = 1 then FreeAlgebra.ι R i else 0 := by
      rw [Canon.freeMagnus, FreeGroup.lift_apply_of, IsUnit.unit_spec, map_add,
        Canon.GradedCompletion.component_one, Canon.FreeSeries.var,
        Canon.GradedCompletion.component_of]
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      · simp [hd]
    exact h₁.trans (FreeGroup.component_magnus_of R X i d).symm
  exact congrArg Units.val (DFunLike.congr_fun h x)

end Free

section Series

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Substituting single chords for the variables of a homogeneous polynomial gives the
homogeneous series with the product of the chords. -/
theorem component_lift_chordSeries {X : Type*} (c : X → Fin m × Fin m) {k : ℕ}
    {a : FreeAlgebra R X} (ha : a ∈ Canon.freeGrading R X k) (d : ℕ) :
    Canon.GradedCompletion.component d (FreeAlgebra.lift R
        (fun x => Canon.HorizontalChordAlgebra.chordSeries (R := R) (c x).1 (c x).2) a) =
      if d = k then FreeAlgebra.lift R (fun x => Canon.chord (c x).1 (c x).2) a else 0 := by
  induction ha using Submodule.pow_induction_on_left' generalizing d with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Canon.GradedCompletion.component_algebraMap]
  | add x y i hx hy ihx ihy =>
    simp only [map_add, ihx, ihy]
    split_ifs <;> simp
  | mem_mul b hb i x hx ih =>
    have hb' : ∀ e, Canon.GradedCompletion.component e (FreeAlgebra.lift R
        (fun x => Canon.HorizontalChordAlgebra.chordSeries (R := R) (c x).1 (c x).2) b) =
      if e = 1 then FreeAlgebra.lift R (fun x => Canon.chord (c x).1 (c x).2) b else 0 := by
      intro e
      induction hb using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨j, rfl⟩ := ha
        simp [Canon.HorizontalChordAlgebra.chordSeries]
      | zero => simp
      | add a b _ _ iha ihb =>
        simp only [map_add, iha, ihb]
        split_ifs <;> simp
      | smul r a _ iha =>
        simp only [map_smul, iha]
        split_ifs <;> simp
    rw [map_mul (FreeAlgebra.lift R _), map_mul (FreeAlgebra.lift R _),
      Canon.GradedCompletion.component_mul]
    simp only [hb', ih, ite_mul, zero_mul, mul_ite, mul_zero]
    split_ifs with hd
    · rw [Finset.sum_eq_single (1, i) (fun p _ hp => ?_) fun h => ?_]
      · simp
      · split_ifs with h₂ h₁
        · exact absurd (Prod.ext h₁ h₂) hp
        all_goals rfl
      · exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) h
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      split_ifs
      · omega
      all_goals rfl

/-- Reading the variables of a series as the chords to the last strand is applied to every
term. -/
theorem component_lastStrandChords {n : ℕ} (s : Canon.FreeSeries R (Fin n)) (d : ℕ) :
    Canon.GradedCompletion.component d (Canon.lastStrandChords R n s) =
      FreeAlgebra.lift R (fun j : Fin n => Canon.chord j.castSucc (Fin.last n))
        (Canon.GradedCompletion.component d s) := by
  have h : ∀ k, Canon.GradedCompletion.component d (FreeAlgebra.lift R
      (fun j : Fin n => Canon.HorizontalChordAlgebra.chordSeries (R := R) j.castSucc (Fin.last n))
        (Canon.GradedCompletion.component k s)) = if d = k then FreeAlgebra.lift R
          (fun j : Fin n => Canon.chord j.castSucc (Fin.last n))
            (Canon.GradedCompletion.component k s) else 0 := fun k =>
    component_lift_chordSeries (fun j : Fin n => (j.castSucc, Fin.last n))
      (Canon.GradedCompletion.component_mem k s) d
  rw [Canon.lastStrandChords, Canon.FreeSeries.subst, Canon.GradedCompletion.component_extend]
  simp [h]

/-- The chords to the last strand are the same in the two algebras. -/
theorem horizontalEquiv_strandFree_last {n : ℕ} (a : FreeAlgebra R (Fin n)) :
    horizontalEquiv R (n + 1) (HorizontalAlgebra.strandFree R (Fin.last n) a) =
      FreeAlgebra.lift R (fun j : Fin n => Canon.chord j.castSucc (Fin.last n)) a := by
  have h : (horizontalEquiv R (n + 1)).toAlgHom.comp
      (HorizontalAlgebra.strandFree R (Fin.last n)) =
        FreeAlgebra.lift R fun j : Fin n => Canon.chord j.castSucc (Fin.last n) :=
    FreeAlgebra.hom_ext <| funext fun j => by
      have e : HorizontalAlgebra.strandFree R (Fin.last n) (FreeAlgebra.ι R j) =
          HorizontalAlgebra.chord R j.castSucc (Fin.last n) j.castSucc_lt_last.ne :=
        FreeAlgebra.lift_ι_apply _ j
      simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply]
      exact (congrArg _ e).trans (horizontalEquiv_chord _ _ _)
  exact DFunLike.congr_fun h a

/-- Adding a bare strand corresponds under the isomorphism of the two algebras. -/
theorem horizontalEquiv_inclSucc {n : ℕ} (a : HorizontalAlgebra R n) :
    horizontalEquiv R (n + 1) (HorizontalAlgebra.inclSucc R n a) =
      Canon.HorizontalChordAlgebra.strandMap
        (fun j : Fin (n + 1) => Fin.lastCases none some j) (horizontalEquiv R n a) := by
  have h : (horizontalEquiv R (n + 1)).toAlgHom.comp (HorizontalAlgebra.inclSucc R n) =
      (Canon.HorizontalChordAlgebra.strandMap
        fun j : Fin (n + 1) => Fin.lastCases none some j).comp (horizontalEquiv R n).toAlgHom :=
    HorizontalAlgebra.algHom_ext fun c => by
      obtain ⟨i, j, hij, rfl⟩ := ChordDiagram.Chord.exists_eq_mk c
      have hf : ∀ i : Fin n, (Finset.univ.filter fun a : Fin (n + 1) =>
          (Fin.lastCases none some a : Option (Fin n)) = some i) = {i.castSucc} := fun i => by
        ext a
        induction a using Fin.lastCases <;> simp [(Fin.castSucc_ne_last _).symm]
      have e : HorizontalAlgebra.inclSucc R n (HorizontalAlgebra.chord R i j hij) =
          HorizontalAlgebra.chord R i.castSucc j.castSucc
            ((Fin.castSucc_injective n).ne hij) := HorizontalAlgebra.inclSucc_chord i j hij
      show horizontalEquiv R (n + 1) (HorizontalAlgebra.inclSucc R n
        (HorizontalAlgebra.chord R i j hij)) = Canon.HorizontalChordAlgebra.strandMap _
          (horizontalEquiv R n (HorizontalAlgebra.chord R i j hij))
      rw [e, horizontalEquiv_chord, horizontalEquiv_chord,
        Canon.HorizontalChordAlgebra.strandMap_chord, Canon.HorizontalChordAlgebra.blockChord,
        if_neg hij, hf, hf, Finset.sum_singleton, Finset.sum_singleton]
  exact DFunLike.congr_fun h a

end Series

section Braid

open Braid (PureBraidGroup)

/-- The isomorphism of the two pure braid groups that keeps the words in Artin's generators. -/
def pureEquiv (m : ℕ) : PureBraidGroup m ≃* Canon.BraidGroup.pureBraidGroup m :=
  ((Bridge.Braid.groupEquiv m).subgroupMap (PureBraidGroup m)).trans
    (MulEquiv.subgroupCongr (Braid.map_groupEquiv_pureBraidGroup m))

/-- The isomorphism of the pure braid groups is the restriction of the isomorphism of the braid
groups. -/
@[simp]
theorem coe_pureEquiv {m : ℕ} (β : PureBraidGroup m) :
    (pureEquiv m β : Canon.BraidGroup m) = Bridge.Braid.groupEquiv m β :=
  rfl

/-- Adding a straight strand corresponds under the isomorphism of the braid groups. -/
theorem groupEquiv_inclSucc {m : ℕ} (β : Braid.BraidGroup m) :
    Bridge.Braid.groupEquiv (m + 1) (Braid.BraidGroup.inclSucc m β) =
      Canon.BraidGroup.inclusion m.le_succ (Bridge.Braid.groupEquiv m β) :=
  DFunLike.congr_fun (Braid.BraidGroup.hom_ext
    (φ := (Bridge.Braid.groupEquiv (m + 1)).toMonoidHom.comp (Braid.BraidGroup.inclSucc m))
    (ψ := (Canon.BraidGroup.inclusion m.le_succ).comp (Bridge.Braid.groupEquiv m).toMonoidHom)
    fun i => by simp [Braid.BraidGroup.inclSucc_σ, Canon.BraidGroup.inclusion_σ]) β

/-- The braids in which only the last strand moves correspond to the products of its loops. -/
theorem groupEquiv_freeToBraid {m : ℕ} (x : FreeGroup (Fin m)) :
    Bridge.Braid.groupEquiv (m + 1) (Braid.Combing.freeToBraid m x) =
      FreeGroup.lift (Canon.BraidGroup.lastLoop m) x :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((Bridge.Braid.groupEquiv (m + 1)).toMonoidHom.comp (Braid.Combing.freeToBraid m))
    (FreeGroup.lift (Canon.BraidGroup.lastLoop m)) fun k => by
      rw [MonoidHom.comp_apply, Braid.Combing.freeToBraid_of_eq_A, FreeGroup.lift_apply_of]
      exact groupEquiv_A_eq_lastLoop m k) x

/-- Combing the last strand gives corresponding factors. -/
theorem combingEquiv_symm_pureEquiv {m : ℕ} (β : PureBraidGroup (m + 1)) :
    (Canon.combingEquiv m).symm (pureEquiv (m + 1) β) =
      ⟨(Braid.combing m β).left, pureEquiv m (Braid.combing m β).right⟩ := by
  rw [MulEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  obtain ⟨x, rfl⟩ := (Braid.combing m).symm.surjective β
  rw [MulEquiv.apply_symm_apply, coe_pureEquiv, Braid.combing_symm_apply, map_mul,
    groupEquiv_freeToBraid, groupEquiv_inclSucc]
  rfl

variable (R : Type*) [CommRing R]

/-- **The Magnus expansion of pure braids.** The two Magnus expansions of a pure braid are the same
series of horizontal chord diagrams, term by term. -/
theorem component_magnus_pureEquiv {m : ℕ} (β : PureBraidGroup m) (d : ℕ) :
    Canon.GradedCompletion.component d (Canon.magnus R m (pureEquiv m β)) =
      horizontalEquiv R m
        (GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d (Braid.magnus R m β)) := by
  induction m generalizing d with
  | zero =>
    rw [Braid.magnus_zero, Canon.magnus, Canon.GradedCompletion.component_one,
      GradedCompletion.component_one]
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  | succ m ih =>
    rw [Braid.magnus_succ, Canon.magnus, combingEquiv_symm_pureEquiv,
      Canon.GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul]
    congr 1
    · have e : Canon.GradedCompletion.component p.1
            (Canon.freeMagnus R (Fin m) (Braid.combing m β).left).val =
          GradedCompletion.component (FreeAlgebra.gradedPart R (Fin m)) p.1
            (FreeGroup.magnus R (Fin m) (Braid.combing m β).left).val :=
        congrArg (PowerSeries.coeff p.1) (freeMagnus_eq_magnus R (Fin m) _)
      rw [component_lastStrandChords, e, HorizontalAlgebra.component_strandFreeCompletion]
      exact (horizontalEquiv_strandFree_last _).symm
    · rw [HorizontalAlgebra.component_inclSuccCompletion, horizontalEquiv_inclSucc, ← ih,
        Canon.addStrand, Canon.HorizontalChordAlgebra.strandMapSeries,
        Canon.GradedCompletion.component_map]

end Braid

end Published3.Links
