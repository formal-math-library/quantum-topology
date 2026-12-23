import Canon.Lemmas.DerivedGeometry.ProperPushforward.RegularCells
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.RegularElement

/-!
# Modules torsion at some functions, and the Koszul algebra of a regular sequence

Let `M` be a module torsion at `r` functions.  If its base change to their Koszul algebra has no
homology in degree `m + r`, then `M` has none in degree `m`.  When the functions form a regular
sequence in an algebra with discrete homology, the homology of the Koszul algebra is the quotient by
them.

## Main results

* `DerivedGeometry.homologyVanishes_of_isTorsionAt`: modules torsion at some functions.
* `DerivedGeometry.isHomologyQuotient_koszulIncl`: regular sequences.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace CommDGAlgCat.IsHomologyQuotient

open DerivedGeometry

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}

/-- A quotient has no homology where the algebra has none. -/
theorem subsingleton_homologyModule {I : Ideal (zeroCycles A)} (h : IsHomologyQuotient f I) (q : ℤ)
    [Subsingleton (A.homologyModule q)] : Subsingleton (B.homologyModule q) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := toHomologyModule_surjective q c
  obtain ⟨z, hz, hb⟩ := h.surjective q x hx
  have hz := (toHomologyModule_eq_zero_iff ⟨z, hz⟩).1 (Subsingleton.elim _ _)
  refine (toHomologyModule_eq_zero_iff _).2 ?_
  simpa using add_mem hb (map_mem_boundaries f hz)

/-- A quotient by classes that do not generate the unit ideal is not zero. -/
theorem nontrivial_zeroHomology {s : Set (zeroCycles A)} (h : IsHomologyQuotient f (Ideal.span s))
    (hs : Ideal.span (CommDGAlgCat.toZeroHomology A '' s) ≠ ⊤) : Nontrivial B.zeroHomology := by
  refine ⟨1, 0, fun e => hs ((Ideal.eq_top_iff_one _).2 ?_)⟩
  obtain ⟨w, hw, hdw⟩ := Ideal.Quotient.eq_zero_iff_mem.1 e
  rw [← map_one (CommDGAlgCat.toZeroHomology A), toZeroHomology_mem_span_iff,
    ← mem_relationCycles_zero_iff]
  exact (h.mem_boundaries_iff 0 1 (1 : zeroCycles A).2).1
    ⟨w, by simpa using hw, hdw.trans (map_one _).symm⟩

end CommDGAlgCat.IsHomologyQuotient

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

/-- A module torsion at `r` functions has no homology in a degree `m` when its base change to their
Koszul algebra has none in degree `m + r`. -/
theorem homologyVanishes_of_isTorsionAt (M : SemifreeModule R.obj) :
    ∀ {r : ℕ} (f : Fin r → zeroCycles R), (∀ a, M.toDGModule.IsTorsionAt (f a).1) → ∀ {m : ℤ},
      (M.baseChange (koszulIncl f).hom).toDGModule.HomologyVanishes (m + r) →
        M.toDGModule.HomologyVanishes m
  | 0, f, _, m, h => by
    change (M.baseChange (𝟙 R.obj)).toDGModule.HomologyVanishes _ at h
    simpa [SemifreeModule.baseChange_id] using h
  | r + 1, f, ht, m, h => by
    refine homologyVanishes_of_isTorsionAt M (Fin.init f) (fun a => ht a.castSucc) fun y hy => ?_
    let g := zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))
    obtain ⟨j, hj⟩ := isTorsionAt_baseChange_koszulIncl _ M (ht (Fin.last r)) (Fin.init f) _ y hy
    have ho := oneCell_isOddCell g.2.1 g.2.2
    have h' : ((M.baseChange (koszulIncl (Fin.init f)).hom).baseChange
        (koszulLastCell f).incl.hom).toDGModule.HomologyVanishes (m + r + 1) := by
      rw [SemifreeModule.baseChange_baseChange, add_assoc]
      exact_mod_cast h
    induction j with
    | zero => simpa using hj
    | succ j ih =>
      obtain ⟨hp, hdp⟩ := pow_mem_zero g.2.1 g.2.2 j
      exact ih (SatakeTheory.mem_boundaries_of_isOddCell ho h' (DGModule.smul_mem_cycles hp hdp hy)
        (by rwa [smul_smul, ← pow_succ']))

/-- The Koszul algebra of functions that form a regular sequence of classes, over an algebra with
discrete homology, computes the quotient by them. -/
theorem isHomologyQuotient_koszulIncl
    (hR : ∀ q : ℤ, q ≠ 0 → Subsingleton (R.homologyModule q)) :
    ∀ {r : ℕ} (f : Fin r → zeroCycles R),
      (∀ (j : Fin r) (x : R.zeroHomology),
        CommDGAlgCat.toZeroHomology R (f j) * x ∈
            Ideal.span ((CommDGAlgCat.toZeroHomology R ∘ f) '' Set.Iio j) →
          x ∈ Ideal.span ((CommDGAlgCat.toZeroHomology R ∘ f) '' Set.Iio j)) →
      IsHomologyQuotient (koszulIncl f) (Ideal.span (Set.range f))
  | 0, f, _ => by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact isHomologyQuotient_id
  | r + 1, f, hf => by
    have hlast : (CommDGAlgCat.toZeroHomology R ∘ f) '' Set.Iio (Fin.last r) =
        CommDGAlgCat.toZeroHomology R '' Set.range (Fin.init f) := by
      have : Set.Iio (Fin.last r) = Set.range Fin.castSucc :=
        Set.ext fun i => Fin.lt_last_iff_ne_last.trans Fin.exists_castSucc_eq.symm
      rw [this, ← Set.range_comp, ← Set.range_comp]
      rfl
    have hspan : Ideal.span (Set.range f) =
        Ideal.span (Set.range (Fin.init f)) ⊔ Ideal.span {f (Fin.last r)} := by
      rw [← Ideal.span_union]
      refine congrArg Ideal.span (Set.ext fun x => ?_)
      simp [Fin.exists_fin_succ', Fin.init, eq_comm, or_comm]
    rw [hspan]
    refine (isHomologyQuotient_koszulIncl hR (Fin.init f) fun j x => ?_).oneCell (f (Fin.last r))
      fun q z hz h => ?_
    · have := hf j.castSucc x
      rwa [← Fin.image_castSucc_Iio, Set.image_image] at this
    · by_cases hq : q = 0
      · subst hq
        have := hf (Fin.last r) (CommDGAlgCat.toZeroHomology R ⟨z, hz.1, hz.2⟩)
        rw [hlast, ← map_mul, toZeroHomology_mem_span_iff, toZeroHomology_mem_span_iff,
          ← mem_relationCycles_zero_iff, ← mem_relationCycles_zero_iff, mul_comm] at this
        exact this h
      · have := hR q hq
        exact boundaries_le_relationCycles _ q
          ((toHomologyModule_eq_zero_iff ⟨z, hz⟩).1 (Subsingleton.elim _ _))

end DerivedGeometry
