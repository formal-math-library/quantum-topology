import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CoordinateKoszul
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DerivedCochains
import Canon.OblomkovRozansky.ClosureRestriction

/-!
# The closure of the Koszul factorization of the coordinate of `X`

For `GL₁` the closure of the factorization given by the multiplication with the coordinate of `X` is
the Koszul complex of that coordinate on the triples, with homology where `X = 0`.

## Main results

* `FurtherTheory.CoordinateSupport.stalk_eq_zero_iff`: the support of the homology.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory.CoordinateSupport

open DerivedInvariants FreeTriple

theorem isEmpty_root : IsEmpty (Root 1 1) :=
  ⟨fun a => (lt_irrefl _ (Subsingleton.elim a.row a.col ▸ a.row_lt_col)).elim⟩

/-- The closure of the factorization. -/
abbrev closed : MixedFactorization (restrictedSpace 1) fun _ => 0 :=
  restrictToClosureObj coordinateKoszul

/-- Its complex on the triples. -/
abbrev closedComplex : PeriodicComplex 1 :=
  descendedComplex (restrictedTripleMap 1) closed

theorem ext_cochain {m m' : closedComplex.carrier}
    (h : ∀ z, cochain m ∅ z = cochain m' ∅ z) : m = m' := by
  have := isEmpty_root
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  obtain rfl := Finset.eq_empty_of_isEmpty T
  exact h z

/-- The coordinate of `X`, as a function on the triples. -/
def coordinate : functions 1 :=
  entry 0 0 0

theorem coordinate_movedTriple (z : (productSpace (restrictedSpace 1)).Point) :
    (coordinate : FreeTriple 1 → ℂ) (movedTriple (restrictedTripleMap 1) z) =
      (closurePoint z.2).X.trace := by
  have h : (movedTriple (restrictedTripleMap 1) z).X.trace = z.2.triple.X.trace := by
    show (pairFactor _ 0 • ((matrixPart _).val * z.2.triple.X * ((matrixPart _)⁻¹).val)).trace = _
    rw [Matrix.trace_smul, Matrix.trace_units_conj]
    simp [pairFactor]
  rw [Matrix.trace_fin_one] at h
  exact h

theorem cochain_differential (m : closedComplex.carrier)
    (z : (productSpace (restrictedSpace 1)).Point) :
    cochain (closedComplex.differential m) ∅ z =
      ((0 : ℂ), (coordinate : FreeTriple 1 → ℂ) (movedTriple (restrictedTripleMap 1) z) *
        (cochain m ∅ z : ℂ × ℂ).1) := by
  refine (differential_apply_empty m z).trans ?_
  rw [coordinate_movedTriple]
  refine Eq.trans ?_ (coordinateMap_apply (closurePoint z.2) (cochain m ∅ z))
  refine ((closureSlice 1).pullField_apply coordinateKoszul.diff ∅ z.2 (cochain m ∅ z)).trans ?_
  simp [splitRoots]
  rfl

theorem rep_torus (t : Fin 1 → Fin 1 → ℂˣ) (w : ℂ × ℂ) :
    closed.rep (strongIncl Unit 1 1 ((), t, 1)) w = w := by
  have := isEmpty_root
  show (closureCharacter 1 (strongIncl Unit 1 1 ((), t, 1)) : ℂ) •
    coordinateRep (closureHom 1 (strongIncl Unit 1 1 ((), t, 1))) w = w
  rw [coordinateRep_eq_one rfl]
  simp [closureCharacter, lowerCount, strongIncl]

/-- The map `(a, b) ↦ (b, 0)` on cochains. -/
def lower : closedComplex.carrier → closedComplex.carrier :=
  mapCochain ((LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ ℂ)) fun t w =>
    (rep_torus t _).trans (congrArg _ (rep_torus t w).symm)

/-- Multiplication with the coordinate is null homotopic. -/
theorem differential_lower {m : closedComplex.carrier}
    (hm : closedComplex.differential m = 0) :
    closedComplex.differential (lower m) = coordinate • m := by
  refine ext_cochain fun z => (cochain_differential _ z).trans ?_
  have h : (coordinate : FreeTriple 1 → ℂ) (movedTriple (restrictedTripleMap 1) z) *
      (cochain m ∅ z : ℂ × ℂ).1 = 0 :=
    (Prod.ext_iff.1 ((cochain_differential m z).symm.trans
      (congrArg (fun c => cochain c ∅ z) hm))).2
  exact Prod.ext h.symm rfl

/-- The homology has the triples with `X = 0` as support. -/
theorem stalk_eq_zero_iff (p : FreeTriple 1) :
    (∀ x : LocalizedModule (nonvanishing p) closedComplex.Homology, x = 0) ↔
      p.X ≠ 0 := by
  refine ⟨fun h h0 => ?_, fun hp x => ?_⟩
  · let m : closedComplex.carrier :=
      constant (P := closed) ((0 : ℂ), (1 : ℂ)) fun t => rep_torus t _
    have hd : closedComplex.differential m = 0 :=
      ext_cochain fun z => (cochain_differential _ z).trans (Prod.ext rfl (mul_zero _))
    obtain ⟨f, hf, m', hm'⟩ := exists_boundary hd h
    let z : (productSpace (restrictedSpace 1)).Point := (1, (p, ⟨0, fun _ _ _ => rfl⟩))
    have hz : movedTriple (restrictedTripleMap 1) z = p := one_smul _ p
    have h1 : (coordinate : FreeTriple 1 → ℂ) (movedTriple (restrictedTripleMap 1) z) *
        (cochain m' ∅ z : ℂ × ℂ).1 =
          (f : FreeTriple 1 → ℂ) (movedTriple (restrictedTripleMap 1) z) * 1 := (Prod.ext_iff.1
      ((cochain_differential m' z).symm.trans (congrArg (fun c => cochain c ∅ z) hm'))).2
    have h2 : (coordinate : FreeTriple 1 → ℂ) p = 0 := congrFun (congrFun h0 0) 0
    rw [hz, h2, zero_mul, mul_one] at h1
    exact hf h1.symm
  · induction x using LocalizedModule.induction_on with
    | h a s =>
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      have hX : coordinate ∈ nonvanishing p := by
        refine isUnit_iff_ne_zero.2 fun h0 => hp ?_
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        exact h0
      have h1 : coordinate • (Submodule.Quotient.mk m : closedComplex.Homology) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2
          ⟨lower m.1, differential_lower (LinearMap.mem_ker.1 m.2)⟩
      refine (LocalizedModule.mk_eq.2 ⟨⟨coordinate, hX⟩, ?_⟩).trans (LocalizedModule.zero_mk s)
      rw [smul_zero, smul_zero]
      exact (smul_comm coordinate (s : functions 1) _).trans
        ((congrArg _ h1).trans (smul_zero _))

end FurtherTheory.CoordinateSupport
