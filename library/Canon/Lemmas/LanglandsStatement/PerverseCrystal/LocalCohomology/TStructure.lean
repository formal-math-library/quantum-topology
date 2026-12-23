import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleTransport
import Canon.Lemmas.DerivedGeometry.DGModule.ConcentratedModules
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Modules
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModuleShifts

/-!
# The t-structure of torsion modules

Let `a` be a function on a derived affine scheme.  The modules with torsion homology at `a` and the
modules on which `a` is invertible form a t-structure, both parts being closed under all shifts.
The truncation of a module is its local cohomology with support in the zeros of `a`.

## Main results

* `DerivedGeometry.exists_square_of_isCellQuotient`: quotients by cells as cofibre squares.
* `DerivedGeometry.isTStructure_isTorsionAt`: the t-structure.
-/

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial SSet InfinityCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace DerivedGeometry

open DGModule SemifreeModule

section Homology

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M N : DGModule R.obj}
  {a b : zeroCycles R}

/-- A module is torsion at a function exactly when its homology is. -/
theorem DGModule.isTorsionAt_iff_homology : M.IsTorsionAt a.1 ↔
    ∀ n (c : M.homology n), ∃ j : ℕ, CommDGAlgCat.toZeroHomology R a ^ j • c = 0 := by
  have h {n : ℤ} (x : M.cycles n) (j : ℕ) : CommDGAlgCat.toZeroHomology R a ^ j •
      (QuotientAddGroup.mk x : M.homology n) = 0 ↔ a.1 ^ j • x.1 ∈ M.boundaries n := by
    rw [← map_pow]
    exact QuotientAddGroup.eq_zero_iff _
  refine forall_congr' fun n => ⟨fun H c => ?_, fun H x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (H x.1 x.2).imp fun j hj => (h x j).2 hj
  · exact (H (QuotientAddGroup.mk ⟨x, hx⟩)).imp fun j hj => (h ⟨x, hx⟩ j).1 hj

/-- Torsion depends on the function up to nilpotents only. -/
theorem DGModule.IsTorsionAt.congr (hM : M.IsTorsionAt a.1)
    (h : IsNilpotent (CommDGAlgCat.toZeroHomology R (b - a))) : M.IsTorsionAt b.1 := by
  rw [isTorsionAt_iff_homology] at hM ⊢
  intro n c
  obtain ⟨j, hj⟩ := hM n c
  obtain ⟨m, hm⟩ := h
  have e : CommDGAlgCat.toZeroHomology R b = CommDGAlgCat.toZeroHomology R a +
      CommDGAlgCat.toZeroHomology R (b - a) := by rw [map_sub, add_sub_cancel]
  refine ⟨j + m, ?_⟩
  rw [e]
  exact (Ideal.mem_torsionOf_iff c _).1 (Ideal.add_pow_mem_of_pow_mem_of_le _
    ((Ideal.mem_torsionOf_iff c _).2 hj) (by rw [hm]; exact zero_mem _) (Nat.le_succ _))

/-- Invertibility depends on the function up to nilpotents only. -/
theorem DGModule.IsInvertedAt.congr (hM : M.IsInvertedAt a.1)
    (h : IsNilpotent (CommDGAlgCat.toZeroHomology R (b - a))) : M.IsInvertedAt b.1 := by
  rw [isInvertedAt_iff_bijective] at hM ⊢
  intro n
  have e : CommDGAlgCat.toZeroHomology R b = CommDGAlgCat.toZeroHomology R a +
      CommDGAlgCat.toZeroHomology R (b - a) := by rw [map_sub, add_sub_cancel]
  have hu := (Module.End.isUnit_iff (algebraMap R.zeroHomology
    (Module.End R.zeroHomology (M.homology n)) (CommDGAlgCat.toZeroHomology R a))).2 (hM n)
  have hn := h.map (algebraMap R.zeroHomology (Module.End R.zeroHomology (M.homology n)))
  have := (Module.End.isUnit_iff _).1 (hn.isUnit_add_left_of_commute hu (Algebra.commutes _ _))
  rw [← map_add, ← e] at this
  exact this

/-- The homology of `N` in each degree is a retract of homology of `M`. -/
def DGModule.IsHomologyRetract (N M : DGModule R.obj) : Prop :=
  ∀ n, ∃ (l : ℤ) (s : N.homology n →ₗ[R.zeroHomology] M.homology l)
    (r : M.homology l →ₗ[R.zeroHomology] N.homology n), ∀ c, r (s c) = c

/-- Torsion passes to retracts of the homology. -/
theorem DGModule.IsHomologyRetract.isTorsionAt (h : IsHomologyRetract N M)
    (hM : M.IsTorsionAt a.1) : N.IsTorsionAt a.1 := by
  rw [isTorsionAt_iff_homology] at hM ⊢
  intro n c
  obtain ⟨l, s, r, hr⟩ := h n
  obtain ⟨j, hj⟩ := hM l (s c)
  exact ⟨j, by rw [← hr (_ • c), map_smul, hj, map_zero]⟩

/-- Invertibility of a function passes to retracts of the homology. -/
theorem DGModule.IsHomologyRetract.isInvertedAt (h : IsHomologyRetract N M)
    (hM : M.IsInvertedAt a.1) : N.IsInvertedAt a.1 := by
  rw [isInvertedAt_iff_bijective] at hM ⊢
  intro n
  obtain ⟨l, s, r, hr⟩ := h n
  refine ⟨fun c d hcd => ?_, fun c => ?_⟩
  · rw [← hr c, ← hr d]
    refine congrArg r ((hM l).1 ?_)
    simpa only [map_smul] using congrArg s hcd
  · obtain ⟨b, hb⟩ := (hM l).2 (s c)
    exact ⟨r b, (map_smul r _ b).symm.trans ((congrArg r hb).trans (hr c))⟩

/-- Acyclicity passes to retracts of the homology. -/
theorem DGModule.IsHomologyRetract.isAcyclic (h : IsHomologyRetract N M) (hM : M.IsAcyclic) :
    N.IsAcyclic := fun n z hz => by
  obtain ⟨j, hj⟩ := h.isTorsionAt (a := 1) (hM.isTorsionAt _) n z hz
  rwa [OneMemClass.coe_one, one_pow, one_smul] at hj

end Homology

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (a : zeroCycles R.1)

/-- Isomorphic objects have isomorphic homology. -/
theorem isHomologyRetract_of_iso {x y : (moduleCategory R) _⦋0⦌} (e : hoObj x ≅ hoObj y) :
    IsHomologyRetract (moduleOf R y).toDGModule (moduleOf R x).toDGModule := by
  obtain ⟨g, h, hgh⟩ := exists_maps_of_retract
    ({ i := e.inv, r := e.hom, retract := e.inv_hom_id } : Retract (hoObj y) (hoObj x))
  refine fun n => ⟨n, homologyMapDegree g n, homologyMapDegree h n, fun c => ?_⟩
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact QuotientAddGroup.eq_iff_sub_mem.2 (hgh n z.1 z.2)

/-- Suspension shifts homology. -/
theorem isHomologyRetract_of_isSuspension {x y : (moduleCategory R) _⦋0⦌}
    (h : InfinityCat.IsSuspension (moduleCategory R) x y) :
    IsHomologyRetract (moduleOf R y).toDGModule (moduleOf R x).toDGModule ∧
      IsHomologyRetract (moduleOf R x).toDGModule (moduleOf R y).toDGModule := by
  have := quasicategory_moduleCategory R
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨e⟩ := nonempty_iso_of_isSuspension h (FurtherNotions.PerfectModules.isSuspension_shift M)
  have h₁ := isHomologyRetract_of_iso e
  have h₂ := isHomologyRetract_of_iso e.symm
  rw [moduleOf_moduleObject] at h₁ h₂ ⊢
  refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain ⟨l, s, r, hr⟩ := h₂ n
    obtain ⟨i⟩ := nonempty_homology_shift_equiv M (show l - 1 + 1 = l by ring)
    exact ⟨_, i.symm.toLinearMap ∘ₗ s, r ∘ₗ i.toLinearMap, fun c => by simp [hr]⟩
  · obtain ⟨i⟩ := nonempty_homology_shift_equiv M (show n + 1 = n + 1 from rfl)
    obtain ⟨l, s, r, hr⟩ := h₁ (n + 1)
    exact ⟨_, s ∘ₗ i.toLinearMap, i.symm.toLinearMap ∘ₗ r, fun c => by simp [hr]⟩

/-- A quotient by cells, of a module equivalent to `M`, as a cofibre square at `M`. -/
theorem exists_square_of_isCellQuotient {L K T M : SemifreeModule R.1.obj} {h : L.basis → K.basis}
    {e : T.basis → K.basis} {hdeg : ∀ i, K.degree (h i) = L.degree i}
    {hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i)}
    {q : K.toDGModule ⟶ T.toDGModule} (hq : IsCellQuotient (mapBasis h hdeg hδ) q h e)
    (j : hoObj (moduleObject R M) ≅ hoObj (moduleObject R K)) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex (moduleCategory R) (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      z.app _ (unitSquareVertex 1 0) = moduleObject R M ∧
      Nonempty (hoObj (moduleObject R L) ≅ hoObj (z.app _ (unitSquareVertex 0 0))) ∧
      Nonempty (hoObj (moduleObject R T) ≅ hoObj (z.app _ (unitSquareVertex 1 1))) := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨Z, hZ⟩ := FurtherNotions.PerfectModules.exists_isEmpty_basis R
  let L' : (semifreeModules R).Obj := L
  let K' : (semifreeModules R).Obj := K
  let T' : (semifreeModules R).Obj := T
  let w := CoherentNerve.strictSquare (FurtherNotions.PerfectModules.nullSquare (L := L') (K := K')
    (P := T') Z hq.incl_comp_proj) ≫ (moduleNerveIso R).hom
  have hv : ∀ (a b : Fin 2) (N : SemifreeModule R.1.obj), (FurtherNotions.PerfectModules.nullSquare
      (L := L') (K := K') (P := T') Z hq.incl_comp_proj).obj (a, b) = N →
        w.app _ (unitSquareVertex a b) = moduleObject R N := by
    rintro a b N rfl
    exact (congrArg ((toModuleCategory R).app (op ⦋0⦌)) (CoherentNerve.eq_vertexOf_obj _)).trans
      (toModuleCategory_vertexOf _)
  obtain ⟨z, hx, hk, hpo⟩ := exists_square_corner_eq w 1 0
    (eqToIso (congrArg hoObj (hv 1 0 _ rfl)) ≪≫ j.symm)
  refine ⟨z, isZeroVertex_of_iso (hk _).some (isZeroVertex_app_iso (moduleNerveIso R)
    (FurtherNotions.PerfectModules.isZeroVertex_of_isEmpty Z _ rfl)),
    hpo ((isPushoutSquare_comp_iso_iff _ _).2
      (FurtherNotions.PerfectModules.isPushoutSquare_nullSquare (L := L') (K := K') (P := T') Z hq)),
    hx, ?_, ?_⟩
  · rw [← hv 0 0 L rfl]
    exact hk _
  · rw [← hv 1 1 T rfl]
    exact hk _

/-- The torsion modules and those inverted at a function form a t-structure. -/
theorem isTStructure_isTorsionAt :
    IsTStructure (moduleCategory R) {x | (moduleOf R x).toDGModule.IsTorsionAt a.1}
      {x | (moduleOf R x).toDGModule.IsInvertedAt a.1} where
  isStableCategory := FurtherNotions.PerfectModules.isStableCategory_moduleCategory R
  connective_of_iso := fun ⟨e⟩ hx => (isHomologyRetract_of_iso e).isTorsionAt hx
  coconnective_of_iso := fun ⟨e⟩ hx => (isHomologyRetract_of_iso e).isInvertedAt hx
  connective_suspension := fun h hx => (isHomologyRetract_of_isSuspension h).1.isTorsionAt hx
  coconnective_loop := fun h hy => (isHomologyRetract_of_isSuspension h).2.isInvertedAt hy
  hom_subsingleton := fun {x y y'} hx hy h => by
    have hy' := (isHomologyRetract_of_isSuspension h).2.isInvertedAt hy
    obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
    obtain ⟨L, rfl⟩ := exists_eq_moduleObject y'
    rw [Set.mem_ofPred_eq, moduleOf_moduleObject] at hx
    rw [moduleOf_moduleObject] at hy'
    refine ⟨fun g g' => ?_⟩
    obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge g
    obtain ⟨c', rfl⟩ := exists_homMk_chainMapEdge g'
    exact homMk_chainMapEdge_eq_iff.2 ((homHomology_eq_zero_of_isTorsionAt hx hy' _).trans
      (homHomology_eq_zero_of_isTorsionAt hx hy' _).symm)
  exists_triangle x := by
    obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
    obtain ⟨L, K, T, h, e, hdeg, hδ, q, s, hq, hs, hL, hT⟩ :=
      exists_isCellQuotient_isTorsionAt a M
    obtain ⟨l⟩ := FurtherNotions.PerfectModules.nonempty_iso_of_quasiIsomorphisms hs
    obtain ⟨z, h₀, hpo, hx, ⟨i⟩, ⟨j⟩⟩ := exists_square_of_isCellQuotient hq l
    obtain ⟨y, hy⟩ := exists_isSuspension
      (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R) (z.app _ (unitSquareVertex 1 1))
    have hi := (isHomologyRetract_of_iso i).isTorsionAt (a := a)
    have hj := (isHomologyRetract_of_iso j).isInvertedAt (a := a)
    rw [moduleOf_moduleObject] at hi hj
    refine ⟨diagramVertex z, ?_⟩
    simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
    exact ⟨⟨h₀, hpo⟩, hx, hi hL, y,
      (isHomologyRetract_of_isSuspension hy).1.isInvertedAt (hj hT), hy⟩

end DerivedGeometry
