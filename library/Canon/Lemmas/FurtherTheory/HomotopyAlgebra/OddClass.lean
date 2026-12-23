import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.AcyclicVertex

/-!
# Homotopy groups with one generator

If every cycle of degree `n` of a dg algebra is the multiple of one cycle by a cycle of degree
zero, and the multiple is a boundary only when the factor is, then the homotopy group `π_n` of the
animated algebra is free of rank one.  This holds for the dual numbers with a closed generator of
degree one.

## Main results

* `FurtherTheory.HomotopyAlgebra.nonempty_homotopyGroup_one_equiv`: the first homotopy group of
  these dual numbers is free of rank one over the components.
-/

noncomputable section

namespace FurtherTheory.HomotopyAlgebra

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.DGExamples CommDGAlgCat
  animatedAlgebras

set_option synthInstance.maxHeartbeats 100000 in
/-- A cycle whose multiples represent every class once is a basis of the homotopy group. -/
theorem nonempty_homotopyGroup_equiv_of_generator {k : Type} [CommRing k] [Algebra ℚ k]
    {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1)) (n : ℕ)
    (g : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ))
    (hg : ∀ c : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ),
      ∃ a : zeroCycles (simplexAlgebra σ i).1, c.1 = g.1 * a.1)
    (hz : ∀ (a : zeroCycles (simplexAlgebra σ i).1) (c : homogeneousCycles (simplexAlgebra σ i).1
      (n : ℤ)), c.1 = g.1 * a.1 → toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) c = 0 →
        zeroCycleClass (A := (simplexAlgebra σ i).1) a = 0) :
    Nonempty ((piZeroChain ((toAnimated k).app m σ)).obj i
      ≃ₗ[(piZeroChain ((toAnimated k).app m σ)).obj i]
        homotopyGroup n ((toAnimated k).app m σ) i) := by
  have e : ∀ (a : zeroCycles (simplexAlgebra σ i).1)
      (c : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ)), c.1 = g.1 * a.1 →
      piZeroEquiv σ i (zeroCycleClass (A := (simplexAlgebra σ i).1) a) •
        homotopyGroupEquiv σ i n (toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) g) =
      homotopyGroupEquiv σ i n (toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) c) :=
    fun a c h => (homotopyGroupEquiv_smul σ i n _ _).symm.trans (congrArg _
      ((toHomologyModule_mul (n : ℤ) g a).symm.trans (congrArg _ (Subtype.ext h.symm))))
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton
    ((piZeroChain ((toAnimated k).app m σ)).obj i) _
      (homotopyGroupEquiv σ i n (toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) g)))
    ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun x => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := (piZeroEquiv σ i).surjective r
    obtain ⟨a, rfl⟩ := zeroCycleClass_surjective s
    have h := (e a ⟨g.1 * a.1, mul_zeroCycle_mem_cycles g.2 a⟩ rfl).symm.trans hr
    rw [hz a _ rfl ((homotopyGroupEquiv σ i n).injective (h.trans (map_zero _).symm)), map_zero]
  · obtain ⟨h, rfl⟩ := (homotopyGroupEquiv σ i n).surjective x
    obtain ⟨c, rfl⟩ := toHomologyModule_surjective (A := (simplexAlgebra σ i).1) (n : ℤ) h
    obtain ⟨a, ha⟩ := hg c
    exact ⟨piZeroEquiv σ i (zeroCycleClass (A := (simplexAlgebra σ i).1) a), e a c ha⟩

/-- The first homotopy group of the dual numbers with a closed generator of degree one is free of
rank one over the components. -/
theorem nonempty_homotopyGroup_one_equiv :
    Nonempty ((piZeroChain closedOddVertex).obj (0 : Fin 1)
      ≃ₗ[(piZeroChain closedOddVertex).obj (0 : Fin 1)]
        homotopyGroup 1 closedOddVertex (0 : Fin 1)) := by
  have key : ∀ y : DualNumber ℚ, y.fst = 0 →
      y = DualNumber.eps * algebraMap ℚ (DualNumber ℚ) y.snd := fun y hy => by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul, hy]
  unfold closedOddVertex
  refine nonempty_homotopyGroup_equiv_of_generator (m := op ⦋0⦌) closedOddAlgebra (0 : Fin 1) 1
    ⟨(DualNumber.eps : DualNumber ℚ), oddEps_mem, rfl⟩ (fun c =>
      ⟨algebraMap ℚ (zeroCycles closedOddDual) (show DualNumber ℚ from c.1).snd,
        key _ (mem_oddGrading_one.1 c.2.1)⟩) fun a c hc h => ?_
  obtain ⟨w, -, hw⟩ := (toHomologyModule_eq_zero_iff c).1 h
  obtain ⟨q, hq⟩ := a.2.1
  have ha : a = algebraMap ℚ (zeroCycles closedOddDual) q := Subtype.ext hq.symm
  have h0 : (DualNumber.eps : DualNumber ℚ) * algebraMap ℚ (DualNumber ℚ) q = 0 :=
    (congrArg ((DualNumber.eps : DualNumber ℚ) * ·) hq).trans (hc.symm.trans hw.symm)
  have hq0 : q = 0 := by
    simpa [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul] using
      congrArg TrivSqZeroExt.snd h0
  have ha0 : a = 0 := ha.trans ((congrArg _ hq0).trans (map_zero _))
  exact (congrArg _ ha0).trans (map_zero _)

end FurtherTheory.HomotopyAlgebra

end
