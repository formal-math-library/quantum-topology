import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Charts

/-!
# For examples of simple crystals on the Grassmannian

The free module on one generator of degree one has homology in degree one, and a crystal is
supported in any set that contains all rational points.

## Main results

* `LanglandsTheory.Grassmannian.not_homologyVanishes_free_one`
* `LanglandsTheory.Grassmannian.isSupportedIn_of_forall_mem`
-/

noncomputable section

universe u

open CategoryTheory Simplicial DerivedGeometry InfinityCat LanglandsStatement

namespace LanglandsTheory.Grassmannian

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The free module on one generator of degree one has homology in degree one, unless the
algebra has none in degree zero. -/
theorem not_homologyVanishes_free_one {A : CommDGAlgCat.{u} k} [Nontrivial A.zeroHomology] :
    ¬ (SemifreeModule.free A.obj fun _ : PUnit.{u + 1} => (1 : ℤ)).toDGModule.HomologyVanishes 1 := by
  intro h
  let M := SemifreeModule.free A.obj fun _ : PUnit.{u + 1} => (1 : ℤ)
  let g : M.toDGModule.carrier :=
    (show PUnit.{u + 1} →₀ A.obj.carrier from Finsupp.single PUnit.unit 1)
  have hd : ∀ c : A.obj.carrier, M.toDGModule.d
      (show PUnit.{u + 1} →₀ A.obj.carrier from Finsupp.single PUnit.unit c) =
      (show PUnit.{u + 1} →₀ A.obj.carrier from Finsupp.single PUnit.unit (A.obj.d c)) := fun c =>
    (SemifreeModule.extendD_single _ _ c).trans
      (Finsupp.ext fun i => show _ + _ * (0 : A.obj.carrier) = _ by simp; rfl)
  have hg : g ∈ M.toDGModule.cycles 1 := ⟨M.single_mem (SetLike.one_mem_graded A.obj.deg)
    (show (0 : ℤ) + 1 = 1 from zero_add 1),
    (hd 1).trans (by rw [DGAlgCat.d_unit]; exact Finsupp.single_zero _)⟩
  obtain ⟨z, hz, e⟩ := h hg
  have hz' : (show PUnit.{u + 1} →₀ A.obj.carrier from z) PUnit.unit ∈ A.obj.deg ((0 : ℤ) + 1) :=
    (show ((1 : ℤ) + 1 - 1) = 0 + 1 by norm_num) ▸ hz PUnit.unit
  have he : z = (show PUnit.{u + 1} →₀ A.obj.carrier from Finsupp.single PUnit.unit
      ((show PUnit.{u + 1} →₀ A.obj.carrier from z) PUnit.unit)) :=
    Finsupp.ext fun i => by cases i; exact (Finsupp.single_eq_same).symm
  rw [he] at e
  have h1 : A.obj.d ((show PUnit.{u + 1} →₀ A.obj.carrier from z) PUnit.unit) = 1 :=
    Finsupp.single_injective PUnit.unit ((hd _).symm.trans e)
  have : CommDGAlgCat.toZeroHomology A 1 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 ⟨_, hz', h1⟩
  rw [map_one] at this
  exact one_ne_zero this

variable [IsAlgClosed k]

/-- A set that holds all rational points supports every crystal: a smooth chart has one. -/
theorem isSupportedIn_of_forall_mem {Y : ClassicalPrestack k}
    (F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) {S : Set Y.obj}
    (h : ∀ c, Nonempty (Y.p.obj c ≅ CommAlgCat.of k k) → c ∈ S) : IsSupportedIn Y F S := by
  intro d z hz hav
  have := hz.1.isDomain
  have := hz.1.smooth
  have hbase : Y.p.obj (deRhamPointObject Y z) = ((animatedAlgebras.reducedPiZero k).app _
      ((toAnimated k).app _ ((Prestack.dgPoints.algebra Y.deRham).app _ z))).obj 0 :=
    (congrArg (fun t : ComposableArrows (CommAlgCat.{u} k) 0 => t.obj 0) z.1.1.2).trans
      (congrArg (fun R => ((animatedAlgebras.reducedPiZero k).app _ R).obj 0) z.2)
  obtain ⟨f⟩ := exists_algHom_of_isAlgClosed (k := k)
    (R := (algebraOf ((Prestack.dgPoints.algebra Y.deRham).app _ z)).1.zeroHomology)
  let e := ((((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero _)).trans
    (AlgEquiv.quotientBot k _)).symm.trans
      (reducedPiZeroEquiv ((Prestack.dgPoints.algebra Y.deRham).app _ z)))).trans
    (CommAlgCat.algEquivOfIso (eqToIso hbase.symm))
  obtain ⟨c, φ, hφ⟩ := Y.exists_lift (deRhamPointObject Y z)
    (CommAlgCat.ofHom (f.comp e.symm.toAlgHom) :
      Y.p.obj (deRhamPointObject Y z) ⟶ CommAlgCat.of k k)
  have hc : Nonempty (Y.p.obj c ≅ CommAlgCat.of k k) := ⟨eqToIso
    (@IsHomLift.codomain_eq _ _ _ _ Y.p _ _ _ _ (CommAlgCat.ofHom (f.comp e.symm.toAlgHom)) φ hφ)⟩
  exact ((hav c (h c hc) hc).false φ).elim

end LanglandsTheory.Grassmannian

end
