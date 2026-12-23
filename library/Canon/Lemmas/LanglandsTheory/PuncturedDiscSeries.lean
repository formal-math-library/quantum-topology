import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.TwistSpace
import Canon.Lemmas.LanglandsTheory.CartanPosition.Disc
import Canon.Lemmas.LanglandsStatement.Hecke.DiscBand

/-!
# The functor of functions at one point of a curve

For one point of a smooth projective curve with values in a field `R`, the functor of functions on
punctured discs takes the value `R⟦X⟧` at the disc and `R⸨X⸩` at the disc punctured at the point,
the parameters going to the constants and the restriction being the inclusion of power series.

## Main results

* `LanglandsTheory.exists_functions_series`: both values, with the parameters and the restriction.
* `LanglandsTheory.nonempty_rationalPoint`: a curve over `k` has a point with values in `k`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped PowerSeries LaurentSeries

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : Type u} [Field R] [Algebra k R]
  (p : testScheme (CommAlgCat.of k R) ⟶ X)

/-- The point as a disc with no puncture. -/
abbrev pointDisc : PuncturedDiscData X :=
  ⟨CommAlgCat.of k R, {p}, ∅, Finset.empty_subset _⟩

/-- The point as a disc punctured at it. -/
abbrev pointPuncturedDisc : PuncturedDiscData X :=
  ⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩

/-- **The functions on the disc and on the punctured disc of a point are the power series and the
Laurent series**: the parameters are the constants and restriction is the inclusion. -/
theorem exists_functions_series :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj (pointDisc p) : Type u) ≃+* R⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj (pointPuncturedDisc p) : Type u) ≃+* R⸨X⸩),
      (∀ r, φ ((toPuncturedAt (pointDisc p).tuple (pointDisc p).puncturedLabels).hom
        (discParamMap (discInclusion (pointDisc p).tuple) r)) = PowerSeries.C r) ∧
      (∀ r, ψ ((toPuncturedAt (pointPuncturedDisc p).tuple
        (pointPuncturedDisc p).puncturedLabels).hom
          (discParamMap (discInclusion (pointPuncturedDisc p).tuple) r)) = HahnSeries.C r) ∧
      ∀ f : (pointDisc p) ⟶ (pointPuncturedDisc p), f.map = 𝟙 _ → ∀ s,
        ψ ((PuncturedDiscData.functionsFunctor.map f).hom s) =
          HahnSeries.ofPowerSeries ℤ R (φ s) := by
  classical
  let x : {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k R) ⟶ X))} →
      ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X) := fun q => q.1
  let i : {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k R) ⟶ X))} :=
    ⟨p, Finset.mem_singleton_self p⟩
  have : Subsingleton {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k R) ⟶ X))} :=
    ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩
  obtain ⟨ϖ, e, hϖ, he⟩ := exists_algEquiv_powerSeries_discRing x i
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_laurentSeries x i
    (P := (pointPuncturedDisc p).puncturedLabels) (Finset.mem_singleton_self p) e hϖ he
  have htop : puncturedAt (pointDisc p).tuple (pointDisc p).puncturedLabels = ⊤ := by
    refine eq_top_iff.2 fun q _ hq => ?_
    obtain ⟨a, ha, -⟩ := Set.mem_iUnion₂.1 hq
    exact Finset.notMem_empty _ ha
  have hm : IsIso ((Spec (discRing (pointDisc p).tuple)).presheaf.map
      (homOfLE (le_top :
        puncturedAt (pointDisc p).tuple (pointDisc p).puncturedLabels ≤ ⊤)).op) := by
    refine ⟨(Spec (discRing (pointDisc p).tuple)).presheaf.map (homOfLE htop.ge).op, ?_, ?_⟩ <;>
      rw [← Functor.map_comp, ← (Spec (discRing (pointDisc p).tuple)).presheaf.map_id] <;>
      exact congrArg _ (Subsingleton.elim _ _)
  have hiso : IsIso (toPuncturedAt (pointDisc p).tuple (pointDisc p).puncturedLabels) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hm
  let θ : (discRing x : Type u) ≃+*
      (PuncturedDiscData.functionsFunctor.obj (pointDisc p) : Type u) :=
    (asIso (toPuncturedAt (pointDisc p).tuple
      (pointDisc p).puncturedLabels)).commRingCatIsoToRingEquiv
  have hbase : ∀ r : R, e (discParamMap (discInclusion x) r) = PowerSeries.C r :=
    fun r => e.commutes r
  refine ⟨θ.symm.trans e.toRingEquiv, ψ, fun r => ?_, fun r => ?_, fun f hf s => ?_⟩
  · exact (congrArg e (θ.symm_apply_apply _)).trans (hbase r)
  · refine (hψ _).trans ((congrArg (algebraMap R⟦X⟧ R⸨X⸩) (hbase r)).trans ?_)
    exact HahnSeries.ofPowerSeries_C r
  · obtain ⟨s, rfl⟩ := θ.surjective s
    have h₁ : toPuncturedAt (pointDisc p).tuple (pointDisc p).puncturedLabels ≫
        PuncturedDiscData.functionsMap f = (PuncturedDiscData.isSubtuple f).discMap ≫
          toPuncturedAt (pointPuncturedDisc p).tuple (pointPuncturedDisc p).puncturedLabels :=
      ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
        (PuncturedDiscData.puncturedAt_le f)
    have h₂ : (PuncturedDiscData.isSubtuple f).discMap.hom s = s := by
      rw [(PuncturedDiscData.isSubtuple f).discMap_id
        (by rw [hf]; exact PuncturedDiscData.testHom_id _)]
      rfl
    refine Eq.trans (congrArg ψ ((congrArg (fun φ => φ.hom s) h₁).trans
      (congrArg (toPuncturedAt _ _).hom h₂))) ((hψ s).trans ?_)
    exact congrArg (HahnSeries.ofPowerSeries ℤ R) (congrArg e (θ.symm_apply_apply s).symm)

variable (X) in
/-- A smooth projective connected curve over an algebraically closed field has a rational point. -/
theorem nonempty_rationalPoint : Nonempty (testScheme (CommAlgCat.of k k) ⟶ X) := by
  let : X.left.Over (Spec (CommRingCat.of k)) := ⟨X.hom⟩
  have : LocallyOfFiniteType (BeilinsonDrinfeldGrassmannian.toBase k X.left) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  obtain ⟨x⟩ : Nonempty X.left := inferInstance
  obtain ⟨q, hq, -⟩ :=
    BeilinsonDrinfeldGrassmannian.exists_rationalPoint_specializes (X := X.left) (k := k) x
  exact ⟨Over.homMk q (hq.trans (by simp [testScheme]))⟩

end LanglandsTheory
