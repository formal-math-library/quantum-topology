import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeFinal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoRestriction

/-!
# Base change along a map with initial triples

Let `v : K ⟶ S` and `z : Z ⟶ K` be left fibrations such that every triple category of `z` has an
initial vertex, and let `q` have Cartesian edges that are stable under base change along pushout
squares of `S`.  Then restriction of sections along `z` and along its base change `z'` by a left
fibration `g` have right adjoints and the exchange map is invertible.

## Main results

* `InfinityCat.IsStronglyInitial.of_trivialFibrations`
* `InfinityCat.LocalComma.exists_isExchangeEquivalence_restriction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- A vertex with strongly initial image under a trivial fibration is strongly initial. -/
theorem IsStronglyInitial.of_trivialFibrations {C D : SSet.{u}} {φ : C ⟶ D}
    (hφ : SSet.trivialFibrations φ) {x : C _⦋0⦌} (hx : IsStronglyInitial (φ.app _ x)) :
    IsStronglyInitial x := by
  intro n b hb
  obtain ⟨F, hF⟩ := hx n (b ≫ φ) (by rw [NatTrans.comp_app_apply, hb])
  have := hφ ∂Δ[n + 1].ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq b ∂Δ[n + 1].ι φ F := ⟨hF.symm⟩
  exact ⟨sq.lift, sq.fac_left⟩

namespace LocalComma

open MarkedPair

variable {X S K K' Z Z' : SSet.{u}} {g : K' ⟶ K} {z : Z ⟶ K} {z' : Z' ⟶ K'} {gZ : Z' ⟶ Z}

/-- Initial triples pull back along left fibrations. -/
theorem exists_isStronglyInitial_triples_of_isPullback (hg : leftFibrations g)
    (hZ : IsPullback gZ z' z g)
    (hinit : ∀ y : (Δ[0] : SSet.{u}) ⟶ K, ∃ c : (arrowTriples y z) _⦋0⦌, IsStronglyInitial c)
    (y : (Δ[0] : SSet.{u}) ⟶ K') :
    ∃ c : (arrowTriples y z') _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨c, hc⟩ := hinit (y ≫ g)
  have hp := trivialFibrations_pushTriples hg hZ y
  have := hp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  let b : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ arrowTriples y z' :=
    { app := fun m => TypeCat.ofHom fun t => t.2.elim
      naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun t => t.2.elim }
  have sq : CommSq b (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (pushTriples hZ.w y)
      (SSet.yonedaEquiv.symm c) :=
    ⟨SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => t.2.elim⟩
  refine ⟨SSet.yonedaEquiv sq.lift, IsStronglyInitial.of_trivialFibrations hp ?_⟩
  rwa [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

variable {q : X ⟶ S} {v : K ⟶ S} [Quasicategory S] [Quasicategory K] [Quasicategory K']

/-- **Base change for restriction along a map with initial triples.**  The right adjoints exist
and the exchange map of the square of a base change along a left fibration is invertible. -/
theorem exists_isExchangeEquivalence_restriction (hq : IsCoCartesianFibration q)
    (hv : leftFibrations v) (hz : leftFibrations z) (hg : leftFibrations g)
    (hZ : IsPullback gZ z' z g)
    (hlift : ∀ (e : S _⦋1⦌) (x : X _⦋0⦌), q.app _ x = S.δ 0 e →
      ∃ g : X _⦋1⦌, q.app _ g = e ∧ X.δ 0 g = x ∧ SSet.IsCartesianEdge q g)
    (hsq : ∀ zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ q))
        ((unitSquareTriangle 1 0).map (zz ≫ q)) →
      (∀ t : Fin 2, IsCoCartesianEdge q (SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz))) →
      SSet.IsCartesianEdge q (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz)) →
      SSet.IsCartesianEdge q (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz)))
    (hinit : ∀ y : (Δ[0] : SSet.{u}) ⟶ K, ∃ c : (arrowTriples y z) _⦋0⦌, IsStronglyInitial c) :
    ∃ (G : sectionsQCat hq (z ≫ v) ⟶ sectionsQCat hq v)
      (adj : InfinityCat.Adjunction
        (ObjectProperty.homMk (restriction q z rfl) : sectionsQCat hq v ⟶ sectionsQCat hq (z ≫ v))
        G)
      (G' : sectionsQCat hq (z' ≫ g ≫ v) ⟶ sectionsQCat hq (g ≫ v))
      (adj' : InfinityCat.Adjunction (ObjectProperty.homMk (restriction q z' rfl) :
        sectionsQCat hq (g ≫ v) ⟶ sectionsQCat hq (z' ≫ g ≫ v)) G'),
      IsExchangeEquivalence adj adj' (ObjectProperty.homMk (restriction q g rfl))
        (ObjectProperty.homMk (restriction q gZ
          (by rw [← Category.assoc, hZ.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)))
        (fst _ Δ[1] ≫ restriction q g rfl ≫ restriction q z' rfl) := by
  obtain ⟨G, adj, hfin⟩ := exists_adjunction_restriction hq (z := z) (v := v)
    (fun d y => by
      obtain ⟨c, hc⟩ := hinit y
      obtain ⟨w, T, -, -, hw⟩ := exists_isStronglyFinal_point (v := v) (d := d) hq hlift hc
      exact ⟨w, hw⟩)
    fun d σ => exists_isPointwiseFinal_edge (d := d) hq hv hz hlift hsq hinit σ
  have hinit' := exists_isStronglyInitial_triples_of_isPullback hg hZ hinit
  have hz' : leftFibrations z' := MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) hZ hz
  have hv' : leftFibrations (g ≫ v) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hg hv
  obtain ⟨G', adj', -⟩ := exists_adjunction_restriction hq (z := z') (v := g ≫ v)
    (fun d y => by
      obtain ⟨c, hc⟩ := hinit' y
      obtain ⟨w, T, -, -, hw⟩ := exists_isStronglyFinal_point (v := g ≫ v) (d := d) hq hlift hc
      exact ⟨w, hw⟩)
    fun d σ => exists_isPointwiseFinal_edge (d := d) hq hv' hz' hlift hsq hinit' σ
  exact ⟨G, adj, G', adj', isExchangeEquivalence_restriction q v hq hg hZ adj adj' hfin⟩

end LocalComma

end InfinityCat
