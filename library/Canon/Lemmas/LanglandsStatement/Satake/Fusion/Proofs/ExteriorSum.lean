import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.ExteriorSections
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.SolutionSheaf

/-!
# The sum of pushforwards along sections is the exterior product

Let a crystal on the Beilinson–Drinfeld Grassmannian `Gr_{T,X²}` of a torus be a sum of pushforwards
of `O[-2]` along sections, as many for a pair `(a, b)` as the dimension of `A_a ⊗ B_b` says.  Over
the pairs of different points of the curve it is the exterior product of the D-modules on `Gr_{T,X}`
that belong to `A` and `B`.

## Main results

* `LanglandsStatement.nonempty_iso_separatedSection_of_isBilimit`: the sum on one section.
* `LanglandsStatement.isExteriorProduct_of_isBilimit`: it is the exterior product.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat MonoidalCategory Simplicial
  SSet
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake LanglandsSatake.Torus LanglandsTheory
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open SatakeTheory (CoversLocus StableHomotopy)
open SatakeTheory.CoarseFunctor (hoPull isShift_underlyingPullback unitObject)
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback ofFunctorMap)
open DerivedGeometry.Prestack (QCoh exists_sheafClass_eq isStableCategory_qcoh sheafClass
  structureSheaf underlyingPullback_structureSheaf)

namespace LanglandsStatement

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {p q : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M}
  {s t : TrivialisedTorsor.Class (torusScheme k M)
    (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}

section Restriction

variable [CharZero k] {N : StableHomotopy (isStableCategory_qcoh (pairPrestack M X).deRham)}

/-- The pullback of a crystal to a section over different points, in two ways. -/
theorem hoPull_separatedSection_obj :
    (hoPull (deRhamMap (separatedSection (fun _ => isBlockSeparated_iff_range_subset) s))).obj
        ((hoPull (deRhamMap (setPrestackMap (separatedι X (torusScheme k M) id)))).obj N) =
      (hoPullback ((ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
        (openι (differentPairs X)))).comp (pairSection s))).obj N :=
  congrArg (fun F : _ ⥤ _ => F.obj N) (hoPullback_comp (separatedSection
    (fun _ => isBlockSeparated_iff_range_subset) s) (setPrestackMap (separatedι X _ id)))

/-- A crystal that is a shift of the structure sheaf on a section is so over different points. -/
theorem nonempty_iso_hoPull_separatedSection {n : ℤ}
    (hN : IsShift _ n (structureSheaf _) ((hoPull (deRhamMap (pairSection s))).obj N).as.as) :
    Nonempty ((hoPull (deRhamMap (separatedSection (fun _ => isBlockSeparated_iff_range_subset)
      s))).obj ((hoPull (deRhamMap (setPrestackMap (separatedι X (torusScheme k M) id)))).obj N) ≅
        (unitObject _)⟦n⟧) := by
  have h := isShift_underlyingPullback (deRhamMap (ofFunctorMap ((Scheme.schemePoints
    (CommRingCat.of k)).map (openι (differentPairs X))))) hN
  rw [underlyingPullback_structureSheaf] at h
  rw [hoPull_separatedSection_obj, ← hoPullback_comp]
  exact (SatakeTheory.StableHomotopy.nonempty_shift_iso _ h).map Iso.symm

end Restriction

variable [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left]

/-- A fusion section is the section through its points. -/
theorem IsFusionSection.eq_sectionThrough (hs : IsFusionSection p.1 p.2 s) :
    s = sectionThrough fun i => if i.down then p.2 else p.1 := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact isFusionSection_unique hs (isFusionSection_sectionThrough _)

variable [CharZero k] (hs : IsFusionSection q.1 q.2 s)

include hs

/-- Fusion sections with a common value over different points go through the same points. -/
theorem IsFusionSection.eq_of_map_sectionPoint_eq (ht : IsFusionSection p.1 p.2 t)
    {R R' : CommAlgCat.{u} k} [Nontrivial R'] (φ : R ⟶ R')
    {x : algSpecObj R ⟶ power X (ULift.{u} Bool)} {x' : algSpecObj R' ⟶ power X (ULift.{u} Bool)}
    (hx : IsBlockSeparated id x) (h : (grassmannian X (torusScheme k M) (ULift.{u} Bool)).map φ
      (sectionPoint s x) = sectionPoint t x') : p = q := by
  have hx' : IsBlockSeparated id x' := by
    have h' := congrArg Point.x h
    rw [map_sectionPoint, x_sectionPoint, x_sectionPoint] at h'
    exact h' ▸ hx.comp _
  rw [hs.eq_sectionThrough, ht.eq_sectionThrough] at h
  have h' := LanglandsSatake.eq_of_map_sectionPoint_eq φ hx' h
  exact Prod.ext (congrFun h' ⟨false⟩).symm (congrFun h' ⟨true⟩).symm

/-- Over different points the crystals supported on a section are zero on the sections through other
pairs of points. -/
theorem isZero_hoPull_separatedSection {S O : Set (pairPrestack M X).obj}
    (hcut : CutOut (pairPrestack M X) S O)
    {N : StableHomotopy (isStableCategory_qcoh (pairPrestack M X).deRham)}
    (hN : N.as.as ∈ zeroCrystals (pairPrestack M X) O) (ht : IsFusionSection p.1 p.2 t)
    (hΦ : CoversLocus (pairSection t) S) (hne : p ≠ q) :
    IsZero ((hoPull (deRhamMap (separatedSection (fun _ => isBlockSeparated_iff_range_subset)
      s))).obj ((hoPull (deRhamMap (setPrestackMap
        (separatedι X (torusScheme k M) id)))).obj N)) := by
  rw [hoPull_separatedSection_obj]
  refine SatakeTheory.isZero_hoPullback_of_forall_mem hN fun z hz => hcut.mem_open hz
    fun y f hy _ hyS => ?_
  obtain ⟨b, m, -, r, -⟩ := hΦ.exists_smooth y hyS hy (Classical.arbitrary _)
  have : Nontrivial (b.1 : Type u) := r.nontrivial
  exact hne (hs.eq_of_map_sectionPoint_eq ht (R' := b.1) (f ≫ m).1 (isBlockSeparated_comp_openι
    (fun _ => isBlockSeparated_iff_range_subset) z.2) (f ≫ m).2)

omit hs

variable {A B : TorusSatakeCat k M} {ι : Type*} [Fintype ι]
  {p : ι → TorusGrassmannianPoints k M × TorusGrassmannianPoints k M}
  {N : ι → StableHomotopy (isStableCategory_qcoh (pairPrestack M X).deRham)} {b : Bicone N}
  (hb : b.IsBilimit)

include hb

/-- **A sum of pushforwards along sections** over different points, on the section through one pair:
it is the sum of the copies of the shift of the structure sheaf that belong to this pair. -/
theorem nonempty_iso_separatedSection_of_isBilimit {n : ℤ}
    (hN : ∀ i, ∃ s S O, IsFusionSection (X := X) (p i).1 (p i).2 s ∧
      CutOut (pairPrestack M X) S O ∧ CoversLocus (pairSection s) S ∧
        (N i).as.as ∈ zeroCrystals (pairPrestack M X) O ∧
          IsShift _ n (structureSheaf _) ((hoPull (deRhamMap (pairSection s))).obj (N i)).as.as)
    (hs : IsFusionSection q.1 q.2 s) {κ : Type} [Finite κ] (e : κ ≃ {i | p i = q}) :
    Nonempty ((hoPull (deRhamMap (separatedSection (fun _ => isBlockSeparated_iff_range_subset)
      s))).obj ((hoPull (deRhamMap (setPrestackMap
        (separatedι X (torusScheme k M) id)))).obj b.pt) ≅ ⨁ fun _ : κ => (unitObject _)⟦n⟧) := by
  refine b.nonempty_iso_biproduct hb (hoPull (deRhamMap (setPrestackMap (separatedι X _ id))) ⋙
    hoPull (deRhamMap (separatedSection (fun _ => isBlockSeparated_iff_range_subset) s)))
    (fun i hi => ?_) e fun i hi => ?_
  · obtain ⟨t, S, O, ht, hcut, hΦ, hN, -⟩ := hN i
    exact (isZero_hoPull_separatedSection hs hcut hN ht hΦ hi :)
  · obtain ⟨t, S, O, ht, -, -, -, hN'⟩ := hN i
    obtain rfl : p i = q := hi
    obtain rfl : s = t := hs.eq_sectionThrough.trans ht.eq_sectionThrough.symm
    exact (nonempty_iso_hoPull_separatedSection hN' :)

/-- **The sum of pushforwards along sections is the exterior product** over the pairs of different
points of the curve. -/
theorem isExteriorProduct_of_isBilimit
    {F : (QCoh (curvePrestack M X ⟨false⟩).deRham : SSet.{u + 1}) _⦋0⦌}
    {G : (QCoh (curvePrestack M X ⟨true⟩).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : IsSpreadOverCurve A F) (hG : IsSpreadOverCurve B G)
    (hp : ∀ q, Nat.card {i // p i = q} = Module.finrank k
      ((TorusSatakeCat.stalks.obj A) q.1 ⊗ (TorusSatakeCat.stalks.obj B) q.2 : ModuleCat.{u} k))
    (hN : ∀ i, ∃ s S O, IsFusionSection (X := X) (p i).1 (p i).2 s ∧
      CutOut (pairPrestack M X) S O ∧ CoversLocus (pairSection s) S ∧
        (N i).as.as ∈ zeroCrystals (pairPrestack M X) O ∧
          IsShift _ (-2) (structureSheaf _)
            ((hoPull (deRhamMap (pairSection s))).obj (N i)).as.as) :
    IsExteriorProduct F G b.pt.as.as := by
  obtain ⟨c, hc, -⟩ := BeilinsonDrinfeldGrassmannian.existsUnique_isFactorisation (X := X)
    (G := torusScheme k M) (φ := (id : ULift.{u} Bool → _))
  obtain ⟨T, hT⟩ := exists_sheafClass_eq
    (sheafClass ((dmodPullback (separatedPart c ⟨false⟩)).app _ F) *
      sheafClass ((dmodPullback (separatedPart c ⟨true⟩)).app _ G))
  have hT' := SatakeTheory.isTensorOf_pair_iff_sheafClass.2 hT
  refine ⟨c, hc, isTensorOf_congr hT' ⟨Iso.refl _⟩ ⟨Iso.refl _⟩
    (nonempty_iso_of_isFusionSection fun a b' s hs => ?_)⟩
  obtain ⟨e⟩ := hs.nonempty_iso_of_isTensorOf hc hF hG hT'
  have hcard : Nat.card (Fin (Module.finrank k ((stalks k M).obj A a)) ×
      Fin (Module.finrank k ((stalks k M).obj B b'))) = Nat.card {i | p i = (a, b')} := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
    exact (Module.finrank_tensorProduct (R := k) (S := k) (M := (stalks k M).obj A a)
      (M' := (stalks k M).obj B b')).symm.trans (hp (a, b')).symm
  obtain ⟨e'⟩ := nonempty_iso_separatedSection_of_isBilimit hb hN (q := (a, b')) hs
    (Finite.card_eq.1 hcard).some
  exact ⟨e ≪≫ e'.symm⟩

end LanglandsStatement

end
