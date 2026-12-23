import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.RelativeAdjoint.MateOverBase
import Canon.Lemmas.FurtherNotions.ModuleTensor.EndTransformation
import Canon.Lemmas.FurtherNotions.ModuleTensor.Mate
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.BarFunctor

/-!
# Comparing balanced values along adjunctions of modules

Let `φ ⊣ φ'` and `F ⊣ U` be adjunctions of modules, `P₀` and `P` maps of bilinear domains and `ν` a
natural equivalence from `P₀` followed by `F` to `φ` followed by `P` whose mate is invertible.  Then
the balanced values of `P₀` and `P` are compared by such a natural equivalence, with invertible
mate, over the bar constructions.

See more: Lurie, *Higher algebra*, Definition 4.7.4.13 and Section 4.4.2.

## Main results

* `FurtherNotions.bilinearDomain.exists_transformation_balancedValues`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff)

namespace FurtherNotions.bilinearDomain

open InfinityCat.bilinearDomain

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {N₀ N T₀ T : SSet.QCat.{u}}
  {sN₀ : N₀.obj ⟶ NMarked.{u} Unit} {rN₀ : N₀.obj ⟶ V} {sN : N.obj ⟶ NMarked.{u} Unit}
  {rN : N.obj ⟶ V} {sT₀ : T₀.obj ⟶ NMarked.{u} Unit} {sT : T.obj ⟶ NMarked.{u} Unit}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {φ : N₀ ⟶ N} {φ' : N ⟶ N₀}
  {adjφ : InfinityCat.Adjunction φ φ'} {F : T₀ ⟶ T} {U : T ⟶ T₀} {adj : InfinityCat.Adjunction F U}
  {hM : rM ≫ q = sM ≫ NMarked.collapse} {hN₀ : rN₀ ≫ q = sN₀ ≫ NMarked.collapse}
  {hN : rN ≫ q = sN ≫ NMarked.collapse}
  [Quasicategory (modulePairs sN₀ rN₀ sM rM)] [Quasicategory (modulePairs sN rN sM rM)]
  [hC : Quasicategory (bar q sM rM sN₀ rN₀ hM hN₀)] [hD : Quasicategory (bar q sM rM sN rN hM hN)]

/-- **Comparison of balanced values**: a natural equivalence between maps of bilinear domains whose
mates are invertible gives one between the balanced values whose mates are invertible. -/
theorem exists_transformation_balancedValues (hT : IsCoCartesianFibration sT)
    [InnerFibration sT₀] [InnerFibration sT]
    (hadjφ : adjφ.IsOver (lift sN₀ rN₀) (lift sN rN)) (hadj : adj.IsOver sT₀ sT)
    (hF : ∀ e, IsCoCartesianEdge sT₀ e → IsCoCartesianEdge sT (F.hom.app _ e))
    (hU : ∀ e, IsCoCartesianEdge sT e → IsCoCartesianEdge sT₀ (U.hom.app _ e))
    {P₀ : modulePairs sN₀ rN₀ sM rM ⟶ T₀.obj}
    (hP₀ : P₀ ≫ sT₀ = toBase sN₀ rN₀ sM rM ≫ NMarked.relabel NMarked.keepBoth)
    {P : modulePairs sN rN sM rM ⟶ T.obj}
    (hP : P ≫ sT = toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    {ν : modulePairs sN₀ rN₀ sM rM ⊗ Δ[1] ⟶ T.obj}
    (hν : ν ≫ sT = fst _ _ ≫ toBase sN₀ rN₀ sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hν₀ : ι₀ ≫ ν = P₀ ≫ F.hom)
    (hν₁ : ι₁ ≫ ν = mapFst sM rM φ.hom (components_of_over hadjφ.1).1
      (components_of_over hadjφ.1).2 ≫ P) (hνi : IsInvertibleTransformation ν)
    (hmate : ∀ l, IsIso (mateAt adj (mapFstAdjunction sM rM hadjφ) hν₀ hν₁ l))
    {Q₀ : bar q sM rM sN₀ rN₀ hM hN₀ ⟶ (fibre sT₀ (NMarked.pt 0) : SSet.{u})}
    (hQ₀ : IsBalancedValue hM hN₀ (sT := sT₀) (swap sM rM sN₀ rN₀ ≫ P₀) Q₀)
    {Q : bar q sM rM sN rN hM hN ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})}
    (hQ : IsBalancedValue hM hN (sT := sT) (swap sM rM sN rN ≫ P) Q)
    {adj₀ : InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap F.hom hadj.1 (NMarked.pt 0)) :
        (⟨_, quasicategory_fibre sT₀ (NMarked.pt 0)⟩ : SSet.QCat.{u}) ⟶
          ⟨_, quasicategory_fibre sT (NMarked.pt 0)⟩)
      (ObjectProperty.homMk (fibreMap U.hom hadj.2.1 (NMarked.pt 0)))}
    (hadj₀ : adj₀.unit ≫ (fibre sT₀ (NMarked.pt 0)).ι =
      (fibre sT₀ (NMarked.pt 0)).ι ▷ Δ[1] ≫ adj.unit)
    {adjJ : InfinityCat.Adjunction (C := ⟨bar q sM rM sN₀ rN₀ hM hN₀, hC⟩)
        (D := ⟨bar q sM rM sN rN hM hN, hD⟩)
        (ObjectProperty.homMk (mapBar φ.hom (components_of_over hadjφ.1).1
          (components_of_over hadjφ.1).2))
        (ObjectProperty.homMk (mapBar φ'.hom (components_of_over hadjφ.2.1).1
          (components_of_over hadjφ.2.1).2))}
    (hadjJ : adjJ.counit ≫ ofBarSwap q sN rN sM rM hM hN =
        ofBarSwap q sN rN sM rM hM hN ▷ Δ[1] ≫ (mapFstAdjunction sM rM hadjφ).counit) :
    ∃ (ν' : bar q sM rM sN₀ rN₀ hM hN₀ ⊗ Δ[1] ⟶ (fibre sT (NMarked.pt 0) : SSet.{u}))
      (h₀ : ι₀ ≫ ν' = Q₀ ≫ fibreMap F.hom hadj.1 (NMarked.pt 0))
      (h₁ : ι₁ ≫ ν' = mapBar φ.hom (components_of_over hadjφ.1).1
        (components_of_over hadjφ.1).2 ≫ Q),
      IsInvertibleTransformation ν' ∧ ∀ l, IsIso (mateAt adj₀ adjJ h₀ h₁ l) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory T₀.obj := T₀.property
  have : Quasicategory T.obj := T.property
  let K₀ := ofBarSwap q sN₀ rN₀ sM rM hM hN₀
  let K := ofBarSwap q sN rN sM rM hM hN
  obtain ⟨hφs, hφr⟩ := components_of_over hadjφ.1
  let J : bar q sM rM sN₀ rN₀ hM hN₀ ⟶ bar q sM rM sN rN hM hN := mapBar φ.hom hφs hφr
  have hJ : J ≫ K = K₀ ≫ mapFst sM rM φ.hom hφs hφr := mapBar_ofBarSwap φ.hom hφs hφr
  obtain ⟨G₀, hG₀s, hG₀0, hG₀1, hG₀c⟩ := hQ₀
  obtain ⟨G, hGs, hG0, hG1, hGc⟩ := hQ
  rw [← Category.assoc] at hG₀0 hG0
  obtain ⟨ν₁, h₀, h₁, hν₁s, hν₁i, hsq⟩ := exists_transformation_ends hT
    (G := G₀ ≫ F.hom) (G' := J ▷ Δ[1] ≫ G) (θ := K₀ ▷ Δ[1] ≫ ν)
    (f := (K₀ ≫ P₀) ≫ F.hom) (g := (Q₀ ≫ (fibre _ _).ι) ≫ F.hom)
    (f' := J ≫ K ≫ P) (g' := J ≫ Q ≫ (fibre _ _).ι)
    (by rw [← Category.assoc, hG₀0]) (by rw [← Category.assoc, hG₀1])
    (by rw [ι₀_comp_assoc, hG0]) (by rw [ι₁_comp_assoc, hG1])
    (by rw [Category.assoc, hadj.1, hG₀s, Category.assoc, hGs, ← comp_whiskerRight_assoc,
      barMap_barToBase])
    (fun x => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hF _ (hG₀c x))
    (fun x => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hGc _)
    (by simp only [K₀, ι₀_comp_assoc, hν₀, Category.assoc])
    (by rw [ι₁_comp_assoc, hν₁, reassoc_of% hJ])
    (by simp only [K₀, Category.assoc, hν, whiskerRight_fst_assoc, hadj.1, hP₀])
    (fun x => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hνi _)
  have hν₁c : ν₁ ≫ sT = SSet.const (NMarked.pt 0) := by
    rw [hν₁s, Category.assoc, Category.assoc, hadj.1, fibre_ι_comp, comp_const, comp_const]
  let ν' : bar q sM rM sN₀ rN₀ hM hN₀ ⊗ Δ[1] ⟶ (fibre sT (NMarked.pt 0) : SSet.{u}) :=
    Subcomplex.lift ν₁ (range_le_fibre sT _ _ hν₁c)
  have hν' : ν' ≫ (fibre sT (NMarked.pt 0)).ι = ν₁ := Subcomplex.lift_ι _ _
  have h₀' : ι₀ ≫ ν' = Q₀ ≫ fibreMap F.hom hadj.1 (NMarked.pt 0) := by
    rw [← cancel_mono (fibre sT (NMarked.pt 0)).ι, Category.assoc, hν', h₀, Category.assoc,
      Category.assoc, Straightening.fibreMap_ι]
  have h₁' : ι₁ ≫ ν' = J ≫ Q := by
    rw [← cancel_mono (fibre sT (NMarked.pt 0)).ι, Category.assoc, hν', h₁, Category.assoc]
  refine ⟨ν', h₀', h₁', fun x => ?_, fun l => ?_⟩
  · obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := sT) (s := NMarked.pt 0) (hν₁i x) (by
      change sT.app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hν₁c, comp_const, SSet.yonedaEquiv_const_one])
    obtain rfl : e = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ν') := Subtype.ext he
    exact hei
  obtain ⟨hφs', hφr'⟩ := components_of_over hadjφ.2.1
  let J' : bar q sM rM sN rN hM hN ⟶ bar q sM rM sN₀ rN₀ hM hN₀ := mapBar φ'.hom hφs' hφr'
  have hJ' : J' ≫ K₀ = K ≫ mapFst sM rM φ'.hom hφs' hφr' := mapBar_ofBarSwap φ'.hom hφs' hφr'
  have hover : (mapFstAdjunction sM rM hadjφ).IsOver
      (toBase sN₀ rN₀ sM rM ≫ NMarked.relabel NMarked.keepBoth)
      (toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth) := by
    simpa only [lift_fst] using
      (isOver_mapFstAdjunction_keepBoth sM rM hadjφ).comp_base (fst _ _)
  obtain ⟨θ, hθ, hθ₀, hθ₁, hθc, -⟩ := hadj.exists_mate hover hP₀ hP hν hν₀ hν₁ hνi
  -- the mate at an object of the bilinear domain
  let m := component θ hθ₀ hθ₁ (K.app _ l)
  let m' : Edge ((K₀ ≫ P₀).app _ (J'.app _ l)) (U.hom.app _ ((K ≫ P).app _ l)) :=
    Edge.mk m.edge (m.src_eq.trans (congrArg (fun ψ => P₀.app _ (ψ.app (op ⦋0⦌) l)) hJ').symm)
      m.tgt_eq
  have hm' := homMk_eq_mateAt_restrict adj (mapFstAdjunction sM rM hadjφ) adjJ hJ' hadjJ hν₀ hν₁
    (by simp only [K₀, ι₀_comp_assoc, hν₀, Category.assoc])
    (by rw [ι₁_comp_assoc, hν₁]; exact (reassoc_of% hJ) _ |>.symm) l (d := m) (hθc _) (d' := m') rfl
  -- the mate of the balanced values, in the fibre and in the module
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (mateAt adj₀ adjJ h₀' h₁' l)
  let i : (⟨_, quasicategory_fibre sT₀ (NMarked.pt 0)⟩ : SSet.QCat.{u}) ⟶ T₀ :=
    ObjectProperty.homMk (fibre sT₀ (NMarked.pt 0)).ι
  have hUi : fibreMap U.hom hadj.2.1 (NMarked.pt 0) ≫ i.hom = (fibre _ _).ι ≫ U.hom :=
    Straightening.fibreMap_ι ..
  let e' : Edge ((Q₀ ≫ i.hom).app _ (J'.app _ l)) (U.hom.app _ ((Q ≫ (fibre _ _).ι).app _ l)) :=
    Edge.mk e.edge.1 ((e.map i.hom).src_eq)
      ((e.map i.hom).tgt_eq.trans (congrArg (fun ψ => ψ.app (op ⦋0⦌) (Q.app _ l)) hUi))
  have he' := homMk_eq_mateAt_map adj adjJ adj₀ (i := i) hUi hadj₀ h₀' h₁'
    (by rw [← Category.assoc, h₀', Category.assoc, Category.assoc, Straightening.fibreMap_ι]; rfl)
    (by rw [← Category.assoc, h₁']; rfl) l he (d' := e') rfl
  -- they are the sides of a square with coCartesian edges
  have hsq' := comp_mateAt adj adjJ hG₀0 hG₀1 hG0 hG1
    (ν := K₀ ▷ Δ[1] ≫ ν) (ν' := ν' ≫ (fibre sT (NMarked.pt 0)).ι)
    (by simp only [K₀, ι₀_comp_assoc, hν₀, Category.assoc])
    (by rw [ι₁_comp_assoc, hν₁]; exact (reassoc_of% hJ) _ |>.symm)
    (by rw [← Category.assoc, h₀', Category.assoc, Category.assoc, Straightening.fibreMap_ι])
    (by rw [← Category.assoc, h₁']; rfl) l (homMk_comp_eq_of_edge_eq (hsq (J'.app _ l)) ?_ ?_ ?_ ?_)
  · have hm : sT₀.app _ m'.edge = (NMarked.{u} Unit).σ 0
        ((toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth).app _ (K.app _ l)) := by
      change sT₀.app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hθ, component_fst_comp]
    have he₀ : sT₀.app _ e'.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt 0) :=
      (congrArg (fun ψ => ψ.app (op ⦋1⦌) e.edge) (fibre_ι_comp sT₀ (NMarked.pt 0))).trans
        (const_app_one _ _)
    obtain ⟨hm₁, hm₂⟩ := arrowBelow_eq_eqToHom (D := MarkedFin.{u} Unit) (p := sT₀) hm
    obtain ⟨he₁, he₂⟩ := arrowBelow_eq_eqToHom (D := MarkedFin.{u} Unit) (p := sT₀) he₀
    have hmi : IsInvertibleEdge m := (isInvertibleEdge_iff_isIso_class m).2 (by
      rw [hθc]
      exact hmate _)
    have hi := IsCoCartesianEdge.isInvertibleEdge_of_square (D := MarkedFin.{u} Unit) (p := sT₀)
      (e := component G₀ hG₀0 hG₀1 (J'.app _ l)) (hG₀c _)
      (e' := (component G hG0 hG1 l).map U.hom) (hU _ (hGc _)) (l := m') (r := e')
      hm₁ he₁ hm₂ he₂ (by rw [he', hm']; exact hsq') ((isInvertibleEdge_iff_edge m).1 hmi)
    obtain ⟨d, hd, hdi⟩ := exists_invertible_fibre_edge ((isInvertibleEdge_iff_edge e').2 hi) he₀
    have := quasicategory_fibre sT₀ (NMarked.pt.{u} (ι := Unit) 0)
    obtain rfl : d = e.edge := Subtype.ext hd
    rw [← he]
    exact (isInvertibleEdge_iff_isIso_class e).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl hdi)
  · exact (SSet.yonedaEquiv_comp _ _).symm
  · rfl
  · rfl
  · exact (HoCat.component_whiskerRight G J _).symm

end FurtherNotions.bilinearDomain
