import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLegs
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedFibration

/-!
# Loops of deformations of a local system restricted to a smaller chart

A map of fibrations that agrees with restriction of deformations to a smaller chart acts on the
components of the loops by the restriction of horizontal rows.

## Main results

* `LanglandsSpectral.Internal.exists_conj_mapTerms_of_classified`: loops conjugate to automorphisms.
* `LanglandsSpectral.Internal.isTensorComponentsMap_rowLoops`: the map on loops.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands
open ClassicalLanglands.LocalSystemPoint (restrict restrictObj restrictMap toAlgebra)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open HigherCat (hoMap hoVertex)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SSet (leftFibrations overFibreMap)
open InfinityCat
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

namespace LanglandsSpectral.Internal

section Classified

variable {M C 𝔇 𝔇' : Type (u + 1)} [Category.{u} M] [Category.{u} C] [Category.{u} 𝔇]
  [Category.{u} 𝔇'] {p : 𝔇 ⥤ M} {p' : 𝔇' ⥤ M} {T : M ⥤ C}
  {D D' : Over (nerve C : SSet.{u + 1})} (Ψ : nerve 𝔇 ⟶ D.left)
  (hΨ : Ψ ≫ D.hom = nerveMap p ≫ nerveMap T) (Ψ' : nerve 𝔇' ⟶ D'.left)
  (hΨ' : Ψ' ≫ D'.hom = nerveMap p' ≫ nerveMap T) (G : 𝔇 ⥤ 𝔇') (hG : G ⋙ p' = p)
  (hp : leftFibrations (nerveMap p)) (hD' : leftFibrations D'.hom) (r : D ⟶ D')
  (H : nerve 𝔇 ⊗ Δ[1] ⟶ D'.left) (h₀ : SSet.ι₀ ≫ H = Ψ ≫ r.left)
  (h₁ : SSet.ι₁ ≫ H = nerveMap G ≫ Ψ')
  (hH : H ≫ D'.hom = fst _ _ ≫ nerveMap p ≫ nerveMap T)

include hp hD' h₀ h₁ hH in
/-- A loop conjugate to an automorphism goes to one conjugate to its image. -/
theorem exists_conj_mapTerms_of_classified
    (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D) (s' : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D')
    (hs : s ≫ r = 𝟙 _ ≫ s') {V : M} (o : p.Fiber V) (g : o ⟶ o)
    (z : (objectFibre (pathFibreProduct s s) (T.obj V)) _⦋0⦌)
    (hz : ∃ c : hoVertex (sectionValue s (objectVertex (T.obj V))) ⟶
      (classifiedFunctor Ψ hΨ V).obj o,
        loopAtSection s z ≫ c = c ≫ (classifiedFunctor Ψ hΨ V).map g) :
    ∃ c : hoVertex (sectionValue s' (objectVertex (T.obj V))) ⟶
        (classifiedFunctor Ψ' hΨ' V).obj ((fiberMapFunctor G hG V).obj o),
      loopAtSection s' ((overFibreMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) r hs hs)
          (objectVertex (T.obj V))).app _ z) ≫ c =
        c ≫ (classifiedFunctor Ψ' hΨ' V).map ((fiberMapFunctor G hG V).map g) := by
  refine Exists.elim hz fun c hc ↦ Exists.elim (loopAtSection_mapTerms s r hs z) fun P hP ↦ ?_
  refine Nonempty.elim
    (nonempty_iso_classifiedFunctor Ψ hΨ hp Ψ' hΨ' G hG hD' r H h₀ h₁ hH V) fun η ↦ ?_
  exact ⟨eqToHom P ≫ (hoMap (overFibreMap r _)).map c ≫ η.hom.app o ≫
      (classifiedFunctor Ψ' hΨ' V).map (𝟙 _),
    conj_map_comp_eq _ η.hom P hP hc (u := 𝟙 _) ((Category.comp_id _).trans
        (Category.id_comp _).symm)⟩

end Classified

section Rows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R]
  [Algebra k R] {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {φ : S →ₐ[k] S'} {T : AffineTorsor k H (R ⊗[k] S)} {T' : AffineTorsor k H (R ⊗[k] S')}
  (F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) φ) T T') {n : ℕ}
  (c : Fin n → Fin n → H) {D : Derivation k S S} {D' : Derivation k S' S'}
  {δ : Derivation k T.A T.A} {δ' : Derivation k T'.A T'.A}
  (hδ : T.IsConnectionOver (baseDerivation R D) δ)
  (hδ' : T'.IsConnectionOver (baseDerivation R D') δ') {f : S'}
  (hF : F.IsRestriction ((1 : R) ⊗ₜ[k] f) δ δ')

/-- Restriction of horizontal tensors is that of tensors of rows. -/
theorem scaledRowsMap_horizontalTensor {V : Type u} [AddCommGroup V] [Module R V]
    (t : LinearMap.ker (rowsDerivativeLinear (m := c) hδ) ⊗[R] V) :
    (scaledRowsMap F 1).rTensor V
        ((LinearMap.ker (rowsDerivativeLinear (m := c) hδ)).subtype.rTensor V t) =
      (LinearMap.ker (rowsDerivativeLinear (m := c) hδ')).subtype.rTensor V
        ((horizontalRowsMap F c hδ hδ' hF).rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v => rfl

end Rows

/-- A tensor of elements of the kernel is killed. -/
theorem rTensor_ker_subtype_eq_zero {R M N V : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V] (f : M →ₗ[R] N)
    (t : LinearMap.ker f ⊗[R] V) : f.rTensor V ((LinearMap.ker f).subtype.rTensor V t) = 0 := by
  rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_ker_subtype, LinearMap.rTensor_zero,
    LinearMap.zero_apply]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} [IsIso j]
  {D : Derivation k S S} (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
  (hA : A.connection.HasDerivation r δ)
  {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (hd : FDComod.IsComatrix (k := k) d)
  {C : Type (u + 1)} [Category.{u} C] {T : ModuleCat.{u} A.toBunPoint.algebra ⥤ C}
  {P : Over (nerve C : SSet.{u + 1})} (Ψ : nerve (SystemDeformation A) ⟶ P.left)
  (hΨ : Ψ ≫ P.hom =
    nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A) ≫ nerveMap T)
  (hp : leftFibrations
    (nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A)))
  {U' : Over (Spec (CommRingCat.of k))} [IsSeparated U'.hom]
  [SmoothOfRelativeDimension 1 U'.hom] {jU : U' ⟶ U}
  {S' : Type u} [CommRing S'] [Algebra k S']
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ U'} {D' : Derivation k S' S'}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (U' ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))}
  {C' : P'.ConnectionAlongFst}
  {r' : AffineRestriction P' (prodChart j' A.toBunPoint.algebra)}
  {δ' : Derivation k r'.torsor.A r'.torsor.A}
  (hδ' : r'.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D') δ')
  (L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
    LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))
  (hL : L ⋙ toAlgebra U' _ = toAlgebra U _) (hLA : L.obj A = ⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩)
  {Q : Over (nerve C : SSet.{u + 1})}
  (Ψ' : nerve (SystemDeformation (A := (⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩ :
    LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))))) ⟶ Q.left)
  (hΨ' : Ψ' ≫ Q.hom =
    nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U' _) _) ≫ nerveMap T)
  (hQ : leftFibrations Q.hom) (m : P ⟶ Q)
  (Hh : nerve (SystemDeformation A) ⊗ Δ[1] ⟶ Q.left) (h₀ : SSet.ι₀ ≫ Hh = Ψ ≫ m.left)
  (h₁ : SSet.ι₁ ≫ Hh = nerveMap (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hL hLA) ≫ Ψ')
  (hH : Hh ≫ Q.hom = fst _ _ ≫
    nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A) ≫ nerveMap T)
  {γ : S →ₐ[k] S'} (w : algHomEquivSpec γ ≫ j = j' ≫ jU) {e : S'}
  (he : ∀ a, D' (γ a) = e * γ (D a))
  {θ : restrict U' U jU ((Spec (.of H)).asOver (Spec (.of k))) ≅ L}
  (hθ : ∀ B, ∃ h, (toAlgebra U' _).map (θ.hom.app B) = eqToHom h)
  {F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ)
    r.torsor r'.torsor}
  (hF : algHomEquivSpec F.toAlgHom ≫ r.point = r'.point ≫
    (θ.hom.app A ≫ eqToHom hLA).toBunHom.torsor.hom ≫ (restrictMap jU A).hom)
  (hFr : F.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e) δ δ')

set_option linter.unusedSectionVars false in -- slow on this statement
include hD hA hd hp hQ h₀ h₁ hH w he hθ hF in
/-- **Restriction acts on loops by restriction of horizontal rows.** -/
theorem isTensorComponentsMap_rowLoops [Algebra.FinitePresentation k H]
    (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ P) (s' : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ Q)
    (hs : s ≫ m = s') {φm φm'} (hφ : IsRowLoops hb hδ Ψ hΨ s φm)
    (hφ' : IsRowLoops hb hδ' Ψ' hΨ' s' φm') :
    IsTensorComponentsMap (loopsMap m hs)
      (ModuleCat.ofHom (horizontalRowsMap F (fun i l ↦ antipode k (d l i)) hδ hδ' hFr))
      φm φm' := by
  intro V t
  refine Exists.elim (exists_deformation_of_row hb hδ hA hD V 0) fun X hX ↦
    hX.elim fun h hh ↦ hh.elim fun hl ho ↦ ?_
  refine Exists.elim (ho.exists_isRowTwist hb hδ hD hd (rTensor_ker_subtype_eq_zero _ t))
    fun u hu ↦ ?_
  refine Exists.elim (SSet.π₀.mk_surjective (φm V t)) fun z hz ↦ ?_
  have hu' := isHomLift_linear u hu.1
  have hc := (hφ ⟨V, X, h, hl⟩ ho t u hu' hu z).1 hz
  have hrow := ho.restrict L hL hLA hθ hF w hb he hδ' hFr (scaledRowsMap F e)
    (scaledRowsMap_apply F e)
  rw [map_zero] at hrow
  have htwist := hu.restrict L hL hLA hθ hF w hb (scaledRowsMap F 1) (scaledRowsMap_one F)
  have e' := scaledRowsMap_horizontalTensor F (fun i l ↦ antipode k (d l i)) hδ hδ' hFr t
  have hu'' := isHomLift_linear ((ObjectDeformation.mapFunctor A.toBunPoint.algebra L hL hLA).map u)
    (f := 𝟙 _) hu.1
  refine (congrArg (SSet.mapπ₀ (overFibreMap (loopsMap m hs) _)) hz.symm).trans
    ((SSet.mapπ₀_mk _ _).trans ?_)
  refine (hφ' (pushedDeformation L hL hLA ⟨V, X, h, hl⟩) hrow _ _ hu''
    (holds_of_eq_of_eq htwist e' rfl) _).2 ?_
  have Q := exists_conj_mapTerms_of_classified Ψ hΨ Ψ' hΨ'
    (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hL hLA) rfl hp hQ m Hh h₀ h₁ hH s s'
    (hs.trans (Category.id_comp s').symm) _ _ z hc
  exact Q

end LanglandsSpectral.Internal

end
