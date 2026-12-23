import Canon.Lemmas.LanglandsSpectral.LS.Closed.SemilinearModules
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartDeformations

/-!
# Deformations along a morphism of bundles with connection

Let a morphism of bundles with connection on a chart with a coordinate lie over a map of algebras
`T ⟶ K`, and let `f : V → V'` be semilinear along it.  A deformation with the row `v ⊗ a` maps
over `T ⊕ V ⟶ K ⊕ V'` to every deformation whose row is the inverse image of `v` tensored
with `f a`.

## Main results

* `LanglandsSpectral.IsRowOfLift.exists_hom_semilinear`
* `LanglandsSpectral.Internal.IsRowDeformation.exists_hom_semilinearExtension`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open DerivedGeometry (squareZeroOfModule)
open ClassicalLanglands
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections (baseDerivation_map)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

-- the linter of unused section variables takes most of the elaboration time on these types
set_option linter.unusedSectionVars false

namespace LanglandsSpectral

open Internal

section Lifts

variable {k H R R₂ R' R₂' S V V₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] [CommRing R₂] [Algebra k R₂] [CommRing R']
  [Algebra k R'] [CommRing R₂'] [Algebra k R₂'] [CommRing S] [Algebra k S] [AddCommGroup V]
  [Module R V] [AddCommGroup V₂] [Module R₂ V₂]
  {ι : R →ₐ[k] R'} {p : R' →ₐ[k] R} {z : V →+ R'}
  {ι₂ : R₂ →ₐ[k] R₂'} {p₂ : R₂' →ₐ[k] R₂} {z₂ : V₂ →+ R₂'}
  {γ : R →ₐ[k] R₂} {g : R' →ₐ[k] R₂'}
  {T : AffineTorsor k H (R ⊗[k] S)} {T₂ : AffineTorsor k H (R₂ ⊗[k] S)}
  {E : AffineTorsor k H (R' ⊗[k] S)} {E₂ : AffineTorsor k H (R₂' ⊗[k] S)}
  {q : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E T}
  {q₂ : AffineTorsor.Hom (Algebra.TensorProduct.map p₂ (AlgHom.id k S)) E₂ T₂}
  {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {D : Derivation k S S} {δ : Derivation k T.A T.A} {δ₂ : Derivation k T₂.A T₂.A}
  {δE : Derivation k E.A E.A} {δE₂ : Derivation k E₂.A E₂.A}

/-- **Rows that correspond along a map of parameters give a map of lifts** over a map of
extensions. -/
theorem IsRowOfLift.exists_hom_semilinear {hz : IsSplitExtension ι p z}
    {hz₂ : IsSplitExtension ι₂ p₂ z₂} (hι : ∀ r, g (ι r) = ι₂ (γ r))
    (hp : ∀ r, p₂ (g r) = γ (p r)) (f : V → V₂) (hg : ∀ v, g (z v) = z₂ (f v))
    (F : AffineTorsor.Hom (Algebra.TensorProduct.map γ (AlgHom.id k S)) T T₂)
    (hF : F.IsRestriction 1 δ δ₂) (hE : E.IsConnectionOver (baseDerivation R' D) δE)
    (hE₂ : E₂.IsConnectionOver (baseDerivation R₂' D) δE₂)
    {v : T.rows (fun i l ↦ antipode k (d l i))} {a : V}
    (h : IsRowOfLift hz q hb δ δE (v ⊗ₜ a))
    (h₂ : IsRowOfLift hz₂ q₂ hb δ₂ δE₂ (F.mapRows v ⊗ₜ f a)) :
    ∃ φ : AffineTorsor.Hom (Algebra.TensorProduct.map g (AlgHom.id k S)) E E₂,
      (∀ x, q₂.toAlgHom (φ.toAlgHom x) = F.toAlgHom (q.toAlgHom x)) ∧
        φ.IsRestriction 1 δE δE₂ := by
  obtain ⟨c, hqc, hc⟩ := h
  obtain ⟨c₂, hqc₂, hc₂⟩ := h₂
  have hmap : ∀ x, ((Algebra.TensorProduct.map ι₂ (AlgHom.id k S)).comp
      (Algebra.TensorProduct.map γ (AlgHom.id k S))) x =
        Algebra.TensorProduct.map g (AlgHom.id k S)
          (Algebra.TensorProduct.map ι (AlgHom.id k S) x) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r s => simp [hι]
  have hmap' : ∀ x, Algebra.TensorProduct.map p₂ (AlgHom.id k S)
      (Algebra.TensorProduct.map g (AlgHom.id k S) x) = Algebra.TensorProduct.map γ
        (AlgHom.id k S) (Algebra.TensorProduct.map p (AlgHom.id k S) x) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r s => simp [hp]
  let c₂F := c₂.comp F (χ := (Algebra.TensorProduct.map ι₂ (AlgHom.id k S)).comp
    (Algebra.TensorProduct.map γ (AlgHom.id k S))) fun _ ↦ rfl
  let φ := c.extend hmap c₂F
  have hφ : ∀ x, φ.toAlgHom (c.toAlgHom x) = c₂.toAlgHom (F.toAlgHom x) := c.extend_apply _ _
  have hrow : φ.mapRows (splitRows hz c (v ⊗ₜ a)) = splitRows hz₂ c₂ (F.mapRows v ⊗ₜ f a) := by
    rw [splitRows_tmul, φ.mapRows_smul, splitRows_tmul, Algebra.TensorProduct.map_tmul, hg,
      map_one]
    exact congrArg (_ • ·) (Subtype.ext (funext fun i ↦ hφ _))
  have hgen : ∀ x, δE₂ (c₂.toAlgHom (F.toAlgHom x)) = φ.toAlgHom (δE (c.toAlgHom x)) := fun x ↦ by
    have e := hc x
    have e₂ := hc₂ (F.toAlgHom x)
    rw [Derivation.sub_apply, map_one, one_mul, sub_eq_iff_eq_add] at e e₂
    rw [e₂, e, map_add, φ.apply_rowDerivation, hrow, hφ, hφ, hF x, map_one, one_mul]
  refine ⟨φ, fun x ↦ ?_, fun x ↦ ?_⟩
  · induction x using c.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x y =>
      rw [map_mul, map_mul, map_mul, map_mul, φ.map_algebraMap, q₂.map_algebraMap,
        q.map_algebraMap, F.map_algebraMap, hφ, hqc, hqc₂, hmap']
  · rw [map_one, one_mul]
    induction x using c.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x y =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, φ.map_algebraMap, hφ, hgen,
        hE.apply_algebraMap, hE₂.apply_algebraMap, baseDerivation_map, one_mul]

end Lifts

/-- The paste of four squares of arrows with the square of their sources. -/
theorem comp_eq_of_squares {C : Type*} [Category C] {X Y Z W M N L K : C} {p : X ⟶ Y}
    {h : Y ⟶ Z} {e : W ⟶ Z} {q : X ⟶ W} {p' : M ⟶ N} {m : N ⟶ Y} {F : M ⟶ X} {h' : N ⟶ L}
    {e' : K ⟶ L} {q' : M ⟶ K} {g : K ⟶ W} {t : L ⟶ Z} (hq' : q' ≫ e' = p' ≫ h')
    (hpt : g ≫ e = e' ≫ t) (hFm : F ≫ p = p' ≫ m) (hq : q ≫ e = p ≫ h)
    (hG : q' ≫ g = F ≫ q) : p' ≫ h' ≫ t = p' ≫ m ≫ h := by
  rw [← Category.assoc, ← hq', Category.assoc, ← hpt, reassoc_of% hG, hq, reassoc_of% hFm]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} [IsIso j]
  [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S]
  {D : Derivation k S S} (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  {A A' : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {r' : AffineRestriction A'.toBunPoint.torsor (prodChart j A'.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}
  [Algebra.FiniteType k H] {n : ℕ} {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (m : A ⟶ A')
  {x : SystemDeformation A} {x' : SystemDeformation A'}
  (f : x.module ⟶ (scalarsAlong m.toBunHom.map).obj x'.module)
include hD

/-- **A semilinear map that takes the row of a deformation to that of another gives a map of
them** over the map of extensions, commuting with the morphism of bundles. -/
theorem Internal.IsRowDeformation.exists_hom_semilinearExtension
    (F : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S))
      r.torsor r'.torsor)
    (hFm : algHomEquivSpec F.toAlgHom ≫ r.point = r'.point ≫ m.toBunHom.torsor.hom)
    (hF : F.IsRestriction 1 δ δ') {v : r.torsor.rows (fun i l ↦ antipode k (d l i))} {a : x.module}
    (h : IsRowDeformation D r δ hb x (v ⊗ₜ a))
    (h' : IsRowDeformation D r' δ' hb x' (F.mapRows v ⊗ₜ (f.hom a : x'.module))) :
    ∃ t : x.obj ⟶ x'.obj,
      (LocalSystemPoint.toAlgebra U _).IsHomLift (semilinearExtension f) t ∧
        t ≫ x'.hom = x.hom ≫ m := by
  obtain ⟨E, δE, q, hE, hxE, hq, ht⟩ := h
  obtain ⟨E', δE', q', hE', hxE', hq', ht'⟩ := h'
  let ψ : x.obj.toBunPoint.algebra ⟶ x'.obj.toBunPoint.algebra :=
    eqToHom (ObjectDeformation.obj_algebra x) ≫ semilinearExtension f ≫
      eqToHom (ObjectDeformation.obj_algebra x').symm
  have hι : ∀ c, ψ.hom (deformationIncl x c) = deformationIncl x' (m.toBunHom.map.hom c) :=
    fun c ↦ (congrArg (fun e ↦ (eqToHom (ObjectDeformation.obj_algebra x').symm).hom
      ((semilinearExtension f).hom e))
      (hom_eqToHom_symm_apply (ObjectDeformation.obj_algebra x) _)).trans
      (congrArg _ ((semilinearExtension_apply f _).trans (Prod.ext rfl (map_zero f.hom))))
  let f' : x.module → x'.module := fun c ↦ f.hom c
  have hg : ∀ c, ψ.hom (deformationInr x c) = deformationInr x' (f' c) := fun c ↦
    (congrArg (fun e ↦ (eqToHom (ObjectDeformation.obj_algebra x').symm).hom
      ((semilinearExtension f).hom e))
      (hom_eqToHom_symm_apply (ObjectDeformation.obj_algebra x) _)).trans
      (congrArg _ ((semilinearExtension_apply f _).trans
        (Prod.ext (map_zero m.toBunHom.map.hom) rfl)))
  have hp : ∀ c, deformationRetr x' (ψ.hom c) = m.toBunHom.map.hom (deformationRetr x c) :=
    fun c ↦ by
    obtain ⟨w, hw⟩ := (isSplitExtension_deformation x).exists_eq c
    rw [hw, map_add, map_add, map_add, hι, hg, (isSplitExtension_deformation x').retract,
      (isSplitExtension_deformation x').map_zero, (isSplitExtension_deformation x).retract,
      (isSplitExtension_deformation x).map_zero, add_zero, add_zero]
  obtain ⟨G, hG, hGr⟩ := ht.exists_hom_semilinear hb hι hp f' hg F hF
    hE hE' ht'
  obtain ⟨t, ht₁, hpt⟩ := exists_hom_of_isRestriction hD hxE hE' hxE' ψ G hGr
  refine ⟨t, IsHomLift.of_fac' _ _ _ (ObjectDeformation.obj_algebra x)
    (ObjectDeformation.obj_algebra x') ht₁, localSystem_hom_ext (j := j) r' ?_ ?_⟩
  · show t.toBunHom.map ≫ x'.hom.toBunHom.map = x.hom.toBunHom.map ≫ m.toBunHom.map
    refine CommAlgCat.hom_ext (AlgHom.ext fun c ↦ ?_)
    rw [ht₁]
    exact hp c
  · show r'.point ≫ x'.hom.toBunHom.torsor.hom ≫ t.toBunHom.torsor.hom =
      r'.point ≫ m.toBunHom.torsor.hom ≫ x.hom.toBunHom.torsor.hom
    exact comp_eq_of_squares hq' hpt hFm hq
      (((algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext hG))).trans
        (algHomEquivSpec_comp _ _))

end LanglandsSpectral

end
