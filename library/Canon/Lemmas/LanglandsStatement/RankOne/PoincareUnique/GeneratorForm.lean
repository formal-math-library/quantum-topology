import Canon.Lemmas.ClassicalLanglands.DModule.HorizontalSection
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.FrameCoefficients

/-!
# The logarithmic derivative of the image of a generator

Let the D-module `N` on a smooth group scheme `G` be free over the functions on a section `τ`
which the invariant vector fields `Fᵢ` multiply by constants `cᵢ`. A map of D-modules over
`g : Z ⟶ G` from `N` to the functions on `Z` sends `τ` to a function `w` with
`P w = (∑ cᵢ bᵢ) w` for every vector field `P`, where `bᵢ` are the coefficients of `P` in the frame.

## Main results

* `ClassicalLanglands.vectorField_app_generator`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open CartesianMonoidalCategory MonObj

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {G : Over (Spec (CommRingCat.of k))}
  {N : SheafOfModules.{u} (differentialOperatorSheaf G)} {τ : sectionsModule G N ⊤}
  (hτ : ∀ U : G.left.Opens, Function.Bijective (multiples τ U))

include hτ in
/-- The functions by which the coordinate fields multiply a generator determine the function by
which a vector field multiplies it. -/
theorem sum_vectorField_coord_mul_eq {W : G.left.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (x : CoordinateSystem k Γ(G.left, W) (Fin n)) {a : Fin n → Γ(G.left, W)}
    (ha : ∀ l, mulOn G W (a l) • restrictModule G N (le_top : W ≤ ⊤) τ =
      (differentialFrameOn G hW x).op l • restrictModule G N (le_top : W ≤ ⊤) τ)
    {v : differentialOperatorsOn G W} (hv : IsVectorField v) {c : Γ(G.left, W)}
    (hc : v • restrictModule G N (le_top : W ≤ ⊤) τ =
      mulOn G W c • restrictModule G N (le_top : W ≤ ⊤) τ) :
    ∑ l, v.1 ⟨W, le_rfl⟩ (x.coord l) * a l = c := by
  refine (hτ W).1 (Eq.trans ?_ hc)
  rw [map_sum]
  conv_rhs => rw [vectorField_eq_sum hW x le_rfl hv, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (congrArg (· • restrictModule G N (le_top : W ≤ ⊤) τ) (map_mul (mulOn G W) _ _)).trans ?_
  refine (mul_smul _ _ _).trans ?_
  rw [ha l, restrictSections_self]
  exact (mul_smul _ _ _).symm

variable {Z : Over (Spec (CommRingCat.of k))} {g : Z ⟶ G}

/-- The derivative of the image of a generator in coordinates of the target. -/
theorem vectorField_app_coord (φ : DModuleMap g N (structureModule Z)) {w : Γ(Z.left, ⊤)}
    (hw : φ.app ⊤ τ = w) {W : G.left.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (x : CoordinateSystem k Γ(G.left, W) (Fin n)) {a : Fin n → Γ(G.left, W)}
    (ha : ∀ l, mulOn G W (a l) • restrictModule G N (le_top : W ≤ ⊤) τ =
      (differentialFrameOn G hW x).op l • restrictModule G N (le_top : W ≤ ⊤) τ)
    {V : Z.left.Opens} (h : V ≤ g.left ⁻¹ᵁ W) {v : differentialOperatorsOn Z V}
    (hv : IsVectorField v) :
    v.1 ⟨V, le_rfl⟩ (restrictSections Z le_top w) =
      (∑ l, v.1 ⟨V, le_rfl⟩ (pullbackSections g h (x.coord l)) * pullbackSections g h (a l)) *
        restrictSections Z le_top w := by
  let m : DSections N W := restrictModule G N (le_top : W ≤ ⊤) τ
  have hr : restrictDSection (structureModule Z) h (φ.app W m) =
      restrictSections Z (le_top : V ≤ ⊤) w := by
    refine (congrArg (restrictDSection (structureModule Z) h) (φ.app_restrict le_top τ)).trans ?_
    rw [hw]
    exact restrictSections_restrictSections Z _ h w
  refine (congrArg (v.1 ⟨V, le_rfl⟩) hr).symm.trans
    ((φ.operatorSMul_restrict_app g hW x h hv m).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show operatorSMul N ((differentialFrameOn G hW x).op l) m = functionSMul N (a l) m from
    (ha l).symm, φ.app_smul]
  refine (congrArg₂ (· * ·) (restrictSections_self Z V _)
    ((map_mul (restrictSections Z h) _ _).trans (congrArg₂ (· * ·) ?_ hr))).trans
      (mul_assoc _ _ _).symm
  rw [restrictSections_self, Scheme.Hom.app_eq_appLE]
  exact restrict_pullbackSections g le_rfl h (a l)

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k] [IsScalarTower k B₀ k] {n : ℕ}
  (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k])) [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1)

private theorem sum_sum_mul_map {A B I J : Type*} [CommRing A] [CommRing B] [Fintype I] [Fintype J]
    (π : A →+* B) {f : I → B} {E : J → I → A} {a : J → A} {c : I → A}
    (h : ∀ i, ∑ l, E l i * a l = c i) :
    ∑ l, (∑ i, f i * π (E l i)) * π (a l) = ∑ i, π (c i) * f i := by
  simp only [Finset.sum_mul, ← h, map_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

include hτ in
/-- **The logarithmic derivative of the image of a generator.** -/
theorem vectorField_app_generator [Smooth G.hom] (φ : DModuleMap g N (structureModule Z))
    {w : Γ(Z.left, ⊤)} (hw : φ.app ⊤ τ = w) {c : Fin n → k}
    (hc : ∀ i : Fin n, ((cotangentFrame b j₀ h₀).field i).1 • τ =
      mulOn G ⊤ (algebraMap k Γ(G.left, ⊤) (c i)) • τ)
    {V : Z.left.Opens} (P : vectorFields Z V) :
    P.1.1 ⟨V, le_rfl⟩ (restrictSections Z le_top w) =
      (∑ i, algebraMap k Γ(Z.left, V) (c i) * frameCoeff b j₀ h₀ g P i) *
        restrictSections Z le_top w := by
  refine sections_ext_nhds Z fun z hz => ?_
  obtain ⟨W, hzW, hW, d, ⟨x⟩⟩ := exists_isAffineOpen_coordinateSystem (X := G) (g.left z)
  let V' : Z.left.Opens := V ⊓ g.left ⁻¹ᵁ W
  have h₁ : V' ≤ V := inf_le_left
  have h₂ : V' ≤ g.left ⁻¹ᵁ W := inf_le_right
  refine ⟨V', h₁, ⟨hz, hzW⟩, ?_⟩
  choose a ha using fun l => (hτ W).2 ((differentialFrameOn G hW x).op l •
    restrictModule G N (le_top : W ≤ ⊤) τ)
  have hc' : ∀ i : Fin n, ∑ l, ((cotangentFrame b j₀ h₀).field i).1.1 ⟨W, le_top⟩ (x.coord l) *
      a l = algebraMap k Γ(G.left, W) (c i) := fun i =>
    sum_vectorField_coord_mul_eq hτ hW x ha
      (v := restrictOperators G (le_top : W ≤ ⊤) ((cotangentFrame b j₀ h₀).field i).1)
      (fun T => ((cotangentFrame b j₀ h₀).field i).2 ⟨T.1, le_top⟩) (by
        rw [← restrictModule_smul, hc i, restrictModule_smul, restrictOperators_mulOn,
          AlgHom.commutes])
  have hP : ∀ l, P.1.1 ⟨V', h₁⟩ (pullbackSections g h₂ (x.coord l)) =
      ∑ i, restrictSections Z h₁ (frameCoeff b j₀ h₀ g P i) *
        pullbackSections g h₂ (((cotangentFrame b j₀ h₀).field i).1.1 ⟨W, le_top⟩ (x.coord l)) :=
    fun l => isFrameDifferential_frameCoeff b j₀ h₀ g P W V' h₁ h₂ (x.coord l)
  have key := vectorField_app_coord φ hw hW x ha h₂ (v := restrictOperators Z h₁ P.1)
    fun T => P.2 ⟨T.1, T.2.trans h₁⟩
  rw [map_mul, P.1.2.1 ⟨V, le_rfl⟩ ⟨V', h₁⟩ h₁, restrictSections_restrictSections]
  refine key.trans (congrArg (· * _) ?_)
  refine (Finset.sum_congr rfl fun l _ => congrArg (· * _) (hP l)).trans
    ((sum_sum_mul_map (pullbackSections g h₂).toRingHom hc').trans ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, AlgHom.commutes]
  exact congrArg (· * _) (AlgHom.commutes (pullbackSections g h₂) (c i))

end ClassicalLanglands
