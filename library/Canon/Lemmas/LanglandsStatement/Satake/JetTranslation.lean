import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.Lemmas.LanglandsStatement.Satake.JetSpaceSmooth

/-!
# Translations of the lattice ambient by jets

A rational point of the scheme of jets gives an automorphism of the ambient, the action at that
point, which carries the point of a loop to that of an arc with this jet times the loop. A module
equivariant for the jets is fixed by it, so the extensions with supports in a set and in its
translate agree. The points of a Schubert cell are the translates of the point of `t^l`.

## Main definitions

* `MatrixRealisation.jetTranslation`: the automorphism of a jet.
* `MatrixRealisation.familyAction`, `MatrixRealisation.familySlice`: the map of a family of
  matrices over an algebra, and the ambient at a rational point of the algebra.
* `MatrixRealisation.jetSlice`: the ambient at a jet, in the ambient over all jets.

## Main results

* `MatrixRealisation.nonempty_iso_transport_jetTranslation`.
* `MatrixRealisation.nonempty_extEquiv_jetTranslation`.
* `MatrixRealisation.jetTranslation_loopClosedPoint`.
* `MatrixRealisation.exists_jetTranslation_of_mem_schubertPoints`.
-/

universe u

noncomputable section

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsStatement

section Subspace

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u} [Fintype ι]

/-- Any frame of a subspace gives its point. -/
theorem subspacePoint_left_eq (W : Submodule K (ι → K))
    (h : Module.finrank K W < Fintype.card ι + 1) {d : Fin (Fintype.card ι + 1)}
    (hd : Module.finrank K W = d) (M : Matrix (Fin d) ι K) (J : Fin d → ι)
    (hJ : IsUnit (M.submatrix id J).det) (hM : Submodule.span K (Set.range M.row) = W) :
    (MatrixRealisation.subspacePoint (k := k) W h).left =
      Grassmannian.chartPoint (k := k) M J hJ ≫ latticeFactorι k ι d := by
  obtain rfl : d = ⟨_, h⟩ := Fin.ext hd.symm
  unfold MatrixRealisation.subspacePoint latticeFactorι
  exact congrArg (fun c => c ≫ Sigma.ι (fun d : Fin (Fintype.card ι + 1) =>
      (grassmannianScheme k ι d).left) ⟨_, h⟩)
    (Grassmannian.chartPoint_eq_of_span_eq (k := k)
      (Grassmannian.exists_frame W).choose_spec.choose_spec.1 hJ
      ((Grassmannian.exists_frame W).choose_spec.choose_spec.2.trans hM.symm))

/-- An invertible matrix carries the point of a subspace to that of its image. -/
theorem subspacePoint_latticeFactorMap [DecidableEq ι] {W W' : Submodule k (ι → k)}
    (h : Module.finrank k W < Fintype.card ι + 1) (h' : Module.finrank k W' < Fintype.card ι + 1)
    (C : Matrix ι ι k) (hC : ∃ D, C * D = 1) (hW : W' = W.map C.vecMulLinear) :
    (MatrixRealisation.subspacePoint (k := k) W h).left ≫
        (latticeFactorMap (RingHom.id k) C hC).left =
      (MatrixRealisation.subspacePoint (k := k) W' h').left := by
  obtain ⟨M, J, hJ, hM⟩ := Grassmannian.exists_frame W
  let d : Fin (Fintype.card ι + 1) := ⟨Module.finrank k W, h⟩
  obtain ⟨D, hD⟩ := hC
  have hinj : Function.Injective C.vecMulLinear := fun v w hvw => by
    have := congrArg (fun x => Matrix.vecMul x D) hvw
    simpa [Matrix.vecMul_vecMul, hD] using this
  have hrow : Set.range (M * C).row = C.vecMulLinear '' Set.range M.row := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => rfl)
  have hspan : Submodule.span k (Set.range (M * C).row) = W' := by
    rw [hrow, Submodule.span_image, hM, hW]
  have hfin : Module.finrank k W' = Module.finrank k W := by
    rw [hW, ← LinearEquiv.finrank_eq (W.equivMapOfInjective _ hinj)]
  obtain ⟨J', hJ'⟩ := Grassmannian.exists_minor_isUnit (M := M * C)
    ((linearIndependent_iff_card_eq_finrank_span).2 (by
      rw [Fintype.card_fin]
      exact ((congrArg (fun S : Submodule k (ι → k) => Module.finrank k S) hspan).trans hfin).symm))
  rw [subspacePoint_left_eq W h (d := d) rfl M J hJ hM,
    subspacePoint_left_eq W' h' (d := d) hfin (M * C) J' hJ' hspan]
  have hmap : C.map (algebraMap k k) = C := Matrix.ext fun _ _ => rfl
  exact (chartPoint_latticeFactorMap (φ := RingHom.id k) rfl C ⟨D, hD⟩ d M J J' hJ
    (by rwa [hmap])).trans (by congr 2)

end Subspace

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

variable (φ : JetAlgebra k H (2 * N) →ₐ[k] k)

/-- The matrices of a jet. -/
abbrev jetValue (j : Fin ρ.count) : Matrix (ρ.Slots j N) (ρ.Slots j N) k :=
  (ρ.jetMatrix j N).map φ

/-- An inverse of the matrices of a jet. -/
def jetValueInverse (j : Fin ρ.count) : Matrix (ρ.Slots j N) (ρ.Slots j N) k :=
  (ρ.jetMatrix_rightInverse j N).choose.map φ

theorem jetValue_mul_inverse (j : Fin ρ.count) :
    ρ.jetValue N φ j * ρ.jetValueInverse N φ j = 1 := by
  rw [jetValue, jetValueInverse, ← Matrix.map_mul, (ρ.jetMatrix_rightInverse j N).choose_spec,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem jetValueInverse_mul (j : Fin ρ.count) :
    ρ.jetValueInverse N φ j * ρ.jetValue N φ j = 1 :=
  mul_eq_one_comm.1 (ρ.jetValue_mul_inverse N φ j)

/-- A family of invertible matrices over the ground field moves the ambient. -/
def linearTranslation (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) k)
    (hC : ∀ j, ∃ D, C j * D = 1) : ρ.latticeAmbient N k ⟶ ρ.latticeAmbient N k :=
  Over.homMk (ρ.ambientMap N (RingHom.id k) C hC) (by
    rw [ambientMap_hom, show CommRingCat.ofHom (RingHom.id k) = 𝟙 _ from rfl, Spec.map_id,
      Category.comp_id])

theorem linearTranslation_comp_eq_id {C D : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) k}
    (hC : ∀ j, ∃ E, C j * E = 1) (hD : ∀ j, ∃ E, D j * E = 1) (h : ∀ j, D j * C j = 1) :
    ρ.linearTranslation N D hD ≫ ρ.linearTranslation N C hC = 𝟙 _ := by
  have hm : ∀ j, D j * (C j).map (RingHom.id k) = 1 := fun j => by
    rw [show (C j).map (RingHom.id k) = C j from Matrix.ext fun _ _ => rfl, h j]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.id_left]
  change ρ.ambientMap N (RingHom.id k) D hD ≫ ρ.ambientMap N (RingHom.id k) C hC = _
  rw [ambientMap_comp ρ N _ _ _ _ _ _ fun j => ⟨1, by rw [hm j, mul_one]⟩]
  exact (ρ.ambientMap_congr N rfl (funext hm) _ fun j => ⟨1, mul_one 1⟩).trans
    (ρ.ambientMap_one N fun j => ⟨1, mul_one 1⟩)

/-- The automorphism of the ambient given by a rational jet: the action at that point. -/
def jetTranslation : ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k where
  hom := ρ.linearTranslation N (ρ.jetValue N φ) fun j => ⟨_, ρ.jetValue_mul_inverse N φ j⟩
  inv := ρ.linearTranslation N (ρ.jetValueInverse N φ) fun j => ⟨_, ρ.jetValueInverse_mul N φ j⟩
  hom_inv_id := ρ.linearTranslation_comp_eq_id N _ _ fun j => ρ.jetValue_mul_inverse N φ j
  inv_hom_id := ρ.linearTranslation_comp_eq_id N _ _ fun j => ρ.jetValueInverse_mul N φ j

section Family

variable {K' : Type u} [CommRing K'] [Algebra k K']

/-- The map of a family of invertible matrices over a `k`-algebra, over `k`. -/
def familyAction (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K') (hC : ∀ j, ∃ D, C j * D = 1) :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K')))).obj (ρ.latticeAmbient N K') ⟶
      ρ.latticeAmbient N k :=
  Pi.lift fun j => (Over.map _).map (Pi.π _ j) ≫ latticeFactorMap _ (C j) (hC j)

/-- The ambient at a rational point of an algebra, inside the ambient over the algebra. -/
def familySlice (ε : K' →ₐ[k] k) : ρ.latticeAmbient N k ⟶
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K')))).obj (ρ.latticeAmbient N K') :=
  Over.homMk (ρ.ambientMap N ε.toRingHom (fun _ => 1) fun _ => ⟨1, one_mul 1⟩) (by
    rw [Over.map_obj_hom, ← Category.assoc, ambientMap_hom, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, show ε.toRingHom.comp (algebraMap k K') = RingHom.id k from
        ε.comp_algebraMap]
    exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _))

/-- A family at a rational point is invertible. -/
theorem map_rightInverse {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K'}
    (hC : ∀ j, ∃ D, C j * D = 1) (ε : K' →ₐ[k] k) (j : Fin ρ.count) :
    ∃ D, (C j).map ε * D = 1 := by
  obtain ⟨D, hD⟩ := hC j
  exact ⟨D.map ε, by rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- The slice is a section of the projection. -/
theorem familySlice_projection (ε : K' →ₐ[k] k) :
    ρ.familySlice N ε ≫ ρ.ambientProjection N K' = 𝟙 _ := by
  have hone : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k) *
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K').map ε.toRingHom = 1 :=
    fun j => by rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.id_left, ambientProjection_left_eq_ambientMap]
  change ρ.ambientMap N ε.toRingHom (fun _ => 1) _ ≫ _ = _
  rw [ambientMap_comp ρ N _ _ _ _ _ _ fun j => ⟨1, by rw [hone j, mul_one]⟩]
  exact (ρ.ambientMap_congr N ε.comp_algebraMap (funext hone) _ fun j => ⟨1, mul_one 1⟩).trans
    (ρ.ambientMap_one N fun j => ⟨1, mul_one 1⟩)

/-- On the slice a family acts as its matrices at the point. -/
theorem familySlice_action (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K')
    (hC : ∀ j, ∃ D, C j * D = 1) (ε : K' →ₐ[k] k) :
    ρ.familySlice N ε ≫ ρ.familyAction N C hC =
      ρ.linearTranslation N (fun j => (C j).map ε) (ρ.map_rightInverse N hC ε) := by
  have h : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k) *
      (C j).map ε.toRingHom = (C j).map ε := fun j => one_mul _
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left]
  change ρ.ambientMap N ε.toRingHom (fun _ => 1) _ ≫ ρ.ambientMap N (algebraMap k K') C hC = _
  rw [ambientMap_comp ρ N _ _ _ _ _ _ fun j =>
      ⟨_, (congrArg (· * _) (h j)).trans (ρ.map_rightInverse N hC ε j).choose_spec⟩]
  exact ρ.ambientMap_congr N ε.comp_algebraMap (funext h) _ _

end Family

/-- The ambient at a rational jet, inside the ambient over all jets. -/
def jetSlice : ρ.latticeAmbient N k ⟶
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))).obj
      (ρ.latticeAmbient N (JetAlgebra k H (2 * N))) :=
  ρ.familySlice N φ

/-- The slice is a section of the projection. -/
theorem jetSlice_projection :
    ρ.jetSlice N φ ≫ ρ.ambientProjection N (JetAlgebra k H (2 * N)) = 𝟙 _ :=
  ρ.familySlice_projection N φ

/-- On the slice the action is the automorphism of the jet. -/
theorem jetSlice_action : ρ.jetSlice N φ ≫ ρ.ambientAction N = (ρ.jetTranslation N φ).hom :=
  ρ.familySlice_action N (fun j => ρ.jetMatrix j N) (fun j => ρ.jetMatrix_rightInverse j N) φ

/-- The slice is closed. -/
theorem isClosedImmersion_jetSlice : IsClosedImmersion (ρ.jetSlice N φ).left := by
  let p := ρ.ambientProjection N (JetAlgebra k H (2 * N))
  have hsep : IsSeparated (p.left ≫ (ρ.latticeAmbient N k).hom) := by
    rw [Over.w p, Over.map_obj_hom]
    infer_instance
  have : IsSeparated p.left := IsSeparated.of_comp p.left (ρ.latticeAmbient N k).hom
  have : IsClosedImmersion ((ρ.jetSlice N φ).left ≫ p.left) := by
    rw [← Over.comp_left, jetSlice_projection, Over.id_left]
    infer_instance
  exact IsClosedImmersion.of_comp _ p.left

section Equivariant

variable [CharZero k] [Algebra.Smooth k H]
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- An equivariant module is fixed by the translations. -/
theorem nonempty_iso_transport_jetTranslation
    (hM : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M)
    (hqc : isQuasicoherentDModule (ρ.latticeAmbient N k) M) :
    Nonempty (M ≅ (transportModules (ρ.jetTranslation N φ)).obj M) := by
  have : ((forgetAction (ρ.latticeAmbient N k)).obj M).IsQuasicoherent := hqc
  have := ρ.smooth_latticeAmbient_jets N
  have := ρ.isClosedImmersion_jetSlice N φ
  exact nonempty_iso_transportModules_of_isInvariantAlong (ρ.jetTranslation N φ)
    (ρ.jetSlice_projection N φ) (ρ.jetSlice_action N φ) hM

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))]

/-- An equivariant module has the same extensions by `O` with supports in a set and in the
preimage of the set under a translation. -/
theorem nonempty_extEquiv_jetTranslation
    (hM : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M)
    (hqc : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    {Z' Z : Set (ρ.latticeAmbient N k).left} (hZ' : IsLocallyClosed Z') (hZ : IsLocallyClosed Z)
    (h : Z' = (ρ.jetTranslation N φ).hom.left ⁻¹' Z) (q : ℕ) :
    Nonempty (Ext.{u} ((extendByZero hZ).obj M) (structureModule (ρ.latticeAmbient N k)) q ≃ₗ[k]
      Ext.{u} ((extendByZero hZ').obj M) (structureModule (ρ.latticeAmbient N k)) q) := by
  obtain ⟨i⟩ := ρ.nonempty_iso_transport_jetTranslation N φ hM hqc
  let i' := (extendByZero hZ).mapIso i
  exact ⟨LinearEquiv.ofLinearMap
      (Ext.precompOfLinear (Ext.mk₀ i'.inv) k _ (zero_add q))
      (Ext.precompOfLinear (Ext.mk₀ i'.hom) k _ (zero_add q))
      (LinearMap.ext fun x => by simp [Ext.mk₀_comp_mk₀_assoc])
      (LinearMap.ext fun x => by simp [Ext.mk₀_comp_mk₀_assoc]) ≪≫ₗ
    (Semipurity.transportLocalExtEquiv (ρ.jetTranslation N φ) M hZ' hZ h q)⟩

end Equivariant

/-- Loops with the same windows give the same point. -/
theorem loopPoint_congr {x y : LoopGroup k H k} (h : ∀ j, ρ.window N x j = ρ.window N y j) :
    ρ.loopPoint N x = ρ.loopPoint N y := by
  refine congrArg Pi.lift (funext fun j => ?_)
  congr 1
  exact h j

/-- The translation by the jet of an arc is left multiplication by the arc on points of loops. -/
theorem loopPoint_jetTranslation (h : ArcGroup k H k) {x : LoopGroup k H k}
    (hx : ∀ j, ρ.HasNoPolesBelow N j x) :
    ρ.loopPoint N x ≫ (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom =
      ρ.loopPoint N (ArcGroup.toLoopGroup k H k h * x) := by
  refine Over.OverMorphism.ext (ρ.ambient_hom_ext N ?_ fun j => ?_)
  · rw [Over.w, Over.w]
  · rw [Over.comp_left, Category.assoc]
    refine (congrArg ((ρ.loopPoint N x).left ≫ ·) (ρ.ambientMap_factor N _ _ _ j)).trans ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (over_pi_lift_left _ j)).trans ?_
    exact (subspacePoint_latticeFactorMap _ _ _ _ (ρ.window_arc_mul N j (hx j) h)).trans
      (over_pi_lift_left (fun i => subspacePoint
        (ρ.window N (ArcGroup.toLoopGroup k H k h * x) i) (ρ.finrank_window_lt N _ i)) j).symm

/-- The translation by the jet of an arc on closed points. -/
theorem jetTranslation_loopClosedPoint (h : ArcGroup k H k) {x : LoopGroup k H k}
    (hx : ∀ j, ρ.HasNoPolesBelow N j x) :
    (ρ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left (ρ.loopClosedPoint N x) =
      ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * x) := by
  rw [loopClosedPoint, loopClosedPoint, ← ρ.loopPoint_jetTranslation N h hx]
  rfl

/-- Every point of a Schubert cell is a translate of the point of `t^l`, which then has that
level. -/
theorem exists_jetTranslation_of_mem_schubertPoints [IsAlgClosed k] {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) {l : X →+ ℤ}
    {y : (ρ.latticeAmbient N k).left} (hy : y ∈ ρ.schubertPoints P N l) :
    ρ.IsBounded N (P.loopPoint l) ∧ ∃ φ : JetAlgebra k H (2 * N) →ₐ[k] k,
      (ρ.jetTranslation N φ).hom.left (ρ.loopClosedPoint N (P.loopPoint l)) = y := by
  obtain ⟨g, ⟨hg, h, hh⟩, rfl⟩ := hy
  obtain ⟨h', hh'⟩ := loopQuotientPoint_ground_eq_iff.1 hh
  rw [eq_inv_mul_iff_mul_eq] at hh'
  have e : ArcGroup.toLoopGroup k H k h⁻¹ * g * ArcGroup.toLoopGroup k H k h'⁻¹ =
      P.loopPoint l := by
    rw [← hh', map_inv, map_inv]
    group
  have hl : ρ.IsBounded N (P.loopPoint l) := e ▸ hg.arc_mul_mul_arc h⁻¹ h'⁻¹
  have hl' : ∀ j, ρ.HasNoPolesBelow N j (P.loopPoint l) := fun j =>
    ((ρ.isBounded_iff N).1 hl j).1
  refine ⟨hl, ArcGroup.jetPoint h (2 * N), ?_⟩
  rw [ρ.jetTranslation_loopClosedPoint N h hl', ← hh', loopClosedPoint, loopClosedPoint,
    ρ.loopPoint_congr N fun j => (ρ.window_mul_arc N j ((hl' j).arc_mul h) h').symm]

end MatrixRealisation

end LanglandsStatement

end
