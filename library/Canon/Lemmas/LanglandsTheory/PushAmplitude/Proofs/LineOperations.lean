import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineScalars
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.LineAtlas
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineConservative
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineKernel
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.UnitObject
import Canon.Lemmas.LanglandsTheory.PushAmplitude.SpencerOfKernel

/-!
# The crystals on a line at a field point

Let `q` be the line over its de Rham prestack, `s` a point of the ground over a field, `Q` the
pullback of sheaves along `q` over `s`, `L` its left adjoint and `O` the structure sheaf of the
line there with the coordinate `t`.  Then every sheaf on the de Rham line over `s` is the cofibre
of an endomorphism of `L (Q X)`, by the counit, and the commutator with `t` is locally nilpotent
on the arrows from `O` to the shifts of `Q (L O)`.

## Main results

* `LanglandsTheory.exists_line_kernelTriangle`: the fibre of the commutator is `O`.
* `LanglandsTheory.exists_line_spencer_triangle`: the triangle.
* `LanglandsTheory.exists_line_iterate_eq_zero`: local nilpotence.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactLocalizing InfinityFoundations
open CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

/-- A triangle is carried to one on an isomorphic middle object. -/
theorem exists_triangle_of_map {C E : Type*} [Category* C] [Category* E] [Preadditive C]
    [Preadditive E] [HasZeroObject C] [HasZeroObject E] [HasShift C ℤ] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated C] [Pretriangulated E] (G : C ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    {A B : C} {η : A ⟶ B} {D : B ⟶ B} {δ : B ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk η D δ ∈ distTriang C) {N : E} (e : G.obj B ≅ N) {K : N ⟶ N}
    (h : G.map D ≫ e.hom = e.hom ≫ K) :
    ∃ (η' : G.obj A ⟶ N) (δ' : N ⟶ (G.obj A)⟦(1 : ℤ)⟧), Triangle.mk η' K δ' ∈ distTriang E := by
  refine ⟨G.map η ≫ e.hom, e.inv ≫ G.map δ ≫ (G.commShiftIso (1 : ℤ)).hom.app A,
    isomorphic_distinguished _ (G.map_distinguished _ hT) _
      (Triangle.isoMk _ _ (Iso.refl _) e.symm e.symm ?_ ?_ ?_)⟩
  · change (G.map η ≫ e.hom) ≫ e.inv = 𝟙 _ ≫ G.map η
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change K ≫ e.inv = e.inv ≫ G.map D
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change (e.inv ≫ G.map δ ≫ (G.commShiftIso (1 : ℤ)).hom.app A) ≫
      (shiftFunctor E (1 : ℤ)).map (𝟙 _) = e.inv ≫ G.map δ ≫ (G.commShiftIso (1 : ℤ)).hom.app A
    exact (congrArg ((e.inv ≫ G.map δ ≫ (G.commShiftIso (1 : ℤ)).hom.app A) ≫ ·)
      ((shiftFunctor E (1 : ℤ)).map_id (G.obj A))).trans (Category.comp_id _)

/-- An endomorphism under another one is carried along a base change of a universal arrow to the
image under the left adjoint. -/
theorem map_comm_of_baseChange {D₀ E₀ D E : Type*} [Category* D₀] [Category* E₀] [Category* D]
    [Category* E] {Q₀ : D₀ ⥤ E₀} {G : E₀ ⥤ E} {G' : D₀ ⥤ D} {Q : D ⥤ E} {L : E ⥤ D}
    (adj : L ⊣ Q) (sq : Q₀ ⋙ G = G' ⋙ Q) {M : E₀} {L₀ : D₀} {η : M ⟶ Q₀.obj L₀} {ℓ : L₀ ⟶ L₀}
    {τ : M ⟶ M} (hℓ : η ≫ Q₀.map ℓ = τ ≫ η)
    (hηs : Q.IsUniversalArrowTo (G.map η ≫ eqToHom (CategoryTheory.Functor.congr_obj sq L₀)))
    (θ₁ : G'.obj L₀ ≅ L.obj (G.obj M))
    (hθ₁ : (G.map η ≫ eqToHom (CategoryTheory.Functor.congr_obj sq L₀)) ≫ Q.map θ₁.hom =
      adj.unit.app (G.obj M)) :
    G.map (Q₀.map ℓ) ≫ eqToHom (CategoryTheory.Functor.congr_obj sq L₀) ≫ Q.map θ₁.hom =
      (eqToHom (CategoryTheory.Functor.congr_obj sq L₀) ≫ Q.map θ₁.hom) ≫
        Q.map (L.map (G.map τ)) := by
  have es := CategoryTheory.Functor.congr_hom sq ℓ
  simp only [Functor.comp_map] at es
  have ec' := congrArg G.map hℓ =≫ eqToHom (CategoryTheory.Functor.congr_obj sq L₀)
  rw [G.map_comp, G.map_comp, es] at ec'
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at ec'
  have hℓ' : G'.map ℓ ≫ θ₁.hom = θ₁.hom ≫ L.map (G.map τ) := by
    refine (hηs _).1 ?_
    dsimp only
    rw [Q.map_comp, Q.map_comp, ← Category.assoc _ (Q.map θ₁.hom), hθ₁, Category.assoc,
      reassoc_of% ec']
    rw [Category.assoc] at hθ₁
    rw [hθ₁]
    exact (adj.unit_naturality _).symm
  rw [es]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Q.map_comp,
    hℓ']

variable {k : Type u} [Field k] [CharZero k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]
  [∀ X : Prestack k, HasShift (qcohHo.obj (op X)) ℤ]
  [∀ X : Prestack k, Preadditive (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasZeroObject (qcohHo.obj (op X))]
  [∀ (X : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op X)) n).Additive]
  [∀ X : Prestack k, Pretriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasCoproducts.{u} (qcohHo.obj (op X))]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).CommShift ℤ]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).IsTriangulated]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ :=
      inferInstanceAs (HasShift (qcohHo.obj (op T)) ℤ)
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
    (ClassicalPrestack.affineLine k).deRham) (τ : (polynomialDGAlgebra k 1).1.zeroCycles)
  (hτX : τ.1 = MvPolynomial.X 0)
  (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
    LinePoints.pointAt (polynomialDGAlgebra k 1) τ)
  (hbij : Function.Bijective
    (Polynomial.aeval (LinePoints.residue (polynomialDGAlgebra k 1) τ) :
      Polynomial k →ₐ[k] LinePoints.residueRing (polynomialDGAlgebra k 1)))
  {r : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶ point k}
  (hr : q ≫ toPoint (ClassicalPrestack.affineLine k).deRham = r)
  {S : Prestack k} {s : S ⟶ point k} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {y : (dgPoints (pathReplacement s) : SSet.{u + 1}) _⦋0⦌}
  (hy : (dgPoints.algebra (pathReplacement s)).app _ y = algebraVertex R)
  (hyi : IsStronglyInitial y)
  {M : qcohHo.obj (op (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))))}
  (hM : HasUnitValue (a := Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
    (R := polynomialDGAlgebra k 1) rfl M)
  {τM : End M}
  (hτM : (valueFunctor (a := Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
      (R := polynomialDGAlgebra k 1) rfl).map τM =
    scalarEnd (CommDGAlgCat.toZeroHomology _ τ) _)
  {O : qcohHo.obj (op (Prestack.fibreProduct r s))}
  (h : (sheafPullback (fibreProduct.fst r s)).obj M = O)
  {L : qcohHo.obj (op (Prestack.fibreProduct r s)) ⥤
    qcohHo.obj (op (Prestack.fibreProduct (toPoint (ClassicalPrestack.affineLine k).deRham) s))}
  (adj : L ⊣ sheafPullback (fibreProduct.mapLeft (g := s) q hr))

include hψ hτX hq hbij hy hyi hM hτM adj in
/-- **The fibre of the commutator with the coordinate on the push of the structure sheaf.** -/
theorem exists_line_kernelTriangle :
    let Q := sheafPullback (fibreProduct.mapLeft (g := s) q hr)
    ∃ (K : End (Q.obj (L.obj O))) (η' : O ⟶ Q.obj (L.obj O))
      (δ : Q.obj (L.obj O) ⟶ O⟦(1 : ℤ)⟧),
      Triangle.mk η' K δ ∈ distTriang _ ∧
      (∀ (n : ℤ) (x : O⟦n⟧ ⟶ Q.obj (L.obj O)), ∃ m : ℕ, x ≫ (K ^ m : End _) = 0) ∧
      ∀ x : O ⟶ Q.obj (L.obj O), x ≫ (K : Q.obj (L.obj O) ⟶ _) =
        x ≫ Q.map (L.map (pullEnd (fibreProduct.fst r s) h τM)) -
          (pullEnd (fibreProduct.fst r s) h τM : O ⟶ O) ≫ x := by
  subst hr h
  intro Q
  have hT := isEquivalence_toAnimated (k := k)
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  let A := polynomialDGAlgebra k 1
  let V := Spec ((toAnimated k).app _ (algebraVertex A))
  let x₀ := Spec.dgIdentityPoint (algebraVertex A)
  have hxi : IsStronglyInitial x₀ :=
    isStronglyInitial_dgPoint_of_point hT V (InfinityCat.HomInitial.isStronglyInitial_identity _)
  let p := q ≫ toPoint (ClassicalPrestack.affineLine k).deRham
  obtain ⟨z, hz, hzi, ⟨ζ, hζ⟩, ε, hε⟩ :=
    exists_dgPoint_fibreProduct_point p s (A := A) (x := x₀) rfl hxi hy hyi
  let g := fibreProduct.fst p s
  let G := sheafPullback g
  let O' := G.obj M
  let c₀ : A.1.zeroHomology := CommDGAlgCat.toZeroHomology A.1 τ
  let c := zeroHomologyMap (CommDGAlgCat.tensorLeft A.1 R.1) c₀
  let θ := fun N => scalarAction hz hzi c N
  have hline := isUniversallyLeftAdjointable_lineToDeRham q τ hq hbij
  obtain ⟨L₀, η, hη, -⟩ := hline.exists_isKeptUniversal hT M
  obtain ⟨ℓ, hℓ⟩ := (hη L₀).2 (scalarAction rfl hxi c₀ M ≫ η)
  dsimp only at hℓ
  obtain ⟨⟨η', δ, hker⟩, hoss⟩ := exists_lineKernel hψ q τ hτX hq hbij hxi hM hη ℓ hℓ
  -- base change of the universal arrow
  have hdR : IsDiscreteLeftFibration (ClassicalPrestack.affineLine k).deRham.proj :=
    isDiscreteLeftFibration_functorDeRham (forget (CommAlgCat.{u} k))
  let m := fibreProduct.mapLeft (g := s) (f := p) q rfl
  let g' := fibreProduct.fst (toPoint (ClassicalPrestack.affineLine k).deRham) s
  have w : g ≫ q = m ≫ g' := (fibreProduct.mapLeft_fst q rfl).symm
  have hηs : IsKeptUniversal w η := (hline.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
    (hdR.leftFibrations_of_comp (Over.w q.hom) V.property)
    (fibreProduct.isPullback_fst_mapLeft q _ s) w hη
  let ηs : O' ⟶ Q.obj ((sheafPullback g').obj L₀) := G.map η ≫
    eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square w) L₀)
  obtain ⟨θ₁, hθ₁⟩ := GluedPair.exists_iso_of_isUniversalArrowTo (η := ηs) hηs
    (adj.isUniversalArrowTo_unit O') (𝟙 _)
  rw [Category.id_comp] at hθ₁
  let N := Q.obj (L.obj O')
  let e : G.obj ((sheafPullback q).obj L₀) ≅ N :=
    eqToIso (CategoryTheory.Functor.congr_obj (sheafPullback_square w) L₀) ≪≫ Q.mapIso θ₁
  -- the coordinate
  let t : O' ⟶ O' := pullEnd g (rfl : G.obj M = O') τM
  have ht : θ O' = t := scalarAction_eq hz hzi (valueFunctor_map_pullEnd rfl hζ hM τ hτM)
  have hM' : scalarAction rfl hxi c₀ M = τM := scalarAction_eq rfl hxi hτM
  have hGM : G.map τM = t := by simp [t, G, pullEnd]
  let K : End N := (Q.map (L.map t) - θ N : N ⟶ N)
  let D : (sheafPullback q).obj L₀ ⟶ (sheafPullback q).obj L₀ :=
    (sheafPullback q).map ℓ - scalarAction rfl hxi c₀ _
  have hl : G.map ((sheafPullback q).map ℓ) ≫ e.hom = e.hom ≫ Q.map (L.map t) :=
    hGM ▸ map_comm_of_baseChange adj (sheafPullback_square w) (hM' ▸ hℓ) hηs θ₁ hθ₁
  have hcomm : G.map D ≫ e.hom = e.hom ≫ (K : N ⟶ N) := by
    change G.map (_ - _) ≫ e.hom = e.hom ≫ (_ - _)
    rw [G.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, hl,
      map_scalarAction rfl hxi hz hzi g ζ hζ]
    exact congrArg (_ - ·) (scalarAction_naturality hz hzi c e.hom).symm
  -- the triangle and nilpotence
  obtain ⟨η₁, δ₁, h₁⟩ := exists_triangle_of_map G hker e hcomm
  refine ⟨K, η₁, δ₁, h₁, fun n x => ?_, fun x => ?_⟩
  · have := hoss
    have h' := (isIso_oneSubShift_map.{u} G ((sheafPullback q).obj L₀) D).1 (Functor.map_isIso _ _)
    have := isIso_oneSubShift_of_iso e (s := G.map D) (t := (K : N ⟶ N)) hcomm
    exact exists_comp_pow_eq_zero K (finitelySupported_of_factorsFiniteSums
      ((CompactThick.factorsFiniteSums.{u} _).le_shift n _
        (factorsFiniteSums_of_hasUnitValue hz hzi (hasUnitValue_pullback g rfl hz ζ hζ hM)))) x
  · change x ≫ (Q.map (L.map t) - θ N) = _
    rw [Preadditive.comp_sub]
    exact congrArg (_ - ·) ((scalarAction_naturality hz hzi c x).trans (congrArg (· ≫ x) ht))

include hτX hy hyi hM hτM in
omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  [∀ X : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasCoproducts.{u} (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasShift (qcohHo.obj (op X)) ℤ]
  [∀ X : Prestack k, HasZeroObject (qcohHo.obj (op X))]
  [∀ (X : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op X)) n).Additive]
  [∀ X : Prestack k, Pretriangulated (qcohHo.obj (op X))]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).CommShift ℤ]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).IsTriangulated]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)] in
/-- The scalars of the structure sheaf of the line at a field point. -/
theorem exists_line_scalars (hR : IsFieldAlgebra R) :
    ∃ (z : (dgPoints (Prestack.fibreProduct r s) : SSet.{u + 1}) _⦋0⦌)
      (T : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (hz : (dgPoints.algebra (Prestack.fibreProduct r s)).app _ z = algebraVertex T)
      (ρ : Polynomial R.1.zeroHomology →+* End O),
      IsStronglyInitial z ∧ HasUnitValue hz O ∧ Function.Bijective ρ ∧
        ρ Polynomial.X = pullEnd (fibreProduct.fst r s) h τM ∧
        ∀ n : ℤ, n ≠ 0 → Subsingleton (T.1.homologyModule n) := by
  subst h
  have hT := isEquivalence_toAnimated (k := k)
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hxi : IsStronglyInitial (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) :=
    isStronglyInitial_dgPoint_of_point hT
      (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))))
      (InfinityCat.HomInitial.isStronglyInitial_identity _)
  obtain ⟨z, hz, hzi, ⟨ζ, hζ⟩, ε, hε⟩ :=
    exists_dgPoint_fibreProduct_point r s (A := polynomialDGAlgebra k 1)
      (x := Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) rfl hxi hy hyi
  obtain ⟨η₀, a, haX, hη₀, hpol⟩ := exists_polynomialDGAlgebra_coordinate (k := k)
  let T := tensorSemifree (polynomialDGAlgebra k 1) R
  let φ := zeroHomologyMap (CommDGAlgCat.tensorRight (polynomialDGAlgebra k 1).1 R.1)
  have hO := hasUnitValue_pullback (fibreProduct.fst r s) rfl hz ζ hζ hM
  refine ⟨z, T, hz, (scalarHom hz hzi _).comp (Polynomial.eval₂RingHom φ.toRingHom
    (CommDGAlgCat.toZeroHomology T.1 (zeroCyclesMap
      (CommDGAlgCat.tensorLeft (polynomialDGAlgebra k 1).1 R.1) a))), hzi, hO,
    (bijective_scalarHom hz hzi hO).comp (bijective_eval₂_tensorRight η₀ hη₀ R.2 a hpol), ?_,
    (noetherian_discrete_tensorSemifree hR).2⟩
  rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  obtain rfl : a = τ := Subtype.ext (haX.trans hτX.symm)
  exact scalarAction_eq hz hzi (valueFunctor_map_pullEnd rfl hζ hM a hτM)

include hψ hτX hq hbij hy hyi hM hτM h in
/-- **The Spencer triangle on a line at a field point.** -/
theorem exists_line_spencer_triangle (hR : IsFieldAlgebra R)
    (X : qcohHo.obj
      (op (Prestack.fibreProduct (toPoint (ClassicalPrestack.affineLine k).deRham) s))) :
    let Q := sheafPullback (fibreProduct.mapLeft (g := s) q hr)
    ∃ (ψ : L.obj (Q.obj X) ⟶ L.obj (Q.obj X)) (δ : X ⟶ (L.obj (Q.obj X))⟦(1 : ℤ)⟧),
      Triangle.mk ψ (adj.counit.app X) δ ∈ distTriang _ := by
  intro Q
  have := quasicategory_dgAlgebra k
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have : L.Additive := adj.left_adjoint_additive
  obtain ⟨K, η', δ, hK, hnil, hKt⟩ :=
    exists_line_kernelTriangle hψ q τ hτX hq hbij hr hy hyi hM hτM h adj
  obtain ⟨z, T, hz, ρ, hzi, hO, hρ, hρX, hT⟩ := exists_line_scalars τ hτX hy hyi hM hτM h hR
  have hsh := eq_zero_of_shifts (Z := Prestack.fibreProduct r s) (i₄ := fun n => inferInstance)
    (hψ _) hz hzi hO hT
  let _ := hR.1.toField
  have := locallySmall_qcohHo_of_isStronglyInitial hz hzi
  obtain ⟨O₁, hO₁⟩ := exists_sheaf_hasUnitValue (k := k)
  let m := fibreProduct.mapLeft (g := s) q hr
  let W := (sheafPullback (toPoint
    (Prestack.fibreProduct (toPoint (ClassicalPrestack.affineLine k).deRham) s))).obj O₁
  obtain ⟨u⟩ := nonempty_iso_of_hasUnitValue hzi hO
    (U' := Q.obj W) ((sheafPullback_obj_eq rfl O₁).symm ▸ hO₁ (m ≫ toPoint _) hz)
  have hch : CharZero R.1.zeroHomology :=
    charZero_of_injective_algebraMap (algebraMap k R.1.zeroHomology).injective
  have hc : CompactThick.factorsFiniteSums.{u} _ O := factorsFiniteSums_of_hasUnitValue hz hzi hO
  refine exists_spencer_triangle_of_kernel adj (τ := Polynomial.X) hρ hc
    (fun Y hY => isZero_of_forall_hasUnitValue_hom_eq_zero (Z := Prestack.fibreProduct r s)
      (i₄ := fun n => inferInstance) (hψ _) hz hzi hO hY) (fun Y hY => ?_) hsh (fun n hn => ?_) u
    hK hnil (fun x => by rw [hρX]; exact hKt x) X
  · subst hr
    exact isZero_of_pullback_mapLeft_line q τ hq hbij _ s (fun T => isStableCategory_qcoh T)
      (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
        exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
        exists_adjunction_baseChange T).2.2) Y hY
  · have hn' := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn :
      (n : R.1.zeroHomology) ≠ 0)).map (Polynomial.C : R.1.zeroHomology →+* _)
    rwa [map_natCast] at hn'

include hψ hτX hq hbij hy hyi hM hτM adj in
/-- **The commutator with the coordinate is locally nilpotent.** -/
theorem exists_line_iterate_eq_zero (hR : IsFieldAlgebra R) (n : ℤ)
    (x : O ⟶ ((L ⋙ sheafPullback (fibreProduct.mapLeft (g := s) q hr)).obj O)⟦n⟧) :
    ∃ m : ℕ, (fun y => y ≫ ((L ⋙ sheafPullback (fibreProduct.mapLeft (g := s) q hr)).map
      (pullEnd (fibreProduct.fst r s) h τM))⟦n⟧' -
        (pullEnd (fibreProduct.fst r s) h τM : O ⟶ O) ≫ y)^[m] x = 0 := by
  obtain ⟨K, η', δ, hK, hnil, hKt⟩ :=
    exists_line_kernelTriangle hψ q τ hτX hq hbij hr hy hyi hM hτM h adj
  obtain ⟨z, T, hz, ρ, hzi, hO, hρ, hρX, hT⟩ := exists_line_scalars τ hτX hy hyi hM hτM h hR
  have := exists_iterate_eq_zero_of_kernel (ρ := ρ) (τ := Polynomial.X)
    (eq_zero_of_shifts (Z := Prestack.fibreProduct r s) (i₄ := fun n => inferInstance) (hψ _) hz hzi
      hO hT) hK hnil (fun y => by rw [hρX]; exact hKt y) n x
  rwa [hρX] at this

end LanglandsTheory

end
