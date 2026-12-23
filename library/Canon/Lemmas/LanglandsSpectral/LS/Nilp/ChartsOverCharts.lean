import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointCoproduct
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.DeformationImage

/-!
# Affines smooth over a prestack over affines smooth over its target

Let `F : Y' ⟶ Y` be a map of prestacks, let an affine smooth over `Y` and one smooth over `Y'`
pass through points `σ` and `σ'` over a field, and let `σ` receive the image of `σ'`.  Their fibre
product over `Y` is smooth over the second one, hence over `Y'`, and passes through `σ'`.

## Main results

* `LanglandsSpectral.exists_dgEdge_of_class`: classes of maps between dg points come from maps of
  algebras;
* `LanglandsSpectral.exists_smoothPoint_over`: the fibre product;
* `LanglandsSpectral.exists_chart_over_chart`: it passes through the point.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk homMk_id)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k}

/-- A class of maps between the points of two dg points is that of a map of algebras. -/
theorem exists_dgEdge_of_class (hT : InfinityCat.IsEquivalence (toAnimated k))
    {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (a : hoObj v.1.1 ⟶ hoObj w.1.1) :
    ∃ (f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ w)).1)
      (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w),
      (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge ∧
        edgeClass (E.map (dgPoints.point Y)) = a := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq a
  let b₁ : Edge ((toAnimated k).app _ (algebraVertex (algebraOf ((dgPoints.algebra Y).app _ v))))
      ((toAnimated k).app _ (algebraVertex (algebraOf ((dgPoints.algebra Y).app _ w)))) :=
    (e.map Y.proj).ofEq (proj_eq_toAnimated v) (proj_eq_toAnimated w)
  obtain ⟨f, hf⟩ := exists_map_of_edge hT b₁
  let b : Edge (Y.proj.app _ v.1.1) (Y.proj.app _ w.1.1) :=
    ((algebraEdge f).map (toAnimated k)).ofEq (proj_eq_toAnimated v).symm
      (proj_eq_toAnimated w).symm
  have hb : imageClass Y.proj a = edgeClass b :=
    (congrArg (imageClass Y.proj) he.symm).trans
      (edgeClass_eq_of_edge_eq (proj_eq_toAnimated v).symm (proj_eq_toAnimated w).symm b₁
        ((algebraEdge f).map (toAnimated k)) (e.map Y.proj) b rfl rfl hf.symm)
  obtain ⟨g, hg, hga⟩ := exists_edge_of_imageClass Y.property a b hb
  obtain ⟨E, hE, rfl⟩ := exists_dgEdge f g hg
  exact ⟨f, E, hE, hga⟩

omit [CharZero k] in
/-- A class out of an edge with another name for its source. -/
theorem edgeClass_ofEq_comp {p p' c y : Y.points _⦋0⦌} (e : p = p') (f : Edge p c)
    (t : hoObj c ⟶ hoObj y) (r : hoObj p' ⟶ hoObj y)
    (h : edgeClass f ≫ t = eqToHom (congrArg hoObj e) ≫ r) : edgeClass (f.ofEq e rfl) ≫ t = r := by
  subst e
  exact (congrArg (fun f' : Edge p c => edgeClass f' ≫ t) (Edge.ext rfl)).trans
    (h.trans (Category.id_comp r))

omit [CharZero k] in
/-- Composites with two pairs of inverse maps. -/
theorem comp_inverses {C : Type*} [Category C] {a b c d e : C} {E : b ⟶ c} {E' : c ⟶ b}
    (hE : E ≫ E' = 𝟙 b) {I : c ⟶ d} {J : d ⟶ c} (hI : I ≫ J = 𝟙 c) (A : a ⟶ b) (t : b ⟶ e) :
    (A ≫ E ≫ I) ≫ J ≫ E' ≫ t = A ≫ t := by
  simp [reassoc_of% hI, reassoc_of% hE]

/-- **The fibre product over `Y` of an affine smooth over it with a point of `Y'`**, smooth over
`Y'` when that point is. -/
theorem exists_smoothPoint_over (hT : InfinityCat.IsEquivalence (toAnimated k)) (F : Y' ⟶ Y)
    {x : Y.points _⦋0⦌} (hx : IsSmoothPoint Y x) {z : Y'.points _⦋0⦌} (hz : IsSmoothPoint Y' z) :
    ∃ (w : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌) (b : hoObj z ⟶ hoObj w.1.1.1)
      (a : hoObj x ⟶ hoObj ((Hom.points F).app _ w.1.1.1)),
      ∀ (y : Y.points _⦋0⦌) (p₁ : hoObj x ⟶ hoObj y)
        (p₂ : hoObj ((Hom.points F).app _ z) ⟶ hoObj y),
        ∃ t, a ≫ t = p₁ ∧ imageClass (Hom.points F) b ≫ t = p₂ := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have := Y'.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have : Quasicategory Y'.points := quasicategory_of_innerFibration Y'.proj
  obtain ⟨u₁, hu₁, e₁⟩ := exists_slice_vertex x
  obtain ⟨u₂, hu₂, e₂⟩ := exists_slice_vertex ((Hom.points F).app _ z)
  obtain ⟨v, a₀, b₁, -, hbs, hcop⟩ := IsAffineMorphismWith.exists_coproduct_leg isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y.property (altSlice.leftFibrations_forget _)
    (altSlice.leftFibrations_forget _) hx hu₁ hu₂
  obtain ⟨c, a₁, b₀, hbs, hcop'⟩ : ∃ (c : Y.points _⦋0⦌) (a' : Edge x c)
      (b' : Edge ((Hom.points F).app _ z) c), animatedAlgebras.IsSmooth (Y.proj.app _ b'.edge) ∧
      ∀ (y : Y.points _⦋0⦌) (p₁ : hoObj x ⟶ hoObj y)
        (p₂ : hoObj ((Hom.points F).app _ z) ⟶ hoObj y),
        ∃ t : hoObj c ⟶ hoObj y, edgeClass a' ≫ t = p₁ ∧ edgeClass b' ≫ t = p₂ :=
    ⟨_, a₀.ofEq e₁ rfl, b₁.ofEq e₂ rfl, hbs, fun y p₁ p₂ =>
      (hcop y (eqToHom (congrArg hoObj e₁) ≫ p₁) (eqToHom (congrArg hoObj e₂) ≫ p₂)).exists.imp
        fun t ht =>
          ⟨edgeClass_ofEq_comp e₁ a₀ t p₁ ht.1, edgeClass_ofEq_comp e₂ b₁ t p₂ ht.2⟩⟩
  have hproj : ∀ (d : ℕ) (q : Y'.points _⦋d⦌),
      Y.proj.app _ ((Hom.points F).app _ q) = Y'.proj.app _ q := fun d q =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj F) (op ⦋d⦌)) q
  let β : Edge (Y'.proj.app _ z) (Y.proj.app _ c) := (b₀.map Y.proj).ofEq (hproj 0 z) rfl
  obtain ⟨l, hl₁, hl⟩ := leftFibrations.exists_lift_edge Y'.property z β.edge β.src_eq
  obtain ⟨z', L, hL, hz'⟩ : ∃ (z' : Y'.points _⦋0⦌) (L : Edge z z'),
      Y'.proj.app _ L.edge = β.edge ∧ Y'.proj.app _ z' = Y.proj.app _ c :=
    ⟨_, Edge.mk l hl₁ rfl, hl,
      (δ_naturality_apply Y'.proj 0 l).trans ((congrArg _ hl).trans β.tgt_eq)⟩
  have hz's : IsSmoothPoint Y' z' :=
    IsSmoothPoint.of_isSmooth_edge hT hz L ((congrArg animatedAlgebras.IsSmooth hL).mpr hbs)
  obtain ⟨ε, hε, hεb⟩ := exists_edge_over_identity Y.property b₀ (L.map (Hom.points F))
    (b₀.map Y.proj) (b₀.map Y.proj) rfl ((hproj 1 L.edge).trans hL) rfl
  obtain ⟨ε', hεε', hε'ε⟩ := (isInvertibleEdge_iff_isIso_class ε).1
    ((InfinityCat.isInvertibleEdge_iff_edge ε).2 (Y.property.isInvertibleEdge_of_map
      ((congrArg _ hε).mpr ((InfinityCat.isInvertibleEdge_iff_edge (Edge.id _)).1
        (isInvertibleEdge_id _)))))
  obtain ⟨w, j, hj⟩ := (isEquivalence_dgPoints_fst hT Y').exists_invertible_edge_to z'
  obtain ⟨j', hjj', hj'j⟩ := (isInvertibleEdge_iff_isIso_class j).1 hj
  obtain ⟨j₁, hj₁⟩ := TwoCells.exists_homMk_eq j'
  have hw : IsSmoothPoint Y' w.1.1 := hz's.of_isInvertibleEdge j₁
    ((isInvertibleEdge_iff_isIso_class j₁).2 ⟨edgeClass j, by rw [hj₁, hj'j], by rw [hj₁, hjj']⟩)
  refine ⟨⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩, edgeClass L ≫ j',
    edgeClass a₁ ≫ edgeClass ε ≫ imageClass (Hom.points F) j', fun y p₁ p₂ => ?_⟩
  obtain ⟨t, ht₁, ht₂⟩ := hcop' y p₁ p₂
  have hid : imageClass (Hom.points F) j' ≫ imageClass (Hom.points F) (edgeClass j) = 𝟙 _ :=
    (imageClass_comp _ j' (edgeClass j)).symm.trans
      ((congrArg (imageClass (Hom.points F)) hj'j).trans ((hoFunctor.map _).toFunctor.map_id _))
  refine ⟨imageClass (Hom.points F) (edgeClass j) ≫ ε' ≫ t, ?_, ?_⟩
  · exact (comp_inverses hεε' hid (edgeClass a₁) t).trans ht₁
  · exact (congrArg (· ≫ _) ((imageClass_comp (Hom.points F) (edgeClass L) j').trans
      ((congrArg (· ≫ _) hεb.symm).trans (Category.assoc _ _ _)))).trans
        ((comp_inverses hεε' hid (edgeClass b₀) t).trans ht₂)

variable {F : Y' ⟶ Y} {K : CommAlgCat.{u} k} {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}
  {m : hoObj ((Hom.points F).app _ σ') ⟶ hoObj σ}

omit [CharZero k] in
/-- A map of algebras read through identifications of its ends. -/
theorem exists_hom_through_equivs {A R S T : Type u} [CommRing A] [CommRing R] [CommRing S]
    [CommRing T] [Algebra k A] [Algebra k R] [Algebra k S] [Algebra k T] (e₁ : A ≃ₐ[k] R)
    (M : R →ₐ[k] S) (e₂ : T ≃ₐ[k] S) : ∃ θ : A →ₐ[k] T, ∀ z, M (e₁ z) = e₂ (θ z) :=
  ⟨e₂.symm.toAlgHom.comp (M.comp e₁.toAlgHom), fun _ => (e₂.apply_symm_apply _).symm⟩

omit [CharZero k] in
/-- Every class to a point over a constant algebra has an evaluation. -/
theorem exists_isEvaluationAlong [Algebra ℚ k] [Quasicategory Y.points]
    (hσ : Y.proj.app _ σ = constantVertex K) {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (a : hoObj w.1.1 ⟶ hoObj σ) :
    ∃ θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K,
      dgPoints.IsEvaluationAlong a θ := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  let P := pointMap (animatedAlgebras.piZero k) Y.proj e
  have h := exists_hom_through_equivs (S := pointRing (animatedAlgebras.piZero k) Y.proj σ)
    (dgPoints.pointRingEquiv w) P.hom (constantEquiv hσ)
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ, (isEvaluationAlong_iff hσ).2 fun z => ?_⟩
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (pointRingFunctor_map_homMk _ _ e))
      _).trans
    (hθ z)

/-- **An affine smooth over `Y'` over one smooth over `Y`, through the point.** -/
theorem exists_chart_over_chart (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hm : ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (a : hoObj w.1.1 ⟶ hoObj ((Hom.points F).app _ σ'))
      (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K),
        dgPoints.IsEvaluationAlong a θ → dgPoints.IsEvaluationAlong (a ≫ m) θ)
    (x : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (h : hoObj x.1.1.1 ⟶ hoObj σ)
    (z : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌) {hz : hoObj z.1.1.1 ⟶ hoObj σ'}
    {θz : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ z.1)).1 →ₐ[k] K}
    (hhz : dgPoints.IsEvaluationAlong hz θz) :
    ∃ (w : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌)
      (φ : (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y').app _ w.1)).1)
      (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) x.1 ((dgPointsMap F).app _ w.1))
      (h' : hoObj w.1.1.1 ⟶ hoObj σ')
      (θ' : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ w.1)).1 →ₐ[k] K),
      (dgPoints.algebra Y).app _ E.edge = (algebraEdge φ).edge ∧
        dgPoints.IsEvaluationAlong h' θ' ∧
        edgeClass (E.map (dgPoints.point Y)) ≫ (imageClass (Hom.points F) h' ≫ m) = h := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have := Y'.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have : Quasicategory Y'.points := quasicategory_of_innerFibration Y'.proj
  obtain ⟨w, b, a, huniv⟩ := exists_smoothPoint_over hT F (isSmoothPoint_of_mem_smoothPoints x)
    (isSmoothPoint_of_mem_smoothPoints z)
  obtain ⟨t, hta, htb⟩ := huniv σ h (imageClass (Hom.points F) hz ≫ m)
  obtain ⟨f, E', hE', rfl⟩ := exists_dgEdge_of_class hT (v := z.1) (w := w.1) b
  obtain ⟨φ, E, hE, rfl⟩ := exists_dgEdge_of_class hT (v := x.1) (w := (dgPointsMap F).app _ w.1) a
  have hFz := hm ((dgPointsMap F).app _ z.1) _ θz (isEvaluationAlong_map F hhz)
  obtain ⟨hσ, -⟩ := id hFz
  obtain ⟨θ', ht⟩ := exists_isEvaluationAlong hσ (w := (dgPointsMap F).app _ w.1) t
  have hθ : θ'.comp (zeroHomologyMap f) = θz := by
    refine eq_of_isEvaluationAlong (x := (dgPointsMap F).app _ z.1) ?_ hFz
    exact (congrArg (fun c => dgPoints.IsEvaluationAlong (w := (dgPointsMap F).app _ z.1) c _)
      htb).mp (isEvaluationAlong_comp_edge (v := (dgPointsMap F).app _ z.1)
        (w := (dgPointsMap F).app _ w.1) (f := f) ht (E'.map (dgPointsMap F)) hE')
  obtain ⟨r, hr, hrθ⟩ := exists_comp_eq_of_isEvaluationAlong (v := z.1) (w := w.1) (f := f) E' hE'
    (θ := θ') (h := hz) (hθ.symm ▸ hhz)
  refine ⟨w, φ, E, r, θ', hE, hrθ, ?_⟩
  have hrt : imageClass (Hom.points F) r ≫ m = t := by
    refine eq_of_comp_eq_of_piZero_constant hσ
      (imageClass (Hom.points F) (edgeClass (E'.map (dgPoints.point Y')))) _ _ ?_
      (map_eq_of_isEvaluationAlong (w := (dgPointsMap F).app _ w.1)
        (hm _ _ _ (isEvaluationAlong_map F hrθ)) ht)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m)
      ((imageClass_comp (Hom.points F) _ r).symm.trans (congrArg (imageClass (Hom.points F))
          hr)))).trans
        htb.symm
  exact (congrArg (edgeClass (E.map (dgPoints.point Y)) ≫ ·) hrt).trans hta

end LanglandsSpectral

end
