import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.ModuleUnit.MinMapEnds
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineBase
import Canon.Lemmas.InfinityCat.StrictSquarePoints
import Canon.Lemmas.InfinityCat.UnderObjectsCorrespondence
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Initial points of fibre products by paths

Let `f : X ⟶ V` and `g : U ⟶ V` be maps of left fibrations over a quasicategory and let `z` be a
point of their fibre product by paths.  An edge `w ⟶ w'` of `U` to the second projection of `z`
gives a strongly initial object under `w` along that projection, as soon as its image in `V` is
the composite of the path of `z` with an edge `g w ⟶ f x` that is strongly initial under `g w`
along `f`.

The fibre product is the base change along `g` of the end of the paths out of the images of `f`,
and the constant paths embed `X` in those paths by an equivalence.  Objects under a vertex of `U`
and under its image in `V` are both corepresented over the base.

## Main results

* `InfinityCat.underObjects.isStronglyInitial_ofEdge_of_isEquivalence`: change of source.
* `InfinityCat.underObjects.isStronglyInitial_ofEdge_of_isPullback`: change of target.
* `InfinityCat.pathFibreProduct.isStronglyInitial_ofEdge_snd`: the initial points.
* `InfinityCat.underObjects.exists_isStronglyInitial_pointFibreProduct`: the vertex of the fibre
  product with a point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open DerivedGeometry (quasicategory_of_leftFibrations)

noncomputable section

namespace InfinityCat

namespace underObjects

variable {C D : SSet.{u}}

/-- A map that keeps the arrows carries the vertex of an edge to that of an edge with the same
underlying simplex. -/
theorem app_ofEdge {D' C' : SSet.{u}} {G : D ⟶ C} {G' : D' ⟶ C'} {c : C _⦋0⦌} {c' : C' _⦋0⦌}
    (φ : underObjects G c ⟶ underObjects G' c') (r : C ⟶ C') (a : D ⟶ D')
    (h₁ : φ ≫ base G' c' = base G c ≫ a) (h₂ : homotopy φ = homotopy (𝟙 _) ≫ r) {d : D _⦋0⦌}
    (e : Edge c (G.app _ d)) (e' : Edge c' (G'.app _ (a.app _ d)))
    (he : e'.edge = r.app _ e.edge) : φ.app _ (ofEdge e) = ofEdge e' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hom_ext ?_ ?_))
  · rw [Category.assoc, h₁, ← Category.assoc, mk_base, mk_base, const_comp]
  · rw [homotopy_comp, h₂, ← Category.assoc, ← homotopy_comp, Category.comp_id, homotopy_mk,
      homotopy_mk, Category.assoc, SSet.yonedaEquiv_symm_comp, he]

/-- **Change of source.**  An equivalence of the sources carries strongly initial edges under a
vertex to strongly initial ones. -/
theorem isStronglyInitial_ofEdge_of_isEquivalence [Quasicategory C] {D' : SSet.{u}} {a : D' ⟶ D}
    (ha : IsEquivalence a) {G : D ⟶ C} {G' : D' ⟶ C} (h : a ≫ G = G') {c : C _⦋0⦌} {d : D' _⦋0⦌}
    {e : Edge c (G'.app _ d)} (e' : Edge c (G.app _ (a.app _ d))) (he : e'.edge = e.edge)
    (hi : IsStronglyInitial (ofEdge e)) : IsStronglyInitial (ofEdge e') := by
  let φ : underObjects G' c ⟶ underObjects G c := mk (base G' c ≫ a) (homotopy (𝟙 _))
    (homotopy_ends _).1 (by rw [(homotopy_ends _).2, Category.id_comp, Category.assoc, h])
  have hφ : φ ≫ base G c = base G' c ≫ a := mk_base _ _ _ _
  have hφ' : homotopy φ = homotopy (𝟙 _) := homotopy_mk _ _ _ _
  have sq : IsPullback φ (base G' c) (base G c) a := by
    refine IsPullback.of_right ?_ hφ (isPullback_toArrowsUnder G c)
    rw [h, show φ ≫ toArrowsUnder G c = toArrowsUnder G' c from hom_ext ?_ ?_]
    · exact isPullback_toArrowsUnder G' c
    · rw [Category.assoc, toArrowsUnder, mk_base, toArrowsUnder, mk_base, ← Category.assoc, hφ,
        Category.assoc, h]
    · rw [homotopy_comp, toArrowsUnder, homotopy_mk, ← homotopy_comp, Category.comp_id, hφ',
        toArrowsUnder, homotopy_mk]
  obtain ⟨_, _, a', -, ha'⟩ := id ha
  have hinit := ((leftFibrations_base G c).isCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
    sq ha ha'.symm).1.isStronglyInitial_app hi
  rwa [app_ofEdge φ (𝟙 C) a hφ (by rw [hφ', Category.comp_id]) e e' (by rw [he]; rfl)] at hinit

/-- **Change of target.**  Along a pullback of a left fibration `t` by a map `q` that induces an
equivalence of the objects under `w` and under `q w`, an edge out of `w` is strongly initial if
its image is. -/
theorem isStronglyInitial_ofEdge_of_isPullback [Quasicategory D] [Quasicategory C]
    {P X : SSet.{u}} {m : P ⟶ X} {p : P ⟶ D} {t : X ⟶ C} {q : D ⟶ C} (sq : IsPullback m p t q)
    (ht : leftFibrations t) {w : D _⦋0⦌} {c : C _⦋0⦌} (hw : q.app _ w = c)
    (hq : IsEquivalence (postcompTo q hw)) {z : P _⦋0⦌} {e : Edge w (p.app _ z)}
    (e' : Edge c (t.app _ (m.app _ z))) (he : e'.edge = q.app _ e.edge)
    (hi : IsStronglyInitial (ofEdge e')) : IsStronglyInitial (ofEdge e) := by
  let ψ : underObjects p w ⟶ underObjects t c := mk (base p w ≫ m) (homotopy (𝟙 _) ≫ q)
    (by rw [← Category.assoc, (homotopy_ends _).1, const_comp, hw])
    (by rw [← Category.assoc, (homotopy_ends _).2, Category.id_comp, Category.assoc,
      Category.assoc, sq.w])
  have hψ : ψ ≫ base t c = base p w ≫ m := mk_base _ _ _ _
  have hψ' : homotopy ψ = homotopy (𝟙 _) ≫ q := homotopy_mk _ _ _ _
  have e₁ : ψ ≫ toArrowsUnder t c = toArrowsUnder p w ≫ postcompTo q hw := by
    refine hom_ext ?_ ?_
    · rw [Category.assoc, toArrowsUnder, mk_base, reassoc_of% hψ, sq.w, comp_postcompTo_base,
        toArrowsUnder, mk_base, Category.assoc]
    · rw [homotopy_comp, toArrowsUnder, homotopy_mk, ← homotopy_comp, Category.comp_id, hψ',
        homotopy_comp_postcompTo, toArrowsUnder, homotopy_mk]
  have sq' : IsPullback ψ (toArrowsUnder p w) (toArrowsUnder t c) (postcompTo q hw) := by
    refine IsPullback.of_right ?_ e₁ (isPullback_toArrowsUnder t c).flip
    rw [hψ, show postcompTo q hw ≫ base (𝟙 C) c = base (𝟙 D) w ≫ q from mk_base _ _ _ _]
    exact (isPullback_toArrowsUnder p w).flip.paste_horiz sq
  have hl : leftFibrations (toArrowsUnder t c) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (isPullback_toArrowsUnder t c).flip ht
  have : Quasicategory (underObjects (𝟙 C) c) := quasicategory _ _
  obtain ⟨_, _, g', -, hg'⟩ := id hq
  refine (hl.isCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
    sq' hq hg'.symm).1.isStronglyInitial_of_app ?_
  rwa [app_ofEdge ψ q m hψ hψ' e e' he]

/-- Composition with a map of left fibrations induces equivalences of the objects under vertices,
both being corepresented over the base. -/
theorem isEquivalence_postcompTo_of_over {B : SSet.{u}} [Quasicategory B] {U V : Over B}
    (g : U ⟶ V) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (w : U.left _⦋0⦌) :
    IsEquivalence (postcompTo g.left (rfl : g.left.app _ w = _)) := by
  have := quasicategory_of_leftFibrations hU
  have := quasicategory_of_leftFibrations hV
  refine SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    (leftFibrations.comp (leftFibrations_base _ w) hU)
    (leftFibrations.comp (leftFibrations_base _ _) hV) _ ?_ (isStronglyInitial_mk_const w) ?_
  · rw [← Category.assoc, postcompTo, mk_base, Category.assoc, Over.w g]
  · convert isStronglyInitial_mk_const (g.left.app _ w) using 1
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hom_ext ?_ ?_))
    · rw [comp_postcompTo_base, mk_base, mk_base, const_comp]
    · rw [homotopy_comp_postcompTo, homotopy_mk, homotopy_mk, const_comp]

end underObjects

namespace pathFibreProduct

variable {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- The end of the paths out of the images of `f` is a left fibration. -/
theorem leftFibrations_snd_id (hX : leftFibrations X.hom) (hV : leftFibrations V.hom) :
    leftFibrations (snd f (𝟙 V)).left :=
  leftHornInclusions.{u}.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hV.leftFibrations_ends)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hX)

/-- The fibre product by paths is the base change along `g` of the end of the paths out of the
images of `f`. -/
theorem exists_isPullback_snd : ∃ m : (pathFibreProduct f g).left ⟶ (pathFibreProduct f (𝟙 V)).left,
    m ≫ (fst f (𝟙 V)).left = (fst f g).left ∧
    m ▷ Δ[1] ≫ homotopy f (𝟙 V) = homotopy f g ∧
    IsPullback m (snd f g).left (snd f (𝟙 V)).left g.left := by
  obtain ⟨m, -, hm₁, hm₂, hm₃⟩ := exists_lift_of_path f (𝟙 V) (l := (pathFibreProduct f g).hom)
    (fst f g).left ((snd f g).left ≫ g.left) (Over.w _)
    (by rw [Category.assoc, Over.w g, Over.w (snd f g)]) (homotopy f g) (ι₀_homotopy f g)
    ((ι₁_homotopy f g).trans (Category.comp_id _).symm) (homotopy_hom f g)
  have w : m ≫ (snd f (𝟙 V)).left = (snd f g).left ≫ g.left := hm₂
  refine ⟨m, hm₁, hm₃, ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => ?_) ?_ ?_ ?_⟩⟩⟩
  · exact Classical.choose (exists_lift_of_path f g
      (l := s.fst ≫ (pathFibreProduct f (𝟙 V)).hom) (s.fst ≫ (fst f (𝟙 V)).left) s.snd
      (by rw [Category.assoc, Over.w (fst f (𝟙 V))])
      (by rw [← Over.w g, ← reassoc_of% s.condition, Over.w (snd f (𝟙 V))])
      (s.fst ▷ Δ[1] ≫ homotopy f (𝟙 V))
      (by rw [ι₀_comp_assoc, ι₀_homotopy, Category.assoc])
      (by rw [ι₁_comp_assoc, ι₁_homotopy, ← s.condition]; simp)
      (by rw [Category.assoc, homotopy_hom, whiskerRight_fst_assoc]))
  all_goals intro s
  all_goals generalize_proofs h
  · obtain ⟨-, h₁, h₂, h₃⟩ := h.choose_spec
    refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hm₁, h₁]
    · rw [Category.assoc, w, ← Category.assoc, h₂, s.condition]
    · rw [comp_whiskerRight_assoc, hm₃, h₃]
  · exact h.choose_spec.2.2.1
  · intro b hb₁ hb₂
    obtain ⟨-, h₁, h₂, h₃⟩ := h.choose_spec
    refine hom_ext ?_ ?_ ?_
    · rw [h₁, ← hb₁, Category.assoc, hm₁]
    · rw [h₂, hb₂]
    · rw [h₃, ← hb₁, comp_whiskerRight_assoc, hm₃]

/-- Shrinking the paths out of the images of `f` to their starts is a homotopy over the base. -/
theorem exists_shrinking : ∃ Ψ : (pathFibreProduct f (𝟙 V)).left ⊗ Δ[1] ⟶
      (pathFibreProduct f (𝟙 V)).left,
    ι₀ ≫ Ψ = (fst f (𝟙 V)).left ≫ (lift (𝟙 X) f (by simp)).left ∧ ι₁ ≫ Ψ = 𝟙 _ ∧
    Ψ ≫ (pathFibreProduct f (𝟙 V)).hom =
      CartesianMonoidalCategory.fst _ _ ≫ (pathFibreProduct f (𝟙 V)).hom ∧
    Ψ ≫ (snd f (𝟙 V)).left = homotopy f (𝟙 V) := by
  let P := (pathFibreProduct f (𝟙 V)).left
  let M : (P ⊗ Δ[1]) ⊗ Δ[1] ⟶ V.left := (α_ P Δ[1] Δ[1]).hom ≫ (P ◁ minMap) ≫ homotopy f (𝟙 V)
  have e₁ : ι₁ ≫ (α_ P Δ[1] Δ[1]).hom ≫ (P ◁ minMap) = 𝟙 (P ⊗ Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [Category.assoc, whiskerLeft_snd]
    rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc, Category.id_comp]
    convert lift_minMap_one (CartesianMonoidalCategory.snd P Δ[1]) using 2
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have e₀ : ι₀ ≫ (α_ P Δ[1] Δ[1]).hom ≫ (P ◁ minMap) =
      CartesianMonoidalCategory.fst P Δ[1] ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [Category.assoc, whiskerLeft_snd, ι₀_snd]
    rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc]
    refine Eq.trans ?_ ((lift_minMap_zero (CartesianMonoidalCategory.snd P Δ[1])).trans
      (SSet.comp_const _ _).symm)
    congr 1
  have e₁' : (ι₁ ▷ Δ[1]) ≫ (α_ P Δ[1] Δ[1]).hom ≫ (P ◁ minMap) = 𝟙 (P ⊗ Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [Category.assoc, whiskerLeft_snd]
    rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc, Category.id_comp]
    convert lift_one_minMap (CartesianMonoidalCategory.snd P Δ[1]) using 2
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have e₀' : (ι₀ ▷ Δ[1]) ≫ (α_ P Δ[1] Δ[1]).hom ≫ (P ◁ minMap) =
      CartesianMonoidalCategory.fst P Δ[1] ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [Category.assoc, whiskerLeft_snd, ι₀_snd]
    rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc]
    refine Eq.trans ?_ ((lift_zero_minMap (CartesianMonoidalCategory.snd P Δ[1])).trans
      (SSet.comp_const _ _).symm)
    congr 1
  have hM : M ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫
      (pathFibreProduct f (𝟙 V)).hom := by
    simp only [M, P, Category.assoc, homotopy_hom]
    rw [whiskerLeft_fst_assoc, associator_hom_fst_assoc]
  obtain ⟨Ψ, hΨ, hΨ₁, hΨ₂, hΨ₃⟩ := exists_lift_of_path f (𝟙 V)
    (l := CartesianMonoidalCategory.fst _ _ ≫ (pathFibreProduct f (𝟙 V)).hom)
    (CartesianMonoidalCategory.fst _ Δ[1] ≫ (fst f (𝟙 V)).left) (homotopy f (𝟙 V))
    (by rw [Category.assoc, Over.w (fst f (𝟙 V))]) (homotopy_hom f (𝟙 V)) M
    (by
      simp only [M]
      rw [reassoc_of% e₀, ι₀_homotopy, Category.assoc])
    (by
      simp only [M]
      rw [reassoc_of% e₁]
      exact (Category.comp_id _).symm) hM
  obtain ⟨c₁, c₂, c₃⟩ := lift_projections (f := f) (g := 𝟙 V) (𝟙 X) f (by simp)
  refine ⟨Ψ, hom_ext ?_ ?_ ?_, hom_ext ?_ ?_ ?_, hΨ, hΨ₂⟩
  · rw [Category.assoc, hΨ₁, ι₀_fst_assoc, Category.assoc, c₁]
    exact (Category.comp_id _).symm
  · rw [Category.assoc, hΨ₂, ι₀_homotopy, Category.assoc, c₂]
  · rw [comp_whiskerRight_assoc, hΨ₃, comp_whiskerRight_assoc, c₃]
    simp only [M]
    rw [reassoc_of% e₀', ι₀_homotopy, whiskerRight_fst_assoc]
    simp
    rfl
  · rw [Category.assoc, hΨ₁, ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, hΨ₂, ι₁_homotopy, Category.id_comp]
    exact Category.comp_id _
  · rw [comp_whiskerRight_assoc, hΨ₃, id_whiskerRight, Category.id_comp]
    simp only [M]
    rw [reassoc_of% e₁']

/-- The constant paths are an equivalence of `X` with the paths out of its images. -/
theorem isEquivalence_lift_id [Quasicategory B] (hX : leftFibrations X.hom)
    (hV : leftFibrations V.hom) :
    IsEquivalence (lift (𝟙 X) f (by simp) : X ⟶ pathFibreProduct f (𝟙 V)).left := by
  have hP : leftFibrations (pathFibreProduct f (𝟙 V)).hom := leftFibrations_hom _ _ hX hV hV
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ, -⟩ := exists_shrinking f
  refine ⟨quasicategory_of_leftFibrations hX,
    quasicategory_of_leftFibrations hP, (fst f (𝟙 V)).left, ?_,
    SSet.leftFibrations.areNaturallyEquivalent_of_homotopy hP Ψ hΨ hΨ₀ hΨ₁⟩
  rw [(lift_projections (f := f) (g := 𝟙 V) (𝟙 X) f (by simp)).1]
  exact areNaturallyEquivalent_refl _

/-- **Initial points of fibre products by paths.**  If the image of an edge from `w` to the second
projection of a point is the composite of the path of the point with an edge that is strongly
initial under `g w` along `f`, the edge is strongly initial under `w` along the projection. -/
theorem isStronglyInitial_ofEdge_snd [Quasicategory B] (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    {z : (pathFibreProduct f g).left _⦋0⦌} {w : U.left _⦋0⦌}
    {bR : Edge w ((snd f g).left.app _ z)}
    {d : Edge (g.left.app _ w) (f.left.app _ ((fst f g).left.app _ z))}
    (s : Edge.CompStruct d (vertexPath f g z) (bR.map g.left))
    (hd : IsStronglyInitial (underObjects.ofEdge (G := f.left) d)) :
    IsStronglyInitial (underObjects.ofEdge (G := (snd f g).left) bR) := by
  have := quasicategory_of_leftFibrations hU
  have := quasicategory_of_leftFibrations hV
  have hP : leftFibrations (pathFibreProduct f (𝟙 V)).hom := leftFibrations_hom _ _ hX hV hV
  have := quasicategory_of_leftFibrations hP
  obtain ⟨m, hm₁, hm₃, sq⟩ := exists_isPullback_snd f g
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ, hΨt⟩ := exists_shrinking f
  let t := (snd f (𝟙 V)).left
  let c₀ := (lift (𝟙 X) f (by simp) : X ⟶ pathFibreProduct f (𝟙 V)).left
  have hc₀ : c₀ ≫ t = f.left := (lift_projections (f := f) (g := 𝟙 V) (𝟙 X) f (by simp)).2.1
  have happ : ∀ {W W' : SSet.{u}} {φ φ' : W ⟶ W'} (_ : φ = φ') (v : W _⦋0⦌),
      φ.app _ v = φ'.app _ v := fun h _ => h ▸ rfl
  let ε := componentEdge Ψ hΨ₀ hΨ₁ (m.app _ z)
  let ε' : Edge (c₀.app _ ((fst f g).left.app _ z)) (m.app _ z) :=
    ε.ofEq (congrArg (c₀.app _) (happ hm₁ z)) rfl
  let d' : Edge (g.left.app _ w) (t.app _ (c₀.app _ ((fst f g).left.app _ z))) :=
    d.ofEq rfl (happ hc₀ _).symm
  let b' : Edge (g.left.app _ w) (t.app _ (m.app _ z)) := (bR.map g.left).ofEq rfl (happ sq.w z).symm
  have hpath : (ε'.map t).edge = (vertexPath f g z).edge := by
    show t.app _ ε.edge = _
    simp only [ε, vertexPath, componentEdge, homotopyEdge, ← hm₃, ← hΨt]
    exact congrArg (fun x => t.app _ (Ψ.app (op ⦋1⦌) (x, SSet.yonedaEquiv (𝟙 Δ[1]))))
      (σ_naturality_apply m 0 z).symm
  obtain ⟨E, hE⟩ := underObjects.exists_edge_ofEdge (G := t) (e := d') (γ := ε') (e' := b')
    (Edge.CompStruct.mk s.simplex s.d₂ (s.d₀.trans hpath.symm) s.d₁)
  have hinv : (underObjects t (g.left.app _ w)).IsInvertibleEdge E.edge := by
    refine (leftFibrations.comp (underObjects.leftFibrations_base t _) hP).isInvertibleEdge_of_map
      ?_
    have hdeg : ((underObjects.base t (g.left.app _ w)) ≫ (pathFibreProduct f (𝟙 V)).hom).app _
        E.edge = B.σ 0 ((pathFibreProduct f (𝟙 V)).hom.app _ (m.app _ z)) := by
      show (pathFibreProduct f (𝟙 V)).hom.app _ ((underObjects.base t _).app _ E.edge) = _
      rw [hE]
      show (Ψ ≫ (pathFibreProduct f (𝟙 V)).hom).app _ _ = _
      rw [hΨ]
      exact σ_naturality_apply (pathFibreProduct f (𝟙 V)).hom 0 _
    rw [hdeg]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  have := underObjects.quasicategory t (g.left.app _ w)
  obtain ⟨I⟩ := hinv
  exact underObjects.isStronglyInitial_ofEdge_of_isPullback sq (leftFibrations_snd_id f hX hV) rfl
    (underObjects.isEquivalence_postcompTo_of_over g hU hV w) b' rfl
    ((underObjects.isStronglyInitial_ofEdge_of_isEquivalence (isEquivalence_lift_id f hX hV) hc₀
      d' rfl hd).of_invStruct (I.ofEq (hom' := E) rfl))

end pathFibreProduct

open DerivedGeometry SSet.ArrowRetraction in
/-- An edge out of a vertex is a vertex of the fibre product with that vertex, strongly initial
exactly when the edge is. -/
theorem underObjects.exists_pointFibreProduct {X Y : SSet.{u}} {f : X ⟶ Y}
    {y : Y _⦋0⦌} {x : X _⦋0⦌} (e : Edge y (f.app _ x)) :
    ∃ v : (pointFibreProduct f y : SSet.{u}) _⦋0⦌,
      (IsStronglyInitial v ↔ IsStronglyInitial (underObjects.ofEdge (G := f) e)) ∧
        v.1.1 = x ∧ pointFibreProduct.edge v = e.edge := by
  have := isIso_underPairs f y
  let v := (pointFibreProduct.pairsIso f y).inv.app _
    ((underPairs f y).app _ (underObjects.ofEdge (G := f) e))
  refine ⟨v, (isStronglyInitial_app_iff_of_isIso _ _).trans
    (isStronglyInitial_app_iff_of_isIso _ _), ?_, ?_⟩
  · refine Eq.trans ?_ (underObjects.base_ofEdge e)
    show (underPairs f y ≫ pullback.snd _ f).app _ _ = _
    rw [underPairs, pullback.lift_snd]
  · have hg : (SSet.yonedaEquiv.symm (underObjects.ofEdge (G := f) e) ≫ underPairs f y) ≫
        pullback.fst _ f ≫ pullback.snd _ (source Y) =
          MonoidalClosed.curry (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫
            snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) := by
      simp only [underPairs, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
      rw [underObjects.ofEdge, Equiv.symm_apply_apply, underObjects.mk, pullback.lift_fst]
    simp only [pointFibreProduct.edge, v]
    refine congrArg SSet.yonedaEquiv ?_ |>.trans (Equiv.apply_symm_apply _ e.edge)
    change _ ≫ snd _ _ ▷ Δ[1] ≫ toHomotopy (SSet.yonedaEquiv.symm
      ((underPairs f y).app _ _) ≫ _) = _
    rw [← SSet.yonedaEquiv_symm_comp, hg, toHomotopy, MonoidalClosed.uncurry_curry]
    simp

open DerivedGeometry in
/-- A strongly initial edge out of a vertex gives a strongly initial vertex of the fibre product
with that vertex, over the same point and carrying that edge. -/
theorem underObjects.exists_isStronglyInitial_pointFibreProduct {X Y : SSet.{u}} {f : X ⟶ Y}
    {y : Y _⦋0⦌} {x : X _⦋0⦌} {e : Edge y (f.app _ x)}
    (he : IsStronglyInitial (underObjects.ofEdge (G := f) e)) :
    ∃ v : (pointFibreProduct f y : SSet.{u}) _⦋0⦌,
      IsStronglyInitial v ∧ v.1.1 = x ∧ pointFibreProduct.edge v = e.edge :=
  let ⟨v, hv, h⟩ := underObjects.exists_pointFibreProduct e
  ⟨v, hv.2 he, h⟩

end InfinityCat
