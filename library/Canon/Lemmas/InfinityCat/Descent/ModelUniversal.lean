import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibrewiseAdjunction
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Universal arrows into a model of a fibre

Let `p : X ⟶ N(P)` be an inner fibration and `e : Δ[1] ⊗ B ⟶ X` a family over a morphism
`f : x ⟶ y` with coCartesian components, whose start is an equivalence `B ⟶ X_x`; let `F : B ⟶ X_y`
be its end.  If an arrow `c ⟶ F b` of the fibre over `y` is universal for `F`, then with the
component of `e` at `b` it forms a pair universal along `f` in the homotopy category.

## Main results

* `InfinityCat.isUniversalAlong_of_isUniversalArrow`: the universal pair.
* `InfinityCat.isUniversalArrow_of_isUniversalAlong`: the converse, given one universal arrow.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} {p : X ⟶ nerve P} [InnerFibration p]

/-- The class of an edge of a fibre, read in the total simplicial set. -/
theorem fibreHo_map_homMk {a : P} {x y : (fibreQCat p a).obj _⦋0⦌}
    (ε : Edge (X := (fibre p (nerveEquiv.symm a) : SSet.{max u v})) x y) :
    (fibreHo p a).map (HomotopyCategory.homMk ε.toTruncated) =
      HomotopyCategory.homMk (ε.map (fibre p (nerveEquiv.symm a)).ι).toTruncated := by
  erw [Truncated.mapHomotopyCategory_homMk]
  rfl

/-- An edge of a fibre lies over the identity. -/
theorem isHomLift_homMk_fibre {a : P} {x y : (fibreQCat p a).obj _⦋0⦌}
    (ε : Edge (X := (fibre p (nerveEquiv.symm a) : SSet.{max u v})) x y) :
    (indexFunctor p).IsHomLift (𝟙 a)
      (HomotopyCategory.homMk (ε.map (fibre p (nerveEquiv.symm a)).ι).toTruncated) :=
  fibreHo_map_homMk ε ▸ isHomLift_fibreHo_map _

omit [InnerFibration p] in
/-- A universal pair may be read with the endpoints stated in another way. -/
theorem isUniversalAlong_homMk_congr {R S : P} {f : R ⟶ S} {a b c a' b' c' : X _⦋0⦌}
    {φ : Edge a b} {k : Edge c b} {φ' : Edge a' b'} {k' : Edge c' b'}
    (hφ : φ.edge = φ'.edge) (hk : k.edge = k'.edge)
    (h : (indexFunctor p).IsUniversalAlong f (HomotopyCategory.homMk φ.toTruncated)
      (HomotopyCategory.homMk k.toTruncated)) :
    (indexFunctor p).IsUniversalAlong f (HomotopyCategory.homMk φ'.toTruncated)
      (HomotopyCategory.homMk k'.toTruncated) := by
  obtain rfl : a = a' := φ.src_eq.symm.trans ((congrArg _ hφ).trans φ'.src_eq)
  obtain rfl : b = b' := φ.tgt_eq.symm.trans ((congrArg _ hφ).trans φ'.tgt_eq)
  obtain rfl : c = c' := k.src_eq.symm.trans ((congrArg _ hk).trans k'.src_eq)
  obtain rfl := SSet.Edge.ext hφ
  obtain rfl := SSet.Edge.ext hk
  exact h

variable {x y : P} {f : x ⟶ y} {B : SSet.{max u v}} [Quasicategory B] {e : Δ[1] ⊗ B ⟶ X}
  {e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{max u v})}
  {F : B ⟶ (fibre p (nerveEquiv.symm y) : SSet.{max u v})}

omit [Quasicategory B] in
/-- A component of a family over `f` with coCartesian components is cocartesian over `f`. -/
theorem isStronglyCocartesian_homMk_cylinderEdge
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) {b : B _⦋0⦌}
    (hco : IsCoCartesianEdge p (cylinderEdge e b)) {a a' : X _⦋0⦌} (φ : Edge a a')
    (hφ : φ.edge = cylinderEdge e b) :
    (indexFunctor p).IsStronglyCocartesian f (HomotopyCategory.homMk φ.toTruncated) := by
  have := quasicategory_of_innerFibration p
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (hφ ▸ hco) f ?_
  rw [hφ, ← cylinderEdge_comp, he, cylinderEdge, lift_fst_assoc, Category.id_comp,
    Equiv.apply_symm_apply]
  rfl

/-- **A universal arrow into the end of a model gives a universal pair.** -/
theorem isUniversalAlong_of_isUniversalArrow
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    (hF : F ≫ (fibre p (nerveEquiv.symm y)).ι = endIncl 1 B ≫ e)
    {c : (fibre p (nerveEquiv.symm y) : SSet.{max u v}) _⦋0⦌} {b : B _⦋0⦌}
    {ε : Edge c (F.app _ b)} (hU : IsUniversalArrow F ε) {a a' c' : X _⦋0⦌} (φ : Edge a a')
    (k : Edge c' a') (hφ : φ.edge = cylinderEdge e b) (hk : k.edge = ε.edge.1) :
    (indexFunctor p).IsUniversalAlong f (HomotopyCategory.homMk φ.toTruncated)
      (HomotopyCategory.homMk k.toTruncated) := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre p (nerveEquiv.symm x)
  have := quasicategory_fibre p (nerveEquiv.symm y)
  let h : B ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ e
  have h₀ : ι₀ ≫ h = e₀ ≫ (fibre p (nerveEquiv.symm x)).ι := by
    rw [← Category.assoc, he₀]
    refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have h₁ : ι₁ ≫ h = F ≫ (fibre p (nerveEquiv.symm y)).ι := by
    rw [← Category.assoc, hF]
    refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  let χ : ∀ b : B _⦋0⦌, Edge (e₀.app _ b).1 (F.app _ b).1 := fun b =>
    Edge.mk (MapEdge.component h h₀ h₁ b).edge (MapEdge.component h h₀ h₁ b).src_eq
      (MapEdge.component h h₀ h₁ b).tgt_eq
  have hχe : ∀ b, (χ b).edge = cylinderEdge e b := fun b =>
    yonedaEquiv_swap_eq_cylinderEdge e b
  have hχ : ∀ b, (indexFunctor p).IsStronglyCocartesian f
      (HomotopyCategory.homMk (χ b).toTruncated) := fun b =>
    isStronglyCocartesian_homMk_cylinderEdge he (hco b) (χ b) (hχe b)
  let m₀ : ∀ {b b' : B _⦋0⦌} (_ : Edge b b'), HomotopyCategory.mk (V := (truncation 2).obj X)
      (e₀.app _ b).1 ⟶ HomotopyCategory.mk (e₀.app _ b').1 := fun g =>
    HomotopyCategory.homMk ((g.map e₀).map (fibre p (nerveEquiv.symm x)).ι).toTruncated
  let m₁ : ∀ {b b' : B _⦋0⦌} (_ : Edge b b'), HomotopyCategory.mk (V := (truncation 2).obj X)
      (F.app _ b).1 ⟶ HomotopyCategory.mk (F.app _ b').1 := fun g =>
    HomotopyCategory.homMk ((g.map F).map (fibre p (nerveEquiv.symm y)).ι).toTruncated
  have hm₀ : ∀ {b b' : B _⦋0⦌} (g : Edge b b'), (indexFunctor p).IsHomLift (𝟙 x) (m₀ g) :=
    fun g => isHomLift_homMk_fibre (g.map e₀)
  have hm₁ : ∀ {b b' : B _⦋0⦌} (g : Edge b b'), (indexFunctor p).IsHomLift (𝟙 y) (m₁ g) :=
    fun g => isHomLift_homMk_fibre (g.map F)
  let k₀ : HomotopyCategory.mk (V := (truncation 2).obj X) c.1 ⟶
      HomotopyCategory.mk (F.app _ b).1 :=
    HomotopyCategory.homMk (ε.map (fibre p (nerveEquiv.symm y)).ι).toTruncated
  have hnat : ∀ {b b' : B _⦋0⦌} (g : Edge b b'),
      HomotopyCategory.homMk (χ b).toTruncated ≫ m₁ g =
        m₀ g ≫ HomotopyCategory.homMk (χ b').toTruncated := fun g =>
    homMk_component_square h h₀ h₁ g
  refine isUniversalAlong_homMk_congr (φ := χ b) (k := ε.map (fibre p (nerveEquiv.symm y)).ι)
    ((hχe b).trans hφ.symm) hk.symm ⟨hχ b, isHomLift_homMk_fibre ε, fun z z' ψ hψ l hl => ?_⟩
  let E := mapHomotopyCategory ((truncation 2).map e₀)
  have : E.IsEquivalence := isEquivalence_hoFunctor_map heq
  obtain ⟨w, rfl⟩ := exists_fibre_vertex_mk z (IsHomLift.domain_eq (indexFunctor p) f ψ)
  -- an object of the model over `w`
  obtain ⟨z₁, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := E)
    (HomotopyCategory.mk (V := (truncation 2).obj
      (fibre p (nerveEquiv.symm x) : SSet.{max u v})) w)
  obtain ⟨b₁, rfl⟩ := HomotopyCategory.mk_surjective z₁
  let i₁ : HomotopyCategory.mk (V := (truncation 2).obj X) (e₀.app _ b₁).1 ≅
      HomotopyCategory.mk w.1 := (fibreHo p x).mapIso i
  have hi : (indexFunctor p).IsHomLift (𝟙 x) i₁.hom := isHomLift_fibreHo_map _
  have hi' : (indexFunctor p).IsHomLift (𝟙 x) i₁.inv := isHomLift_fibreHo_map _
  have := Functor.IsStronglyCocartesian.of_isIso (indexFunctor p) (𝟙 x) i₁.hom
  have hi'' : (indexFunctor p).IsStronglyCocartesian (𝟙 x ≫ f) (i₁.hom ≫ ψ) := inferInstance
  rw [Category.id_comp] at hi''
  have := hχ b₁
  have := hχ b
  obtain ⟨j, hj, hj'⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := indexFunctor p) (f := f)
    (HomotopyCategory.homMk (χ b₁).toTruncated) (i₁.hom ≫ ψ)
  have : (indexFunctor p).IsHomLift (𝟙 y) j.inv := IsHomLift.lift_id_inv (indexFunctor p) y j
  have hlj : (indexFunctor p).IsHomLift (𝟙 y) (l ≫ j.inv) := Functor.isHomLift_id_comp _ _
  obtain ⟨m, hm⟩ := @exists_fibreHo_map_eq _ _ _ p _ y c (F.app _ b₁) (l ≫ j.inv) hlj
  obtain ⟨ε', rfl⟩ := TwoCells.exists_homMk_eq
    (E := (fibre p (nerveEquiv.symm y) : SSet.{max u v})) m
  replace hm := (fibreHo_map_homMk ε').symm.trans hm
  obtain ⟨g, sg⟩ := hU.exists_compStruct ε'
  have hg : k₀ ≫ m₁ g = l ≫ j.inv :=
    (HomotopyCategory.homMk_comp_homMk
      (sg.some.map (fibre p (nerveEquiv.symm y)).ι).toTruncated).trans hm
  have := hm₀ g
  have := hm₁ g
  refine ⟨m₀ g ≫ i₁.hom, ⟨Functor.isHomLift_id_comp _ _, m₁ g ≫ j.hom,
        Functor.isHomLift_id_comp _ _, ?_, ?_⟩, fun n ⟨hn, r, hr, hr₁, hr₂⟩ => ?_⟩
  · rw [reassoc_of% (hnat g), hj', Category.assoc]
  · change k₀ ≫ m₁ g ≫ j.hom = l
    rw [reassoc_of% hg]
    exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) j.inv_hom_id).trans (Category.comp_id l))
  have hni : (indexFunctor p).IsHomLift (𝟙 x) (n ≫ i₁.inv) := Functor.isHomLift_id_comp _ _
  obtain ⟨m₂, hm₂⟩ := @exists_fibreHo_map_eq _ _ _ p _ x (e₀.app _ b) (e₀.app _ b₁)
    (n ≫ i₁.inv) hni
  obtain ⟨m₃, rfl⟩ := E.map_surjective
    (X := HomotopyCategory.mk (V := (truncation 2).obj B) b) (Y := HomotopyCategory.mk b₁) m₂
  obtain ⟨g₂, rfl⟩ := TwoCells.exists_homMk_eq (E := B) m₃
  erw [Truncated.mapHomotopyCategory_homMk] at hm₂
  change (fibreHo p x).map (HomotopyCategory.homMk (g₂.map e₀).toTruncated) = _ at hm₂
  replace hm₂ := (fibreHo_map_homMk (g₂.map e₀)).symm.trans hm₂
  replace hm₂ : m₀ g₂ = n ≫ i₁.inv := hm₂
  have := hm₁ g₂
  have : (indexFunctor p).IsHomLift (𝟙 y) (m₁ g₂ ≫ j.hom) := Functor.isHomLift_id_comp _ _
  have hr' : m₁ g₂ ≫ j.hom = r := Functor.IsStronglyCocartesian.ext (indexFunctor p) f
        (HomotopyCategory.homMk (χ b).toTruncated) (𝟙 y) (by
          rw [reassoc_of% (hnat g₂), hj', hr₁, reassoc_of% hm₂, i₁.inv_hom_id_assoc])
  replace hr₂ : k₀ ≫ r = l := hr₂
  have hg₂ : k₀ ≫ m₁ g₂ = l ≫ j.inv := by
    rw [← hr₂, ← hr']
    erw [Category.assoc, Category.assoc, j.hom_inv_id, Category.comp_id]
    rfl
  have key : HomotopyCategory.homMk ε.toTruncated ≫
      HomotopyCategory.homMk (g₂.map F).toTruncated = HomotopyCategory.homMk ε'.toTruncated :=
    fibreHo_map_injective (p := p) (a := y) (((fibreHo p y).map_comp _ _).trans
      (((congrArg₂ (· ≫ ·) (fibreHo_map_homMk ε) (fibreHo_map_homMk (g₂.map F))).trans
        (hg₂.trans hm.symm)).trans (fibreHo_map_homMk ε').symm))
  have hgg : HomotopyCategory.homMk g₂.toTruncated = HomotopyCategory.homMk g.toTruncated :=
    hU.homotopic ((TwoCells.nonempty_compStruct_iff _ _ _).2 key) sg
  have he₀g := congrArg (fun t => (fibreHo p x).map (E.map t)) hgg
  beta_reduce at he₀g
  erw [Truncated.mapHomotopyCategory_homMk, Truncated.mapHomotopyCategory_homMk] at he₀g
  change (fibreHo p x).map (HomotopyCategory.homMk (g₂.map e₀).toTruncated) =
    (fibreHo p x).map (HomotopyCategory.homMk (g.map e₀).toTruncated) at he₀g
  replace he₀g := hm₂.symm.trans ((fibreHo_map_homMk (g₂.map e₀)).symm.trans
    (he₀g.trans (fibreHo_map_homMk (g.map e₀))))
  rw [show m₀ g = n ≫ i₁.inv from he₀g.symm]
  erw [Category.assoc, i₁.inv_hom_id, Category.comp_id]

/-- Conversely, when the vertex has one universal arrow, a universal pair comes from one. -/
theorem isUniversalArrow_of_isUniversalAlong
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    (hF : F ≫ (fibre p (nerveEquiv.symm y)).ι = endIncl 1 B ≫ e)
    {z : (fibre p (nerveEquiv.symm y) : SSet.{max u v}) _⦋0⦌} {b₀ b : B _⦋0⦌}
    {ε₀ : Edge z (F.app _ b₀)} (hU : IsUniversalArrow F ε₀) {ε : Edge z (F.app _ b)}
    {a a' c' : X _⦋0⦌} (φ : Edge a a') (k : Edge c' a')
    (hφ : φ.edge = cylinderEdge e b) (hk : k.edge = ε.edge.1)
    (h : (indexFunctor p).IsUniversalAlong f (HomotopyCategory.homMk φ.toTruncated)
      (HomotopyCategory.homMk k.toTruncated)) : IsUniversalArrow F ε := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre p (nerveEquiv.symm x)
  have := quasicategory_fibre p (nerveEquiv.symm y)
  -- components of the family, between the fibres
  let g : B ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ e
  have g₀ : ι₀ ≫ g = e₀ ≫ (fibre p (nerveEquiv.symm x)).ι := by
    rw [← Category.assoc, he₀]
    refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have g₁ : ι₁ ≫ g = F ≫ (fibre p (nerveEquiv.symm y)).ι := by
    rw [← Category.assoc, hF]
    refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  let χ := MapEdge.component g g₀ g₁
  have hχ : ∀ b, (χ b).edge = cylinderEdge e b := fun b => yonedaEquiv_swap_eq_cylinderEdge e b
  obtain ⟨i, j, hi, hj, hij, hkj⟩ :=
    (isUniversalAlong_of_isUniversalArrow he hco he₀ heq hF hU (χ b₀)
      (ε₀.map (fibre p (nerveEquiv.symm y)).ι) (hχ b₀) rfl).exists_iso
      (isUniversalAlong_homMk_congr (φ' := χ b) (k' := ε.map (fibre p (nerveEquiv.symm y)).ι)
        (hφ.trans (hχ b).symm) hk h)
  -- the isomorphism between the objects of the model
  let E := mapHomotopyCategory ((truncation 2).map e₀)
  have : E.IsEquivalence := isEquivalence_hoFunctor_map heq
  obtain ⟨m, hm⟩ := @exists_fibreHo_map_eq _ _ _ p _ x (e₀.app _ b₀) (e₀.app _ b) i.hom hi
  obtain ⟨m', rfl⟩ := E.map_surjective (X := HomotopyCategory.mk (V := (truncation 2).obj B) b₀)
    (Y := HomotopyCategory.mk b) m
  obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq (E := B) m'
  have hiso : IsIso (HomotopyCategory.homMk (V := (truncation 2).obj B) γ.toTruncated) := by
    obtain ⟨n, hn⟩ := @exists_fibreHo_map_eq _ _ _ p _ x (e₀.app _ b) (e₀.app _ b₀) i.inv
      (IsHomLift.lift_id_inv (indexFunctor p) x i)
    have : IsIso (E.map (HomotopyCategory.homMk γ.toTruncated)) :=
      ⟨n, fibreHo_map_injective (p := p) (a := x) (((fibreHo p x).map_comp _ _).trans
          ((congrArg₂ (· ≫ ·) hm hn).trans (i.hom_inv_id.trans ((fibreHo p x).map_id
            (HomotopyCategory.mk (V := (truncation 2).obj
              (fibre p (nerveEquiv.symm x) : SSet.{max u v})) (e₀.app _ b₀))).symm))),
        fibreHo_map_injective (p := p) (a := x) (((fibreHo p x).map_comp _ _).trans
          ((congrArg₂ (· ≫ ·) hn hm).trans (i.inv_hom_id.trans ((fibreHo p x).map_id
            (HomotopyCategory.mk (V := (truncation 2).obj
              (fibre p (nerveEquiv.symm x) : SSet.{max u v})) (e₀.app _ b))).symm)))⟩
    exact isIso_of_fully_faithful E _
  -- the arrows correspond
  erw [Truncated.mapHomotopyCategory_homMk] at hm
  replace hm : HomotopyCategory.homMk ((γ.map e₀).map (fibre p (nerveEquiv.symm x)).ι).toTruncated =
      i.hom := (fibreHo_map_homMk (γ.map e₀)).symm.trans hm
  have hcar := isStronglyCocartesian_homMk_cylinderEdge he (hco b₀) (χ b₀) (hχ b₀)
  have := isHomLift_homMk_fibre (γ.map F)
  have hjγ : j.hom =
      HomotopyCategory.homMk ((γ.map F).map (fibre p (nerveEquiv.symm y)).ι).toTruncated := by
    refine @Functor.IsStronglyCocartesian.ext _ _ _ _ (indexFunctor p) _ _ _ _ f
      (HomotopyCategory.homMk (χ b₀).toTruncated) hcar _ _ (𝟙 y) _ _ hj this ?_
    rw [hij, ← hm]
    exact (homMk_component_square g g₀ g₁ γ).symm
  refine hU.of_homMk_eq γ (fibreHo_map_injective (p := p) (a := y) ?_)
  refine ((fibreHo p y).map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) (fibreHo_map_homMk ε₀) (fibreHo_map_homMk (γ.map F))).trans ?_)
  refine Eq.trans ?_ (fibreHo_map_homMk ε).symm
  exact (congrArg (_ ≫ ·) hjγ.symm).trans hkj

end InfinityCat
