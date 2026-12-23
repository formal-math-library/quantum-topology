import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.Descent.ModelUniversal
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Initial arrows into a model of a fibre

Let `p : X ⟶ N(P)` be a coCartesian fibration, `e : Δ[1] ⊗ B ⟶ X` a family over `f : x ⟶ y` with
coCartesian components whose start is an equivalence of `B` with the fibre over `x`, and `c` an
object over `y`.  If transport along `f` has a left adjoint then the vertical arrows from `c` to
the end of `e` have an initial vertex, and a vertex is initial exactly when, with the component of
`e`, it is a pair universal along `f` in the homotopy category.  So squares that preserve universal
pairs carry initial arrows to initial arrows (compare Lurie, *Higher algebra*, proof of
Corollary 4.7.5.3).

## Main results

* `InfinityCat.vertArrows.exists_isStronglyInitial`: initial arrows exist.
* `InfinityCat.vertArrows.isUniversalAlong_of_isStronglyInitial`,
  `InfinityCat.vertArrows.isStronglyInitial_of_isUniversalAlong`: the criterion.
* `InfinityCat.vertArrows.isStronglyInitial_of_preservesUniversalAlong`: the transport of an
  initial arrow along a square.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

namespace vertArrows

section Vertices

variable {N S X₁ : SSet.{u}} {q : N ⟶ S} {c : N _⦋0⦌} {G : X₁ ⟶ N}

/-- The edge of `N` of a vertical arrow out of `c`. -/
noncomputable def arrowEdgeAt (η : (vertArrows q (SSet.const c : Δ[0] ⟶ N) G) _⦋0⦌) :
    Edge c (G.app _ ((π₁ q (SSet.const c : Δ[0] ⟶ N) G).app _ η)) :=
  Edge.mk (cylinderEdge (arrow (SSet.yonedaEquiv.symm η)) (stdSimplex.obj₀Equiv.symm 0))
    (by
      rw [δ_one_cylinderEdge, endIncl_zero_arrow, comp_const, comp_const]
      exact const_app_vertex c _)
    (by
      rw [δ_zero_cylinderEdge, endIncl_one_arrow, SSet.yonedaEquiv_symm_zero, const_comp]
      exact const_app_vertex _ _)

/-- A vertical arrow out of `c` is determined by its object and its edge. -/
theorem vertex_ext {η η' : (vertArrows q (SSet.const c : Δ[0] ⟶ N) G) _⦋0⦌}
    (h₁ : (π₁ q (SSet.const c : Δ[0] ⟶ N) G).app _ η = (π₁ q (SSet.const c : Δ[0] ⟶ N) G).app _ η')
    (h : (arrowEdgeAt η).edge = (arrowEdgeAt η').edge) : η = η' := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · have e : fst (Δ[1] : SSet.{u}) Δ[0] ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h' := SSet.yonedaEquiv.injective h
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) e.symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) h').trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.id_comp _)))))

variable [InnerFibration q] {s : S _⦋0⦌} {F : X₁ ⟶ fibre q s}

omit [InnerFibration q] in
/-- The vertical arrows from an object over `s` to the values of a map into the fibre over `s` are
the objects under it along that map. -/
theorem exists_isIso_underObjects (hF : F ≫ (fibre q s).ι = G) (z : (fibre q s : SSet.{u}) _⦋0⦌)
    (hz : z.1 = c) :
    ∃ Φ : underObjects F z ⟶ vertArrows q (SSet.const c : Δ[0] ⟶ N) G, IsIso Φ ∧
      ∀ {b : X₁ _⦋0⦌} (ε : Edge z (F.app _ b)),
        (π₁ q (SSet.const c : Δ[0] ⟶ N) G).app _ (Φ.app _ (underObjects.ofEdge ε)) = b ∧
          (arrowEdgeAt (Φ.app _ (underObjects.ofEdge ε))).edge = ε.edge.1 := by
  subst hz hF
  let swap : ∀ T : SSet.{u}, Δ[1] ⊗ T ⟶ T ⊗ Δ[1] := fun T => lift (snd _ _) (fst _ _)
  have hswap : ∀ (T : SSet.{u}), endIncl 0 T ≫ swap T = ι₀ ∧ endIncl 1 T ≫ swap T = ι₁ :=
    fun T => ⟨CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap]),
      CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])⟩
  have hswap' : ∀ (T : SSet.{u}), lift (snd T Δ[1]) (fst T Δ[1]) ≫ swap T = 𝟙 _ :=
    fun T => CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦa⟩ := exists_lift (q := q) (f₀ := (SSet.const z.1 : Δ[0] ⟶ N))
    (f₁ := F ≫ (fibre q s).ι) (T := underObjects F z) (stdSimplex.isTerminalObj₀.from _)
    (underObjects.base F z) (swap _ ≫ underObjects.homotopy (𝟙 _) ≫ (fibre q s).ι)
    (by
      rw [reassoc_of% (hswap _).1,
        reassoc_of% (underObjects.homotopy_ends (𝟙 (underObjects F z))).1,
        const_comp, comp_const]
      rfl)
    (by
      rw [reassoc_of% (hswap _).2,
        reassoc_of% (underObjects.homotopy_ends (𝟙 (underObjects F z))).2])
    (by
      rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const, const_comp,
        comp_const, comp_const]
      exact congrArg SSet.const ((vertex_mem_fibre_iff q s _).1 z.2).symm)
  let H : (vertArrows q (SSet.const z.1 : Δ[0] ⟶ N) (F ≫ (fibre q s).ι)) ⊗ Δ[1] ⟶
      (fibre q s : SSet.{u}) :=
    Subcomplex.lift (lift (snd _ _) (fst _ _) ≫ arrow (𝟙 _)) (range_le_fibre _ _ _ (by
      rw [Category.assoc, arrow_comp_proj, const_comp, comp_const, comp_const, comp_const,
        comp_const]
      exact congrArg SSet.const ((vertex_mem_fibre_iff q s _).1 z.2)))
  have hHι : H ≫ (fibre q s).ι = lift (snd _ _) (fst _ _) ≫ arrow (𝟙 _) := Subcomplex.lift_ι _ _
  let Ψ : vertArrows q (SSet.const z.1 : Δ[0] ⟶ N) (F ≫ (fibre q s).ι) ⟶ underObjects F z :=
    underObjects.mk (π₁ _ _ _) H
      ((cancel_mono (fibre q s).ι).1 (by
        rw [Category.assoc, hHι, const_comp, ← Category.assoc ι₀]
        have e : ι₀ ≫ lift (snd _ _) (fst _ _) =
            endIncl 0 (vertArrows q (SSet.const z.1 : Δ[0] ⟶ N) (F ≫ (fibre q s).ι)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [e, endIncl_zero_arrow, Category.id_comp, comp_const]
        rfl))
      ((cancel_mono (fibre q s).ι).1 (by
        rw [Category.assoc, hHι, ← Category.assoc ι₁]
        have e : ι₁ ≫ lift (snd _ _) (fst _ _) =
            endIncl 1 (vertArrows q (SSet.const z.1 : Δ[0] ⟶ N) (F ≫ (fibre q s).ι)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [e, endIncl_one_arrow, Category.id_comp, Category.assoc]))
  have h₁ : Φ ≫ Ψ = 𝟙 _ := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, hΦ₁, Category.id_comp]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk]
      refine (cancel_mono (fibre q s).ι).1 ?_
      rw [Category.assoc, hHι]
      have e : Φ ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) =
          lift (snd _ _) (fst _ _) ≫ (Δ[1] : SSet.{u}) ◁ Φ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [reassoc_of% e, ← arrow_comp, Category.comp_id, hΦa, reassoc_of% (hswap' _)]
  have h₂ : Ψ ≫ Φ = 𝟙 _ := by
    refine hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
    · rw [Category.assoc, hΦ₁, underObjects.mk_base, Category.id_comp]
    · rw [arrow_comp, hΦa]
      have e : (Δ[1] : SSet.{u}) ◁ Ψ ≫ swap _ = swap _ ≫ Ψ ▷ Δ[1] :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])
      rw [reassoc_of% e, ← Category.assoc (Ψ ▷ _), ← underObjects.homotopy_comp, Category.comp_id,
        underObjects.homotopy_mk, hHι, ← Category.assoc]
      refine (congrArg (· ≫ arrow (𝟙 _)) ?_).trans (Category.id_comp _)
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])
  refine ⟨Φ, ⟨Ψ, h₁, h₂⟩, fun {b} ε => ⟨?_, ?_⟩⟩
  · rw [← NatTrans.comp_app_apply, hΦ₁]
    exact underObjects.base_ofEdge ε
  · change cylinderEdge (arrow (SSet.yonedaEquiv.symm _)) _ = _
    rw [← SSet.yonedaEquiv_symm_comp, arrow_comp, hΦa, SSet.yonedaEquiv_symm_zero]
    have e : (Δ[1] : SSet.{u}) ◁ (SSet.const (underObjects.ofEdge ε) : Δ[0] ⟶ underObjects F z) ≫
        swap _ = swap _ ≫ (SSet.const (underObjects.ofEdge ε) : Δ[0] ⟶ underObjects F z) ▷ Δ[1] :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])
    rw [reassoc_of% e, ← Category.assoc ((SSet.const _ : Δ[0] ⟶ _) ▷ _),
      ← underObjects.homotopy_comp, Category.comp_id, underObjects.homotopy_const_ofEdge,
      cylinderEdge]
    simp only [swap, Category.assoc, lift_snd_assoc, lift_fst_assoc]
    rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

omit [InnerFibration q] in
/-- Every vertical arrow out of an object over `s` is given by an edge of the fibre. -/
theorem exists_edge_fibre (hF : F ≫ (fibre q s).ι = G) (z : (fibre q s : SSet.{u}) _⦋0⦌)
    (hz : z.1 = c) (η : (vertArrows q (SSet.const c : Δ[0] ⟶ N) G) _⦋0⦌) :
    ∃ ε : Edge z (F.app _ ((π₁ q (SSet.const c : Δ[0] ⟶ N) G).app _ η)),
      ε.edge.1 = (arrowEdgeAt η).edge := by
  subst hz hF
  let H : Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift
    (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ arrow (SSet.yonedaEquiv.symm η))
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, arrow_comp_proj, const_comp, comp_const, comp_const, comp_const,
        comp_const]
      exact congrArg SSet.const ((vertex_mem_fibre_iff q s _).1 z.2)))
  exact ⟨Edge.mk (SSet.yonedaEquiv H) (Subtype.ext (arrowEdgeAt η).src_eq)
    (Subtype.ext (arrowEdgeAt η).tgt_eq), rfl⟩

omit [InnerFibration q] in
/-- A vertical arrow is strongly initial exactly when its edge is a universal arrow. -/
theorem isStronglyInitial_iff_isUniversalArrow [Quasicategory X₁]
    [Quasicategory (fibre q s : SSet.{u})] (hF : F ≫ (fibre q s).ι = G)
    {z : (fibre q s : SSet.{u}) _⦋0⦌} (hz : z.1 = c)
    (η : (vertArrows q (SSet.const c : Δ[0] ⟶ N) G) _⦋0⦌) {b : X₁ _⦋0⦌}
    (hb : (π₁ q (SSet.const c : Δ[0] ⟶ N) G).app _ η = b) (ε : Edge z (F.app _ b))
    (hε : ε.edge.1 = (arrowEdgeAt η).edge) :
    IsStronglyInitial η ↔ IsUniversalArrow F ε := by
  obtain ⟨Φ, hΦ, hΦε⟩ := exists_isIso_underObjects hF z hz
  obtain ⟨h₁, h₂⟩ := hΦε ε
  rw [vertex_ext (hb.trans h₁.symm) (hε.symm.trans h₂.symm), isStronglyInitial_app_iff_of_isIso]
  exact ⟨underObjects.isUniversalArrow_of_isStronglyInitial,
    underObjects.isStronglyInitial_of_isUniversalArrow⟩

end Vertices

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} {p : X ⟶ nerve P} [InnerFibration p]
  {x y : P} {f : x ⟶ y} {B : SSet.{max u v}} [Quasicategory B] {e : Δ[1] ⊗ B ⟶ X}

omit [InnerFibration p] [Quasicategory B] in
/-- The end of a family over `f` factors through the fibre over the target. -/
theorem exists_end_fibre (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) :
    ∃ F : B ⟶ (fibre p (nerveEquiv.symm y) : SSet.{max u v}),
      F ≫ (fibre p (nerveEquiv.symm y)).ι = endIncl 1 B ≫ e := by
  refine ⟨Subcomplex.lift (endIncl 1 B ≫ e) (range_le_fibre _ _ _ ?_), Subcomplex.lift_ι _ _⟩
  rw [Category.assoc, he, lift_fst_assoc, const_comp, yonedaEquiv_symm_app_one]
  exact congrArg SSet.const (nerve.edgeMk f).tgt_eq

omit [Quasicategory B] in
/-- The end of a model of a fibre is its start followed by a transport, up to natural
equivalence. -/
theorem areNaturallyEquivalent_end (hp : IsCoCartesianFibration p) (t : Transport p f)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    {e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{max u v})}
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e)
    {F : B ⟶ (fibre p (nerveEquiv.symm y) : SSet.{max u v})}
    (hF : F ≫ (fibre p (nerveEquiv.symm y)).ι = endIncl 1 B ≫ e) :
    AreNaturallyEquivalent (e₀ ≫ t.functor.hom) F := by
  let h : (fibre p (nerveEquiv.symm x) : SSet.{max u v}) ⊗ Δ[1] ⟶ X := t.homotopy
  let G : (fibre p (nerveEquiv.symm x) : SSet.{max u v}) ⟶ fibre p (nerveEquiv.symm y) :=
    t.functor.hom
  have h₀ : ι₀ ≫ h = (fibre p (nerveEquiv.symm x)).ι := t.ι₀_homotopy
  have h₁ : ι₁ ≫ h = G ≫ (fibre p (nerveEquiv.symm y)).ι := t.ι₁_homotopy
  have hc : IsCoCartesianTransformation p (nerve.edgeMk f).edge h := t.isCoCartesian
  change AreNaturallyEquivalent (e₀ ≫ G) F
  refine hp.areNaturallyEquivalent_transport (nerve.edgeMk f) (h := e₀ ▷ Δ[1] ≫ h)
    (h' := lift (snd _ _) (fst _ _) ≫ e) ⟨?_, fun k => ?_⟩ ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
  · rw [Category.assoc, hc.1, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc.2 _
  · rw [Category.assoc, he, lift_fst_assoc]
  · rw [yonedaEquiv_swap_eq_cylinderEdge]
    exact hco k
  · rw [ι₀_comp_assoc, h₀, ← Category.assoc ι₀, he₀]
    refine (congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_).symm)
    · simp
    · simp
  · rw [ι₁_comp_assoc, h₁, Category.assoc]
  · rw [hF, ← Category.assoc ι₁]
    refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- The end of a model of a fibre has a left adjoint when transport along the morphism has one. -/
theorem exists_adjunction_end (hp : IsCoCartesianFibration p) (t : Transport p f)
    {L : fibreQCat p y ⟶ fibreQCat p x} (adj : Bicategory.Adjunction L t.functor)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    {e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{max u v})}
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    (F : B ⟶ (fibre p (nerveEquiv.symm y) : SSet.{max u v}))
    (hF : F ≫ (fibre p (nerveEquiv.symm y)).ι = endIncl 1 B ≫ e) :
    ∃ L' : fibreQCat p y ⟶ (⟨B, inferInstance⟩ : SSet.QCat.{max u v}),
      Nonempty (InfinityCat.Adjunction L' (ObjectProperty.homMk F)) := by
  have := quasicategory_of_innerFibration p
  let E₀ : (⟨B, inferInstance⟩ : SSet.QCat.{max u v}) ⟶ fibreQCat p x := ObjectProperty.homMk e₀
  obtain ⟨Ψ, -, ⟨adj₀⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := E₀) heq
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
    (f := E₀ ≫ t.functor) (g := ObjectProperty.homMk F)
    (areNaturallyEquivalent_end hp t he hco he₀ hF)
  exact ⟨L ≫ Ψ, (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2
    ((adj.comp adj₀).nonempty_of_isoRight i)⟩

/-- **An initial arrow exists**: a left adjoint of transport along `f` gives one into every
model. -/
theorem exists_isStronglyInitial (hp : IsCoCartesianFibration p) (t : Transport p f)
    {L : fibreQCat p y ⟶ fibreQCat p x} (adj : Bicategory.Adjunction L t.functor)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    (e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{max u v}))
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    {c : X _⦋0⦌} (hc : p.app _ c = nerveEquiv.symm y) :
    ∃ η : (vertArrows p (SSet.const c : Δ[0] ⟶ X) (endIncl 1 B ≫ e)) _⦋0⦌,
      IsStronglyInitial η := by
  have := quasicategory_fibre p (nerveEquiv.symm y)
  obtain ⟨F, hF⟩ := exists_end_fibre he
  obtain ⟨L', ⟨adj'⟩⟩ := exists_adjunction_end hp t adj he hco he₀ heq F hF
  let z : (fibre p (nerveEquiv.symm y) : SSet.{max u v}) _⦋0⦌ :=
    ⟨c, (vertex_mem_fibre_iff p _ c).2 hc⟩
  obtain ⟨-, -, hu⟩ := adj'.isUnitTransformation
  obtain ⟨ε, -, hε⟩ := hu z
  obtain ⟨Φ, hΦ, hΦε⟩ := exists_isIso_underObjects hF z rfl
  exact ⟨Φ.app _ (underObjects.ofEdge ε), (isStronglyInitial_app_iff_of_isIso Φ _).2
    (underObjects.isStronglyInitial_of_isUniversalArrow hε)⟩

/-- **Initial arrows are universal along the morphism.** -/
theorem isUniversalAlong_of_isStronglyInitial
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    {e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{max u v})}
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    {c : X _⦋0⦌} (hc : p.app _ c = nerveEquiv.symm y)
    {η : (vertArrows p (SSet.const c : Δ[0] ⟶ X) (endIncl 1 B ≫ e)) _⦋0⦌}
    (hη : IsStronglyInitial η) {a a' c' : X _⦋0⦌} (φ : Edge a a') (k : Edge c' a')
    (hφ : φ.edge =
      cylinderEdge e ((π₁ p (SSet.const c : Δ[0] ⟶ X) (endIncl 1 B ≫ e)).app _ η))
    (hk : k.edge = (arrowEdgeAt η).edge) :
    (indexFunctor p).IsUniversalAlong f (HomotopyCategory.homMk φ.toTruncated)
      (HomotopyCategory.homMk k.toTruncated) := by
  have := quasicategory_fibre p (nerveEquiv.symm y)
  obtain ⟨F, hF⟩ := exists_end_fibre he
  let z : (fibre p (nerveEquiv.symm y) : SSet.{max u v}) _⦋0⦌ :=
    ⟨c, (vertex_mem_fibre_iff p _ c).2 hc⟩
  obtain ⟨ε, hε⟩ := exists_edge_fibre hF z rfl η
  have hz : z.1 = c := rfl
  have hU : IsUniversalArrow F ε :=
    (isStronglyInitial_iff_isUniversalArrow (q := p) (s := nerveEquiv.symm y) (G := endIncl 1 B ≫ e)
      hF hz η rfl ε hε).1 hη
  exact isUniversalAlong_of_isUniversalArrow he hco he₀ heq hF hU φ k hφ (hk.trans hε.symm)

/-- **Universal pairs are initial arrows**, as soon as an initial arrow exists. -/
theorem isStronglyInitial_of_isUniversalAlong
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    {e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{max u v})}
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    {c : X _⦋0⦌} (hc : p.app _ c = nerveEquiv.symm y)
    {η₀ : (vertArrows p (SSet.const c : Δ[0] ⟶ X) (endIncl 1 B ≫ e)) _⦋0⦌}
    (hη₀ : IsStronglyInitial η₀)
    (η : (vertArrows p (SSet.const c : Δ[0] ⟶ X) (endIncl 1 B ≫ e)) _⦋0⦌)
    {a a' c' : X _⦋0⦌} (φ : Edge a a') (k : Edge c' a')
    (hφ : φ.edge =
      cylinderEdge e ((π₁ p (SSet.const c : Δ[0] ⟶ X) (endIncl 1 B ≫ e)).app _ η))
    (hk : k.edge = (arrowEdgeAt η).edge)
    (h : (indexFunctor p).IsUniversalAlong f (HomotopyCategory.homMk φ.toTruncated)
      (HomotopyCategory.homMk k.toTruncated)) : IsStronglyInitial η := by
  have := quasicategory_fibre p (nerveEquiv.symm y)
  obtain ⟨F, hF⟩ := exists_end_fibre he
  let z : (fibre p (nerveEquiv.symm y) : SSet.{max u v}) _⦋0⦌ :=
    ⟨c, (vertex_mem_fibre_iff p _ c).2 hc⟩
  obtain ⟨ε₀, hε₀⟩ := exists_edge_fibre hF z rfl η₀
  obtain ⟨ε, hε⟩ := exists_edge_fibre hF z rfl η
  have hz : z.1 = c := rfl
  have hU : IsUniversalArrow F ε₀ :=
    (isStronglyInitial_iff_isUniversalArrow (q := p) (s := nerveEquiv.symm y) (G := endIncl 1 B ≫ e)
      hF hz η₀ rfl ε₀ hε₀).1 hη₀
  refine (isStronglyInitial_iff_isUniversalArrow (q := p) (s := nerveEquiv.symm y)
    (G := endIncl 1 B ≫ e) hF hz η rfl ε hε).2 ?_
  exact isUniversalArrow_of_isUniversalAlong he hco he₀ heq hF hU φ k hφ (hk.trans hε.symm) h

/-- **Squares that preserve universal pairs carry initial arrows to initial arrows.** -/
theorem isStronglyInitial_of_preservesUniversalAlong {x' y' : P} {f' : x' ⟶ y'} {u : x ⟶ x'}
    {v : y ⟶ y'} (hp : IsCoCartesianFibration p)
    (hP : (indexFunctor p).PreservesUniversalAlong f u v f')
    {B' : SSet.{max u v}} [Quasicategory B'] {e' : Δ[1] ⊗ B' ⟶ X}
    (t' : Transport p f') {L' : fibreQCat p y' ⟶ fibreQCat p x'}
    (adj' : Bicategory.Adjunction L' t'.functor)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    {e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{max u v})}
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    (he' : e' ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f').edge)
    (hco' : ∀ b, IsCoCartesianEdge p (cylinderEdge e' b))
    {e₀' : B' ⟶ (fibre p (nerveEquiv.symm x') : SSet.{max u v})}
    (he₀' : e₀' ≫ (fibre p (nerveEquiv.symm x')).ι = endIncl 0 B' ≫ e') (heq' : IsEquivalence e₀')
    {c c' : X _⦋0⦌} (hc : p.app _ c = nerveEquiv.symm y)
    {η : (vertArrows p (SSet.const c : Δ[0] ⟶ X) (endIncl 1 B ≫ e)) _⦋0⦌}
    (hη : IsStronglyInitial η)
    (η' : (vertArrows p (SSet.const c' : Δ[0] ⟶ X) (endIncl 1 B' ≫ e')) _⦋0⦌)
    {a b a₁ b₁ : X _⦋0⦌} (φ : Edge a b) (k : Edge c b) (φ' : Edge a₁ b₁) (k' : Edge c' b₁)
    (hφ : φ.edge = cylinderEdge e ((π₁ p (SSet.const c : Δ[0] ⟶ X) (endIncl 1 B ≫ e)).app _ η))
    (hk : k.edge = (arrowEdgeAt η).edge)
    (hφ' : φ'.edge =
      cylinderEdge e' ((π₁ p (SSet.const c' : Δ[0] ⟶ X) (endIncl 1 B' ≫ e')).app _ η'))
    (hk' : k'.edge = (arrowEdgeAt η').edge)
    (χa : Edge a a₁) (χb : Edge b b₁) (χc : Edge c c')
    (hua : IsCoCartesianEdge p χa.edge) (hua' : p.app _ χa.edge = (nerve.edgeMk u).edge)
    (hvb : IsCoCartesianEdge p χb.edge) (hvb' : p.app _ χb.edge = (nerve.edgeMk v).edge)
    (hvc : IsCoCartesianEdge p χc.edge) (hvc' : p.app _ χc.edge = (nerve.edgeMk v).edge)
    (hsq : HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk χb.toTruncated =
      HomotopyCategory.homMk χa.toTruncated ≫ HomotopyCategory.homMk φ'.toTruncated)
    (hsq' : HomotopyCategory.homMk χc.toTruncated ≫ HomotopyCategory.homMk k'.toTruncated =
      HomotopyCategory.homMk k.toTruncated ≫ HomotopyCategory.homMk χb.toTruncated) :
    IsStronglyInitial η' := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre p (nerveEquiv.symm y')
  have hc' : p.app _ c' = nerveEquiv.symm y' := by
    rw [← χc.tgt_eq, δ_naturality_apply, hvc']
    exact (nerve.edgeMk v).tgt_eq
  obtain ⟨η₀, hη₀⟩ := exists_isStronglyInitial hp t' adj' he' hco' e₀' he₀' heq' hc'
  obtain ⟨F, hF⟩ := exists_end_fibre he'
  obtain ⟨ε', hε'⟩ := exists_edge_fibre hF ⟨c', (vertex_mem_fibre_iff p _ c').2 hc'⟩ rfl η'
  refine isStronglyInitial_of_isUniversalAlong he' hco' he₀' heq' hc' hη₀ η' φ' k' hφ' hk'
    (hP _ _ (isUniversalAlong_of_isStronglyInitial he hco he₀ heq hc hη φ k hφ hk) _ _ _ _ _
      (IsCoCartesianEdge.isStronglyCocartesian_homMk hua u hua')
      (IsCoCartesianEdge.isStronglyCocartesian_homMk hvb v hvb')
      (IsCoCartesianEdge.isStronglyCocartesian_homMk hvc v hvc')
      (isStronglyCocartesian_homMk_cylinderEdge he' (hco' _) φ' hφ') ?_ hsq hsq')
  have key : ∀ {r s : X _⦋0⦌} (l : Edge r s) {r' s' : (fibreQCat p y').obj _⦋0⦌}
      (l' : Edge (X := (fibre p (nerveEquiv.symm y') : SSet.{max u v})) r' s'),
      l.edge = l'.edge.1 → (indexFunctor p).IsHomLift (𝟙 y')
        (HomotopyCategory.homMk l.toTruncated) := by
    intro r s l r' s' l' hl
    obtain rfl : r = r'.1 := l.src_eq.symm.trans ((congrArg _ hl).trans
      (l'.map (fibre p (nerveEquiv.symm y')).ι).src_eq)
    obtain rfl : s = s'.1 := l.tgt_eq.symm.trans ((congrArg _ hl).trans
      (l'.map (fibre p (nerveEquiv.symm y')).ι).tgt_eq)
    rw [show l = l'.map (fibre p (nerveEquiv.symm y')).ι from SSet.Edge.ext hl]
    exact isHomLift_homMk_fibre l'
  exact key k' ε' (hk'.trans hε'.symm)

end vertArrows

end InfinityCat
