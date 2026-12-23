import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Descent.InitialArrows
import Canon.Lemmas.InfinityCat.Descent.TransportCartesian
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows

/-!
# Terminal arrows out of a model of a fibre

Let `p : X ⟶ N(P)` be a coCartesian fibration, `e : Δ[1] ⊗ B ⟶ X` a family over `f : x ⟶ y` with
coCartesian components whose start is an equivalence of `B` with the fibre over `x`, and `c` an
object over `y`.  If transport along `f` has a right adjoint then the vertical arrows from the end
of `e` to `c` have a final vertex, and a vertex is final exactly when the component of `e`
followed by it is cartesian over `f` in the homotopy category.  So squares that preserve cartesian
arrows carry terminal arrows to terminal arrows (compare Lurie, *Higher algebra*, proof of
Corollary 4.7.5.3).

## Main results

* `InfinityCat.vertArrows.exists_isStronglyFinal`: terminal arrows exist.
* `InfinityCat.vertArrows.isStronglyFinal_iff_isCartesian`: the criterion.
* `InfinityCat.vertArrows.isStronglyFinal_of_preservesCartesianAlong`: the transport of a terminal
  arrow along a square.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- The opposite of a right fibration is a left fibration. -/
theorem IsRightFibration.leftFibrations_opFunctor {Y Z : SSet.{u}} {q : Y ⟶ Z}
    (hq : IsRightFibration q) : leftFibrations (opFunctor.map q) := by
  rintro _ _ _ ⟨i, hi⟩
  refine (opEquivalence.toAdjunction.hasLiftingProperty_iff _ q).1 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left (JoyalHorn.opHornArrowIso i) q).2
    ⟨fun {a b} sq => ?_⟩
  obtain ⟨σ, h₁, h₂⟩ := hq _ i.rev (by simpa [← Fin.rev_last] using Fin.rev_lt_rev.2 hi) a b sq.w
  exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩

/-- The projection of `F / d` to the source is conservative. -/
theorem overObjects.isConservative_base {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (d : D _⦋0⦌) : IsConservative (overObjects.base F d) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  rw [← isConservative_opFunctor_map_iff]
  exact isConservative_of_leftFibrations
    (overObjects.liftsHomotopiesFromOne_base F d).isRightFibration.leftFibrations_opFunctor

namespace vertArrows

section Vertices

variable {N S X₀ : SSet.{u}} {q : N ⟶ S} {c : N _⦋0⦌} {G : X₀ ⟶ N}

/-- The edge of `N` of a vertical arrow into `c`. -/
noncomputable def arrowEdgeTo (η : (vertArrows q G (SSet.const c : Δ[0] ⟶ N)) _⦋0⦌) :
    Edge (G.app _ ((π₀ q G (SSet.const c : Δ[0] ⟶ N)).app _ η)) c :=
  Edge.mk (cylinderEdge (arrow (SSet.yonedaEquiv.symm η)) (stdSimplex.obj₀Equiv.symm 0))
    (by
      rw [δ_one_cylinderEdge, endIncl_zero_arrow, SSet.yonedaEquiv_symm_zero, const_comp]
      exact const_app_vertex _ _)
    (by
      rw [δ_zero_cylinderEdge, endIncl_one_arrow, comp_const, comp_const]
      exact const_app_vertex c _)

/-- A vertical arrow into `c` is determined by its object and its edge. -/
theorem vertex_ext_to {η η' : (vertArrows q G (SSet.const c : Δ[0] ⟶ N)) _⦋0⦌}
    (h₀ : (π₀ q G (SSet.const c : Δ[0] ⟶ N)).app _ η = (π₀ q G (SSet.const c : Δ[0] ⟶ N)).app _ η')
    (h : (arrowEdgeTo η).edge = (arrowEdgeTo η').edge) : η = η' := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₀]
  · have e : fst (Δ[1] : SSet.{u}) Δ[0] ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h' := SSet.yonedaEquiv.injective h
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) e.symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) h').trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.id_comp _)))))

variable [InnerFibration q] {s : S _⦋0⦌} {F : X₀ ⟶ fibre q s}

omit [InnerFibration q] in
/-- The vertical arrows from the values of a map into the fibre over `s` to an object over `s`
are the objects over it along that map. -/
theorem exists_isIso_overObjects (hF : F ≫ (fibre q s).ι = G) (z : (fibre q s : SSet.{u}) _⦋0⦌)
    (hz : z.1 = c) :
    ∃ Φ : overObjects F z ⟶ vertArrows q G (SSet.const c : Δ[0] ⟶ N), IsIso Φ ∧
      ∀ {b : X₀ _⦋0⦌} (ε : Edge (F.app _ b) z),
        (π₀ q G (SSet.const c : Δ[0] ⟶ N)).app _
            (Φ.app _ (SSet.yonedaEquiv (overObjects.pointOfEdge ε))) = b ∧
          (arrowEdgeTo (Φ.app _ (SSet.yonedaEquiv (overObjects.pointOfEdge ε)))).edge =
            ε.edge.1 := by
  subst hz hF
  let swap : ∀ T : SSet.{u}, Δ[1] ⊗ T ⟶ T ⊗ Δ[1] := fun T => lift (snd _ _) (fst _ _)
  have hswap : ∀ (T : SSet.{u}), endIncl 0 T ≫ swap T = ι₀ ∧ endIncl 1 T ≫ swap T = ι₁ :=
    fun T => ⟨CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap]),
      CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])⟩
  have hswap' : ∀ (T : SSet.{u}), lift (snd T Δ[1]) (fst T Δ[1]) ≫ swap T = 𝟙 _ :=
    fun T => CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦa⟩ := exists_lift (q := q) (f₀ := F ≫ (fibre q s).ι)
    (f₁ := (SSet.const z.1 : Δ[0] ⟶ N)) (T := overObjects F z)
    (overObjects.base F z) (stdSimplex.isTerminalObj₀.from _)
    (swap _ ≫ overObjects.homotopy (𝟙 _) ≫ (fibre q s).ι)
    (by
      rw [reassoc_of% (hswap _).1,
        reassoc_of% (overObjects.ι₀_homotopy (𝟙 (overObjects F z)))])
    (by
      rw [reassoc_of% (hswap _).2,
        reassoc_of% (overObjects.ι₁_homotopy (𝟙 (overObjects F z))), const_comp, comp_const]
      rfl)
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const,
        comp_const, comp_const, comp_const])
  let H : (vertArrows q (F ≫ (fibre q s).ι) (SSet.const z.1 : Δ[0] ⟶ N)) ⊗ Δ[1] ⟶
      (fibre q s : SSet.{u}) :=
    Subcomplex.lift (lift (snd _ _) (fst _ _) ≫ arrow (𝟙 _)) (range_le_fibre _ _ _ (by
      rw [Category.assoc, arrow_comp_proj, Category.assoc, fibre_ι_comp, comp_const, comp_const,
        comp_const, comp_const, comp_const]))
  have hHι : H ≫ (fibre q s).ι = lift (snd _ _) (fst _ _) ≫ arrow (𝟙 _) := Subcomplex.lift_ι _ _
  let Ψ : vertArrows q (F ≫ (fibre q s).ι) (SSet.const z.1 : Δ[0] ⟶ N) ⟶ overObjects F z :=
    overObjects.mk (π₀ _ _ _) H
      ((cancel_mono (fibre q s).ι).1 (by
        rw [Category.assoc, hHι, ← Category.assoc ι₀]
        have e : ι₀ ≫ lift (snd _ _) (fst _ _) =
            endIncl 0 (vertArrows q (F ≫ (fibre q s).ι) (SSet.const z.1 : Δ[0] ⟶ N)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [e, endIncl_zero_arrow, Category.id_comp, Category.assoc]))
      ((cancel_mono (fibre q s).ι).1 (by
        rw [Category.assoc, hHι, const_comp, ← Category.assoc ι₁]
        have e : ι₁ ≫ lift (snd _ _) (fst _ _) =
            endIncl 1 (vertArrows q (F ≫ (fibre q s).ι) (SSet.const z.1 : Δ[0] ⟶ N)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [e, endIncl_one_arrow, Category.id_comp, comp_const]
        rfl))
  have h₁ : Φ ≫ Ψ = 𝟙 _ := by
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, hΦ₀, Category.id_comp]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
      refine (cancel_mono (fibre q s).ι).1 ?_
      rw [Category.assoc, hHι]
      have e : Φ ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) =
          lift (snd _ _) (fst _ _) ≫ (Δ[1] : SSet.{u}) ◁ Φ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [reassoc_of% e, ← arrow_comp, Category.comp_id, hΦa, reassoc_of% (hswap' _)]
  have h₂ : Ψ ≫ Φ = 𝟙 _ := by
    refine hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hΦ₀, overObjects.mk_base, Category.id_comp]
    · rw [arrow_comp, hΦa]
      have e : (Δ[1] : SSet.{u}) ◁ Ψ ≫ swap _ = swap _ ≫ Ψ ▷ Δ[1] :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])
      rw [reassoc_of% e, ← Category.assoc (Ψ ▷ _), ← overObjects.homotopy_comp, Category.comp_id,
        overObjects.homotopy_mk, hHι, ← Category.assoc]
      refine (congrArg (· ≫ arrow (𝟙 _)) ?_).trans (Category.id_comp _)
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])
  refine ⟨Φ, ⟨Ψ, h₁, h₂⟩, fun {b} ε => ⟨?_, ?_⟩⟩
  · rw [← NatTrans.comp_app_apply, hΦ₀, ← SSet.yonedaEquiv_comp, overObjects.pointOfEdge_base,
      Equiv.apply_symm_apply]
  · change cylinderEdge (arrow (SSet.yonedaEquiv.symm _)) _ = _
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, arrow_comp, hΦa]
    have e : (Δ[1] : SSet.{u}) ◁ overObjects.pointOfEdge ε ≫ swap _ =
        swap _ ≫ overObjects.pointOfEdge ε ▷ Δ[1] :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) (by simp [swap])
    rw [reassoc_of% e, ← Category.assoc (_ ▷ _), ← overObjects.homotopy_comp, Category.comp_id,
      overObjects.homotopy_pointOfEdge, cylinderEdge]
    simp only [swap, Category.assoc, lift_snd_assoc, lift_fst_assoc]
    rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

omit [InnerFibration q] in
/-- Every vertical arrow into an object over `s` is given by an edge of the fibre. -/
theorem exists_edge_fibre_to (hF : F ≫ (fibre q s).ι = G) (z : (fibre q s : SSet.{u}) _⦋0⦌)
    (hz : z.1 = c) (η : (vertArrows q G (SSet.const c : Δ[0] ⟶ N)) _⦋0⦌) :
    ∃ ε : Edge (F.app _ ((π₀ q G (SSet.const c : Δ[0] ⟶ N)).app _ η)) z,
      ε.edge.1 = (arrowEdgeTo η).edge := by
  subst hz hF
  let H : Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift
    (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ arrow (SSet.yonedaEquiv.symm η))
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, arrow_comp_proj, Category.assoc, fibre_ι_comp, comp_const, comp_const,
        comp_const, comp_const, comp_const]))
  exact ⟨Edge.mk (SSet.yonedaEquiv H) (Subtype.ext (arrowEdgeTo η).src_eq)
    (Subtype.ext (arrowEdgeTo η).tgt_eq), rfl⟩

/-- Isomorphisms preserve and detect strongly final vertices. -/
theorem isStronglyFinal_app_iff_of_isIso {Y Y' : SSet.{u}} (φ : Y ⟶ Y') [IsIso φ] (y : Y _⦋0⦌) :
    IsStronglyFinal (φ.app _ y) ↔ IsStronglyFinal y := by
  refine ⟨fun h => ?_, fun h => h.app_of_isIso⟩
  have := h.app_of_isIso (φ := inv φ)
  rwa [← NatTrans.comp_app_apply, IsIso.hom_inv_id] at this

omit [InnerFibration q] in
/-- A vertical arrow is strongly final exactly when its edge is, as an object over `z`. -/
theorem isStronglyFinal_iff_pointOfEdge (hF : F ≫ (fibre q s).ι = G)
    {z : (fibre q s : SSet.{u}) _⦋0⦌} (hz : z.1 = c)
    (η : (vertArrows q G (SSet.const c : Δ[0] ⟶ N)) _⦋0⦌) {b : X₀ _⦋0⦌}
    (hb : (π₀ q G (SSet.const c : Δ[0] ⟶ N)).app _ η = b) (ε : Edge (F.app _ b) z)
    (hε : ε.edge.1 = (arrowEdgeTo η).edge) :
    IsStronglyFinal η ↔ IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) := by
  obtain ⟨Φ, hΦ, hΦε⟩ := exists_isIso_overObjects hF z hz
  obtain ⟨h₁, h₂⟩ := hΦε ε
  rw [vertex_ext_to (hb.trans h₁.symm) (hε.symm.trans h₂.symm), isStronglyFinal_app_iff_of_isIso]

end Vertices

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} {p : X ⟶ nerve P} [InnerFibration p]
  {x y : P} {f : x ⟶ y} {B : SSet.{max u v}} [Quasicategory B] {e : Δ[1] ⊗ B ⟶ X}
  {e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{max u v})}
  {F : B ⟶ (fibre p (nerveEquiv.symm y) : SSet.{max u v})}

omit [InnerFibration p] in
/-- A cartesian composite may be read with the endpoints stated in another way. -/
theorem isCartesian_homMk_congr {R T : P} {g : R ⟶ T} {a b c a' b' c' : X _⦋0⦌}
    {φ : Edge a b} {k : Edge b c} {φ' : Edge a' b'} {k' : Edge b' c'}
    (hφ : φ.edge = φ'.edge) (hk : k.edge = k'.edge)
    (h : (indexFunctor p).IsCartesian g
      (HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk k.toTruncated)) :
    (indexFunctor p).IsCartesian g
      (HomotopyCategory.homMk φ'.toTruncated ≫ HomotopyCategory.homMk k'.toTruncated) := by
  obtain rfl : a = a' := φ.src_eq.symm.trans ((congrArg _ hφ).trans φ'.src_eq)
  obtain rfl : b = b' := φ.tgt_eq.symm.trans ((congrArg _ hφ).trans φ'.tgt_eq)
  obtain rfl : c = c' := k.tgt_eq.symm.trans ((congrArg _ hk).trans k'.tgt_eq)
  obtain rfl := SSet.Edge.ext hφ
  obtain rfl := SSet.Edge.ext hk
  exact h

/-- The end of a model of a fibre has a right adjoint when transport along the morphism has
one. -/
theorem exists_adjunction_end_right (hp : IsCoCartesianFibration p) (t : Transport p f)
    {R : fibreQCat p y ⟶ fibreQCat p x} (adj : Bicategory.Adjunction t.functor R)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    (hF : F ≫ (fibre p (nerveEquiv.symm y)).ι = endIncl 1 B ≫ e) :
    ∃ R' : fibreQCat p y ⟶ (⟨B, inferInstance⟩ : SSet.QCat.{max u v}),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk F) R') := by
  have := quasicategory_of_innerFibration p
  let E₀ : (⟨B, inferInstance⟩ : SSet.QCat.{max u v}) ⟶ fibreQCat p x := ObjectProperty.homMk e₀
  obtain ⟨Ψ, ⟨adj₀⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := E₀) heq
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
    (f := E₀ ≫ t.functor) (g := ObjectProperty.homMk F)
    (areNaturallyEquivalent_end hp t he hco he₀ hF)
  exact ⟨R ≫ Ψ, (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2
    ((adj₀.comp adj).nonempty_of_isoLeft i)⟩

/-- The components of a model, followed by the counit of a right adjoint of its end: the object
over an object of the fibre that they give is strongly final and cartesian over the morphism. -/
theorem exists_isStronglyFinal_isCartesian (hp : IsCoCartesianFibration p) (t : Transport p f)
    {R : fibreQCat p y ⟶ fibreQCat p x} (adj : Bicategory.Adjunction t.functor R)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    (hF : F ≫ (fibre p (nerveEquiv.symm y)).ι = endIncl 1 B ≫ e)
    (z : (fibre p (nerveEquiv.symm y) : SSet.{max u v}) _⦋0⦌) :
    ∃ (b : B _⦋0⦌) (ε : Edge (F.app _ b) z),
      IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) ∧
      ∀ {a a' c' : X _⦋0⦌} (φ : Edge a a') (k : Edge a' c'), φ.edge = cylinderEdge e b →
        k.edge = ε.edge.1 → (indexFunctor p).IsCartesian f
          (HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk k.toTruncated) := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre p (nerveEquiv.symm x)
  have := quasicategory_fibre p (nerveEquiv.symm y)
  obtain ⟨R', ⟨adj'⟩⟩ := exists_adjunction_end_right hp t adj he hco he₀ heq hF
  let b : B _⦋0⦌ := R'.hom.app _ z
  let FQ : (⟨B, inferInstance⟩ : SSet.QCat.{max u v}) ⟶ fibreQCat p y := ObjectProperty.homMk F
  let εH := TwoCells.componentEdge (f := R' ≫ FQ)
    (g := 𝟙 (fibreQCat p y)) adj'.counit adj'.ι₀_counit adj'.ι₁_counit z
  let ε : Edge (F.app _ b) z := Edge.mk εH.edge εH.src_eq εH.tgt_eq
  have hε : overObjects.pointOfEdge ε =
      overObjects.mk (F := F) (d := z) (SSet.const (R'.hom.app _ z))
        ((SSet.const z ▷ Δ[1]) ≫ adj'.counit)
        ((adj'.ι₀_whisker_counit _).trans (congrArg (· ≫ F) (const_comp _ _)))
        (adj'.ι₁_whisker_counit _) := by
    refine overObjects.hom_ext ?_ ?_
    · exact (overObjects.pointOfEdge_base ε).trans
        ((SSet.yonedaEquiv_symm_zero _).trans (overObjects.mk_base _ _ _ _).symm)
    · refine (overObjects.homotopy_pointOfEdge ε).trans
        (Eq.trans ?_ (overObjects.homotopy_mk _ _ _ _).symm)
      change snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        (lift (SSet.const z) (𝟙 Δ[1]) ≫ adj'.counit)) = _
      rw [Equiv.symm_apply_apply]
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ adj'.counit) ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · simp
  refine ⟨b, ε, ?_, ?_⟩
  · rw [hε]
    exact adj'.isStronglyFinal_counitObject z
  -- components of the family, between the fibres
  let g : B ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ e
  have g₀ : ι₀ ≫ g = e₀ ≫ (fibre p (nerveEquiv.symm x)).ι := by
    rw [← Category.assoc, he₀]
    refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have g₁ : ι₁ ≫ g = F ≫ (fibre p (nerveEquiv.symm y)).ι := by
    rw [← Category.assoc, hF]
    refine congrArg (· ≫ e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  let χ : ∀ b : B _⦋0⦌, Edge (e₀.app _ b).1 (F.app _ b).1 := fun b =>
    Edge.mk (MapEdge.component g g₀ g₁ b).edge (MapEdge.component g g₀ g₁ b).src_eq
      (MapEdge.component g g₀ g₁ b).tgt_eq
  have hχ : ∀ b, (χ b).edge = cylinderEdge e b := fun b => yonedaEquiv_swap_eq_cylinderEdge e b
  let ιA : ((truncation 2).obj B).HomotopyCategory ⥤ ((truncation 2).obj X).HomotopyCategory :=
    mapHomotopyCategory ((truncation 2).map e₀) ⋙ fibreHo p x
  let τ : ∀ w : ((truncation 2).obj B).HomotopyCategory, ιA.obj w ⟶ (fibreHo p y).obj
      ((mapHomotopyCategory ((truncation 2).map F)).obj w) := fun w =>
    HomotopyCategory.homMk (χ w.as.as).toTruncated
  have : (mapHomotopyCategory ((truncation 2).map e₀)).IsEquivalence :=
    isEquivalence_hoFunctor_map heq
  let E := mapHomotopyCategory ((truncation 2).map e₀)
  have key := Functor.isCartesian_counit_of_essSurj (π := indexFunctor p) (ιA := ιA)
    (G := mapHomotopyCategory ((truncation 2).map F)) (H := HoCat.functor R') (f := f)
    (fun m => (isFibreModel_fibreHo (p := p) x).isHomLift (E.map m))
    (fun ψ hψ => by
      obtain ⟨m, hm⟩ := (isFibreModel_fibreHo (p := p) x).exists_map_eq ψ hψ
      exact ⟨E.preimage m, (congrArg (fibreHo p x).map (E.map_preimage m)).trans hm⟩)
    (fun a ha => by
      obtain ⟨w, rfl⟩ := (isFibreModel_fibreHo (p := p) x).exists_obj_eq a ha
      exact ⟨E.objPreimage w, (fibreHo p x).mapIso (E.objObjPreimageIso w),
        (isFibreModel_fibreHo (p := p) x).isHomLift _⟩)
    (isFibreModel_fibreHo y) τ
    (fun w => isStronglyCocartesian_homMk_cylinderEdge he (hco w.as.as) (χ w.as.as) (hχ w.as.as))
    (fun {v w} m => by
      obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective v
      obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective w
      obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq (E := B) m
      refine Eq.trans ?_ ((homMk_component_square g g₀ g₁ γ).symm.trans ?_)
      · refine congrArg (· ≫ _) ?_
        erw [Functor.comp_map, Truncated.mapHomotopyCategory_homMk]
        exact fibreHo_map_homMk (γ.map e₀)
      · refine congrArg (_ ≫ ·) ?_
        erw [Truncated.mapHomotopyCategory_homMk]
        exact (fibreHo_map_homMk (γ.map F)).symm)
    adj'.homotopyCategoryAdjunction (HomotopyCategory.mk z)
  intro a a' c' φ k hφ hk
  refine isCartesian_homMk_congr (φ := χ b) (k := ε.map (fibre p (nerveEquiv.symm y)).ι)
    ((hχ b).trans hφ.symm) hk.symm ?_
  exact (congrArg (fun w => (indexFunctor p).IsCartesian f
    (HomotopyCategory.homMk (χ b).toTruncated ≫ w)) (fibreHo_map_homMk ε)).mp key

/-- The vertical arrows from the end of a model: terminal ones are cartesian over the morphism,
and those cartesian over it are terminal. -/
theorem isStronglyFinal_iff_isCartesian (hp : IsCoCartesianFibration p) (t : Transport p f)
    {R : fibreQCat p y ⟶ fibreQCat p x} (adj : Bicategory.Adjunction t.functor R)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    {c : X _⦋0⦌} (hc : p.app _ c = nerveEquiv.symm y)
    (η : (vertArrows p (endIncl 1 B ≫ e) (SSet.const c : Δ[0] ⟶ X)) _⦋0⦌)
    {a a' c' : X _⦋0⦌} (φ : Edge a a') (k : Edge a' c')
    (hφ : φ.edge =
      cylinderEdge e ((π₀ p (endIncl 1 B ≫ e) (SSet.const c : Δ[0] ⟶ X)).app _ η))
    (hk : k.edge = (arrowEdgeTo η).edge) :
    IsStronglyFinal η ↔ (indexFunctor p).IsCartesian f
      (HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk k.toTruncated) := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre p (nerveEquiv.symm x)
  have := quasicategory_fibre p (nerveEquiv.symm y)
  obtain ⟨F, hF⟩ := exists_end_fibre he
  let z : (fibre p (nerveEquiv.symm y) : SSet.{max u v}) _⦋0⦌ :=
    ⟨c, (vertex_mem_fibre_iff p _ c).2 hc⟩
  obtain ⟨b₀, ε₀, hε₀, hcart⟩ :=
    exists_isStronglyFinal_isCartesian hp t adj he hco he₀ heq hF z
  obtain ⟨ε, hε⟩ := exists_edge_fibre_to hF z rfl η
  rw [isStronglyFinal_iff_pointOfEdge (q := p) (s := nerveEquiv.symm y) (G := endIncl 1 B ≫ e) hF
    (z := z) rfl η rfl ε hε]
  -- an edge to the chosen final vertex
  obtain ⟨E⟩ := hε₀.nonempty_edge (SSet.yonedaEquiv (overObjects.pointOfEdge ε))
  have hb : ∀ {b : B _⦋0⦌} (δ : Edge (F.app _ b) z),
      (overObjects.base F z).app _ (SSet.yonedaEquiv (overObjects.pointOfEdge δ)) = b := fun δ => by
    rw [← SSet.yonedaEquiv_comp, overObjects.pointOfEdge_base, Equiv.apply_symm_apply]
  let γ : Edge ((π₀ p (endIncl 1 B ≫ e) (SSet.const c : Δ[0] ⟶ X)).app _ η) b₀ :=
    (E.map (overObjects.base F z)).ofEq (hb ε) (hb ε₀)
  have hγ : HomotopyCategory.homMk (γ.map F).toTruncated ≫
      HomotopyCategory.homMk ε₀.toTruncated = HomotopyCategory.homMk ε.toTruncated := by
    let fE : Δ[1] ⟶ overObjects F z := SSet.yonedaEquiv.symm E.edge
    refine overObjects.homMk_comp_homMk_of_edge (overObjects.homotopy fE) γ ε ε₀
      ((overObjects.ι₀_homotopy fE).trans
        (congrArg (· ≫ F) (SSet.yonedaEquiv_symm_comp _ _))) (overObjects.ι₁_homotopy fE) ?_ ?_
    all_goals
      refine Eq.trans ?_ (show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          overObjects.homotopy (overObjects.pointOfEdge _) = _ from by
        rw [overObjects.homotopy_pointOfEdge, ← Category.assoc, lift_snd, Category.id_comp])
    · rw [show overObjects.pointOfEdge ε = SSet.stdSimplex.δ 1 ≫ fE by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, E.src_eq, Equiv.symm_apply_apply],
        overObjects.homotopy_comp, ← Category.assoc]
      rfl
    · rw [show overObjects.pointOfEdge ε₀ = SSet.stdSimplex.δ 0 ≫ fE by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, E.tgt_eq, Equiv.symm_apply_apply],
        overObjects.homotopy_comp, ← Category.assoc]
      rfl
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
  let m₀ := HomotopyCategory.homMk ((γ.map e₀).map (fibre p (nerveEquiv.symm x)).ι).toTruncated
  let κ := HomotopyCategory.homMk (χ ((π₀ p (endIncl 1 B ≫ e)
    (SSet.const c : Δ[0] ⟶ X)).app _ η)).toTruncated ≫
      HomotopyCategory.homMk (ε.map (fibre p (nerveEquiv.symm y)).ι).toTruncated
  let κ₀ := HomotopyCategory.homMk (χ b₀).toTruncated ≫
    HomotopyCategory.homMk (ε₀.map (fibre p (nerveEquiv.symm y)).ι).toTruncated
  have hκ : m₀ ≫ κ₀ = κ := by
    have h := congrArg (fibreHo p y).map hγ
    have hh := ((congrArg₂ (· ≫ ·) (fibreHo_map_homMk (γ.map F)).symm
      (fibreHo_map_homMk ε₀).symm).trans ((fibreHo p y).map_comp _ _).symm).trans
        (h.trans (fibreHo_map_homMk ε))
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (homMk_component_square g g₀ g₁ γ).symm).trans
          (Category.assoc _ _ _))).trans
        (congrArg (_ ≫ ·) hh)
  have hκ₀ : (indexFunctor p).IsCartesian f κ₀ := hcart (χ b₀) _ (hχ b₀) rfl
  have hm₀ : (indexFunctor p).IsHomLift (𝟙 x) m₀ := isHomLift_homMk_fibre (γ.map e₀)
  have hiff : (indexFunctor p).IsCartesian f
      (HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk k.toTruncated) ↔
        (indexFunctor p).IsCartesian f κ :=
    ⟨isCartesian_homMk_congr (hφ.trans (hχ _).symm) (hk.trans hε.symm),
      isCartesian_homMk_congr ((hχ _).trans hφ.symm) (hε.trans hk.symm)⟩
  rw [hiff]
  have hiso : IsInvertibleEdge γ → IsIso m₀ := fun hγ' => (isInvertibleEdge_iff_isIso_class _).1
    ((hγ'.map e₀).map (fibre p (nerveEquiv.symm x)).ι)
  constructor
  · intro h
    have hm := hiso (isInvertibleEdge_of_edge_eq (f' := γ) (f := E.map (overObjects.base F z)) rfl
      ((h.isInvertibleEdge hε₀ E).map (overObjects.base F z)))
    let i := @asIso _ _ _ _ m₀ hm
    rw [← hκ]
    exact @Functor.IsCartesian.of_iso_comp _ _ _ _ (indexFunctor p) _ _ _ _ f κ₀ hκ₀ _ i hm₀
  · intro h
    let i := @Functor.IsCartesian.domainUniqueUpToIso _ _ _ _ (indexFunctor p) _ _ _ _ f κ₀ hκ₀
      _ κ h
    have hm : m₀ = i.hom :=
      @Functor.IsCartesian.map_uniq _ _ _ _ (indexFunctor p) _ _ _ _ f κ₀ hκ₀ _ κ _ m₀ hm₀ hκ
    have hinv : IsInvertibleEdge (γ.map e₀) := by
      obtain ⟨n, hn⟩ := @exists_fibreHo_map_eq _ _ _ p _ x (e₀.app _ b₀)
        (e₀.app _ ((π₀ p (endIncl 1 B ≫ e) (SSet.const c : Δ[0] ⟶ X)).app _ η)) i.inv
        (Functor.IsCartesian.domainUniqueUpToIso_hom_isHomLift (indexFunctor p) f κ₀ κ)
      have hm' : (fibreHo p x).map (HomotopyCategory.homMk (γ.map e₀).toTruncated) = i.hom :=
        (fibreHo_map_homMk (γ.map e₀)).trans hm
      refine (isInvertibleEdge_iff_isIso_class _).2 ⟨n, fibreHo_map_injective (p := p) (a := x) ?_,
        fibreHo_map_injective (p := p) (a := x) ?_⟩
      · exact ((fibreHo p x).map_comp _ _).trans ((congrArg₂ (· ≫ ·) hm' hn).trans
          (i.hom_inv_id.trans ((fibreHo p x).map_id (HomotopyCategory.mk (V := (truncation 2).obj
            (fibre p (nerveEquiv.symm x) : SSet.{max u v})) _)).symm))
      · exact ((fibreHo p x).map_comp _ _).trans ((congrArg₂ (· ≫ ·) hn hm').trans
          (i.inv_hom_id.trans ((fibreHo p x).map_id (HomotopyCategory.mk (V := (truncation 2).obj
            (fibre p (nerveEquiv.symm x) : SSet.{max u v})) _)).symm))
    exact hε₀.of_edge_to (overObjects.isConservative_base F z _
      (isInvertibleEdge_of_edge_eq (f' := E.map (overObjects.base F z)) (f := γ) rfl
        (heq.isInvertibleEdge_of_map γ hinv)))

/-- **A terminal arrow exists**: a right adjoint of transport along `f` gives one out of every
model. -/
theorem exists_isStronglyFinal (hp : IsCoCartesianFibration p) (t : Transport p f)
    {R : fibreQCat p y ⟶ fibreQCat p x} (adj : Bicategory.Adjunction t.functor R)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    {c : X _⦋0⦌} (hc : p.app _ c = nerveEquiv.symm y) :
    ∃ η : (vertArrows p (endIncl 1 B ≫ e) (SSet.const c : Δ[0] ⟶ X)) _⦋0⦌,
      IsStronglyFinal η := by
  obtain ⟨F, hF⟩ := exists_end_fibre he
  obtain ⟨b₀, ε₀, hε₀, -⟩ := exists_isStronglyFinal_isCartesian hp t adj he hco he₀ heq hF
    ⟨c, (vertex_mem_fibre_iff p _ c).2 hc⟩
  obtain ⟨Φ, hΦ, -⟩ := exists_isIso_overObjects hF ⟨c, (vertex_mem_fibre_iff p _ c).2 hc⟩ rfl
  exact ⟨Φ.app _ _, hε₀.app_of_isIso⟩

/-- **Squares that preserve cartesian arrows carry terminal arrows to terminal arrows.** -/
theorem isStronglyFinal_of_preservesCartesianAlong {x' y' : P} {f' : x' ⟶ y'} {u : x ⟶ x'}
    {v : y ⟶ y'} (hp : IsCoCartesianFibration p)
    (hP : (indexFunctor p).PreservesCartesianAlong f u v f')
    {B' : SSet.{max u v}} [Quasicategory B'] {e' : Δ[1] ⊗ B' ⟶ X}
    (t : Transport p f) {R : fibreQCat p y ⟶ fibreQCat p x}
    (adj : Bicategory.Adjunction t.functor R)
    (t' : Transport p f') {R' : fibreQCat p y' ⟶ fibreQCat p x'}
    (adj' : Bicategory.Adjunction t'.functor R')
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    (he' : e' ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f').edge)
    (hco' : ∀ b, IsCoCartesianEdge p (cylinderEdge e' b))
    {e₀' : B' ⟶ (fibre p (nerveEquiv.symm x') : SSet.{max u v})}
    (he₀' : e₀' ≫ (fibre p (nerveEquiv.symm x')).ι = endIncl 0 B' ≫ e') (heq' : IsEquivalence e₀')
    {c c' : X _⦋0⦌} (hc : p.app _ c = nerveEquiv.symm y)
    {η : (vertArrows p (endIncl 1 B ≫ e) (SSet.const c : Δ[0] ⟶ X)) _⦋0⦌}
    (hη : IsStronglyFinal η)
    (η' : (vertArrows p (endIncl 1 B' ≫ e') (SSet.const c' : Δ[0] ⟶ X)) _⦋0⦌)
    {a b a₁ b₁ : X _⦋0⦌} (φ : Edge a b) (k : Edge b c) (φ' : Edge a₁ b₁) (k' : Edge b₁ c')
    (hφ : φ.edge = cylinderEdge e ((π₀ p (endIncl 1 B ≫ e) (SSet.const c : Δ[0] ⟶ X)).app _ η))
    (hk : k.edge = (arrowEdgeTo η).edge)
    (hφ' : φ'.edge =
      cylinderEdge e' ((π₀ p (endIncl 1 B' ≫ e') (SSet.const c' : Δ[0] ⟶ X)).app _ η'))
    (hk' : k'.edge = (arrowEdgeTo η').edge)
    (χa : Edge a a₁) (χc : Edge c c')
    (hua : IsCoCartesianEdge p χa.edge) (hua' : p.app _ χa.edge = (nerve.edgeMk u).edge)
    (hvc : IsCoCartesianEdge p χc.edge) (hvc' : p.app _ χc.edge = (nerve.edgeMk v).edge)
    (hsq : HomotopyCategory.homMk χa.toTruncated ≫ HomotopyCategory.homMk φ'.toTruncated ≫
        HomotopyCategory.homMk k'.toTruncated =
      (HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk k.toTruncated) ≫
        HomotopyCategory.homMk χc.toTruncated) :
    IsStronglyFinal η' := by
  have := quasicategory_of_innerFibration p
  have hc' : p.app _ c' = nerveEquiv.symm y' := by
    rw [← χc.tgt_eq, δ_naturality_apply, hvc']
    exact (nerve.edgeMk v).tgt_eq
  obtain ⟨F, hF⟩ := exists_end_fibre he'
  obtain ⟨ε', hε'⟩ := exists_edge_fibre_to hF ⟨c', (vertex_mem_fibre_iff p _ c').2 hc'⟩ rfl η'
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
  have := key k' ε' (hk'.trans hε'.symm)
  have := isStronglyCocartesian_homMk_cylinderEdge he' (hco' _) φ' hφ'
  refine (isStronglyFinal_iff_isCartesian hp t' adj' he' hco' he₀' heq' hc' η' φ' k' hφ' hk').2
    (hP _ ((isStronglyFinal_iff_isCartesian hp t adj he hco he₀ heq hc η φ k hφ hk).1 hη) _ _ _
      (IsCoCartesianEdge.isStronglyCocartesian_homMk hua u hua')
      (IsCoCartesianEdge.isStronglyCocartesian_homMk hvc v hvc') ?_ hsq)
  exact Functor.isHomLift_comp_of_id_right _ _

end vertArrows

end InfinityCat
