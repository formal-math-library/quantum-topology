import Canon.InfinityCat.Colimit
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.FurtherTheory.NerveCodiscreteHom
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.Thickening

/-!
# A contractible symmetric monoidal target with many objects

For a nonempty type `A` the product of `N(Fin_*)` with the nerve of the codiscrete category on `A`
is a symmetric monoidal `∞`-category whose underlying `∞`-category is equivalent to a point and
has the elements of `A` as objects.  Functors into it over `N(Fin_*)` are given by their values
on vertices, all of them are symmetric monoidal and any two of them are equivalent, and every
cocone in it is a colimit cocone.

## Main definitions and results

* `FurtherTheory.CodiscreteTarget.proj A`: the target over `N(Fin_*)`, with its instance.
* `FurtherTheory.CodiscreteTarget.exists_isInvertibleEdge_funTensor`: any two symmetric monoidal
  functors into the target are joined by an invertible edge, also in a full simplicial subset.
* `FurtherTheory.CodiscreteTarget.isColimitCocone_underlying`: every cocone is a colimit cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat

noncomputable section

namespace FurtherTheory.CodiscreteTarget

variable {A : Type u} {X Y C : SSet.{u}}

/-- The element that a vertex of the nerve of the codiscrete category on `A` is. -/
abbrev val (x : (nerve (Codiscrete A)) _⦋0⦌) : A :=
  (nerveEquiv x).as

theorem val_injective : Function.Injective (val (A := A)) :=
  fun _ _ h => nerveEquiv.injective (Codiscrete.ext h)

/-- Maps to the nerve of a codiscrete category with the same values on vertices are equal. -/
theorem hom_ext {f g : X ⟶ nerve (Codiscrete A)}
    (h : ∀ x, val (f.app _ x) = val (g.app _ x)) : f = g :=
  hom_ext_nerve_codiscrete fun x => val_injective (h x)

/-- The homotopy between two maps given by the values of one over `0` and of the other over
`1`. -/
def homotopy (f g : X ⟶ nerve (Codiscrete A)) : X ⊗ Δ[1] ⟶ nerve (Codiscrete A) :=
  toNerveCodiscrete fun z =>
    if (SSet.stdSimplex.obj₀Equiv z.2 : Fin 2) = 0 then val (f.app _ z.1) else val (g.app _ z.1)

theorem ι₀_homotopy (f g : X ⟶ nerve (Codiscrete A)) : ι₀ ≫ homotopy f g = f :=
  hom_ext fun x => by
    change val ((homotopy f g).app _ ((ι₀ : X ⟶ X ⊗ Δ[1]).app _ x)) = _
    rw [homotopy]
    exact (nerveEquiv_toNerveCodiscrete _ _).trans <| if_pos rfl

theorem ι₁_homotopy (f g : X ⟶ nerve (Codiscrete A)) : ι₁ ≫ homotopy f g = g :=
  hom_ext fun x => by
    change val ((homotopy f g).app _ ((ι₁ : X ⟶ X ⊗ Δ[1]).app _ x)) = _
    rw [homotopy]
    exact (nerveEquiv_toNerveCodiscrete _ _).trans <| if_neg fun h : (1 : Fin 2) = 0 => absurd h (by decide)

/-- Any two maps to the nerve of a codiscrete category are naturally equivalent. -/
theorem areNaturallyEquivalent (f g : X ⟶ nerve (Codiscrete A)) : AreNaturallyEquivalent f g := by
  have := HigherCat.kanComplex_nerve_codiscrete A
  exact ⟨homotopy f g, ι₀_homotopy f g, ι₁_homotopy f g,
    fun _ => isInvertibleEdge_of_kanComplex _⟩

/-- Maps to a simplicial set isomorphic to the nerve of a codiscrete category are naturally
equivalent. -/
theorem areNaturallyEquivalent_of_iso (e : C ≅ nerve (Codiscrete A)) (f g : X ⟶ C) :
    AreNaturallyEquivalent f g := by
  simpa using (areNaturallyEquivalent (f ≫ e.hom) (g ≫ e.hom)).comp_right e.inv

/-- The diagonal of the nerve of the codiscrete category on a nonempty type to a power is an
equivalence. -/
theorem isEquivalence_diagonal [Nonempty A] (ι : Type) :
    IsEquivalence (Pi.lift fun _ : ι => 𝟙 (nerve (Codiscrete A))) := by
  let d : Codiscrete A ⥤ ((i : ι) → Codiscrete A) := Functor.pi' fun _ => 𝟭 _
  have : d.IsEquivalence :=
    { faithful := ⟨fun _ => rfl⟩
      full := ⟨fun _ => ⟨⟨⟩, rfl⟩⟩
      essSurj := ⟨fun _ => ⟨Codiscrete.mk (Classical.arbitrary A),
        ⟨⟨fun _ => ⟨⟩, fun _ => ⟨⟩, rfl, rfl⟩⟩⟩⟩ }
  have := isIso_pi_lift_nerveMap_eval fun _ : ι => Codiscrete A
  let ev := Pi.lift fun i => nerveMap (Pi.eval (fun _ : ι => Codiscrete A) i)
  have hd : nerveMap d.asEquivalence.functor ≫ ev =
      Pi.lift fun _ : ι => 𝟙 (nerve (Codiscrete A)) :=
    Pi.hom_ext _ _ fun i => by
      simp only [ev, Category.assoc, Pi.lift_π]
      rfl
  have h := (CoherentNerve.isEquivalence_nerveMap d.asEquivalence).iso_comp_iso (Iso.refl _) (asIso ev)
  rw [Iso.refl_hom, Category.id_comp, asIso_hom] at h
  exact hd ▸ h

variable (A) in
/-- The product of `N(Fin_*)` with the nerve of the codiscrete category on `A`. -/
abbrev target : SSet.{u} :=
  NFin.{u} ⊗ nerve (Codiscrete A)

variable (A) in
/-- The projection of the target to `N(Fin_*)`. -/
abbrev proj : target A ⟶ NFin.{u} :=
  fst _ _

instance [Nonempty A] : IsSymmetricMonoidal (proj A) := by
  have := HigherCat.kanComplex_nerve_codiscrete A
  exact isSymmetricMonoidal_fst _ fun _ => isEquivalence_diagonal _

/-- The functor into the target over `p` that has the value `φ` at every vertex. -/
def homOver (p : X ⟶ NFin.{u}) (φ : X _⦋0⦌ → A) : X ⟶ target A :=
  lift p (toNerveCodiscrete φ)

theorem homOver_proj (p : X ⟶ NFin.{u}) (φ : X _⦋0⦌ → A) : homOver p φ ≫ proj A = p :=
  lift_fst _ _

theorem val_homOver (p : X ⟶ NFin.{u}) (φ : X _⦋0⦌ → A) (x : X _⦋0⦌) :
    val ((homOver p φ).app _ x).2 = φ x :=
  nerveEquiv_toNerveCodiscrete φ x

/-- The maps over `N(Fin_*)` into the target are the symmetric monoidal functors. -/
theorem isSymMonFunctor_iff (p : X ⟶ NFin.{u}) (F : X ⟶ target A) :
    IsSymMonFunctor p (proj A) F ↔ F ≫ proj A = p := by
  have := HigherCat.kanComplex_nerve_codiscrete A
  exact ⟨And.left, fun h => ⟨h, fun e _ => isCoCartesianEdge_fst _ _ _⟩⟩

/-- Every edge of a simplicial set isomorphic to the nerve of a codiscrete category is
invertible. -/
theorem isInvertibleEdge_of_iso (e : C ≅ nerve (Codiscrete A)) {x y : C _⦋0⦌} (f : Edge x y) :
    IsInvertibleEdge f := by
  have := HigherCat.kanComplex_nerve_codiscrete A
  refine isInvertibleEdge_of_edge_eq (f := (f.map e.hom).map e.inv) ?_
    ((isInvertibleEdge_of_kanComplex (f.map e.hom)).map e.inv)
  exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id _) f.edge

/-- An edge of the target over an identity is invertible. -/
theorem isInvertibleEdge_of_proj {x y : (target A) _⦋0⦌} (f : Edge x y) {s : NFin.{u} _⦋0⦌}
    (h : (proj A).app _ f.edge = NFin.σ 0 s) : IsInvertibleEdge f := by
  let e : (fibre (proj A) s : SSet.{u}) _⦋1⦌ :=
    ⟨f.edge, (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨(SimplexCategory.σ 0), h.symm⟩⟩
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map (fibre (proj A) s).ι) rfl
    ((isInvertibleEdge_of_iso (fibreFstIso _ _ s) (Edge.mk' e)).map _)

/-- Two maps into the target with one projection are naturally equivalent over `N(Fin_*)`. -/
theorem areNaturallyEquivalentOver [Nonempty A] {F G : X ⟶ target A}
    (h : F ≫ proj A = G ≫ proj A) : AreNaturallyEquivalentOver (proj A) F G := by
  let H : X ⊗ Δ[1] ⟶ target A :=
    lift (fst _ _ ≫ F ≫ proj A) (homotopy (F ≫ snd _ _) (G ≫ snd _ _))
  have hH : H ≫ proj A = fst _ _ ≫ F ≫ proj A := lift_fst _ _
  refine areNaturallyEquivalentOver_of_transformation H ?_ ?_ hH fun k => ?_
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₀_fst_assoc]
    · rw [Category.assoc, lift_snd, ι₀_homotopy]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₁_fst_assoc, h]
    · rw [Category.assoc, lift_snd, ι₁_homotopy]
  · exact isInvertibleEdge_of_proj _ (app_component_eq hH k)

/-- The vertices `false` and `true` of the nerve of the codiscrete category on two elements. -/
abbrev choice (b : Bool) : (nerve (Codiscrete (ULift.{u} Bool))) _⦋0⦌ :=
  nerveEquiv.symm ⟨⟨b⟩⟩

/-- Two maps over `N(Fin_*)` into the target are the values at two isomorphic objects of one map
to the symmetric monoidal functors. -/
theorem exists_map_funTensor (p : C ⟶ NFin.{u})
    (F G : (FunTensor p (proj A) : SSet.{u}) _⦋0⦌) :
    ∃ ψ : nerve (Codiscrete (ULift.{u} Bool)) ⟶ (FunTensor p (proj A) : SSet.{u}),
      ψ.app _ (choice false) = F ∧ ψ.app _ (choice true) = G := by
  have hFG : ∀ H : (FunTensor p (proj A) : SSet.{u}) _⦋0⦌,
      (homVertexEquiv C (target A)).symm H.1 ≫ proj A = p := fun H =>
    ((isSymMonFunctor_iff p _).1 ((vertex_mem_fullSubcomplex_iff _).1 H.2.2))
  let val' (H : (FunTensor p (proj A) : SSet.{u}) _⦋0⦌) (c : C _⦋0⦌) : A :=
    val (((homVertexEquiv C (target A)).symm H.1).app _ c).2
  let w (b : Bool) : (FunTensor p (proj A) : SSet.{u}) _⦋0⦌ := bif b then G else F
  let H : C ⊗ nerve (Codiscrete (ULift.{u} Bool)) ⟶ target A :=
    homOver (fst _ _ ≫ p) fun z => val' (w (val z.2).down) z.1
  let φ := MonoidalClosed.curry H
  have hφ : φ ≫ (ihom C).map (proj A) = SSet.const (homVertexEquiv C NFin p) := by
    rw [← MonoidalClosed.curry_natural_right, homOver_proj]
    ext d y
    refine Functor.functorHom_ext fun Y f => ?_
    rfl
  have hv : ∀ b, φ.app _ (choice b) = (w b).1 := fun b => by
    rw [← (homVertexEquiv C (target A)).symm.injective.eq_iff,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hom_ext fun c => ?_)
    · rw [Category.assoc, homOver_proj, lift_fst_assoc, Category.id_comp]
      exact (hFG _).symm
    · change val (H.app _ (c, (SSet.const (choice b) : C ⟶ _).app _ c)).2 = _
      rw [InfinityCat.const_app_vertex]
      exact (val_homOver (fst C (nerve (Codiscrete (ULift.{u} Bool))) ≫ p) _ (c, choice b)).trans rfl
  have hT : Subcomplex.range φ ≤ FunTensor p (proj A) := by
    rintro d _ ⟨y, rfl⟩
    refine ⟨range_le_fibre _ _ φ hφ _ ⟨y, rfl⟩, fun v => ?_⟩
    rw [← NatTrans.naturality_apply]
    obtain ⟨b, hb⟩ : ∃ b, choice b = (nerve (Codiscrete (ULift.{u} Bool))).map v.op y :=
      ⟨(val ((nerve (Codiscrete (ULift.{u} Bool))).map v.op y)).down, val_injective rfl⟩
    rw [← hb, hv]
    exact (vertex_mem_fullSubcomplex_iff _).1 (w b).2.2
  exact ⟨Subcomplex.lift φ hT, Subtype.ext (hv false), Subtype.ext (hv true)⟩

/-- Any two symmetric monoidal functors into the target are joined by an invertible edge, and
so are any two vertices of a full simplicial subset of them. -/
theorem exists_isInvertibleEdge_funTensor (p : C ⟶ NFin.{u})
    (F G : (FunTensor p (proj A) : SSet.{u}) _⦋0⦌) :
    (∃ e : Edge F G, IsInvertibleEdge e) ∧
      ∀ (P : Set ((FunTensor p (proj A) : SSet.{u}) _⦋0⦌)) (hF : F ∈ P) (hG : G ∈ P),
        ∃ e : Edge (X := (InfinityCat.fullSubcomplex _ P : SSet.{u}))
          ⟨F, (vertex_mem_fullSubcomplex_iff F).2 hF⟩ ⟨G, (vertex_mem_fullSubcomplex_iff G).2 hG⟩,
          IsInvertibleEdge e := by
  have := HigherCat.kanComplex_nerve_codiscrete (ULift.{u} Bool)
  let k : Edge (choice.{u} false) (choice true) :=
    nerve.edgeMk (⟨⟩ : Codiscrete.mk (ULift.up false) ⟶ Codiscrete.mk (ULift.up true))
  have hk : IsInvertibleEdge k := isInvertibleEdge_of_kanComplex k
  obtain ⟨ψ, h₀, h₁⟩ := exists_map_funTensor p F G
  refine ⟨?_, fun P hF hG => ?_⟩
  · obtain rfl := h₀
    obtain rfl := h₁
    exact ⟨k.map ψ, hk.map ψ⟩
  · have hP : Subcomplex.range ψ ≤ InfinityCat.fullSubcomplex _ P := range_le_fullSubcomplex ψ fun y => by
      obtain ⟨b, rfl⟩ : ∃ b, choice b = y := ⟨(val y).down, val_injective rfl⟩
      cases b
      · rwa [h₀]
      · rwa [h₁]
    let ψ' := Subcomplex.lift ψ hP
    obtain rfl := h₀
    obtain rfl := h₁
    exact ⟨k.map ψ', hk.map ψ'⟩

/-- Under any diagram the vertices of the slice of a simplicial set isomorphic to the nerve of a
codiscrete category are strongly initial, so every cocone is a colimit cocone. -/
theorem isColimitCocone_of_iso (e : C ≅ nerve (Codiscrete A)) {h : X ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) : IsColimitCocone h x := by
  have ext' : ∀ {Z : SSet.{u}} {f g : Z ⟶ C}, (∀ z, f.app _ z = g.app _ z) → f = g :=
    fun hfg => (cancel_mono e.hom).1 (hom_ext fun z => congrArg (fun t => val (e.hom.app _ t)) (hfg z))
  have mk : ∀ {Z : SSet.{u}} (φ : Z _⦋0⦌ → C _⦋0⦌), ∃ f : Z ⟶ C, ∀ z, f.app _ z = φ z := fun φ =>
    ⟨toNerveCodiscrete (fun z => val (e.hom.app _ (φ z))) ≫ e.inv, fun z => by
      refine (congrArg (e.inv.app _) (val_injective (nerveEquiv_toNerveCodiscrete _ z))).trans ?_
      exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id _) _⟩
  have ext_slice : ∀ {m : SimplexCategoryᵒᵖ} (s t : (altSlice (ι₀ ≫ h)).obj m),
      s.1.2 = t.1.2 → s = t := fun s t hst => Subtype.ext (Prod.ext (ext' fun z => by
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, SSet.stdSimplex.obj₀Equiv.symm i = z.2 :=
      SSet.stdSimplex.obj₀Equiv.symm.surjective _
    fin_cases i
    · have := ConcreteCategory.congr_hom (congr_app (s.2.1.trans t.2.1.symm) _) z.1
      rwa [show z = (z.1, SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) from Prod.ext rfl hi.symm]
    · have := ConcreteCategory.congr_hom
        (congr_app (s.2.2.trans ((congrArg (_ ≫ ·) hst).trans t.2.2.symm)) _) z.1
      rwa [show z = (z.1, SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) from Prod.ext rfl hi.symm])
    hst)
  refine ⟨hx, fun n σ _ => ?_⟩
  obtain ⟨v, hv⟩ := mk (Z := Δ[n + 1]) fun y =>
    (altSlice.forget _).app _ (σ.app _ (boundaryVertex n (SSet.stdSimplex.obj₀Equiv y)))
  obtain ⟨G, hG⟩ := mk (Z := (X ⊗ Δ[n + 1]) ⊗ Δ[1]) fun z =>
    if (SSet.stdSimplex.obj₀Equiv z.2 : Fin 2) = 0 then (ι₀ ≫ h).app _ z.1.1 else v.app _ z.1.2
  let s : (altSlice (ι₀ ≫ h)) _⦋n + 1⦌ := ⟨(G, v), ext' fun z => (hG _).trans (if_pos rfl),
    ext' fun z => (hG _).trans (if_neg fun h : (1 : Fin 2) = 0 => absurd h (by decide))⟩
  refine ⟨SSet.yonedaEquiv.symm s, ?_⟩
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun y => ext_slice _ _ ?_)
  apply SSet.yonedaEquiv.injective
  change (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm s ≫ altSlice.forget _).app m y =
    (σ ≫ altSlice.forget _).app m y
  refine ConcreteCategory.congr_hom (congr_app (ext' fun y => ?_) m) y
  have hs : SSet.yonedaEquiv.symm s ≫ altSlice.forget (ι₀ ≫ h) = v :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
  rw [hs]
  refine (hv _).trans (congrArg (fun t => (σ ≫ altSlice.forget _).app _ t) ?_)
  exact Subtype.ext (SSet.stdSimplex.obj₀Equiv.symm_apply_apply y.1)

/-- In the underlying `∞`-category of the target every cocone is a colimit cocone. -/
theorem isColimitCocone_underlying {h : X ⊗ Δ[1] ⟶ (underlying (proj A) : SSet.{u})}
    {x : (underlying (proj A) : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone h x :=
  isColimitCocone_of_iso (fibreFstIso _ _ _) hx

/-- Any two maps to the underlying `∞`-category of the target are naturally equivalent. -/
theorem areNaturallyEquivalent_underlying (f g : X ⟶ (underlying (proj A) : SSet.{u})) :
    AreNaturallyEquivalent f g :=
  areNaturallyEquivalent_of_iso (fibreFstIso _ _ _) f g

end FurtherTheory.CodiscreteTarget
