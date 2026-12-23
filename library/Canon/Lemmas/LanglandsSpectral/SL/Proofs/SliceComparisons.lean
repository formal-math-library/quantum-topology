import Canon.InfinityCat.Collage.Proofs.SliceLift
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.BaseChangeLocality

/-!
# Base changes to slices: cone spaces and sieves

The map of a cone space to the base change of a slice is natural in the shape.  For a left
fibration `v : K ⟶ S`, a simplicial subset of `K` closed under targets of edges and a union of
components `G` of the base change of `K` to the slice over `s` with the same vertices over the
identity of `s`, the base change of the subset maps to `G` by a weak homotopy equivalence.

## Main results

* `LanglandsSpectral.coneMap_comp_coneToBaseChange`: naturality.
* `LanglandsSpectral.isWeakEquivalence_lift_sieve`: the comparison for a sieve.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  SimplicialCategory CoherentNerve CoherentNerve.Collage

noncomputable section

namespace LanglandsSpectral

section cones

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {E E' : Type u} [Category.{v} E]
  [Category.{v} E'] {M : Eᵒᵖ ⥤ SSet.{v}} {M' : E'ᵒᵖ ⥤ SSet.{v}} (T : E ⥤ E')
  (α : M ⟶ T.op ⋙ M')

/-- The chain of a cone after a map of cone spaces. -/
theorem isChainOf_comp_mapFunctor {n : ℕ}
    {S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M)}
    {e : ComposableArrows E n} (he : IsChainOf S e) :
    IsChainOf (S.comp SSet (mapFunctor T α)) (e ⋙ T) := fun i j h d s => by
  refine (congrArg (fun t : Σ P Q : Collage M, (sHom P Q).obj d =>
    (⟨_, _, ((mapFunctor T α).map t.1 t.2.1).app d t.2.2⟩ :
      Σ P Q : Collage M', (sHom P Q).obj d)) (he i j h d s)).trans ?_
  exact congrArg (fun g => (⟨base (T.obj (e.obj i)), base (T.obj (e.obj j)), g⟩ :
    Σ P Q : Collage M', (sHom P Q).obj d)) (constSimplex_base _ d)

variable (F : E' ⥤ C) (x : C) (β : ∀ a : E', M'.obj (op a) ⟶ sHom (F.obj a) x)
  (hβ : ∀ {a b : E'} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ) (m : (M'.obj (op b)).obj d),
    (β a).app d ((M'.map f.op).app d m) =
      (sHomComp _ _ _).app d (constSimplex (F.map f) d, (β b).app d m))
  (γ : ∀ a : E, M.obj (op a) ⟶ sHom ((T ⋙ F).obj a) x)
  (hγ : ∀ {a b : E} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ) (m : (M.obj (op b)).obj d),
    (γ a).app d ((M.map f.op).app d m) =
      (sHomComp _ _ _).app d (constSimplex ((T ⋙ F).map f) d, (γ b).app d m))

/-- **The map to the base change of the slice is natural in the shape.** -/
theorem coneMap_comp_coneToBaseChange (h : ∀ a, α.app (op a) ≫ β (T.obj a) = γ a) :
    coneMap T α ≫ coneToBaseChange F x β hβ = coneToBaseChange (T ⋙ F) x γ hγ ≫
      SSet.baseChange.map (SSet.overVertex.forget (vertexOf x)) (nerveMap T)
        (rfl : nerveMap T ≫ nerveMap F ≫ ofNerve C = nerveMap (T ⋙ F) ≫ ofNerve C) := by
  ext d σ
  refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
  · have h' : IsChainOf (n := d.unop.len) ((coneMap T α).app d σ).1.1
        (chainArrows (n := d.unop.len) σ.1.1 σ.2 ⋙ T) := by
      rw [coneMap_val]
      exact isChainOf_comp_mapFunctor T α (isChainOf_chainArrows σ.1.1 σ.2)
    exact (isChainOf_chainArrows (n := d.unop.len) _ ((coneMap T α).app d σ).2).eq h'
  · refine (congrArg ((mapOfEnriched (desc F x β hβ)).app _) (coneMap_val T α σ)).trans ?_
    let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
      (Collage M) := σ.1.1
    show (S.comp SSet (mapFunctor T α)).comp SSet (desc F x β hβ) =
      S.comp SSet (desc (T ⋙ F) x γ hγ)
    refine enrichedFunctor_ext_of_sigma fun i j e w => ?_
    have key : ∀ {X Y : Collage M} (f : (homObj M X Y).obj e),
        (⟨_, _, ((desc F x β hβ).map _ _).app e (((mapFunctor T α).map X Y).app e f)⟩ :
          Σ P Q : C, (sHom P Q).obj e) = ⟨_, _, ((desc (T ⋙ F) x γ hγ).map X Y).app e f⟩ := by
      rintro (a | _) (b | _) f
      · exact congrArg (fun g : T.obj a ⟶ T.obj b =>
          (⟨F.obj (T.obj a), F.obj (T.obj b), constSimplex (F.map g) e⟩ :
            Σ P Q : C, (sHom P Q).obj e)) (constSimplex_base _ e)
      · exact congrArg (fun g => (⟨F.obj (T.obj a), x, g⟩ : Σ P Q : C, (sHom P Q).obj e))
          (congrArg (fun φ : M.obj (op a) ⟶ sHom (F.obj (T.obj a)) x => φ.app e f) (h a))
      · exact PEmpty.elim f
      · exact congrArg (fun g : x ⟶ x => (⟨x, x, constSimplex g e⟩ : Σ P Q : C, (sHom P Q).obj e))
          rfl
    exact key ((S.map i j).app e w)

end cones

section sieve

variable {K S : SSet.{u}} {v : K ⟶ S} (hv : SSet.leftFibrations v)
  (P : Set (K _⦋0⦌)) (hP : ∀ y z, SSet.Edge y z → y ∈ P → z ∈ P) (s : S _⦋0⦌)
  {G : (SSet.baseChange.complex (SSet.overVertex.forget s) v : SSet.{u}).Subcomplex}

include hv hP in
/-- **The base change of a sieve is the union of components it meets.** -/
theorem isWeakEquivalence_lift_sieve (hG : G.IsComponentwise)
    (hle : SSet.Subcomplex.range (SSet.baseChange.map (SSet.overVertex.forget s)
      (InfinityCat.fullSubcomplex K P).ι (rfl : (InfinityCat.fullSubcomplex K P).ι ≫ v = _)) ≤ G)
    (hfib : ∀ y : (pullback v (SSet.const (X := Δ[0]) s)) _⦋0⦌,
      (SSet.toSliceBaseChange v s).app _ y ∈ G.obj _ →
        (pullback.fst v (SSet.const (X := Δ[0]) s)).app _ y ∈ P) :
    HigherCat.IsWeakEquivalence (SSet.Subcomplex.lift _ hle) := by
  let D := InfinityCat.fullSubcomplex K P
  let c : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let ω := SSet.overVertex.forget s
  have hD : SSet.leftFibrations (D.ι ≫ v) := MorphismProperty.comp_mem
    SSet.leftHornInclusions.rlp _ _ (InfinityCat.leftFibrations_fullSubcomplex_ι P hP) hv
  have hj := isWeakEquivalence_preimage_of_isComponentwise
    (SSet.isWeakEquivalence_toSliceBaseChange (exists_lift_homotopy hv) s) hG
  let GK := G.preimage (SSet.toSliceBaseChange v s)
  let m := SSet.baseChange.map ω D.ι (rfl : D.ι ≫ v = _)
  let π : pullback (D.ι ≫ v) c ⟶ pullback v c := SSet.pullbackFibreMap D.ι rfl c
  have hπ : π ≫ SSet.toSliceBaseChange v s = SSet.toSliceBaseChange (D.ι ≫ v) s ≫ m := by
    rw [← cancel_mono (SSet.baseChange.complex ω v).ι]
    change π ≫ lift (pullback.fst _ _) (SSet.const (SSet.overVertex.idVertex s)) =
      lift (pullback.fst _ _) (SSet.const (SSet.overVertex.idVertex s)) ≫ D.ι ▷ SSet.overVertex s
    rw [comp_lift, SSet.pullbackFibreMap_fst, SSet.comp_const, lift_whiskerRight]
  let φ : pullback (D.ι ≫ v) c ⟶ (GK : SSet.{u}) := SSet.Subcomplex.lift π (by
    rintro d _ ⟨y, rfl⟩
    show (SSet.toSliceBaseChange v s).app d (π.app d y) ∈ G.obj d
    exact hle d ⟨(SSet.toSliceBaseChange (D.ι ≫ v) s).app d y,
      (ConcreteCategory.congr_hom (NatTrans.congr_app hπ d) y).symm⟩)
  let f₁ : (GK : SSet.{u}) ⟶ D := SSet.Subcomplex.lift (GK.ι ≫ pullback.fst v c) (by
    rintro d _ ⟨y, rfl⟩ i
    rw [← NatTrans.naturality_apply]
    exact hfib _ ((GK : SSet.{u}).map i.op y).2)
  have hf₁ : f₁ ≫ D.ι = GK.ι ≫ pullback.fst v c := SSet.Subcomplex.lift_ι _ _
  let ψ : (GK : SSet.{u}) ⟶ pullback (D.ι ≫ v) c := pullback.lift f₁ (GK.ι ≫ pullback.snd v c)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hf₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (GK.ι ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)))
  have hφι : φ ≫ GK.ι = π := SSet.Subcomplex.lift_ι _ _
  have : Mono GK.ι := inferInstanceAs (Mono (Subfunctor.ι _))
  have : Mono D.ι := inferInstanceAs (Mono (Subfunctor.ι _))
  have hψφ : ψ ≫ φ = 𝟙 _ := (cancel_mono GK.ι).1 (pullback.hom_ext
    (by rw [Category.assoc ψ, hφι, Category.assoc, SSet.pullbackFibreMap_fst,
      pullback.lift_fst_assoc, hf₁, Category.id_comp])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine ((Category.assoc φ ψ _).trans (congrArg (φ ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
    refine ((cancel_mono D.ι).1 ?_).trans (Category.id_comp _).symm
    refine ((Category.assoc φ f₁ D.ι).trans (congrArg (φ ≫ ·) hf₁)).trans ?_
    exact (reassoc_of% hφι) (pullback.fst v c) |>.trans (SSet.pullbackFibreMap_fst D.ι rfl c)
  have : IsIso φ := ⟨ψ, hφψ, hψφ⟩
  refine (SSet.isWeakEquivalence_toSliceBaseChange (exists_lift_homotopy hD) s).of_comp_left ?_
  refine Eq.subst ?_ ((HigherCat.isWeakEquivalence_of_isIso φ).comp hj)
  rw [← cancel_mono G.ι]
  change φ ≫ GK.ι ≫ SSet.toSliceBaseChange v s = SSet.toSliceBaseChange (D.ι ≫ v) s ≫ m
  rw [reassoc_of% hφι, hπ]

end sieve

end LanglandsSpectral

end
