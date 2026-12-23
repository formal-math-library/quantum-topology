import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# The values of a simplex of correspondences on spaces over its parts

Let `s` be a section on the points over the parts of a chain of operators, `γ` a family of parts
indexed by a simplicial set `C` and `H` a family of points over them parametrised by a space `K`
over the base whose points do not move in the base along `C`.  Then `s` gives a map from `C` to
the coCartesian sections along `K`, over the pointed finite sets of positions.  It is natural in
`C`, in `K` and in the chain.

With `C` the levels between the ends of the chain under one output and `K` the space of the whole
operation, an edge of the family on correspondences gives the map from the tensor product of the
pullbacks of the inputs to the pullback of the output, a triangle the factorisation of such a map.

## Main definitions and results

* `LanglandsSpectral.partsValue`: the map to the sections, with its family and its projection.
* `LanglandsSpectral.partsValue_restrict`, `partsValue_whiskerLeft`, `partsValue_whiskerRight`:
  it is natural.
* `LanglandsSpectral.rootValue`: the value on the space of the whole operation.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W K C : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {s : partPoints ω σ ⟶ E}

/-- The pointed sets of the positions at the levels of a family of parts. -/
abbrev partsPositions (γ : C ⟶ nerve (SubOperation π σ)) : C ⟶ NFin.{w} :=
  γ ≫ (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w})

/-- A family of parts with points over them, in the points over all parts. -/
abbrev partsPoints (γ : C ⟶ nerve (SubOperation π σ)) (H : K ⊗ C ⟶ W)
    (hω : H ≫ ω = snd K C ≫ γ ≫ nerveMap (SubOperation.toOperation σ)) :
    K ⊗ C ⟶ partPoints ω σ :=
  pullback.lift (snd K C ≫ γ) H ((Category.assoc _ _ _).trans hω.symm)

variable (γ : C ⟶ nerve (SubOperation π σ)) (H : K ⊗ C ⟶ W)
  (hω : H ≫ ω = snd K C ≫ γ ≫ nerveMap (SubOperation.toOperation σ)) (a : K ⟶ B)
  (hβ : H ≫ β = fst K C ≫ a)

include hβ in
/-- They lie over the base of the parameters and the positions. -/
theorem partsPoints_base :
    partsPoints γ H hω ≫ partPoints.base ω β σ = K ◁ partsPositions γ ≫ a ▷ NFin.{w} := by
  rw [partPoints.base]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, whiskerLeft_fst_assoc,
      pullback.lift_snd_assoc]
    exact hβ
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerLeft_snd]
    exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

include hβ in
/-- A section on the parts gives a map to the coCartesian sections along the parameters. -/
theorem exists_partsValue (hs : IsCorrespondenceSection ω β p σ s) :
    ∃ h : C ⟶ (coCartesianSections p (a ▷ NFin.{w}) : SSet.{w}),
      MonoidalClosed.uncurry (h ≫ (coCartesianSections p _).ι ≫ fst _ _) =
          partsPoints γ H hω ≫ s ∧
        h ≫ (coCartesianSections p _).ι ≫ snd _ _ = partsPositions γ := by
  refine exists_hom_coCartesianSections (partsPoints γ H hω ≫ s) _
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hs.1).trans (partsPoints_base γ H hω a hβ)))
    fun e y => hs.2 _ ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ)) (g := ω)
      (snd K C ≫ γ) H _ : partsPoints γ H hω ≫ _ = _) (op ⦋1⦌))
    ((e, C.σ 0 y) : (K ⊗ C) _⦋1⦌)
  refine (congrArg SubOperation.IsLevelEdge h).mpr ?_
  exact (congrArg SubOperation.IsLevelEdge
    (NatTrans.naturality_apply γ (SimplexCategory.σ 0).op y)).mpr rfl

/-- The map to coCartesian sections given by a section on the parts. -/
def partsValue (hs : IsCorrespondenceSection ω β p σ s) :
    C ⟶ (coCartesianSections p (a ▷ NFin.{w}) : SSet.{w}) :=
  (exists_partsValue γ H hω a hβ hs).choose

/-- Its family is the section at the points. -/
theorem uncurry_partsValue (hs : IsCorrespondenceSection ω β p σ s) :
    MonoidalClosed.uncurry
        (partsValue γ H hω a hβ hs ≫ (coCartesianSections p _).ι ≫ fst _ _) =
      partsPoints γ H hω ≫ s :=
  (exists_partsValue γ H hω a hβ hs).choose_spec.1

/-- It lies over the pointed sets of positions. -/
theorem partsValue_proj (hs : IsCorrespondenceSection ω β p σ s) :
    partsValue γ H hω a hβ hs ≫ coCartesianSectionsProj p _ = partsPositions γ :=
  (exists_partsValue γ H hω a hβ hs).choose_spec.2

/-- It is natural in the indices. -/
theorem partsValue_whiskerLeft (hs : IsCorrespondenceSection ω β p σ s) {C' : SSet.{w}}
    (φ : C' ⟶ C)
    (hω' : (K ◁ φ ≫ H) ≫ ω = snd K C' ≫ (φ ≫ γ) ≫ nerveMap (SubOperation.toOperation σ))
    (hβ' : (K ◁ φ ≫ H) ≫ β = fst K C' ≫ a) :
    partsValue (φ ≫ γ) (K ◁ φ ≫ H) hω' a hβ' hs = φ ≫ partsValue γ H hω a hβ hs := by
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_partsValue, Category.assoc, MonoidalClosed.uncurry_natural_left,
      uncurry_partsValue, ← Category.assoc]
    refine congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst, whiskerLeft_snd_assoc]
    · simp only [Category.assoc, pullback.lift_snd]
  · simp only [Category.assoc, partsValue_proj]
    exact Category.assoc _ _ _

/-- It is natural in the parameters. -/
theorem partsValue_whiskerRight (hs : IsCorrespondenceSection ω β p σ s) {K' : SSet.{w}}
    (f : K' ⟶ K)
    (hω' : (f ▷ C ≫ H) ≫ ω = snd K' C ≫ γ ≫ nerveMap (SubOperation.toOperation σ))
    (hβ' : (f ▷ C ≫ H) ≫ β = fst K' C ≫ f ≫ a) :
    partsValue γ (f ▷ C ≫ H) hω' (f ≫ a) hβ' hs =
      partsValue γ H hω a hβ hs ≫ coCartesianSectionsRestrict p (a ▷ NFin.{w}) f ≫
        eqToHom (by rw [← MonoidalCategory.comp_whiskerRight]) := by
  have key : ∀ {g : K' ⊗ NFin.{w} ⟶ B ⊗ NFin.{w}} (e : f ▷ NFin.{w} ≫ a ▷ NFin.{w} = g)
      (h : (coCartesianSections p (f ▷ NFin.{w} ≫ a ▷ NFin.{w}) : SSet.{w}) =
        (coCartesianSections p g : SSet.{w})),
      eqToHom h ≫ (coCartesianSections p g).ι =
        (coCartesianSections p (f ▷ NFin.{w} ≫ a ▷ NFin.{w})).ι := by
    rintro g rfl h
    exact Category.id_comp _
  have hk := key (MonoidalCategory.comp_whiskerRight f a NFin.{w}).symm
    (by rw [← MonoidalCategory.comp_whiskerRight])
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_partsValue]
    simp only [Category.assoc, reassoc_of% hk]
    rw [coCartesianSectionsRestrict, SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
      ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app, Category.assoc,
      uncurry_partsValue, ← Category.assoc]
    refine congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst, whiskerRight_snd_assoc]
    · simp only [Category.assoc, pullback.lift_snd]
  · simp only [Category.assoc, reassoc_of% hk, partsValue_proj, coCartesianSectionsRestrict_proj]

/-- It is natural in the parameters, over any base of the new ones. -/
theorem partsValue_comp_restrict (hs : IsCorrespondenceSection ω β p σ s) {K' : SSet.{w}}
    (f : K' ⟶ K) {a' : K' ⟶ B} (ha : f ≫ a = a')
    (hω' : (f ▷ C ≫ H) ≫ ω = snd K' C ≫ γ ≫ nerveMap (SubOperation.toOperation σ))
    (hβ' : (f ▷ C ≫ H) ≫ β = fst K' C ≫ a') :
    partsValue γ (f ▷ C ≫ H) hω' a' hβ' hs =
      partsValue γ H hω a hβ hs ≫ coCartesianSectionsRestrict p (a ▷ NFin.{w}) f ≫
        eqToHom (by rw [← MonoidalCategory.comp_whiskerRight, ha]) := by
  subst ha
  exact partsValue_whiskerRight γ H hω a hβ hs f hω' hβ'

/-- It is natural in the chain. -/
theorem partsValue_restrict {m : ℕ} (τ : Fin (m + 1) →o Fin (n + 1))
    (γ' : C ⟶ nerve (SubOperation π (σ.whiskerLeft τ.monotone.functor)))
    (hω' : H ≫ ω = snd K C ≫ γ' ≫ nerveMap (SubOperation.toOperation _))
    (hγ : γ' ≫ nerveMap (SubOperation.restrict σ τ) = γ)
    (hs : IsCorrespondenceSection ω β p σ s) :
    partsValue γ' H hω' a hβ (hs.restrict _ _ _ τ) = partsValue γ H hω a hβ hs := by
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_partsValue, uncurry_partsValue, ← Category.assoc]
    refine congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, partPoints.restrict, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_fst, Category.assoc, hγ]
    · rw [Category.assoc, partPoints.restrict, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd]
  · simp only [partsValue_proj, partsPositions]
    subst hγ
    rfl

/-! ### The space of the whole operation -/

variable (σ) in
/-- The parts of a chain from its first to its last level under a position of the last. -/
def rootChain (c : Fin (π.obj (σ.obj (Fin.last n))).card) :
    ComposableArrows (SubOperation π σ) n where
  obj l := ⟨0, l, Fin.last n, Fin.zero_le l, Fin.le_last l, c⟩
  map f := ⟨le_rfl, leOfHom f, le_rfl, by
    rw [show σ.map (homOfLE (le_refl (Fin.last n))) = 𝟙 _ from σ.map_id _, positionMap_id]⟩

variable (σ) in
/-- The whole operation of a chain with a position of its last tuple. -/
abbrev rootOperation (c : Fin (π.obj (σ.obj (Fin.last n))).card) : Operation π :=
  ⟨σ.obj 0, σ.obj (Fin.last n), σ.map (homOfLE (Fin.zero_le (Fin.last n))), c⟩

/-- The operation under the parts with the whole interval is constant. -/
theorem rootChain_toOperation (c : Fin (π.obj (σ.obj (Fin.last n))).card) :
    rootChain σ c ⋙ SubOperation.toOperation σ =
      (Functor.const _).obj (rootOperation σ c) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (Operation.Hom.ext (σ.map_id _) (σ.map_id _))

variable (σ) in
/-- The parts with the whole interval, as a simplex of parts. -/
abbrev rootSimplex (c : Fin (π.obj (σ.obj (Fin.last n))).card) :
    (Δ[n] : SSet.{w}) ⟶ nerve (SubOperation π σ) :=
  (SSet.yonedaEquiv (X := nerve (SubOperation π σ)) (n := ⦋n⦌)).symm (rootChain σ c)

variable (ω) in
/-- The space over an operation. -/
abbrev operationPoints (ρ : Operation π) : SSet.{w} :=
  pullback (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve (Operation π)) ω

variable (ω β) in
/-- The base of the space over an operation. -/
abbrev operationPoints.base (ρ : Operation π) : operationPoints ω ρ ⟶ B :=
  pullback.snd _ _ ≫ β

/-- The points of the whole operation lie over the parts with the whole interval. -/
theorem rootPoints_toOperation (c : Fin (π.obj (σ.obj (Fin.last n))).card) :
    (fst (operationPoints ω (rootOperation σ c)) (Δ[n] : SSet.{w}) ≫ pullback.snd _ _) ≫ ω =
      snd _ _ ≫ rootSimplex σ c ≫ nerveMap (SubOperation.toOperation σ) := by
  rw [Category.assoc, ← pullback.condition]
  ext d x
  refine Eq.trans ?_ (congrArg (fun F => CategoryTheory.Functor.comp
    ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone.functor) F)
    (rootChain_toOperation c)).symm
  rfl

/-- The value of a simplex of correspondences on the space of its whole operation. -/
def rootValue (c : Fin (π.obj (σ.obj (Fin.last n))).card)
    (hs : IsCorrespondenceSection ω β p σ s) :
    (Δ[n] : SSet.{w}) ⟶ (coCartesianSections p
      (operationPoints.base ω β (rootOperation σ c) ▷ NFin.{w}) : SSet.{w}) :=
  partsValue (rootSimplex σ c) (fst _ _ ≫ pullback.snd _ _) (rootPoints_toOperation c) _
    (Category.assoc _ _ _) hs

end LanglandsSpectral
