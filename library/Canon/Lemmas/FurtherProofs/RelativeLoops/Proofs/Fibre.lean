import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.PairArrow
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.HigherFusion.Condensation.FullSubArrows
import Canon.Lemmas.FurtherProofs.RelativeLoops.Basic

/-!
# The arrows over one vertex of the source of two families of objects

The arrows between the values of two families of objects at a vertex of their source are some of
the arrows between the families. If the source is homotopically discrete, the 2-morphisms between
them are all the 2-morphisms.

## Main results

* `FurtherProofs.RelativeLoops.isFibreOver_fibreHom`: for families over a set, the arrows
  between the values at an element are the part of the arrows between the families over it.
* `FurtherProofs.RelativeLoops.isDwyerKanEquivalence_homSpaceMap_fibreHom`: the comparison of
  2-morphisms.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace

variable {n : ℕ}

/-- The map `φ` identifies `A` with the part of `B` over the element `d` of the set `D`. -/
structure IsFibreOver {A B : NUpleSimplicialSpace.{u} n} {D : Type u}
    (q : B ⟶ (Functor.const _).obj (discrete.obj D)) (d : D) (φ : A ⟶ B) : Prop where
  injective : ∀ M L, Function.Injective ((φ.app M).app L)
  mem_range_iff : ∀ M L z, z ∈ Set.range ((φ.app M).app L) ↔ (q.app M).app L z = d

namespace IsFibreOver

variable {A B : NUpleSimplicialSpace.{u} n} {D : Type u}
  {q : B ⟶ (Functor.const _).obj (discrete.obj D)} {d : D} {φ : A ⟶ B}

/-- The part over an element of a set consists of whole components. -/
theorem isComponentwiseMono (h : IsFibreOver q d φ) (M) : IsComponentwiseMono (φ.app M) := by
  refine ⟨h.injective M, fun L s v hs => ?_⟩
  rw [h.mem_range_iff] at hs ⊢
  exact (discrete_app_map (q.app M) v.op s).symm.trans hs

end IsFibreOver

/-- A componentwise inclusion that contains every arrow with both ends in it induces isomorphisms of
spaces of arrows. -/
theorem isIso_homSpaceMap_of_isPullback {A B : NUpleSimplicialSpace.{u} (n + 1)} (φ : A ⟶ B)
    (h : ∀ M, IsComponentwiseMono (φ.app M))
    (sq : ∀ k, IsPullback (((curryMap φ).app (op ⦋1⦌)).app k) (A.ends.app k) (B.ends.app k)
      (((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)).app k)) (x y : A.Obj) :
    IsIso (homSpaceMap φ x y) := by
  have h : ∀ k, IsIso ((homSpaceMap φ x y).app k) := fun k => by
    dsimp only [homSpaceMap, hoPullbackFunctor.map]
    have : IsIso (NatTrans.app
        (𝟙 ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) k) :=
      inferInstanceAs (IsIso (𝟙 _))
    exact HigherFusion.Condensation.isIso_hoPullback_map_of_isPullback _ _ _ _ _
      (IsComponentwiseMono.tensorHom (h _) (h _)) (sq k)
  exact NatIso.isIso_of_isIso_app _

/-- The part over an element of a set contains every arrow with both ends in it. -/
theorem IsFibreOver.isIso_homSpaceMap {A B : NUpleSimplicialSpace.{u} (n + 1)} {D : Type u}
    {q : B ⟶ (Functor.const _).obj (discrete.obj D)} {d : D} {φ : A ⟶ B} (h : IsFibreOver q d φ)
    (x y : A.Obj) : IsIso (homSpaceMap φ x y) := by
  refine isIso_homSpaceMap_of_isPullback φ h.isComponentwiseMono (fun k => ?_) x y
  have w := (congrArg (fun t => t.app k) (ends_comp_tensorHom φ)).symm
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact congrArg (fun t => t.app L) w
  · rintro x y ⟨hxy, -⟩
    exact h.injective _ _ hxy
  · intro z p hzp
    have hz : ∀ {M M' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (f : M ⟶ M') (z : (B.obj M).obj L),
        (q.app M').app L ((B.map f).app L z) = (q.app M).app L z := fun f z =>
      congrArg (fun t => t.app L z) (q.naturality f)
    have h0 : (q.app (op ((consFunctor n).obj (⦋0⦌, k.unop)))).app L
        ((((curryMap φ).app (op ⦋0⦌)).app k).app L p.1) = d := (h.mem_range_iff _ L _).1 ⟨p.1, rfl⟩
    have h1 : ((B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k).app L z =
        (((curryMap φ).app (op ⦋0⦌)).app k).app L p.1 := congrArg Prod.fst hzp
    rw [← h1] at h0
    let f : (consFunctor n).obj (⦋0⦌, k.unop) ⟶ (consFunctor n).obj (⦋1⦌, k.unop) :=
      (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 k.unop) :
        ((⦋0⦌, k.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, k.unop))
    obtain ⟨a, ha⟩ := (h.mem_range_iff _ L z).2 ((hz f.op z).symm.trans h0)
    refine ⟨a, ha, ?_⟩
    have ha' := (congrArg (fun t => t.app L a) w).symm.trans
      ((congrArg ((B.ends.app k).app L) ha).trans hzp)
    exact Prod.ext (h.injective _ _ (congrArg Prod.fst ha'))
      (h.injective _ _ (congrArg Prod.snd ha'))

/-- The arrows between the values at the element `d` of families over a set are those over `d`. -/
theorem isFibreOver_fibreHom {X : NUpleSimplicialSpace.{u} (n + 1)} {D : Type u}
    (σ τ : discrete.obj D ⟶ X.obj (op (zeroIndex (n + 1)))) (d : D) {x y : X.Obj}
    (hx : σ.app (op ⦋0⦌) d = x) (hy : τ.app (op ⦋0⦌) d = y) :
    IsFibreOver (FurtherTheory.FusionLoops.HigherCat.hoPullbackFunctor.snd _ _) d
      (fibreHom σ τ d hx hy) := by
  have sq (M : (Fin n → SimplexCategory)ᵒᵖ) : IsPullback ((fibreHom σ τ d hx hy).app M)
      (hoPullback.snd _ _) (hoPullback.snd _ _) (SSet.const (d : (discrete.obj D) _⦋0⦌)) := by
    subst hx hy
    refine isPullback_hoPullback_map_snd_of_eq _ _ _ (congrArg (fun t => NatTrans.app t M) (?_ :
      lift (X.objPoint _) (X.objPoint _) ≫ 𝟙 _ = (Functor.const _).map (SSet.const d) ≫
        lift (family σ) (family τ)))
    rw [Category.comp_id, comp_lift, objPoint_eq_const_comp_family, objPoint_eq_const_comp_family]
  have (L : SimplexCategoryᵒᵖ) : Unique ((Δ[0] : SSet.{u}).obj L) :=
    SSet.stdSimplex.objEquiv.unique
  have sq' M L := (Types.isPullback_iff _ _ _ _).1 ((sq M).map ((evaluation _ _).obj L))
  refine ⟨fun M L z z' hzz => (sq' M L).2.1 _ _ ⟨hzz, ?_⟩, fun M L z => ⟨?_, fun hz => ?_⟩⟩
  · exact Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj L) _ _
  · rintro ⟨z, rfl⟩
    exact congrArg (fun t => t z) (sq' M L).1
  · obtain ⟨a, ha, -⟩ := (sq' M L).2.2 z (default : (Δ[0] : SSet.{u}).obj L) hz
    exact ⟨a, ha⟩

/-- Representatives of the path components of a homotopically discrete simplicial set form a weak
homotopy equivalence from its set of path components. -/
theorem exists_isWeakEquivalence_discrete {S : SSet.{u}} (hS : IsHomotopicallyDiscrete S)
    {r : SSet.π₀ S → S _⦋0⦌} (hr : ∀ c, SSet.π₀.mk (r c) = c) :
    ∃ ε : discrete.obj (SSet.π₀ S) ⟶ S, IsWeakEquivalence ε ∧ ∀ c, ε.app (op ⦋0⦌) c = r c := by
  let ε : discrete.obj (SSet.π₀ S) ⟶ S :=
    { app k := ↾fun c => S.map (SimplexCategory.const k.unop ⦋0⦌ 0).op (r c)
      naturality k l θ := by
        refine ConcreteCategory.hom_ext _ _ fun c => ?_
        change S.map _ (r c) = S.map θ (S.map _ (r c))
        rw [← Functor.map_comp_apply]
        rfl }
  have hε (c) : ε.app (op ⦋0⦌) c = r c := by
    change S.map _ (r c) = r c
    rw [SimplexCategory.const_eq_id]
    simp
  refine ⟨ε, IsWeakEquivalence.of_comp_right hS ?_, hε⟩
  convert isWeakEquivalence_id (discrete.obj (SSet.π₀ S)) using 1
  refine discrete_hom_ext fun c => ?_
  change (discreteHomEquiv.symm id).app (op ⦋0⦌) (ε.app (op ⦋0⦌) c) = c
  rw [discreteHomEquiv_symm_app, hε, hr]
  rfl

/-- The levels of the arrows between two families of objects are Kan complexes. -/
theorem kanComplex_arrowsOver_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {S : SSet.{u}} [SSet.KanComplex S]
    (σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((arrowsOver σ τ).obj K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj S).obj K) :=
    inferInstanceAs (SSet.KanComplex S)
  exact kanComplex_hoPullback _ _

/-- A weak homotopy equivalence of the sources of families of objects induces weak homotopy
equivalences of the spaces of arrows between the families. -/
theorem isWeakEquivalence_arrowsOverMap_id_app {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {S T : SSet.{u}} [SSet.KanComplex S] [SSet.KanComplex T]
    {ε : S ⟶ T} (hε : IsWeakEquivalence ε) {σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))}
    {σ' τ' : T ⟶ X.obj (op (zeroIndex (n + 1)))}
    (hσ : σ ≫ (𝟙 X : X ⟶ X).app (op (zeroIndex (n + 1))) = ε ≫ σ')
    (hτ : τ ≫ (𝟙 X : X ⟶ X).app (op (zeroIndex (n + 1))) = ε ≫ τ')
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((arrowsOverMap (𝟙 X) ε hσ hτ).app K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj S).obj K) :=
    inferInstanceAs (SSet.KanComplex S)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj T).obj K) :=
    inferInstanceAs (SSet.KanComplex T)
  dsimp only [arrowsOverMap, hoPullbackFunctor.map]
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) hε ?_ _ _
  exact isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_id ((X.curry _⦋0⦌).obj K))
    (isWeakEquivalence_id ((X.curry _⦋0⦌).obj K))

/-- The arrows over a vertex of the source of two families of objects have the spaces of
2-morphisms of all arrows, if this source is homotopically discrete. -/
theorem isWeakEquivalence_homSpaceMap_fibreHom_app {X : NUpleSimplicialSpace.{u} (n + 2)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {S : SSet.{u}} [SSet.KanComplex S]
    (hS : IsHomotopicallyDiscrete S) (σ τ : S ⟶ X.obj (op (zeroIndex (n + 2)))) (s : S _⦋0⦌)
    {x y : X.Obj} (hx : σ.app (op ⦋0⦌) s = x) (hy : τ.app (op ⦋0⦌) s = y)
    (f g : (X.homSpace x y).Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap (fibreHom σ τ s hx hy) f g).app K) := by
  classical
  let r := Function.update (fun c => (SSet.π₀.mk_surjective (X := S) c).choose) (SSet.π₀.mk s) s
  have hr (c) : SSet.π₀.mk (r c) = c := by
    by_cases h : c = SSet.π₀.mk s
    · simp [r, h]
    · simpa [r, h] using (SSet.π₀.mk_surjective (X := S) c).choose_spec
  obtain ⟨ε, hε, hεr⟩ := exists_isWeakEquivalence_discrete hS hr
  have := discrete_kanComplex (SSet.π₀ S)
  have ht : ε.app (op ⦋0⦌) (SSet.π₀.mk s) = s := (hεr _).trans (by simp [r])
  have hx' : (ε ≫ σ).app (op ⦋0⦌) (SSet.π₀.mk s) = x := (congrArg (σ.app (op ⦋0⦌)) ht).trans hx
  have hy' : (ε ≫ τ).app (op ⦋0⦌) (SSet.π₀.mk s) = y := (congrArg (τ.app (op ⦋0⦌)) ht).trans hy
  have e := homSpaceMapOfEq_comp_fibreHom (𝟙 X) ε (σ := ε ≫ σ) (τ := ε ≫ τ) (Category.comp_id _)
    (Category.comp_id _) (SSet.π₀.mk s) ht hx' hy' hx hy rfl rfl
  have e' := (Category.id_comp _).symm.trans ((congrArg (· ≫ fibreHom σ τ s hx hy)
    (homSpaceMapOfEq_id x y rfl rfl)).symm.trans e)
  rw [e', homSpaceMap_comp]
  have := (NatTrans.isIso_iff_isIso_app _).1
    ((isFibreOver_fibreHom (ε ≫ σ) (ε ≫ τ) (SSet.π₀.mk s) hx' hy').isIso_homSpaceMap f g) K
  exact (@isWeakEquivalence_of_isIso _ _ _ this).comp
    (isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl (kanComplex_arrowsOver_obj kX _ _)
      (kanComplex_arrowsOver_obj kX _ _) (isWeakEquivalence_arrowsOverMap_id_app kX hε _ _) K)

/-- The arrows over a vertex of the source of two families of objects have the 2-morphisms of
all arrows, if this source is homotopically discrete. -/
theorem isDwyerKanEquivalence_homSpaceMap_fibreHom {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {S : SSet.{u}} [SSet.KanComplex S]
    (hS : IsHomotopicallyDiscrete S) (σ τ : S ⟶ X.obj (op (zeroIndex (n + 2)))) (s : S _⦋0⦌)
    {x y : X.Obj} (hx : σ.app (op ⦋0⦌) s = x) (hy : τ.app (op ⦋0⦌) s = y)
    (f g : (X.homSpace x y).Obj) :
    IsDwyerKanEquivalence (homSpaceMap (fibreHom σ τ s hx hy) f g) :=
  FurtherTheory.FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj (kanComplex_homSpace_obj (fun M => hX.2.1 M.unop) x y) f g)
    (kanComplex_homSpace_obj (kanComplex_arrowsOver_obj (fun M => hX.2.1 M.unop) σ τ) _ _)
    (isWeakEquivalence_homSpaceMap_fibreHom_app (fun M => hX.2.1 M.unop) hS σ τ s hx hy f g)

end FurtherProofs.RelativeLoops
