/-
The comparison map out of the shape of the structures does not depend on the chosen points.
-/
import Canon.Bordism.Higher.ShapeEvaluation
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.PairingReindex

/-!
# The comparison map does not depend on the chosen points

The comparison map `HigherBord.PBordStrGamma.evalShape` reads the structures over a chain
`U_k → ⋯ → U₀` of cartesian spaces at a singular simplex of `U₀`, chosen for all chains compatibly
with the simplicial operators. Every other choice gives a homotopic map, for every target.

* `FurtherTheory.ChainPoint S`: the choices that may depend on a simplex of `S`; those that depend
  on nothing are the case of the terminal simplicial set.
* `FurtherTheory.ChainPoint.eval E C`: the comparison map of such a choice.
* `FurtherTheory.ChainPoint.mk_rightUnitor_inv_eval`: it is homotopic to the given one.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle

namespace FurtherTheory

open HigherBord HigherCat CartesianSpace

/-- A choice of a singular simplex in the first space of each chain of cartesian spaces, depending
on a simplex of `S`, that is compatible with the simplicial operators and the maps of the chains. -/
structure ChainPoint (S : SSet.{0}) where
  /-- The simplex of a chain. -/
  point {k : SimplexCategoryᵒᵖ} (c : (nerve CartesianSpaceᵒᵖ).obj k) (x : S.obj k) :
    C(ExtSimplex k.unop.len, ((c : ComposableArrows _ _).obj 0).unop.carrier)
  /-- The simplices are compatible. -/
  natural {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c : (nerve CartesianSpaceᵒᵖ).obj k)
      (x : S.obj k) (s : ExtSimplex k'.unop.len) :
    chainMap (c : ComposableArrows _ _) (Fin.zero_le (θ.unop.toOrderHom 0))
        (point ((nerve CartesianSpaceᵒᵖ).map θ c) (S.map θ x) s) =
      point c x (extSimplexMap θ.unop s)

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

namespace ChainPoint

variable {S : SSet.{0}} (w : ChainPoint S)

/-- The family of maps of bundles of a simplex of the shape of the structures, read at the points
of `w`. -/
noncomputable def total {k : SimplexCategoryᵒᵖ}
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj k) (x : S.obj k) :
    ExtSimplex k.unop.len × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) →
      TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
  structureTotal
    (show C(ExtSimplex k.unop.len, FamilyStructure n E _) from
      ((z.1 : ComposableArrows _ _).obj 0).2)
    (w.point ((z.1 : ComposableArrows _ _) ⋙ CategoryOfElements.π _) x)

/-- The families of maps commute with the simplicial operators. -/
theorem total_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj k) (x : S.obj k) :
    w.total (((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.map θ z) (S.map θ x) =
      fun p => w.total z x (extSimplexMap θ.unop p.1, p.2) := by
  funext p
  obtain ⟨z, e⟩ := z
  let d : Fin (k.unop.len + 1) ⥤ _ := z
  let h : (0 : Fin (k.unop.len + 1)) ⟶ θ.unop.toOrderHom 0 := homOfLE (Fin.zero_le _)
  have hσ := (d.map h).2
  unfold total structureTotal
  have hp := w.natural θ ((z : ComposableArrows _ _) ⋙ CategoryOfElements.π _) x p.1
  with_unfolding_all
    exact (congrArg (fun x : C(ExtSimplex k.unop.len, FamilyStructure n E _) =>
      (x (extSimplexMap θ.unop p.1)).toContinuousMap ((0, _), p.2.snd)) hσ.symm).trans
      (congrArg (fun y => FamilyStructure.toContinuousMap _ ((0, y), p.2.snd)) hp)

/-- Translating a simplex of the shape and the framings by the same simplex of the general linear
group does not change the family of maps. -/
theorem total_smulApp_reframeTotal {k : SimplexCategoryᵒᵖ}
    (γ : C(ExtSimplex k.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj k) (x : S.obj k) :
    (fun q => w.total (E := E)
      (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        _ γ z) x (q.1, reframeTotal γ q)) = w.total z x := by
  funext q
  obtain ⟨z, e⟩ := z
  unfold total structureTotal
  refine Eq.trans (b := FamilyStructure.toContinuousMap _
    ((generalLinearEquiv (γ q.1)⁻¹ 0, _),
      generalLinearEquiv (γ q.1)⁻¹ (generalLinearEquiv (γ q.1) q.2.snd))) rfl ?_
  refine congrArg₂ (fun a b => FamilyStructure.toContinuousMap _ ((a, _), b)) (map_zero _) ?_
  exact (generalLinearEquiv_mul _ _ _).symm.trans
    ((congrArg (fun g => generalLinearEquiv g q.2.snd) (inv_mul_cancel _)).trans
      (generalLinearEquiv_one _))

variable [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The family of maps of a simplex of the shape is a continuous family of fibrewise linear
isomorphisms. -/
theorem isFibrewiseIso_total {k : SimplexCategoryᵒᵖ}
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj k) (x : S.obj k) :
    IsFibrewiseIso (w.total z x) :=
  isFibrewiseIso_structureTotal _ _

variable [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

variable (E) in
/-- The pairing of framed bordisms with the shape of the structures, read at the points of `w`. -/
noncomputable def pairing (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((PBordFrGamma n n).obj m).obj K ⊗ (((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X ⊗ S) ⟶
      ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K where
  app L := ↾fun p => StableStrTuple.postcomp (w.total p.2.1 p.2.2) (w.isFibrewiseIso_total _ _) p.1
  naturality L L' θ := by
    ext p
    refine Eq.trans ?_ (StableStrTuple.postcomp_spatial (w.isFibrewiseIso_total p.2.1 p.2.2)
      θ.unop.toOrderHom p.1).symm
    exact StableStrTuple.postcomp_congr (w.total_map θ p.2.1 p.2.2) (w.isFibrewiseIso_total _ _)
      ((w.isFibrewiseIso_total p.2.1 p.2.2).comp_left (extSimplexMap θ.unop).continuous) _

/-- The pairing commutes with the simplicial structure maps. -/
theorem pairing_map (m : SegalGamma) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    ((PBordFrGamma n n).obj m).map g ▷ _ ≫ w.pairing E m K' =
      w.pairing E m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).map g := by
  ext L p
  exact (StableStrTuple.postcomp_reindex (w.isFibrewiseIso_total p.2.1 p.2.2)
    (fun i => (g.unop i).toOrderHom) p.1).symm

/-- The pairing commutes with the maps induced by pointed maps. -/
theorem pairing_app {m m' : SegalGamma} (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((PBordFrGamma n n).map f).app K ▷ _ ≫ w.pairing E m' K =
      w.pairing E m K ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map f).app K := by
  ext L p
  exact (StableStrTuple.postcomp_gamma (w.isFibrewiseIso_total p.2.1 p.2.2) f.hom.toFun p.1).symm

/-- The pairing does not change when the general linear group acts on the framed bordisms and on
the shape. -/
theorem pairing_smulApp (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj c)
    (x : (((PBordFrGamma n n).obj m).obj K).obj c)
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj c) (s : S.obj c) :
    (w.pairing E m K).app c (smulApp _ _ g x, (smulApp _ _ g z, s)) =
      (w.pairing E m K).app c (x, (z, s)) :=
  (StableStrTuple.postcomp_postcomp (isFibrewiseIso_reframeTotal g)
    (w.isFibrewiseIso_total _ _) x).trans
    (StableStrTuple.postcomp_congr (w.total_smulApp_reframeTotal g z s)
      ((isFibrewiseIso_reframeTotal g).comp (w.isFibrewiseIso_total _ _))
      (w.isFibrewiseIso_total z s) x)

variable (E) in
/-- The restriction of field theories along the structures of the shape, read at the points of
`w`. -/
noncomputable def restriction (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⊗ S) ⊗
        ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X ⟶
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫
    symmMonoidalFun.pair (w.pairing E) (fun _ _ _ g => w.pairing_map _ g)
      (fun _ _ f K => w.pairing_app f K) C

/-- The restriction is equivariant. -/
theorem restriction_smulApp (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (c : SimplexCategoryᵒᵖ)
    (T : ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⊗ S).obj c)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj c)
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj c) :
    (w.restriction E C).app c (T, smulApp _ _ g z) =
      smulApp _ _ g ((w.restriction E C).app c (T, z)) := by
  let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)
  let P := (borelHomotopyColimit CartesianSpaceᵒᵖ G).obj (structurePresheaf n E)
  let _ : ModObj G (P.X ⊗ S) := tensorLeftModObj G P.X S
  exact symmMonoidalFun.pair_smulApp G (w.pairing E) (fun _ _ _ g => w.pairing_map _ g)
    (fun _ _ f K => w.pairing_app f K)
    (fun m K c g x s => w.pairing_smulApp m K c g x s.1 s.2) C c T.1 g (z, T.2)

variable (E) in
/-- The comparison map that reads the structures at the points of `w`. -/
noncomputable def eval (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⊗ S ⟶
      (equivariantHom
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X
        (symmMonoidalFun (PBordFrGamma n n) C).core).toSSet :=
  equivariantHom.curry _ (w.restriction E C) (w.restriction_smulApp C)

/-- Two choices that agree after maps into their parameter spaces give equal comparison maps along
these maps. -/
theorem whiskerLeft_eval {S' R : SSet.{0}} (w' : ChainPoint S') (q : R ⟶ S) (p : R ⟶ S')
    (h : ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k) (r : R.obj k),
      w.point c (q.app k r) = w'.point c (p.app k r))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ◁ q ≫ w.eval E C =
      (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ◁ p ≫
        w'.eval E C := by
  refine NatTrans.ext (funext fun k => ?_)
  refine ConcreteCategory.hom_ext _ _ fun T => ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  let P := ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X
  let T' := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.map b T.1
  refine Eq.trans (congrArg (fun s => (symmMonoidalFun.pair (w.pairing E)
    (fun _ _ _ g => w.pairing_map _ g) (fun _ _ f K => w.pairing_app f K) C).app c (T', (z, s)))
      (NatTrans.naturality_apply q b T.2).symm) (Eq.trans ?_
        (congrArg (fun s => (symmMonoidalFun.pair (w'.pairing E)
          (fun _ _ _ g => w'.pairing_map _ g) (fun _ _ f K => w'.pairing_app f K) C).app c
            (T', (z, s))) (NatTrans.naturality_apply p b T.2)))
  exact symmMonoidalFun.pair_app_eq (w.pairing E) (fun _ _ _ g => w.pairing_map _ g)
    (fun _ _ f K => w.pairing_app f K) (w'.pairing E) (fun _ _ _ g => w'.pairing_map _ g)
    (fun _ _ f K => w'.pairing_app f K) (P ◁ q) (P ◁ p)
    (fun m K d x r => StableStrTuple.postcomp_congr
      (congrArg (structureTotal _) (congrArg DFunLike.coe (h d _ r.2)))
      (w.isFibrewiseIso_total _ _) (w'.isFibrewiseIso_total _ _) x) C T'
      ((z, R.map b T.2) : (P ⊗ R).obj c)

/-- The simplices chosen in the definition of the comparison map. -/
noncomputable def chosen : ChainPoint (𝟙_ SSet.{0}) where
  point c _ := chainPoint c
  natural θ c _ s := chainMap_chainPoint_map θ c s

/-- The comparison map reads the structures at the chosen simplices. -/
theorem rightUnitor_inv_chosen_eval (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (ρ_ _).inv ≫ chosen.eval E C = PBordStrGamma.evalShape n E C := by
  refine NatTrans.ext (funext fun k => ?_)
  refine ConcreteCategory.hom_ext _ _ fun T => ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  let P := ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X
  exact symmMonoidalFun.pair_app_eq (chosen.pairing E) (fun _ _ _ g => chosen.pairing_map _ g)
    (fun _ _ f K => chosen.pairing_app f K) (PBordFrGamma.shapePairing n E)
    (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
    (fun _ _ f K => PBordFrGamma.shapePairing_app f K) (ρ_ P).inv (𝟙 P)
    (fun m K d x r => rfl) C
      ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.map b T) z

/-- The chosen simplices and those of another choice are the values at `0` and `1` of a choice
that depends on a continuous function on the simplex. -/
theorem exists_homotopy (v : ChainPoint (𝟙_ SSet.{0})) :
    ∃ H : ChainPoint (ContinuousMap.yonedaPresheaf extSimplexTop ℝ),
      ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k),
        H.point c (0 : C(ExtSimplex k.unop.len, ℝ)) = chosen.point c PUnit.unit ∧
          H.point c (1 : C(ExtSimplex k.unop.len, ℝ)) = v.point c PUnit.unit := by
  obtain ⟨H, hH, h⟩ := exists_chainPoint_forall_homotopic.choose_spec.2
    (fun k c => v.point (k := op ⦋k⦌) c PUnit.unit)
    (fun k k' θ c s => v.natural (k := op ⦋k⦌) (k' := op ⦋k'⦌) θ.op c PUnit.unit s)
  exact ⟨⟨fun {k} c t => H k.unop.len c t, fun {k k'} θ c t s =>
    hH k.unop.len k'.unop.len θ.unop c t s⟩, fun k c => h k.unop.len c⟩

/-- The path of real numbers from `0` to `1`. -/
noncomputable def path : Δ[1] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop ℝ :=
  SSet.yonedaEquiv.symm
    (⟨fun s => s.1 1, (continuous_apply 1).comp continuous_subtype_val⟩ : C(ExtSimplex 1, ℝ))

/-- The ends of the path are `0` and `1`. -/
theorem path_app (i : Fin 2) :
    path.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      (ContinuousMap.const _ (i : ℝ) : C(ExtSimplex 0, ℝ)) := by
  refine ContinuousMap.ext fun s => ?_
  have := s.2
  rw [Fin.sum_univ_one] at this
  change ExtSimplex.pushforward (fun _ => i) s.1 1 = (i : ℝ)
  fin_cases i <;> simp [ExtSimplex.pushforward, this]

/-- A choice that depends on a continuous function on the simplex gives, at the ends of the path,
the comparison maps of its values at `0` and `1`. -/
theorem lift_const_path_eval (H : ChainPoint (ContinuousMap.yonedaPresheaf extSimplexTop ℝ))
    (v : ChainPoint (𝟙_ SSet.{0})) (i : Fin 2)
    (h : ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k),
      H.point c (ContinuousMap.const (ExtSimplex k.unop.len) (i : ℝ)) = v.point c PUnit.unit)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ _ ◁ path ≫ H.eval E C =
      (ρ_ _).inv ≫ v.eval E C := by
  have e : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ◁ path =
        (ρ_ _).inv ≫ _ ◁ SSet.const (path.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) := by
    ext : 1 <;> simp
  rw [reassoc_of% e, H.whiskerLeft_eval v _ (𝟙 (𝟙_ SSet.{0}))
    (fun k c _ => by rw [path_app]; exact h k c), whiskerLeft_id_assoc]

/-- The comparison map that reads the structures at any other compatible choice of simplices is
homotopic to the comparison map. -/
theorem mk_rightUnitor_inv_eval (v : ChainPoint (𝟙_ SSet.{0}))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    HomotopyClass.mk ((ρ_ _).inv ≫ v.eval E C) =
      HomotopyClass.mk (PBordStrGamma.evalShape n E C) := by
  obtain ⟨H, h⟩ := v.exists_homotopy
  exact (HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds (_ ◁ path ≫ H.eval E C)
    ((lift_const_path_eval H chosen 0 (fun k c => (congrArg (H.point c)
      (ContinuousMap.ext fun _ => Nat.cast_zero)).trans (h k c).1) C).trans
        (rightUnitor_inv_chosen_eval C))
    (lift_const_path_eval H v 1 (fun k c => (congrArg (H.point c)
      (ContinuousMap.ext fun _ => Nat.cast_one)).trans (h k c).2) C))).symm

end ChainPoint

end FurtherTheory
