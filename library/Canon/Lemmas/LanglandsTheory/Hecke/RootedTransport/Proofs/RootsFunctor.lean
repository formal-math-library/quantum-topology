import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.CurveRoots

/-!
# Morphisms to chains with roots from the chains and the roots at the cuts

A morphism to the chains on the curve over an operation with square roots at the bundles of the
cuts, functorially, gives one to the chains with roots.  The roots of a family may be changed at
one cut.

See more: Gaitsgory's outline for GL(2), twisted D-modules on the stack of Hecke modifications.

## Main definitions and results

* `LanglandsTheory.Hecke.rootsFunctor`: the morphism with given roots.
* `LanglandsTheory.Hecke.rootsFunctor_eq`: a morphism is the one with its own roots.
* `LanglandsTheory.Hecke.updateRootHom`: maps of roots changed at one cut.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry

namespace LanglandsTheory.Hecke

section Update

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} {M : StackLine Z}

/-- A map of roots, read between equal roots. -/
def castRootHom {a b : Z.obj} {R R' : RootAt M a} {S S' : RootAt M b} (e : R = R') (e' : S = S')
    (f : R'.point ⟶ S'.point) : R.point ⟶ S.point :=
  eqToHom (congrArg (fun T : RootAt M a => T.point) e) ≫ f ≫
    eqToHom (congrArg (fun T : RootAt M b => T.point) e').symm

/-- It is over the same map of points. -/
theorem castRootHom_point {a b : Z.obj} {R R' : RootAt M a} {S S' : RootAt M b} (e : R = R')
    (e' : S = S') (f : R'.point ⟶ S'.point) : (castRootHom e e' f).point = f.point := by
  subst e e'
  simp [castRootHom]

/-- It has the same map of modules. -/
theorem castRootHom_root {a b : Z.obj} {R R' : RootAt M a} {S S' : RootAt M b} (e : R = R')
    (e' : S = S') (f : R'.point ⟶ S'.point) : (castRootHom e e' f).root ≍ f.root := by
  subst e e'
  simp [castRootHom]

/-- A cast of a map that negates negates. -/
theorem castRootHom_root_neg {a : Z.obj} {R R' : RootAt M a} (e : R = R')
    (f : R'.point ⟶ R'.point) (hf : ∀ y, f.root y = -y) (y : R.root) :
    (castRootHom e e f).root y = -y := by
  subst e
  simpa [castRootHom] using hf y

/-- A cast of a map that is the identity on roots is one. -/
theorem castRootHom_root_self {a : Z.obj} {R R' : RootAt M a} (e : R = R')
    (f : R'.point ⟶ R'.point) (hf : ∀ y, f.root y = y) (y : R.root) :
    (castRootHom e e f).root y = y := by
  subst e
  simpa [castRootHom] using hf y

/-- Casts of identities are identities. -/
theorem castRootHom_id {a : Z.obj} {R R' : RootAt M a} (e : R = R') :
    castRootHom e e (𝟙 R'.point) = 𝟙 R.point := by
  subst e
  simp [castRootHom]

/-- Casts of composites are composites of casts. -/
theorem castRootHom_comp {a b c : Z.obj} {R R' : RootAt M a} {S S' : RootAt M b}
    {T T' : RootAt M c} (e : R = R') (e' : S = S') (e'' : T = T') (f : R'.point ⟶ S'.point)
    (g : S'.point ⟶ T'.point) :
    castRootHom e e'' (f ≫ g) = castRootHom e e' f ≫ castRootHom e' e'' g := by
  subst e e' e''
  simp [castRootHom]

variable {ι : Type*} [DecidableEq ι] {B C D : ι → Z.obj} {i₀ : ι}

/-- Maps of roots changed at one index. -/
def updateRootHom {R : ∀ i, RootAt M (B i)} {S : ∀ i, RootAt M (C i)} {x : RootAt M (B i₀)}
    {y : RootAt M (C i₀)} (f : x.point ⟶ y.point) (g : ∀ i, (R i).point ⟶ (S i).point) (i : ι) :
    (Function.update R i₀ x i).point ⟶ (Function.update S i₀ y i).point :=
  if h : i = i₀ then by
    cases h
    refine castRootHom ?_ ?_ f <;> exact Function.update_self ..
  else castRootHom (Function.update_of_ne h ..) (Function.update_of_ne h ..) (g i)

/-- At the index it is the new map. -/
theorem updateRootHom_self {R : ∀ i, RootAt M (B i)} {S : ∀ i, RootAt M (C i)}
    {x : RootAt M (B i₀)} {y : RootAt M (C i₀)} (f : x.point ⟶ y.point)
    (g : ∀ i, (R i).point ⟶ (S i).point) :
    updateRootHom f g i₀ =
      castRootHom (R := Function.update R i₀ x i₀) (S := Function.update S i₀ y i₀)
        (Function.update_self i₀ x R) (Function.update_self i₀ y S) f :=
  (dif_pos rfl).trans rfl

/-- At the other indices it is the old one. -/
theorem updateRootHom_of_ne {R : ∀ i, RootAt M (B i)} {S : ∀ i, RootAt M (C i)}
    {x : RootAt M (B i₀)} {y : RootAt M (C i₀)} (f : x.point ⟶ y.point)
    (g : ∀ i, (R i).point ⟶ (S i).point) {i : ι} (h : i ≠ i₀) :
    updateRootHom f g i =
      castRootHom (Function.update_of_ne h ..) (Function.update_of_ne h ..) (g i) :=
  (dif_neg h).trans rfl

/-- It is over a family of maps of points when both are. -/
theorem updateRootHom_point {R : ∀ i, RootAt M (B i)} {S : ∀ i, RootAt M (C i)}
    {x : RootAt M (B i₀)} {y : RootAt M (C i₀)} (f : x.point ⟶ y.point)
    (g : ∀ i, (R i).point ⟶ (S i).point) (p : ∀ i, B i ⟶ C i) (hf : f.point = p i₀)
    (hg : ∀ i, (g i).point = p i) (i : ι) : (updateRootHom f g i).point = p i := by
  by_cases h : i = i₀
  · subst h
    rw [updateRootHom_self, castRootHom_point, hf]
  · rw [updateRootHom_of_ne f g h, castRootHom_point, hg]

/-- Identities change to identities. -/
theorem updateRootHom_id {R : ∀ i, RootAt M (B i)} {x : RootAt M (B i₀)} {f : x.point ⟶ x.point}
    {g : ∀ i, (R i).point ⟶ (R i).point} (hf : f = 𝟙 _) (hg : ∀ i, g i = 𝟙 _) (i : ι) :
    updateRootHom f g i = 𝟙 _ := by
  by_cases h : i = i₀
  · subst h
    rw [updateRootHom_self, hf, castRootHom_id]
  · rw [updateRootHom_of_ne f g h, hg, castRootHom_id]

/-- Composites change to composites. -/
theorem updateRootHom_comp {R : ∀ i, RootAt M (B i)} {S : ∀ i, RootAt M (C i)}
    {T : ∀ i, RootAt M (D i)} {x : RootAt M (B i₀)} {y : RootAt M (C i₀)} {z : RootAt M (D i₀)}
    {f : x.point ⟶ y.point} {f' : y.point ⟶ z.point} {f'' : x.point ⟶ z.point}
    {g : ∀ i, (R i).point ⟶ (S i).point} {g' : ∀ i, (S i).point ⟶ (T i).point}
    {g'' : ∀ i, (R i).point ⟶ (T i).point} (hf : f'' = f ≫ f')
    (hg : ∀ i, g'' i = g i ≫ g' i) (i : ι) :
    updateRootHom f'' g'' i = updateRootHom f g i ≫ updateRootHom f' g' i := by
  by_cases h : i = i₀
  · subst h
    rw [updateRootHom_self, updateRootHom_self, updateRootHom_self, hf, castRootHom_comp]
  · rw [updateRootHom_of_ne f'' g'' h, updateRootHom_of_ne f g h, updateRootHom_of_ne f' g' h, hg,
      castRootHom_comp]

end Update

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}}

/-- The roots of a chain at the cuts of its operation. -/
abbrev ownRoots (a : (rootedCurveFibre L ρ).obj) (D : GlobalCut ρ) :
    RootAt L ((cutFunctor D).obj ((forgetCurveRoots L ρ).obj a)) :=
  ⟨a.1.root _, a.1.invertible _, a.1.square _, a.1.square_surjective _⟩

/-- The given roots are the roots of the chain. -/
theorem rootPoint_withRoots (a : (curveFibre X G ρ).obj)
    (R : ∀ D, RootAt L ((cutFunctor D).obj a)) (D : GlobalCut ρ) :
    (withRoots a R).1.rootPoint (cutAt a D) = (R D).point := by
  have key : ∀ D', D' = D → ∀ h : cutAt a D' = cutAt a D,
      (castRootAt a D' (R D') (cutAt a D) h).point = (R D).point := by
    rintro D' rfl h
    rfl
  exact key _ (cutAt_injective a (exists_cutAt_eq a (cutAt a D)).choose_spec) _

/-- A chain is the one with its own roots. -/
theorem withRoots_ownRoots (a : (rootedCurveFibre L ρ).obj) :
    withRoots ((forgetCurveRoots L ρ).obj a) (ownRoots a) = a := by
  have key : ∀ c D (h : cutAt ((forgetCurveRoots L ρ).obj a) D = c),
      castRootAt ((forgetCurveRoots L ρ).obj a) D (ownRoots a D) c h =
        ⟨a.1.root c, a.1.invertible c, a.1.square c, a.1.square_surjective c⟩ := by
    rintro _ D rfl
    rfl
  have own : ∀ R : ∀ c : GlobalCut a.1.chain.operation, RootAt L (a.1.chain.cutBundle c.1 c.2),
      R = (fun c => ⟨a.1.root c, a.1.invertible c, a.1.square c, a.1.square_surjective c⟩) →
      (⟨{ chain := a.1.chain, root := fun c => (R c).root
          invertible := fun c => (R c).invertible, square := fun c => (R c).square
          square_surjective := fun c => (R c).square_surjective }, a.2⟩ :
        (rootedCurveFibre L ρ).obj) = a := by
    rintro _ rfl
    rfl
  exact own _ (funext fun c => key c _ _)

/-- The map of roots of a map of chains with given roots, read on these. -/
def readRootHom {a b : (curveFibre X G ρ).obj} {R : ∀ D, RootAt L ((cutFunctor D).obj a)}
    {S : ∀ D, RootAt L ((cutFunctor D).obj b)} (χ : withRoots a R ⟶ withRoots b S)
    (D : GlobalCut ρ) : (R D).point ⟶ (S D).point :=
  eqToHom (rootPoint_withRoots a R D).symm ≫ rootHom χ D ≫ eqToHom (rootPoint_withRoots b S D)

variable {W : ClassicalPrestack k}

/-- A morphism to chains with roots maps identities to identities of roots. -/
theorem rootHom_map_id (F : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory)
    (w : W.obj) (D : GlobalCut ρ) : rootHom (F.map (𝟙 w)) D = 𝟙 _ :=
  (congrArg (rootHom · D) (F.map_id w)).trans (rootHom_id _ D)

/-- A morphism to chains with roots maps composites to composites of roots. -/
theorem rootHom_map_comp (F : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory)
    {w w' w'' : W.obj} (φ : w ⟶ w') (ψ : w' ⟶ w'') (D : GlobalCut ρ) :
    rootHom (F.map (φ ≫ ψ)) D = rootHom (F.map φ) D ≫ rootHom (F.map ψ) D :=
  (congrArg (rootHom · D) (F.map_comp φ ψ)).trans (rootHom_comp _ _ D)

variable (Φ : W.toBasedCategory ⥤ᵇ (curveFibre X G ρ).toBasedCategory)
  (R : ∀ w D, RootAt L ((cutFunctor D).obj (Φ.obj w)))
  (m : ∀ {w w' : W.obj} (_ : w ⟶ w') (D : GlobalCut ρ), (R w D).point ⟶ (R w' D).point)
  (hm : ∀ {w w' : W.obj} (φ : w ⟶ w') D, (m φ D).point = (cutFunctor D).map (Φ.map φ))

/-- The map of roots of the chains with given roots. -/
def rootsMap {w w' : W.obj} (φ : w ⟶ w') (D : GlobalCut ρ) :
    (withRoots (Φ.obj w) (R w)).1.rootPoint (cutAt (Φ.obj w) D) ⟶
      (withRoots (Φ.obj w') (R w')).1.rootPoint (cutAt (Φ.obj w') D) :=
  eqToHom (rootPoint_withRoots _ _ D) ≫ m φ D ≫ eqToHom (rootPoint_withRoots _ _ D).symm

include hm in
/-- It is over the map of bundles. -/
theorem rootsMap_point {w w' : W.obj} (φ : w ⟶ w') (D : GlobalCut ρ) :
    (rootsMap Φ R m φ D).point = (cutFunctor D).map (Φ.map φ) := by
  have h : ∀ {P P' : SquareRootPoint L} (e : P = P'),
      (eqToHom e).point = eqToHom (congrArg SquareRootPoint.point e) := by
    rintro P _ rfl
    rfl
  simp only [rootsMap, SquareRootPoint.comp_point, h, hm]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The map of chains with given roots. -/
def rootsFunctorMap {w w' : W.obj} (φ : w ⟶ w') :
    withRoots (Φ.obj w) (R w) ⟶ withRoots (Φ.obj w') (R w') :=
  (exists_rootHom_eq (a := withRoots (Φ.obj w) (R w)) (b := withRoots (Φ.obj w') (R w')) (Φ.map φ)
    (rootsMap Φ R m φ) (rootsMap_point Φ R m hm φ)).choose

/-- Its map of chains and its maps of roots. -/
theorem rootsFunctorMap_spec {w w' : W.obj} (φ : w ⟶ w') :
    (forgetCurveRoots L ρ).map (rootsFunctorMap Φ R m hm φ) = Φ.map φ ∧
      ∀ D, rootHom (rootsFunctorMap Φ R m hm φ) D = rootsMap Φ R m φ D :=
  (exists_rootHom_eq (a := withRoots (Φ.obj w) (R w)) (b := withRoots (Φ.obj w') (R w')) (Φ.map φ)
    (rootsMap Φ R m φ) (rootsMap_point Φ R m hm φ)).choose_spec

/-- A map of chains with given roots whose maps of roots, read on these, are the given ones has
these maps of roots. -/
theorem rootsMap_eq_rootHom {w w' : W.obj} {φ : w ⟶ w'}
    (χ : withRoots (Φ.obj w) (R w) ⟶ withRoots (Φ.obj w') (R w')) (D : GlobalCut ρ)
    (h : m φ D = readRootHom χ D) :
    rootsMap Φ R m φ D = rootHom χ D := by
  have cancel : ∀ {A A' B B' : SquareRootPoint L} (e : A = A') (e' : B = B') (g : A ⟶ B),
      eqToHom e ≫ (eqToHom e.symm ≫ g ≫ eqToHom e') ≫ eqToHom e'.symm = g := by
    rintro A _ B _ rfl rfl g
    simp
  rw [rootsMap, h, readRootHom]
  exact cancel (rootPoint_withRoots _ _ D) (rootPoint_withRoots _ _ D) (rootHom χ D)

variable (hid : ∀ (w : W.obj) D, m (𝟙 w) D = 𝟙 _)
  (hcomp : ∀ {w w' w'' : W.obj} (φ : w ⟶ w') (ψ : w' ⟶ w'') D,
    m (φ ≫ ψ) D = m φ D ≫ m ψ D)

/-- **The morphism to the chains with given roots.** -/
def rootsFunctor : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory where
  obj w := withRoots (Φ.obj w) (R w)
  map φ := rootsFunctorMap Φ R m hm φ
  map_id w := hom_ext_rootHom
    ((rootsFunctorMap_spec Φ R m hm (𝟙 w)).1.trans ((Φ.map_id w).trans
      ((forgetCurveRoots L ρ).map_id (withRoots (Φ.obj w) (R w))).symm))
    fun D => ((rootsFunctorMap_spec Φ R m hm (𝟙 w)).2 D).trans (by
      rw [rootsMap, hid, Category.id_comp, eqToHom_trans, eqToHom_refl]
      exact (rootHom_id _ D).symm)
  map_comp {w w' w''} φ ψ := hom_ext_rootHom
    ((rootsFunctorMap_spec Φ R m hm (φ ≫ ψ)).1.trans ((Φ.map_comp φ ψ).trans
      ((congrArg₂ (· ≫ ·) (rootsFunctorMap_spec Φ R m hm φ).1.symm
        (rootsFunctorMap_spec Φ R m hm ψ).1.symm).trans
          ((forgetCurveRoots L ρ).map_comp _ _).symm)))
    fun D => ((rootsFunctorMap_spec Φ R m hm (φ ≫ ψ)).2 D).trans (by
      refine Eq.trans ?_ ((congrArg₂ (· ≫ ·) ((rootsFunctorMap_spec Φ R m hm φ).2 D).symm
        ((rootsFunctorMap_spec Φ R m hm ψ).2 D).symm).trans (rootHom_comp _ _ D).symm)
      simp only [rootsMap, hcomp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      rfl)
  w := CategoryTheory.Functor.ext (fun w => BasedFunctor.w_obj Φ w) fun w w' φ => by
    exact (congrArg (curveFibre X G ρ).p.map (rootsFunctorMap_spec Φ R m hm φ).1).trans
      (CategoryTheory.Functor.congr_hom Φ.w φ)


omit Φ R m hm hid hcomp in
/-- **A morphism is the one with its own roots.** -/
theorem rootsFunctor_eq (F : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory)
    (Φ : W.toBasedCategory ⥤ᵇ (curveFibre X G ρ).toBasedCategory)
    (hΦ : F.comp (forgetCurveRoots L ρ) = Φ)
    (R : ∀ w D, RootAt L ((cutFunctor D).obj (Φ.obj w)))
    (m : ∀ {w w' : W.obj} (_ : w ⟶ w') (D : GlobalCut ρ), (R w D).point ⟶ (R w' D).point)
    (hm : ∀ {w w' : W.obj} (φ : w ⟶ w') D, (m φ D).point = (cutFunctor D).map (Φ.map φ))
    (hid : ∀ (w : W.obj) D, m (𝟙 w) D = 𝟙 _)
    (hcomp : ∀ {w w' w'' : W.obj} (φ : w ⟶ w') (ψ : w' ⟶ w'') D,
      m (φ ≫ ψ) D = m φ D ≫ m ψ D)
    (hR : ∀ w, R w ≍ ownRoots (F.obj w))
    (hmF : ∀ {w w' : W.obj} (φ : w ⟶ w') D, (m φ D).root ≍ (rootHom (F.map φ) D).root) :
    rootsFunctor Φ R m hm hid hcomp = F := by
  subst hΦ
  obtain rfl : R = fun w => ownRoots (F.obj w) := funext fun w => eq_of_heq (hR w)
  have key : ∀ {a b a' b' : (rootedCurveFibre L ρ).obj} (_ : a = a') (_ : b = b') (f : a ⟶ b)
      (g : a' ⟶ b'), (forgetCurveRoots L ρ).map f ≍ (forgetCurveRoots L ρ).map g →
      (∀ D, (rootHom f D).root ≍ (rootHom g D).root) → f ≍ g := by
    rintro a b _ _ rfl rfl f g hc hr
    exact heq_of_eq (hom_ext_rootHom (eq_of_heq hc) fun D => SquareRootPoint.Hom.ext
      ((rootHom_point f D).trans ((congrArg (cutFunctor D).map (eq_of_heq hc)).trans
        (rootHom_point g D).symm)) (eq_of_heq (hr D)))
  have ext : ∀ P Q : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory,
      P.toFunctor = Q.toFunctor → P = Q := by
    rintro ⟨P, _⟩ ⟨Q, _⟩ (rfl : P = Q)
    rfl
  refine ext _ _ (CategoryTheory.Functor.ext (fun w => withRoots_ownRoots _) fun w w' φ => ?_)
  refine (conj_eqToHom_iff_heq' _ _ _ _).2 (key (withRoots_ownRoots _) (withRoots_ownRoots _) _ _
    (heq_of_eq (rootsFunctorMap_spec _ _ m hm φ).1) fun D => ?_)
  refine HEq.trans ?_ (hmF φ D)
  refine (heq_of_eq (congrArg SquareRootPoint.Hom.root ((rootsFunctorMap_spec _ _ m hm φ).2 D))).trans ?_
  have h : ∀ {P P' Q Q' : SquareRootPoint L} (e : P = P') (f : P' ⟶ Q') (e' : Q' = Q),
      (eqToHom e ≫ f ≫ eqToHom e').root ≍ f.root := by
    rintro P _ Q _ rfl f rfl
    simp
  exact h _ _ _

end LanglandsTheory.Hecke

end
