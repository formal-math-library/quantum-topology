import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootUpdate

/-!
# Maps between chains with the root at one cut changed

When the source morphism is full and faithful away from the roots at a cut, so is the morphism of
the gerbe with the root there changed.

See more: Gaitsgory's outline for GL(2), twisted D-modules on the stack of Hecke modifications.

## Main results

* `LanglandsTheory.Hecke.bijective_map_updatedFunctor`
* `LanglandsTheory.Hecke.exists_hom_updatedFunctor`: maps to chains with the root changed.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry

namespace LanglandsTheory.Hecke

section Cast

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} {M : StackLine Z}

/-- Casts are injective. -/
theorem castRootHom_injective {a b : Z.obj} {R R' : RootAt M a} {S S' : RootAt M b} (e : R = R')
    (e' : S = S') : Function.Injective (castRootHom e e') := by
  subst e e'
  intro f g h
  simpa [castRootHom] using h

/-- A cast back and forth. -/
theorem castRootHom_symm {a b : Z.obj} {R R' : RootAt M a} {S S' : RootAt M b} (e : R = R')
    (e' : S = S') (f : R.point ⟶ S.point) :
    castRootHom e e' (castRootHom e.symm e'.symm f) = f := by
  subst e e'
  simp [castRootHom]

/-- The point of a map between equal ends. -/
theorem point_eqToHom_comp {a b : Z.obj} {R : RootAt M a} {S : RootAt M b}
    {P Q : SquareRootPoint M} (e : R.point = P) (e' : Q = S.point) (f : P ⟶ Q) {g : a ⟶ b}
    (hg : HEq f.point g) : (eqToHom e ≫ f ≫ eqToHom e').point = g := by
  subst e e'
  simpa using eq_of_heq hg

end Cast

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}} {W : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory) (D₀ : GlobalCut ρ)

omit F D₀ in
/-- A map of chains with given roots, read on these roots, is over its map of bundles. -/
theorem point_withRootsHom {a b : (curveFibre X G ρ).obj}
    {R : ∀ D, RootAt L ((cutFunctor D).obj a)} {S : ∀ D, RootAt L ((cutFunctor D).obj b)}
    (χ : withRoots a R ⟶ withRoots b S) (D : GlobalCut ρ) :
    (readRootHom χ D).point = (cutFunctor D).map ((forgetCurveRoots L ρ).map χ) :=
  (point_eqToHom_comp (R := R D) (S := S D) (rootPoint_withRoots a R D).symm
    (rootPoint_withRoots b S D) (rootHom χ D) HEq.rfl).trans (rootHom_point χ D)

omit F D₀ in
/-- Maps of roots over a map of chains give a map to the chain with given roots. -/
theorem exists_hom_withRoots (a : (rootedCurveFibre L ρ).obj) (b : (curveFibre X G ρ).obj)
    (R : ∀ D, RootAt L ((cutFunctor D).obj b)) (c : (forgetCurveRoots L ρ).obj a ⟶ b)
    (h : ∀ D, ∃ w : (ownRoots a D).point ⟶ (R D).point, w.point = (cutFunctor D).map c) :
    ∃ χ : a ⟶ withRoots b R, (forgetCurveRoots L ρ).map χ = c := by
  choose w hw using h
  obtain ⟨χ, hχ, -⟩ := exists_rootHom_eq (a := a) (b := withRoots b R) c
    (fun D => w D ≫ eqToHom (rootPoint_withRoots b R D).symm) fun D => by
      have he : ∀ {Q : SquareRootPoint L} (e : (R D).point = Q),
          HEq (w D ≫ eqToHom e).point (w D).point := by
        rintro _ rfl
        simp
      exact eq_of_heq ((he _).trans (heq_of_eq (hw D)))
  exact ⟨χ, hχ⟩

/-- A map of roots of bundles at the cut, as one of roots of the line. -/
theorem exists_newRootHom_eq {P Q : SquareRootPoint (lineAtCut F D₀)} (φ : P.point ⟶ Q.point)
    (v : (newRoot F D₀ P).point ⟶ (newRoot F D₀ Q).point)
    (hv : v.point = (bundleFunctor F D₀).map φ) :
    ∃ m : P ⟶ Q, m.point = φ ∧ newRootHom F D₀ m = v := by
  have key : ∀ {R R' S S' : CommAlgCat.{u} k} (h : R = R') (h' : S = S') {M : ModuleCat.{u} R'}
      {N : ModuleCat.{u} S'} (f : M →+ N) {g : R ⟶ S} {g' : R' ⟶ S'}
      (_ : g = eqToHom h ≫ g' ≫ eqToHom h'.symm)
      (_ : ∀ (r : R) (x : transportModule h M),
        transportMap h h' f (r • x) = g.hom r • transportMap h h' f x),
      ∀ (r : R') (x : M), f (r • x) = g'.hom r • f x := by
    intro R R' S S' h h' M N f g g' hg hf r x
    subst h h' hg
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
    exact (congrArg f (transportModule_smul_self M r x).symm).trans
      ((hf r x).trans (transportModule_smul_self N _ _))
  let f : P.root →+ Q.root := v.root
  obtain ⟨m, hm, hm'⟩ := exists_squareRootPoint_hom φ f
    (key ((bundleFunctor F D₀).w_obj P.point) ((bundleFunctor F D₀).w_obj Q.point) f
      (CategoryTheory.Functor.congr_hom (bundleFunctor F D₀).w φ)
      (fun r x => root_smul_of_point_eq v hv r x))
    (fun x y => map_square_of_point_eq v hv x y)
  exact ⟨m, hm, SquareRootPoint.Hom.ext
    ((congrArg (bundleFunctor F D₀).map hm).trans hv.symm) hm'⟩

/-- **The morphism of the gerbe is full and faithful** where the morphism is, up to roots at the
cut. -/
theorem bijective_map_updatedFunctor {P Q : SquareRootPoint (lineAtCut F D₀)}
    (h : ∀ (c : (forgetCurveRoots L ρ).obj (F.obj P.point) ⟶
        (forgetCurveRoots L ρ).obj (F.obj Q.point))
      (u : ∀ D, D ≠ D₀ → ((ownRoots (F.obj P.point) D).point ⟶ (ownRoots (F.obj Q.point) D).point)),
      (∀ D hD, (u D hD).point = (cutFunctor D).map c) →
        ∃! φ : P.point ⟶ Q.point, (forgetCurveRoots L ρ).map (F.map φ) = c ∧
          ∀ D hD, rootHom (F.map φ) D = u D hD) :
    Function.Bijective ((updatedFunctor F D₀).map :
      (P ⟶ Q) → ((updatedFunctor F D₀).obj P ⟶ (updatedFunctor F D₀).obj Q)) := by
  classical
  have spec := fun m : P ⟶ Q => rootsFunctorMap_spec (curveOfRoot F D₀) (updatedRoots F D₀)
    (updatedHom F D₀) (updatedHom_point F D₀) m
  refine ⟨fun m m' e => ?_, fun χ => ?_⟩
  · have hc : (forgetCurveRoots L ρ).map (F.map m.point) =
        (forgetCurveRoots L ρ).map (F.map m'.point) :=
      (spec m).1.symm.trans ((congrArg (forgetCurveRoots L ρ).map e).trans (spec m').1)
    have hu : ∀ D, updatedHom F D₀ m D = updatedHom F D₀ m' D := fun D => by
      have := ((spec m).2 D).symm.trans ((congrArg (rootHom · D) e).trans ((spec m').2 D))
      exact (cancel_mono _).1 ((cancel_epi _).1 this)
    have hp : m.point = m'.point := (h _ (fun D _ => rootHom (F.map m.point) D)
      fun D _ => rootHom_point _ D).unique ⟨rfl, fun _ _ => rfl⟩ ⟨hc.symm, fun D hD => by
        have := hu D
        rw [updatedHom_of_ne F D₀ m hD, updatedHom_of_ne F D₀ m' hD] at this
        exact (castRootHom_injective _ _ this).symm⟩
    have := hu D₀
    rw [updatedHom_self F D₀ m, updatedHom_self F D₀ m'] at this
    exact SquareRootPoint.Hom.ext hp (AddMonoidHom.ext fun x => DFunLike.congr_fun
      (congrArg SquareRootPoint.Hom.root (castRootHom_injective _ _ this)) x :)
  · let c := (forgetCurveRoots L ρ).map χ
    let w : ∀ D, (updatedRoots F D₀ P D).point ⟶ (updatedRoots F D₀ Q D).point := fun D =>
      readRootHom (a := (curveOfRoot F D₀).obj P) (b := (curveOfRoot F D₀).obj Q) χ D
    have hw := fun D => point_withRootsHom χ D
    let u : ∀ D, D ≠ D₀ →
        ((ownRoots (F.obj P.point) D).point ⟶ (ownRoots (F.obj Q.point) D).point) := fun D hD =>
      castRootHom (updatedRoots_of_ne F D₀ P hD).symm (updatedRoots_of_ne F D₀ Q hD).symm (w D)
    obtain ⟨φ, ⟨hφ, hφu⟩, -⟩ := h c u fun D hD =>
      (castRootHom_point (updatedRoots_of_ne F D₀ P hD).symm (updatedRoots_of_ne F D₀ Q hD).symm
        (w D)).trans (hw D)
    let v : (newRoot F D₀ P).point ⟶ (newRoot F D₀ Q).point :=
      castRootHom (updatedRoots_self F D₀ P).symm (updatedRoots_self F D₀ Q).symm (w D₀)
    have hv : v.point = (bundleFunctor F D₀).map φ := by
      rw [bundleFunctor_map, hφ]
      exact (castRootHom_point (updatedRoots_self F D₀ P).symm (updatedRoots_self F D₀ Q).symm
        (w D₀)).trans (hw D₀)
    obtain ⟨m, hm, hmv⟩ := exists_newRootHom_eq F D₀ φ v hv
    subst hm
    refine ⟨m, hom_ext_rootHom ((spec m).1.trans hφ) fun D => ?_⟩
    have hm : updatedHom F D₀ m D = w D := by
      by_cases hD : D = D₀
      · subst hD
        exact (updatedHom_self F D m).trans
          ((congrArg (castRootHom _ _) hmv).trans (castRootHom_symm _ _ _))
      · exact (updatedHom_of_ne F D₀ m hD).trans
          ((congrArg (castRootHom _ _) (hφu D hD)).trans (castRootHom_symm _ _ _))
    exact ((spec m).2 D).trans
      (rootsMap_eq_rootHom (curveOfRoot F D₀) (updatedRoots F D₀) (updatedHom F D₀) χ D hm)

/-- **Maps to the chains with the root at the cut changed.** -/
theorem exists_hom_updatedFunctor (a : (rootedCurveFibre L ρ).obj)
    (P : SquareRootPoint (lineAtCut F D₀))
    (c : (forgetCurveRoots L ρ).obj a ⟶ (forgetCurveRoots L ρ).obj (F.obj P.point))
    (v₀ : (ownRoots a D₀).point ⟶ (newRoot F D₀ P).point)
    (hv₀ : v₀.point = (cutFunctor D₀).map c)
    (v : ∀ D, D ≠ D₀ → ((ownRoots a D).point ⟶ (ownRoots (F.obj P.point) D).point))
    (hv : ∀ D hD, (v D hD).point = (cutFunctor D).map c) :
    ∃ χ : a ⟶ (updatedFunctor F D₀).obj P, (forgetCurveRoots L ρ).map χ = c := by
  classical
  refine exists_hom_withRoots a ((curveOfRoot F D₀).obj P) (updatedRoots F D₀ P) c fun D => ?_
  by_cases hD : D = D₀
  · subst hD
    exact ⟨castRootHom rfl (updatedRoots_self F D P) v₀, (castRootHom_point rfl (updatedRoots_self F D P) v₀).trans hv₀⟩
  · exact ⟨castRootHom rfl (updatedRoots_of_ne F D₀ P hD) (v D hD),
      (castRootHom_point rfl (updatedRoots_of_ne F D₀ P hD) (v D hD)).trans (hv D hD)⟩

end LanglandsTheory.Hecke

end
