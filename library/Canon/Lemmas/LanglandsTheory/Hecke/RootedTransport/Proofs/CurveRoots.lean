import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.LanglandsTheory.Hecke.CurveRootTarget
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FibreProductAdjointable
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily

/-!
# Transports of chains on the curve with roots at the cuts

Let a map of operations have one cut in the target.  Chains with roots over the source are chains
with a chain with roots over the target and roots at the cuts other than the lift.  So transport
of chains with roots has universally left adjointable de Rham map with transport of chains, when
chains over reduced algebras come from reduced algebras of finite type.

## Main definitions

* `LanglandsTheory.Hecke.withRoots`: a chain with given roots at the cuts.
* `LanglandsTheory.Hecke.curveRootFamily`: the roots at the cuts other than a lift.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_rootedCurveTransport`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd)

namespace LanglandsTheory.Hecke

section Roots

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ σ : ModuleOperation.{u + 1}}

/-- A morphism of roots is semilinear over its map of points. -/
theorem root_smul_of_point_eq {Z : ClassicalPrestack k} {M : StackLine Z}
    {P Q : SquareRootPoint M} (m : P ⟶ Q) {h : P.point ⟶ Q.point} (e : m.point = h)
    (r : Z.p.obj P.point) (x : P.root) : m.root (r • x) = (Z.p.map h).hom r • m.root x := by
  subst e
  exact m.root_smul r x

/-- A morphism of roots keeps squares over its map of points. -/
theorem map_square_of_point_eq {Z : ClassicalPrestack k} {M : StackLine Z}
    {P Q : SquareRootPoint M} (m : P ⟶ Q) {h : P.point ⟶ Q.point} (e : m.point = h)
    (x y : P.root) : M.map h (P.square x y) = Q.square (m.root x) (m.root y) := by
  subst e
  exact m.map_square x y

/-- Equal roots are identified over the identity. -/
theorem exists_hom_of_eq {Z : ClassicalPrestack k} {M : StackLine Z} {x : Z.obj}
    {R R' : RootAt M x} (h : R = R') : ∃ m : R.point ⟶ R'.point, m.point = 𝟙 x := by
  subst h
  exact ⟨𝟙 _, rfl⟩

/-- Cuts of the operation give different cuts of a chain over it. -/
theorem cutAt_injective (a : (curveFibre X G ρ).obj) : Function.Injective (cutAt a) := by
  intro D D' h
  have := congrArg (GlobalCut.lift (eqToHom (operation_eq a).symm)) h
  rwa [cutAt, cutAt, lift_lift, lift_lift, eqToHom_trans, eqToHom_refl, lift_id, lift_id] at this

/-- A root at a cut of the operation, at an equal cut of the chain. -/
def castRootAt (a : (curveFibre X G ρ).obj) (D : GlobalCut ρ)
    (R : RootAt L ((cutFunctor D).obj a)) (c : GlobalCut a.1.operation) (h : cutAt a D = c) :
    RootAt L (a.1.cutBundle c.1 c.2) :=
  h ▸ R

/-- The root at a cut of a chain given roots at the cuts of its operation. -/
def rootAtCut (a : (curveFibre X G ρ).obj) (R : ∀ D, RootAt L ((cutFunctor D).obj a))
    (c : GlobalCut a.1.operation) : RootAt L (a.1.cutBundle c.1 c.2) :=
  castRootAt a _ (R (exists_cutAt_eq a c).choose) c (exists_cutAt_eq a c).choose_spec

/-- **A chain with given roots at all cuts.** -/
def withRoots (a : (curveFibre X G ρ).obj) (R : ∀ D, RootAt L ((cutFunctor D).obj a)) :
    (rootedCurveFibre L ρ).obj :=
  ⟨{ chain := a.1
     root := fun c => (rootAtCut a R c).root
     invertible := fun c => (rootAtCut a R c).invertible
     square := fun c => (rootAtCut a R c).square
     square_surjective := fun c => (rootAtCut a R c).square_surjective }, a.2⟩

/-- The given roots are those of the chain. -/
theorem exists_withRootsHom (a : (curveFibre X G ρ).obj)
    (R : ∀ D, RootAt L ((cutFunctor D).obj a)) (D : GlobalCut ρ) :
    ∃ m : (R D).point ⟶ (withRoots a R).1.rootPoint (cutAt a D),
      m.point = 𝟙 ((cutFunctor D).obj a) := by
  have key : ∀ D', D' = D → ∀ h : cutAt a D' = cutAt a D,
      ∃ m : (R D).point ⟶ (castRootAt a D' (R D') (cutAt a D) h).point,
        m.point = 𝟙 ((cutFunctor D).obj a) := by
    rintro D' rfl h
    exact ⟨𝟙 _, rfl⟩
  exact key _ (cutAt_injective a (exists_cutAt_eq a (cutAt a D)).choose_spec) _

variable [Subsingleton (GlobalCut σ)] (c : GlobalCut σ)

/-- With one cut a morphism lifts to one with roots by a map of roots there. -/
theorem exists_rootHom_eq_at {a b : (rootedCurveFibre L σ).obj}
    (φ : (forgetCurveRoots L σ).obj a ⟶ (forgetCurveRoots L σ).obj b)
    (u : a.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj a) c) ⟶
      b.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj b) c))
    (hu : u.point = (cutFunctor c).map φ) :
    ∃ χ : a ⟶ b, (forgetCurveRoots L σ).map χ = φ ∧ rootHom χ c = u := by
  have h : ∀ D, ∃ u' : a.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj a) D) ⟶
      b.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj b) D),
      u'.point = (cutFunctor D).map φ ∧ u' ≍ u := fun D => by
    obtain rfl := Subsingleton.elim c D
    exact ⟨u, hu, HEq.rfl⟩
  choose u' hu' hu'' using h
  obtain ⟨χ, h₁, h₂⟩ := exists_rootHom_eq φ u' hu'
  exact ⟨χ, h₁, (h₂ c).trans (eq_of_heq (hu'' c))⟩

/-- With one cut morphisms with roots agree when their chains and their maps of roots there do. -/
theorem hom_ext_rootHom_at {a b : (rootedCurveFibre L σ).obj} {φ ψ : a ⟶ b}
    (hc : (forgetCurveRoots L σ).map φ = (forgetCurveRoots L σ).map ψ)
    (hr : rootHom φ c = rootHom ψ c) : φ = ψ :=
  hom_ext_rootHom hc fun D => by
    obtain rfl := Subsingleton.elim c D
    exact hr

variable (f : ρ ⟶ σ) {n : ℕ} (cut : Fin n → GlobalCut ρ)

/-- The line at a cut of the source, on the target of forgetting other roots. -/
abbrev cutLine (i : Fin n) : StackLine (rootedTarget f L) :=
  L.pullback ((fiberProductFst (curveTransport X G f) _).comp (cutFunctor (cut i)))

omit [Subsingleton (GlobalCut σ)] in
/-- The map of the line at a cut. -/
theorem cutLine_map (i : Fin n) {y z : (rootedTarget f L).obj} (m : y ⟶ z)
    (x : L.module ((cutFunctor (cut i)).obj y.fst)) :
    (cutLine (L := L) f cut i).map m x = L.map ((cutFunctor (cut i)).map m.fst) x :=
  rfl

omit [Subsingleton (GlobalCut σ)] in
/-- The first component of the map to the target. -/
theorem toRootedTarget_map_fst {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) :
    ((toRootedTarget f).map φ).fst = (forgetCurveRoots L ρ).map φ :=
  rfl

/-- **The roots at the cuts of the source.** -/
def curveRootFamily : RootFamily (toRootedTarget f) (cutLine (L := L) f cut) where
  root i a :=
    ⟨a.1.root (cutAt ((forgetCurveRoots L ρ).obj a) (cut i)), a.1.invertible _, a.1.square _,
      a.1.square_surjective _⟩
  map i {_ _} φ := (rootHom φ (cut i)).root
  map_smul i {_ _} φ r x := root_smul_of_point_eq (rootHom φ (cut i)) (rootHom_point φ (cut i)) r x
  map_square i {_ _} φ x y := (cutLine_map f cut i ((toRootedTarget f).map φ) _).trans
    (map_square_of_point_eq (rootHom φ (cut i)) ((rootHom_point φ (cut i)).trans
      (congrArg (cutFunctor (cut i)).map (toRootedTarget_map_fst f φ).symm)) x y)
  map_id _ _ _ := rfl
  map_comp i {_ _ _} φ ψ x := DFunLike.congr_fun
    (congrArg SquareRootPoint.Hom.root (rootHom_comp φ ψ (cut i))) x

variable (hcut : Function.Injective cut) (hrange : ∀ D, D ∈ Set.range cut ↔ D ≠ c.lift f)

/-- A root of the line at a cut, as a root of `L`. -/
def lowerRoot {y : (rootedTarget f L).obj} (i : Fin n) (Q : RootAt (cutLine (L := L) f cut i) y) :
    RootAt L ((cutFunctor (cut i)).obj y.fst) :=
  ⟨Q.root, Q.invertible, Q.square, Q.square_surjective⟩

omit [Subsingleton (GlobalCut σ)] in
/-- A morphism of roots of the line at a cut gives one of roots of `L`. -/
theorem exists_lowerHom {y : (rootedTarget f L).obj} (i : Fin n)
    (Q : RootAt (cutLine (L := L) f cut i) y) (w : (rootedCurveFibre L ρ).obj)
    (g : y ⟶ (toRootedTarget f).obj w)
    (ν : Q.point ⟶ ((curveRootFamily f cut).root i w).point) (hν : ν.point = g) :
    ∃ v : (lowerRoot f cut i Q).point ⟶
        w.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj w) (cut i)),
      v.point = (cutFunctor (cut i)).map g.fst ∧ v.root = ν.root :=
  exists_squareRootPoint_hom (P := (lowerRoot f cut i Q).point)
    (Q := w.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj w) (cut i))) _ ν.root
    (fun s x => root_smul_of_point_eq ν hν s x)
    fun x z => (cutLine_map f cut i g _).symm.trans (map_square_of_point_eq ν hν x z)

omit [Subsingleton (GlobalCut σ)] in
/-- A morphism of roots of `L` gives one of roots of the line at a cut. -/
theorem exists_liftHom {y : (rootedTarget f L).obj} (i : Fin n)
    (Q : RootAt (cutLine (L := L) f cut i) y) (w : (rootedCurveFibre L ρ).obj)
    (g : y ⟶ (toRootedTarget f).obj w)
    (v : (lowerRoot f cut i Q).point ⟶
      w.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj w) (cut i)))
    (hv : v.point = (cutFunctor (cut i)).map g.fst) :
    ∃ ν : Q.point ⟶ ((curveRootFamily f cut).root i w).point, ν.point = g ∧ ν.root = v.root :=
  exists_squareRootPoint_hom (P := Q.point)
    (Q := ((curveRootFamily f cut).root i w).point) g v.root
    (fun s x => root_smul_of_point_eq v hv s x)
    fun x z => (cutLine_map f cut i g _).trans (map_square_of_point_eq v hv x z)

include hcut hrange in
omit [Subsingleton (GlobalCut σ)] in
/-- A chain with prescribed roots at all cuts of a point of the target. -/
theorem exists_rootSource (y : (rootedTarget f L).obj)
    (R : ∀ i, RootAt L ((cutFunctor (cut i)).obj y.fst))
    (R₀ : RootAt L ((cutFunctor (c.lift f)).obj y.fst)) :
    ∃ (A : (rootedCurveFibre L ρ).obj) (h : (forgetCurveRoots L ρ).obj A = y.fst),
      (∀ i, ∃ e : (R i).point ⟶ A.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj A) (cut i)),
        e.point = (cutFunctor (cut i)).map (eqToHom h.symm)) ∧
      ∃ e₀ : R₀.point ⟶ A.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj A) (c.lift f)),
        e₀.point = (cutFunctor (c.lift f)).map (eqToHom h.symm) := by
  classical
  have hR : ∀ D, ∃ S : RootAt L ((cutFunctor D).obj y.fst),
      (∀ i, D = cut i → S ≍ R i) ∧ (D = c.lift f → S ≍ R₀) := fun D => by
    by_cases h : D = c.lift f
    · subst h
      exact ⟨R₀, fun i hi => ((hrange _).1 ⟨i, hi.symm⟩ rfl).elim, fun _ => HEq.rfl⟩
    · obtain ⟨i, rfl⟩ := (hrange D).2 h
      exact ⟨R i, fun j hj => by rw [hcut hj], fun h' => (h h').elim⟩
  choose S hS hS₀ using hR
  refine ⟨withRoots y.fst S, rfl, fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := exists_hom_of_eq (eq_of_heq (hS _ i rfl)).symm
    obtain ⟨m', hm'⟩ := exists_withRootsHom y.fst S (cut i)
    exact ⟨m ≫ m', (SquareRootPoint.comp_point _ _).trans ((congrArg₂ (· ≫ ·) hm hm').trans
      ((Category.id_comp _).trans ((cutFunctor (cut i)).map_id y.fst).symm))⟩
  · obtain ⟨m, hm⟩ := exists_hom_of_eq (eq_of_heq (hS₀ _ rfl)).symm
    obtain ⟨m', hm'⟩ := exists_withRootsHom y.fst S (c.lift f)
    exact ⟨m ≫ m', (SquareRootPoint.comp_point _ _).trans ((congrArg₂ (· ≫ ·) hm hm').trans
      ((Category.id_comp _).trans ((cutFunctor (c.lift f)).map_id y.fst).symm))⟩

/-- The morphism to the target of a chain with a root at the lift of the cut. -/
theorem exists_homToSource (y : (rootedTarget f L).obj) (A : (rootedCurveFibre L ρ).obj)
    (φ : y.fst ⟶ (forgetCurveRoots L ρ).obj A)
    (e₀ : y.snd.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj y.snd) c) ⟶
      A.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj A) (c.lift f)))
    (he₀ : targetCut f c y ≫ e₀.point = (cutFunctor (c.lift f)).map φ) :
    ∃ g : y ⟶ (toRootedTarget f).obj A,
      g.fst = φ ∧ rootHom g.snd c = e₀ ≫ transportRoot f c A := by
  let φσ : (forgetCurveRoots L σ).obj y.snd ⟶
      (forgetCurveRoots L σ).obj ((rootedCurveTransport L f).obj A) :=
    y.iso.inv ≫ (curveTransport X G f).map φ ≫ ((toRootedTarget f).obj A).iso.hom
  have := isIso_targetCut f c y
  obtain ⟨ψ, hψc, hψr⟩ := exists_rootHom_eq_at c φσ (e₀ ≫ transportRoot f c A) (by
    refine (SquareRootPoint.comp_point _ _).trans ((cancel_epi (targetCut f c y)).1 ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) he₀
      (targetCut_toRootedTarget f c A).symm).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (transportCut_naturality f c φ).symm).trans (Category.assoc _ _ _))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (transportCut f c y.fst ≫ ·) ?_
    exact ((cutFunctor c).map_comp _ _).symm.trans ((congrArg (cutFunctor c).map
      (Iso.hom_inv_id_assoc y.iso _).symm).trans ((cutFunctor c).map_comp _ _)))
  refine ⟨{ fst := φ, snd := ψ, w := ?_ }, rfl, hψr⟩
  exact ((congrArg (y.iso.hom ≫ ·) hψc).trans (Iso.hom_inv_id_assoc y.iso _)).symm

include hcut hrange in
/-- **The points with given roots have an initial one**, over the same algebra. -/
theorem isFiniteAt_curveRootFamily (y : (rootedTarget f L).obj)
    (Q : ∀ i, RootAt (cutLine (L := L) f cut i) y) :
    (curveRootFamily f cut).IsFiniteAt y Q := by
  classical
  have ht := isIso_targetCut f c y
  obtain ⟨N, hN, sq, hs, m, hm⟩ := exists_squareRootPoint_push
    (y.snd.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj y.snd) c))
    (b := (cutFunctor (c.lift f)).obj y.fst) (@inv _ _ _ _ (targetCut f c y) ht)
  obtain ⟨A, h, he, e₁, he₁⟩ := exists_rootSource c f cut hcut hrange y
    (fun i => lowerRoot f cut i (Q i)) ⟨N, hN, sq, hs⟩
  choose e he using he
  obtain ⟨g, hg, hgr⟩ := exists_homToSource c f y A (eqToHom h.symm) (m ≫ e₁)
    ((congrArg (targetCut f c y ≫ ·) ((SquareRootPoint.comp_point _ _).trans
      (congrArg₂ (· ≫ ·) hm he₁))).trans (IsIso.hom_inv_id_assoc _ _))
  have hef : ∀ i, (e i).point = (cutFunctor (cut i)).map g.fst := fun i =>
    (he i).trans (congrArg (cutFunctor (cut i)).map hg.symm)
  choose ν hνp hνr using fun i => exists_liftHom f cut i (Q i) A g (e i) (hef i)
  refine ⟨A, g, ν, hνp, ?_, fun w' _ g' ν' hν' => ?_⟩
  · change ((curveFibre X G ρ).p.map g.fst).hom.toRingHom.Finite
    exact RingHom.Finite.of_surjective _ (@ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ _
      (@Functor.map_isIso _ _ _ _ _ _ (curveFibre X G ρ).p g.fst (isIso_of_eqToHom_map hg))).2
  have hgi : IsIso g.fst := isIso_of_eqToHom_map hg
  let φ : (forgetCurveRoots L ρ).obj A ⟶ (forgetCurveRoots L ρ).obj w' :=
    @inv _ _ _ _ g.fst hgi ≫ g'.fst
  have hφ : g.fst ≫ φ = g'.fst := IsIso.hom_inv_id_assoc _ _
  choose v hvp hvr using fun i => exists_lowerHom f cut i (Q i) w' g' (ν' i) (hν' i)
  have hT := isIso_transportRoot f c w'
  let v₀ := rootHom g'.snd c ≫ @inv _ _ _ _ (transportRoot f c w') hT
  have hv₀ : v₀ ≫ transportRoot f c w' = rootHom g'.snd c :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _ hT)).trans (Category.comp_id _))
  have hv₀p : (m ≫ e₁).point ≫ (cutFunctor (c.lift f)).map φ = v₀.point := by
    have ht' := isIso_targetCut f c ((toRootedTarget f).obj w')
    refine (cancel_mono (targetCut f c ((toRootedTarget f).obj w'))).1
      (Eq.trans ?_ ((rootHom_point g'.snd c).symm.trans ((congrArg SquareRootPoint.Hom.point
      hv₀.symm).trans ((SquareRootPoint.comp_point _ _).trans
        (congrArg (v₀.point ≫ ·) (targetCut_toRootedTarget f c w').symm)))))
    refine (cancel_epi (targetCut f c y)).1 (Eq.trans ?_ (targetCut_naturality f c g'))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((congrArg (targetCut f c y ≫ ·) ((SquareRootPoint.comp_point _ _).trans
        (congrArg₂ (· ≫ ·) hm he₁))).trans ((IsIso.hom_inv_id_assoc _ _).trans
          (congrArg (cutFunctor (c.lift f)).map hg.symm))))).trans ?_
    exact ((cutFunctor (c.lift f)).map_comp _ _).symm.trans
      (congrArg (cutFunctor (c.lift f)).map hφ)
  have hvI : ∀ i, (e i).point ≫ (cutFunctor (cut i)).map φ = (v i).point := fun i =>
    ((congrArg (· ≫ _) (hef i)).trans ((cutFunctor (cut i)).map_comp _ _).symm).trans
      ((congrArg (cutFunctor (cut i)).map hφ).trans (hvp i).symm)
  choose uI huI huI' using fun i =>
    (existsUnique_pointFactor (e i) (v i) _ (hvI i)).exists
  obtain ⟨u₀, hu₀, hu₀'⟩ := (existsUnique_pointFactor (m ≫ e₁) v₀ _ hv₀p).exists
  have hu : ∀ D, ∃ u : A.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj A) D) ⟶
      w'.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj w') D),
      u.point = (cutFunctor D).map φ ∧ (∀ i, D = cut i → u ≍ uI i) ∧
        (D = c.lift f → u ≍ u₀) := fun D => by
    by_cases h : D = c.lift f
    · subst h
      exact ⟨u₀, hu₀, fun i hi => ((hrange _).1 ⟨i, hi.symm⟩ rfl).elim, fun _ => HEq.rfl⟩
    · obtain ⟨i, rfl⟩ := (hrange D).2 h
      exact ⟨uI i, huI i, fun j hj => by rw [hcut hj], fun h' => (h h').elim⟩
  choose u hup huQ hu₀eq using hu
  obtain ⟨χ, hχc, hχr⟩ := exists_rootHom_eq φ u hup
  have hfst : (g ≫ (toRootedTarget f).map χ).fst = g'.fst :=
    (congrArg (g.fst ≫ ·) hχc).trans hφ
  have hgχ : g ≫ (toRootedTarget f).map χ = g' := by
    refine ClassicalPrestack.FiberProductPoint.Hom.ext hfst
      (hom_ext_rootHom_at c (forget_snd_eq f hfst) ?_)
    refine (rootHom_comp g.snd _ c).trans ((congrArg (· ≫ _) hgr).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((m ≫ e₁) ≫ ·) (transportRoot_naturality f c χ)).trans ?_)))
    refine (congrArg (fun s => (m ≫ e₁) ≫ s ≫ _)
      ((hχr _).trans (eq_of_heq (hu₀eq _ rfl)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu₀').trans hv₀)
  refine ⟨χ, ⟨hgχ, fun i => SquareRootPoint.Hom.ext ?_ ?_⟩, fun χ' hχ' => ?_⟩
  · exact (SquareRootPoint.comp_point _ _).trans
      ((congrArg (· ≫ _) (hνp i)).trans (hgχ.trans (hν' i).symm))
  · refine AddMonoidHom.ext fun x => ?_
    refine Eq.trans ?_ ((DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root (huI' i)) x).trans
      (DFunLike.congr_fun (hvr i) x))
    change (rootHom χ (cut i)).root ((ν i).root x) = (uI i).root ((e i).root x)
    rw [hνr i, hχr, eq_of_heq (huQ _ i rfl)]
    rfl
  · have hf : (forgetCurveRoots L ρ).map χ' = φ :=
      (cancel_epi g.fst).1
        ((congrArg ClassicalPrestack.FiberProductPoint.Hom.fst hχ'.1).trans hφ.symm)
    refine hom_ext_rootHom (hf.trans hχc.symm) fun D => (Eq.trans ?_ (hχr D).symm)
    by_cases h : D = c.lift f
    · subst h
      refine Eq.trans ?_ (eq_of_heq (hu₀eq _ rfl)).symm
      refine (existsUnique_pointFactor (m ≫ e₁) v₀ _ hv₀p).unique ⟨(rootHom_point χ' _).trans
        (congrArg _ hf), ?_⟩ ⟨hu₀, hu₀'⟩
      refine (cancel_mono (transportRoot f c w')).1 (Eq.trans ?_ hv₀.symm)
      refine (Category.assoc _ _ _).trans ((congrArg ((m ≫ e₁) ≫ ·)
        (transportRoot_naturality f c χ').symm).trans ((Category.assoc _ _ _).symm.trans ?_))
      refine (congrArg (· ≫ _) hgr.symm).trans ((rootHom_comp g.snd _ c).symm.trans ?_)
      exact congrArg (fun s => rootHom (ClassicalPrestack.FiberProductPoint.Hom.snd s) c) hχ'.1
    · obtain ⟨i, rfl⟩ := (hrange D).2 h
      refine Eq.trans ?_ (eq_of_heq (huQ _ i rfl)).symm
      have hp : (rootHom χ' (cut i)).point = (cutFunctor (cut i)).map φ :=
        (rootHom_point χ' _).trans (congrArg _ hf)
      refine (existsUnique_pointFactor (e i) (v i) _ (hvI i)).unique
        ⟨hp, SquareRootPoint.Hom.ext ?_ ?_⟩ ⟨huI i, huI' i⟩
      · exact (SquareRootPoint.comp_point _ _).trans
          ((congrArg ((e i).point ≫ ·) hp).trans (hvI i))
      · refine AddMonoidHom.ext fun x => ?_
        refine Eq.trans ?_ ((DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root
          (hχ'.2 i)) x).trans (DFunLike.congr_fun (hvr i).symm x))
        change (rootHom χ' (cut i)).root ((e i).root x) = (rootHom χ' (cut i)).root ((ν i).root x)
        rw [hνr i]
        rfl

end Roots

end LanglandsTheory.Hecke

end
