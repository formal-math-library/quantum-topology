import Canon.LanglandsStatement.RootedGlobalChain
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.NodeBijective
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Roots lift backwards along cartesian maps of chains

Let a map of chains on the curve be node bijective on operations, an isomorphism on algebras and
cartesian.  Roots on its target then lift to its source, as every cut comes from a unique cut of
the target and the gerbe of square roots is fibred in groupoids, and the map of chains with roots
is cartesian.

## Main definitions and results

* `LanglandsTheory.RootedBack.chain`: the lift.
* `LanglandsTheory.RootedBack.exists_cartesian`: it has a cartesian map to the chain.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  DerivedGeometry LanglandsStatement

namespace LanglandsTheory.RootedBack

/-- Morphisms of points over isomorphisms of algebras are isomorphisms. -/
theorem isIso_of_isIso_map {k : Type u} [CommRing k] (P : ClassicalPrestack k) {a b : P.obj}
    (φ : a ⟶ b) [IsIso (P.p.map φ)] : IsIso φ :=
  have := P.isStronglyCocartesian φ
  Functor.IsStronglyCocartesian.isIso_of_base_isIso P.p (P.p.map φ) φ

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

section Roots

variable {A A' : RootedGlobalChain.{u, u + 1} L} (f : GlobalChain.Hom A'.chain A.chain)
  (hf : IsNodeBijective f.operation)
  (r : ∀ D : GlobalCut A'.chain.operation, A'.rootPoint D ⟶ A.rootPoint (hf.cutBack D))
  (hr : ∀ D, (r D).point = GlobalChain.cutMap f (D := D) (c := hf.cutBack D)
    (congrArg Subtype.val (hf.lift_cutBack D)).ge)

/-- The cut of the part over the lift of a cut is that cut. -/
theorem cutBack_eq {D : GlobalCut A'.chain.operation} {c : GlobalCut A.chain.operation}
    (h : D = c.lift f.operation) : hf.cutBack D = c :=
  (congrArg hf.cutBack h).trans (hf.cutBack_lift c)

/-- The map to the part. -/
def fromRoots : A' ⟶ A where
  chain := f
  root {D _} h := r D ≫ RootedGlobalChain.castPoint (cutBack_eq f hf h)
  root_point {D c} h := by
    obtain rfl : hf.cutBack D = c := cutBack_eq f hf h
    change (r D ≫ 𝟙 _).point = _
    rw [Category.comp_id, hr]

variable [∀ D, IsIso (r D)]

/-- A map into the part factors uniquely through the map to it. -/
theorem existsUnique_factor
    (hfac : ∀ {B : GlobalChain.{u, u + 1} X G} (g : GlobalChain.Hom B A.chain)
      (v : B.operation ⟶ A'.chain.operation) (ψ : B.algebra ⟶ A'.chain.algebra),
      v ≫ f.operation = g.operation → ψ ≫ f.map = g.map →
        ∃! χ : GlobalChain.Hom B A'.chain,
          χ.operation = v ∧ χ.map = ψ ∧ GlobalChain.Hom.comp χ f = g)
    (hmono : ∀ D, Mono (GlobalChain.cutMap f (D := D) (c := hf.cutBack D)
      (congrArg Subtype.val (hf.lift_cutBack D)).ge))
    {B : RootedGlobalChain.{u, u + 1} L} (g : B ⟶ A) (v : B.chain.operation ⟶ A'.chain.operation)
    (ψ : B.chain.algebra ⟶ A'.chain.algebra) (hv : v ≫ f.operation = g.chain.operation)
    (hψ : ψ ≫ f.map = g.chain.map) :
    ∃! χ : B ⟶ A', χ.chain.operation = v ∧ χ.chain.map = ψ ∧ χ ≫ fromRoots f hf r hr = g := by
  obtain ⟨gc, gr, gp⟩ := g
  obtain ⟨χ₀, ⟨rfl, rfl, hl⟩, huniq⟩ := hfac gc v ψ hv hψ
  subst hl
  let g₀ : B ⟶ A := ⟨GlobalChain.Hom.comp χ₀ f, gr, gp⟩
  change ∃! χ : B ⟶ A', χ.chain.operation = _ ∧ χ.chain.map = _ ∧
    χ ≫ fromRoots f hf r hr = g₀
  have hlift : ∀ D : GlobalCut A'.chain.operation,
      D.lift χ₀.operation = (hf.cutBack D).lift g₀.chain.operation := fun D =>
    ((congrArg (GlobalCut.lift χ₀.operation) (hf.lift_cutBack D)).symm.trans
      (Subtype.ext ((hf.cutBack D).1.lift_comp _ _).symm))
  have hpoint : ∀ D : GlobalCut A'.chain.operation,
      (g₀.root (hlift D) ≫ inv (r D)).point = GlobalChain.cutMap χ₀ (D := D.lift χ₀.operation)
        (c := D) le_rfl := fun D => by
    have := hmono D
    refine (cancel_mono (GlobalChain.cutMap f (D := D) (c := hf.cutBack D)
      (congrArg Subtype.val (hf.lift_cutBack D)).ge)).1 ?_
    refine (congrArg ((g₀.root (hlift D) ≫ inv (r D)).point ≫ ·) (hr D)).symm.trans ?_
    refine (SquareRootPoint.comp_point (g₀.root (hlift D) ≫ inv (r D)) (r D)).symm.trans ?_
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, g₀.root_point (hlift D)]
    exact GlobalChain.cutMap_comp χ₀ f _ _ _
  let χ : B ⟶ A' :=
    { chain := χ₀
      root := fun {_ D} h => RootedGlobalChain.castPoint h ≫ g₀.root (hlift D) ≫ inv (r D)
      root_point := fun {E D} h => by
        subst h
        change (𝟙 _ ≫ g₀.root (hlift D) ≫ inv (r D)).point = _
        rw [Category.id_comp]
        exact hpoint D }
  have key : ∀ {p q : B ⟶ A} (_ : p = q) {E : GlobalCut B.chain.operation}
      {c : GlobalCut A.chain.operation} (a : E = c.lift p.chain.operation)
      (b : E = c.lift q.chain.operation), p.root a = q.root b := by
    rintro p q rfl E c a b
    rfl
  refine ⟨χ, ⟨rfl, rfl, RootedGlobalChain.Hom.ext' rfl fun {E c} h h' => ?_⟩, ?_⟩
  · refine congrArg SquareRootPoint.Hom.root ?_
    have e : E = (c.lift f.operation).lift χ₀.operation :=
      h'.trans (Subtype.ext (c.1.lift_comp _ _))
    refine (RootedGlobalChain.Hom.comp_root χ (fromRoots f hf r hr) h e rfl).trans ?_
    suffices ∀ (D : GlobalCut A'.chain.operation) (hD : D = c.lift f.operation)
        (e' : E = D.lift χ₀.operation),
        χ.root e' ≫ (fromRoots f hf r hr).root hD = g₀.root h' from this _ rfl e
    intro D hD e'
    obtain rfl : hf.cutBack D = c := cutBack_eq f hf hD
    subst e'
    have e₂ : ∀ {P Q R : SquareRootPoint L} (g : P ⟶ R) (r : Q ⟶ R) [IsIso r],
        (𝟙 P ≫ g ≫ inv r) ≫ r ≫ 𝟙 R = g := by intros; simp
    exact e₂ (g₀.root (hlift D)) (r D)
  · rintro χ' ⟨h₁, h₂, h₃⟩
    have e : χ'.chain = χ₀ := huniq χ'.chain ⟨h₁, h₂, congrArg RootedGlobalChain.Hom.chain h₃⟩
    refine RootedGlobalChain.Hom.ext' e fun {E D} h h' => ?_
    subst h'
    refine congrArg SquareRootPoint.Hom.root ?_
    change _ = 𝟙 _ ≫ g₀.root (hlift D) ≫ inv (r D)
    rw [Category.id_comp, IsIso.eq_comp_inv]
    have h₀ : D.lift χ₀.operation =
        (hf.cutBack D).lift (χ' ≫ fromRoots f hf r hr).chain.operation := by
      rw [h₃]
      exact hlift D
    refine Eq.trans ?_ ((RootedGlobalChain.Hom.comp_root χ' (fromRoots f hf r hr) h₀ h
      (hf.lift_cutBack D).symm).symm.trans (key h₃ h₀ (hlift D)))
    exact congrArg (χ'.root h ≫ ·) (Category.comp_id _).symm

end Roots

variable (A : RootedGlobalChain.{u, u + 1} L) {C : GlobalChain.{u, u + 1} X G}
  (f : GlobalChain.Hom C A.chain) (hf : IsNodeBijective f.operation) (hmap : IsIso f.map)

include hmap in
/-- The map of bundles at a cut is an isomorphism. -/
theorem isIso_bundleMap (D : GlobalCut C.operation) :
    IsIso (C := (bunStack X G).obj) (GlobalChain.cutMap f (D := D) (c := hf.cutBack D)
      (congrArg Subtype.val (hf.lift_cutBack D)).ge) :=
  have : IsIso ((bunStack X G).p.map (GlobalChain.cutMap f (D := D) (c := hf.cutBack D)
      (congrArg Subtype.val (hf.lift_cutBack D)).ge)) := hmap
  isIso_of_isIso_map (bunStack X G) _

include hmap in
/-- The root at the cut of the part pulls back to the cut. -/
theorem exists_root (D : GlobalCut C.operation) :
    ∃ (N : ModuleCat.{u} ((bunStack X G).p.obj (C.cutBundle D.1 D.2)))
      (hN : Module.Invertible _ N)
      (sq : N →ₗ[_] N →ₗ[_] L.module (C.cutBundle D.1 D.2))
      (hs : Function.Surjective (TensorProduct.lift sq)),
      ∃ m : (⟨_, N, hN, sq, hs⟩ : SquareRootPoint L) ⟶ A.rootPoint (hf.cutBack D),
        m.point = GlobalChain.cutMap f (D := D) (c := hf.cutBack D)
          (congrArg Subtype.val (hf.lift_cutBack D)).ge ∧ IsIso m := by
  let β : @Quiver.Hom (bunStack X G).obj _ (C.cutBundle D.1 D.2)
      (A.rootPoint (hf.cutBack D)).point :=
    GlobalChain.cutMap f (D := D) (c := hf.cutBack D) (congrArg Subtype.val (hf.lift_cutBack D)).ge
  have : IsIso β := isIso_bundleMap A f hf hmap D
  obtain ⟨N, hN, sq, hs, m, hm⟩ :=
    LanglandsSpectral.exists_squareRootPoint_push (A.rootPoint (hf.cutBack D)) (inv β)
  have : IsIso ((squareRootGerbe L).p.map m) := by
    change IsIso ((bunStack X G).p.map m.point)
    rw [hm]
    infer_instance
  have : IsIso m := isIso_of_isIso_map (squareRootGerbe L) m
  refine ⟨N, hN, sq, hs, inv m, ?_, inferInstance⟩
  have h := congrArg SquareRootPoint.Hom.point (IsIso.hom_inv_id m)
  rw [SquareRootPoint.comp_point, SquareRootPoint.id_point, hm] at h
  exact (IsIso.inv_comp_eq _).1 h |>.trans (Category.comp_id _)

/-- The lift of a chain with roots backwards. -/
@[reducible] def chain : RootedGlobalChain.{u, u + 1} L where
  chain := C
  root D := (exists_root A f hf hmap D).choose
  invertible D := (exists_root A f hf hmap D).choose_spec.choose
  square D := (exists_root A f hf hmap D).choose_spec.choose_spec.choose
  square_surjective D := (exists_root A f hf hmap D).choose_spec.choose_spec.choose_spec.choose

include hmap in
/-- **Roots lift backwards along a cartesian map of chains**, and the map of chains with roots
is cartesian. -/
theorem exists_cartesian
    (hfac : ∀ {B : GlobalChain.{u, u + 1} X G} (g : GlobalChain.Hom B A.chain)
      (v : B.operation ⟶ C.operation) (ψ : B.algebra ⟶ C.algebra),
      v ≫ f.operation = g.operation → ψ ≫ f.map = g.map →
        ∃! χ : GlobalChain.Hom B C, χ.operation = v ∧ χ.map = ψ ∧ GlobalChain.Hom.comp χ f = g) :
    ∃ m : chain A f hf hmap ⟶ A, m.chain = f ∧
      ∀ {B : RootedGlobalChain.{u, u + 1} L} (g : B ⟶ A) (v : B.chain.operation ⟶ C.operation)
        (ψ : B.chain.algebra ⟶ C.algebra), v ≫ f.operation = g.chain.operation →
          ψ ≫ f.map = g.chain.map → ∃! χ : B ⟶ chain A f hf hmap,
            χ.chain.operation = v ∧ χ.chain.map = ψ ∧ χ ≫ m = g := by
  let r : ∀ D : GlobalCut C.operation,
      (chain A f hf hmap).rootPoint D ⟶ A.rootPoint (hf.cutBack D) := fun D =>
    (exists_root A f hf hmap D).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hr := fun D : GlobalCut C.operation =>
    (exists_root A f hf hmap D).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have : ∀ D, IsIso (r D) := fun D => (hr D).2
  exact ⟨fromRoots (A' := chain A f hf hmap) f hf r fun D => (hr D).1, rfl,
    fun g v ψ hv hψ => existsUnique_factor (A' := chain A f hf hmap) f hf r (fun D => (hr D).1)
      hfac (fun D => @IsIso.mono_of_iso _ _ _ _ _ (isIso_bundleMap A f hf hmap D)) g v ψ hv hψ⟩

end LanglandsTheory.RootedBack

end
