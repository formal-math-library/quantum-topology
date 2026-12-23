import Canon.Lemmas.DerivedGeometry.Postnikov.SplitLevels
import Canon.Lemmas.LanglandsSpectral.LS.Chart.SplitCospanBaseChange
import Mathlib.RingTheory.RingHom.Flat

/-!
# The squares of a split sequence as a family over semifree algebras

Let `S₀` be a semifree algebra with `e : H₀(S₀) ≅ R` and `Q` a split sequence over `R → R'`.  For a
semifree algebra `S` under `S₀` extend `Q` to `H₀(S)`: the squares form a family of cones, whose
levels keep flat maps flat and send them to pushouts on `H₀`.

## Main definitions

* `LanglandsSpectral.SplitSemilinearSequence.coneNatOfMaps`: maps of squares.
* `LanglandsSpectral.SplitSemilinearSequence.family`,
  `LanglandsSpectral.SplitSemilinearSequence.familyUnit`: the family and the map to its apexes.

## Main results

* `LanglandsSpectral.SplitSemilinearSequence.isPushout_familyUnit`,
  `LanglandsSpectral.SplitSemilinearSequence.isFlatMap_family`.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat

noncomputable section

open DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- Maps of split extensions along identities are identities. -/
theorem shiftNat_eq_id {T : Type u} [CommRing T] [Algebra k T] {N : Type u} [AddCommGroup N]
    [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (φ : T →ₐ[k] T) (ν : N →+ N) (hν : ∀ t x, ν (t • x) = φ t • ν x) (hφ : ∀ t, φ t = t)
    (hν' : ∀ x, ν x = x) (j : ℤ) : shiftNat φ ν hν j = 𝟙 _ :=
  hom_ext_apply fun x => TrivSqZeroExt.ext ((fst_extensionMap φ ν hν x).trans (hφ _))
    ((snd_extensionMap φ ν hν x).trans (hν' _))

/-- Maps of split extensions compose. -/
theorem shiftNat_eq_comp {T T' T'' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    [CommRing T''] [Algebra k T''] {N N' N'' : Type u} [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] [AddCommGroup N'] [Module k N']
    [Module T' N'] [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] [IsScalarTower k T' N']
    [AddCommGroup N''] [Module k N''] [Module T'' N''] [Module T''ᵐᵒᵖ N''] [IsCentralScalar T'' N'']
    [IsScalarTower k T'' N''] {φ : T →ₐ[k] T'} {φ' : T' →ₐ[k] T''} {φ'' : T →ₐ[k] T''}
    {ν : N →+ N'} {ν' : N' →+ N''} {ν'' : N →+ N''} (hν : ∀ t x, ν (t • x) = φ t • ν x)
    (hν' : ∀ t x, ν' (t • x) = φ' t • ν' x) (hν'' : ∀ t x, ν'' (t • x) = φ'' t • ν'' x)
    (hφc : ∀ t, φ'' t = φ' (φ t)) (hνc : ∀ x, ν'' x = ν' (ν x)) (j : ℤ) :
    shiftNat φ'' ν'' hν'' j = shiftNat φ ν hν j ≫ shiftNat φ' ν' hν' j := by
  refine hom_ext_apply fun (x : TrivSqZeroExt T N) => ?_
  show extensionMap φ'' ν'' hν'' x = extensionMap φ' ν' hν' (extensionMap φ ν hν x)
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_extensionMap, hφc]
  · simp only [snd_extensionMap, hνc]

namespace SplitSemilinearSequence

section Maps

variable {R R' S S' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing S]
  [Algebra k S] [CommRing S'] [Algebra k S'] {φ : R →ₐ[k] R'} {φ' : S →ₐ[k] S'}
  {M M₁ M₀ N N₁ N₀ : Type u}
  [AddCommGroup M] [Module R M] [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [IsScalarTower k R M]
  [AddCommGroup M₁] [Module R' M₁] [Module k M₁] [Module R'ᵐᵒᵖ M₁] [IsCentralScalar R' M₁]
  [IsScalarTower k R' M₁]
  [AddCommGroup M₀] [Module R' M₀] [Module k M₀] [Module R'ᵐᵒᵖ M₀] [IsCentralScalar R' M₀]
  [IsScalarTower k R' M₀]
  [AddCommGroup N] [Module S N] [Module k N] [Module Sᵐᵒᵖ N] [IsCentralScalar S N]
  [IsScalarTower k S N]
  [AddCommGroup N₁] [Module S' N₁] [Module k N₁] [Module S'ᵐᵒᵖ N₁] [IsCentralScalar S' N₁]
  [IsScalarTower k S' N₁]
  [AddCommGroup N₀] [Module S' N₀] [Module k N₀] [Module S'ᵐᵒᵖ N₀] [IsCentralScalar S' N₀]
  [IsScalarTower k S' N₀]
  (Q : SplitSemilinearSequence φ M M₁ M₀) (P : SplitSemilinearSequence φ' N N₁ N₀)
  (g : R →ₐ[k] S) (g' : R' →ₐ[k] S') (hg : ∀ r, g' (φ r) = φ' (g r))
  (ν : M →+ N) (hν : ∀ r x, ν (r • x) = g r • ν x)
  (ν₁ : M₁ →+ N₁) (hν₁ : ∀ r x, ν₁ (r • x) = g' r • ν₁ x)
  (ν₀ : M₀ →+ N₀) (hν₀ : ∀ r x, ν₀ (r • x) = g' r • ν₀ x)
  (hincl : ∀ x, ν₁ (Q.incl x) = P.incl (ν x)) (hproj : ∀ x, ν₀ (Q.proj x) = P.proj (ν₁ x))
  (n : ℤ)

include hproj in
omit [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M] [Module k N]
  [Module Sᵐᵒᵖ N] [IsCentralScalar S N] [IsScalarTower k S N] in
/-- The maps commute with the left legs. -/
theorem extensionMap_leftLeg (z : TrivSqZeroExt R' M₁) :
    extensionMap g' ν₀ hν₀ (extensionMap (AlgHom.id k R') Q.proj Q.proj_smul z) =
      extensionMap (AlgHom.id k S') P.proj P.proj_smul (extensionMap g' ν₁ hν₁ z) :=
  TrivSqZeroExt.ext
    ((fst_extensionMap g' ν₀ hν₀ _).trans
      ((congrArg g' (fst_extensionMap (AlgHom.id k R') Q.proj Q.proj_smul z)).trans
        ((fst_extensionMap g' ν₁ hν₁ z).symm.trans
          (fst_extensionMap (AlgHom.id k S') P.proj P.proj_smul (extensionMap g' ν₁ hν₁ z)).symm)))
    ((snd_extensionMap g' ν₀ hν₀ _).trans
      ((congrArg ν₀ (snd_extensionMap (AlgHom.id k R') Q.proj Q.proj_smul z)).trans
        ((hproj _).trans ((congrArg P.proj (snd_extensionMap g' ν₁ hν₁ z).symm).trans
          (snd_extensionMap (AlgHom.id k S') P.proj P.proj_smul (extensionMap g' ν₁ hν₁ z)).symm))))

/-- **The map of squares of compatible maps.** -/
def coneNatOfMaps : coneFunctor (Q.cone n) ⟶ coneFunctor (P.cone n) :=
  coneNat
    { app := fun
        | WalkingCospan.left => shiftNat g' ν₁ hν₁ n
        | WalkingCospan.right => CommDGAlgCat.ofAlgebraMap g
        | WalkingCospan.one => shiftNat g' ν₀ hν₀ n
      naturality := fun x y f => by
        cases f with
        | id => simp
        | term i =>
          cases i
          · refine hom_ext_apply fun (z : TrivSqZeroExt R' M₁) => ?_
            show extensionMap g' ν₀ hν₀ (extensionMap (AlgHom.id k R') Q.proj Q.proj_smul z) =
              extensionMap (AlgHom.id k S') P.proj P.proj_smul (extensionMap g' ν₁ hν₁ z)
            exact extensionMap_leftLeg Q P g' ν₁ hν₁ ν₀ hν₀ hproj z
          · refine hom_ext_apply fun (r : R) => ?_
            show extensionMap g' ν₀ hν₀ (inl (φ r)) = inl (φ' (g r))
            refine TrivSqZeroExt.ext ?_ ?_
            · simp only [fst_extensionMap, fst_inl, hg]
            · simp only [snd_extensionMap, snd_inl, map_zero] }
    (shiftNat g ν hν n) fun i => by
      have hl : shiftNat φ Q.incl Q.incl_smul n ≫ shiftNat g' ν₁ hν₁ n =
          shiftNat g ν hν n ≫ shiftNat φ' P.incl P.incl_smul n :=
        hom_ext_apply fun (z : TrivSqZeroExt R M) => by
          show extensionMap g' ν₁ hν₁ (extensionMap φ Q.incl Q.incl_smul z) =
            extensionMap φ' P.incl P.incl_smul (extensionMap g ν hν z)
          refine TrivSqZeroExt.ext ?_ ?_
          · simp only [fst_extensionMap, hg]
          · simp only [snd_extensionMap, hincl]
      match i with
      | WalkingCospan.left => exact hl
      | WalkingCospan.right =>
        exact hom_ext_apply fun z => (fst_extensionMap g ν hν z).symm
      | WalkingCospan.one =>
        refine hom_ext_apply fun (z : TrivSqZeroExt R M) => ?_
        have h := apply_eq_of_eq hl z
        show extensionMap g' ν₀ hν₀ (extensionMap (AlgHom.id k R') Q.proj Q.proj_smul
            (extensionMap φ Q.incl Q.incl_smul z)) =
          extensionMap (AlgHom.id k S') P.proj P.proj_smul (extensionMap φ' P.incl P.incl_smul
            (extensionMap g ν hν z))
        replace h : extensionMap g' ν₁ hν₁ (extensionMap φ Q.incl Q.incl_smul z) =
          extensionMap φ' P.incl P.incl_smul (extensionMap g ν hν z) := h
        rw [← h]
        exact extensionMap_leftLeg Q P g' ν₁ hν₁ ν₀ hν₀ hproj _

end Maps

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {ψ : R →ₐ[k] R'}
  {M M₁ M₀ : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R' M₁]
  [AddCommGroup M₀] [Module R' M₀] {S₀ : StrictSemifree k} (e : S₀.obj.zeroHomology ≃ₐ[k] R)
  (Q : SplitSemilinearSequence ψ M M₁ M₀) (m : ℕ)

variable (ψ) in
/-- The algebra `H₀(S) ⊗_R R'`. -/
abbrev underRing (c : Under S₀) : Type u :=
  ExtendedRing (underZeroMap e c) ψ

variable (ψ) in
/-- The extension of an `R'`-module to `H₀(S) ⊗_R R'`. -/
abbrev underCorner (N : Type u) [AddCommGroup N] [Module R' N] (c : Under S₀) : Type u :=
  ExtendedModule (ExtendedRing.inr (underZeroMap e c) ψ) N

variable (ψ) in
/-- The map of algebras `H₀(S) ⊗_R R'` of a map under `S₀`. -/
abbrev underRingMap {c c' : Under S₀} (f : c ⟶ c') : underRing ψ e c →ₐ[k] underRing ψ e c' :=
  ExtendedRing.map ψ _ (zeroHomologyMap_comp_underZeroMap f)

variable (ψ) in
/-- The map of extended modules of a map under `S₀`. -/
abbrev underCornerMap (N : Type u) [AddCommGroup N] [Module R' N] {c c' : Under S₀} (f : c ⟶ c') :
    underCorner ψ e N c →+ underCorner ψ e N c' :=
  ExtendedModule.map (underRingMap ψ e f) (ExtendedRing.map_comp_inr _ _)

/-- The map of rings of a composite. -/
theorem underRingMap_comp {c c' c'' : Under S₀} (f : c ⟶ c') (g : c' ⟶ c'') (x : underRing ψ e c) :
    underRingMap ψ e (f ≫ g) x = underRingMap ψ e g (underRingMap ψ e f x) := by
  refine ExtendedRing.algHom_ext (f := underRingMap ψ e (f ≫ g))
    (g := (underRingMap ψ e g).comp (underRingMap ψ e f)) (fun a => ?_) (fun b => ?_) x
  · simp only [AlgHom.comp_apply, ExtendedRing.map_inl]
    exact congrArg _ (AlgHom.congr_fun (zeroHomologyMap_comp f.right.hom g.right.hom) a)
  · simp only [AlgHom.comp_apply, ExtendedRing.map_inr]

/-- The map of rings of an identity. -/
theorem underRingMap_id (c : Under S₀) (x : underRing ψ e c) : underRingMap ψ e (𝟙 c) x = x := by
  refine ExtendedRing.algHom_ext (f := underRingMap ψ e (𝟙 c)) (g := AlgHom.id k _)
    (fun a => ?_) (fun b => ?_) x
  · rw [ExtendedRing.map_inl, AlgHom.id_apply]
    exact congrArg _ (AlgHom.congr_fun zeroHomologyMap_id a)
  · rw [ExtendedRing.map_inr, AlgHom.id_apply]

/-- The extended sequence of a semifree algebra under `S₀`. -/
abbrev underExtend (c : Under S₀) :
    SplitSemilinearSequence (ExtendedRing.inl (underZeroMap e c) ψ) (underModule e M c)
      (underCorner ψ e M₁ c) (underCorner ψ e M₀ c) :=
  Q.extend (underZeroMap e c)

/-- **The squares over the semifree algebras under `S₀`.** -/
def family : Under S₀ ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k) where
  obj c := coneFunctor ((Q.underExtend e c).cone m)
  map {c c'} f := coneNatOfMaps _ _ (zeroHomologyMap f.right.hom) (underRingMap ψ e f)
    (fun a => ExtendedRing.map_inl _ _ a) (underModuleMap e M f) (ExtendedModule.map_smul _ _)
    (underCornerMap ψ e M₁ f) (ExtendedModule.map_smul _ _)
    (underCornerMap ψ e M₀ f) (ExtendedModule.map_smul _ _)
    (fun y => Q.map_extend_incl (underZeroMap e c) _ _ y)
    (fun y => Q.map_extend_proj (underZeroMap e c) _ _ y) m
  map_id c := by
    refine NatTrans.ext (funext fun l => ?_)
    match l with
    | WithInitial.star =>
      exact shiftNat_eq_id _ _ _ (fun a => AlgHom.congr_fun zeroHomologyMap_id a)
        (fun x => ExtendedModule.map_id (fun a => AlgHom.congr_fun zeroHomologyMap_id a) _ x) _
    | WithInitial.of WalkingCospan.left =>
      exact shiftNat_eq_id _ _ _ (underRingMap_id e c)
        (fun x => ExtendedModule.map_id (underRingMap_id e c) _ x) _
    | WithInitial.of WalkingCospan.one =>
      exact shiftNat_eq_id _ _ _ (underRingMap_id e c)
        (fun x => ExtendedModule.map_id (underRingMap_id e c) _ x) _
    | WithInitial.of WalkingCospan.right =>
      exact hom_ext_apply fun a => AlgHom.congr_fun zeroHomologyMap_id a
  map_comp {c c' c''} f g := by
    have h : ∀ a, zeroHomologyMap (f ≫ g).right.hom a =
        zeroHomologyMap g.right.hom (zeroHomologyMap f.right.hom a) := fun a =>
      AlgHom.congr_fun (zeroHomologyMap_comp f.right.hom g.right.hom) a
    refine NatTrans.ext (funext fun l => ?_)
    match l with
    | WithInitial.star =>
      exact shiftNat_eq_comp _ _ _ h (fun x => ExtendedModule.map_comp _ _ _ h _ _ _ x) _
    | WithInitial.of WalkingCospan.left =>
      exact shiftNat_eq_comp _ _ _ (underRingMap_comp e f g)
        (fun x => ExtendedModule.map_comp _ _ _ (underRingMap_comp e f g) _ _ _ x) _
    | WithInitial.of WalkingCospan.one =>
      exact shiftNat_eq_comp _ _ _ (underRingMap_comp e f g)
        (fun x => ExtendedModule.map_comp _ _ _ (underRingMap_comp e f g) _ _ _ x) _
    | WithInitial.of WalkingCospan.right => exact hom_ext_apply h

/-- **The map to the apex.** -/
def familyUnit : underInclusion S₀ ⟶ (Q.family e m).flip.obj WithInitial.star where
  app c := splitUnitApp e M m c
  naturality _ _ f := (splitUnit e M m).naturality f

/-- The levels are connective. -/
theorem family_connective (l : WithInitial WalkingCospan) (c : Under S₀) :
    ∀ i < 0, (((Q.family e m).flip.obj l).obj c).obj.deg i = ⊥ := by
  match l with
  | WithInitial.star => exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
  | WithInitial.of WalkingCospan.left =>
    exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
  | WithInitial.of WalkingCospan.one =>
    exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
  | WithInitial.of WalkingCospan.right =>
    exact fun i hi => (Submodule.eq_bot_iff _).2 fun _ hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx

/-- An extension of a trivial module is trivial. -/
theorem subsingleton_underCorner {N : Type u} [AddCommGroup N] [Module R' N] (h : Subsingleton N)
    (c : Under S₀) : Subsingleton (underCorner ψ e N c) :=
  subsingleton_of_forall_eq 0 fun x => by
    induction x using induction_on_extended (underZeroMap e c) with
    | h₀ => rfl
    | ht a y =>
      rw [h.elim y 0]
      exact map_zero (ExtendedModule.tmulHom (ExtendedRing.inr (underZeroMap e c) ψ) N _)
    | ha x y hx hy => rw [hx, hy, add_zero]

/-- The map to the left corner on classes. -/
private theorem homologyZeroMap_familyUnit_left (c : Under S₀) (r : c.right.obj.zeroHomology) :
    homologyZeroMap ((levelUnit (Q.familyUnit e m) (WithInitial.of WalkingCospan.left)).app c)
        (zeroClassEquiv c.right.obj r) =
      shiftZeroClass k (underRing ψ e c) (underCorner ψ e M₁ c) m
        (ExtendedRing.inl (underZeroMap e c) ψ r) := by
  let F := shiftNat (ExtendedRing.inl (underZeroMap e c) ψ) (Q.underExtend e c).incl
    (Q.underExtend e c).incl_smul (m : ℤ)
  exact (DFunLike.congr_fun (homologyZeroMap_comp (splitUnitApp e M m c) F) _).trans
    ((congrArg (homologyZeroMap F) (homologyZeroMap_splitUnitApp e M m c r)).trans
      (shiftZeroClass_natural (m : ℤ) (ExtendedRing.inl (underZeroMap e c) ψ)
        (Q.underExtend e c).incl (Q.underExtend e c).incl_smul r))

/-- The map to the base corner on classes. -/
private theorem homologyZeroMap_familyUnit_one (c : Under S₀) (r : c.right.obj.zeroHomology) :
    homologyZeroMap ((levelUnit (Q.familyUnit e m) (WithInitial.of WalkingCospan.one)).app c)
        (zeroClassEquiv c.right.obj r) =
      shiftZeroClass k (underRing ψ e c) (underCorner ψ e M₀ c) m
        (ExtendedRing.inl (underZeroMap e c) ψ r) := by
  let F := shiftNat (ExtendedRing.inl (underZeroMap e c) ψ) (Q.underExtend e c).incl
    (Q.underExtend e c).incl_smul (m : ℤ)
  let G := (Q.underExtend e c).leftLeg (m : ℤ)
  exact (DFunLike.congr_fun (homologyZeroMap_comp (splitUnitApp e M m c) (F ≫ G)) _).trans
    ((congrArg (homologyZeroMap (F ≫ G)) (homologyZeroMap_splitUnitApp e M m c r)).trans
      ((DFunLike.congr_fun (homologyZeroMap_comp F G) _).trans
        ((congrArg (homologyZeroMap G)
          (shiftZeroClass_natural (m : ℤ) (ExtendedRing.inl (underZeroMap e c) ψ)
            (Q.underExtend e c).incl (Q.underExtend e c).incl_smul r)).trans
          (shiftZeroClass_natural (m : ℤ) (AlgHom.id k (underRing ψ e c)) (Q.underExtend e c).proj
            (Q.underExtend e c).proj_smul _))))

/-- The map to the discrete corner is bijective on `H₀`. -/
theorem bijective_familyUnit_right (c : Under S₀) : Function.Bijective
    (homologyZeroMap
      ((levelUnit (Q.familyUnit e m) (WithInitial.of WalkingCospan.right)).app c)) := by
  show Function.Bijective (homologyZeroMap
    (splitUnitApp e M m c ≫ apexFst c.right.obj.zeroHomology (underModule e M c) m))
  refine bijective_homologyZeroMap _ (fun b => ?_) fun a ha => ?_
  · obtain ⟨x, hx, hxb⟩ := c.right.generators.exists_classZero_eq b.1
    refine ⟨⟨x, hx, eq_zero_of_connective c.right.deg_eq_bot (by omega)
      (c.right.obj.obj.d_mem hx)⟩, ?_⟩
    show TrivSqZeroExt.fst (inl (c.right.generators.classZero x) :
      TrivSqZeroExt c.right.obj.zeroHomology (underModule e M c)) - b.1 ∈ _
    rw [fst_inl, hxb, sub_self]
    exact zero_mem _
  · obtain ⟨w, -, hdw⟩ := ha
    exact (c.right.generators.classZero_eq_zero_iff a.2.1).1
      ((fst_inl (underModule e M c) _).symm.trans (hdw.symm.trans rfl))

/-- The maps to the apex and the discrete corner have retractions on `H₀` with nilpotent
kernels. -/
theorem exists_retraction_familyUnit (l : WithInitial WalkingCospan)
    (hl : l = WithInitial.star ∨ l = WithInitial.of WalkingCospan.right) (c : Under S₀) :
    ∃ π : (((Q.family e m).flip.obj l).obj c).homologyZero →+* c.right.obj.homologyZero,
      π.comp (homologyZeroMap ((levelUnit (Q.familyUnit e m) l).app c)) = RingHom.id _ ∧
        IsNilpotent (RingHom.ker π) := by
  rcases hl with rfl | rfl
  · exact exists_retraction_splitUnit_star e M m c
  · let r := RingEquiv.ofBijective _ (Q.bijective_familyUnit_right e m c)
    exact ⟨r.symm.toRingHom, RingHom.ext fun x => r.symm_apply_apply x,
      isNilpotent_ker_of_injective _ r.symm.injective⟩

/-- The algebra classes send base changes of split extensions to pushouts. -/
theorem isPushout_shiftZeroClass_of_isSemilinearBaseChange {T T' N N' : Type u} [CommRing T]
    [Algebra k T] [CommRing T'] [Algebra k T'] [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] [AddCommGroup N'] [Module k N']
    [Module T' N'] [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] [IsScalarTower k T' N']
    (φ : T →ₐ[k] T') (ν : N →+ N') (hν : ∀ t x, ν (t • x) = φ t • ν x)
    (hbc : (semilinearOf φ ν hν).IsSemilinearBaseChange) (j : ℤ) :
    IsPushout (CommRingCat.ofHom (shiftZeroClass k T N j)) (CommRingCat.ofHom φ.toRingHom)
      (zeroRingMap (shiftNat φ ν hν j)) (CommRingCat.ofHom (shiftZeroClass k T' N' j)) := by
  by_cases hj : j = 0
  · exact isPushout_shiftZeroClass φ ν hν hbc hj
  · have h : ∀ (A P : Type u) [CommRing A] [Algebra k A] [AddCommGroup P] [Module k P] [Module A P]
        [Module Aᵐᵒᵖ P] [IsCentralScalar A P] [IsScalarTower k A P],
        IsIso (CommRingCat.ofHom (shiftZeroClass k A P j)) := fun A P _ _ _ _ _ _ _ _ =>
      (RingEquiv.ofBijective (shiftZeroClass k A P j)
        (bijective_shiftZeroClass hj)).toCommRingCatIso.isIso_hom
    exact @IsPushout.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (h T N) (h T' N')
      ⟨CommRingCat.hom_ext (RingHom.ext fun t => shiftZeroClass_natural j φ ν hν t)⟩

/-- Pushouts on the rings of the extended algebras give those on `H₀`. -/
private theorem isPushout_zeroRingMap_underRing {N : Type u} [AddCommGroup N] [Module R' N]
    {c c' : Under S₀} (f : c ⟶ c')
    (u : c.right.obj ⟶ squareZeroShift k (underRing ψ e c) (underCorner ψ e N c) m)
    (u' : c'.right.obj ⟶ squareZeroShift k (underRing ψ e c') (underCorner ψ e N c') m)
    (hu : ∀ r, homologyZeroMap u (zeroClassEquiv c.right.obj r) =
      shiftZeroClass k (underRing ψ e c) (underCorner ψ e N c) m
        (ExtendedRing.inl (underZeroMap e c) ψ r))
    (hu' : ∀ r, homologyZeroMap u' (zeroClassEquiv c'.right.obj r) =
      shiftZeroClass k (underRing ψ e c') (underCorner ψ e N c') m
        (ExtendedRing.inl (underZeroMap e c') ψ r)) :
    IsPushout (zeroRingMap u) (zeroRingMap f.right.hom)
      (zeroRingMap (shiftNat (underRingMap ψ e f) (underCornerMap ψ e N f)
        (ExtendedModule.map_smul _ _) (m : ℤ)))
      (zeroRingMap u') := by
  let i : CommRingCat.of c.right.obj.zeroHomology ≅ zeroRing c.right.obj :=
    (zeroClassEquiv c.right.obj).toCommRingCatIso
  let i' : CommRingCat.of c'.right.obj.zeroHomology ≅ zeroRing c'.right.obj :=
    (zeroClassEquiv c'.right.obj).toCommRingCatIso
  have h := (ExtendedRing.isPushout_map (ψ := ψ) _
    (zeroHomologyMap_comp_underZeroMap (e := e) f)).paste_horiz
      (isPushout_shiftZeroClass_of_isSemilinearBaseChange (underRingMap ψ e f)
        (underCornerMap ψ e N f) (ExtendedModule.map_smul _ _)
        (ExtendedModule.isSemilinearBaseChange_map _ _) (m : ℤ))
  refine h.of_iso i (Iso.refl _) i' (Iso.refl _) ?_ ?_ ?_ ?_
  · exact CommRingCat.hom_ext (RingHom.ext fun r => (hu r).symm)
  · exact CommRingCat.hom_ext (RingHom.ext fun r => zeroClassEquiv_zeroHomologyMap f.right.hom r)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact CommRingCat.hom_ext (RingHom.ext fun r => (hu' r).symm)

/-- **Flat maps give pushouts on `H₀` at every level.** -/
theorem isPushout_familyUnit (l : WithInitial WalkingCospan) {c c' : Under S₀} (f : c ⟶ c') :
    IsPushout (zeroRingMap ((levelUnit (Q.familyUnit e m) l).app c)) (zeroRingMap f.right.hom)
      (zeroRingMap (((Q.family e m).flip.obj l).map f))
      (zeroRingMap ((levelUnit (Q.familyUnit e m) l).app c')) := by
  match l with
  | WithInitial.star => exact isPushout_splitUnit e M m WithInitial.star f
  | WithInitial.of WalkingCospan.right =>
    exact CellExtension.isPushout_zeroRingMap_of_bijective
      ((levelUnit (Q.familyUnit e m) (WithInitial.of WalkingCospan.right)).naturality f).symm
      (Q.bijective_familyUnit_right e m c)
      (Q.bijective_familyUnit_right e m c')
  | WithInitial.of WalkingCospan.left =>
    exact isPushout_zeroRingMap_underRing (N := M₁) e m f _ _
      (Q.homologyZeroMap_familyUnit_left e m c) (Q.homologyZeroMap_familyUnit_left e m c')
  | WithInitial.of WalkingCospan.one =>
    exact isPushout_zeroRingMap_underRing (N := M₀) e m f _ _
      (Q.homologyZeroMap_familyUnit_one e m c) (Q.homologyZeroMap_familyUnit_one e m c')

/-- **The levels keep flat maps flat.** -/
theorem isFlatMap_family (l : WithInitial WalkingCospan) {c c' : Under S₀} (f : c ⟶ c')
    (hf : IsFlatMap f.right.hom) : IsFlatMap (((Q.family e m).flip.obj l).map f) := by
  have hg := flat_zeroHomologyMap hf.1
  have hr : (underRingMap ψ e f).toRingHom.Flat :=
    MorphismProperty.of_isPushout (P := CommRingCat.flat)
      (ExtendedRing.isPushout_map (ψ := ψ) _ (zeroHomologyMap_comp_underZeroMap (e := e) f)) hg
  match l with
  | WithInitial.star => exact isFlatMap_underShiftNat e M f hf m
  | WithInitial.of WalkingCospan.left =>
    exact isFlatMap_shiftNat _ _ _ hr (ExtendedModule.isSemilinearBaseChange_map _ _)
  | WithInitial.of WalkingCospan.one =>
    exact isFlatMap_shiftNat _ _ _ hr (ExtendedModule.isSemilinearBaseChange_map _ _)
  | WithInitial.of WalkingCospan.right =>
    have hs : ∀ c : Under S₀, ∀ q ≠ 0,
        Subsingleton ((CommDGAlgCat.ofAlgebra k c.right.obj.zeroHomology).homologyModule q) :=
      fun c q hq => subsingleton_homologyModule fun _ hx => eq_zero_of_mem_degreeZeroDeg hq hx
    refine isFlatMap_of_subsingleton _ ?_ (hs c) (hs c')
    let η := levelUnit (Q.familyUnit e m) (WithInitial.of WalkingCospan.right)
    let eR := RingEquiv.ofBijective _ (Q.bijective_familyUnit_right e m c)
    let eS := RingEquiv.ofBijective _ (Q.bijective_familyUnit_right e m c')
    let F := ((Q.family e m).flip.obj (WithInitial.of WalkingCospan.right)).map f
    have hw : ∀ r, eS (homologyZeroMap f.right.hom r) = homologyZeroMap F (eR r) :=
      fun r => DFunLike.congr_fun ((homologyZeroMap_comp f.right.hom (η.app c')).symm.trans
        ((congrArg homologyZeroMap (η.naturality f)).trans (homologyZeroMap_comp (η.app c) _))) r
    rw [show homologyZeroMap F =
        eS.toRingHom.comp ((homologyZeroMap f.right.hom).comp eR.symm.toRingHom) from
      RingHom.ext fun r => ((hw (eR.symm r)).trans (congrArg _ (eR.apply_symm_apply r))).symm]
    exact RingHom.Flat.respectsIso.1 _ eS (RingHom.Flat.respectsIso.2 _ eR.symm hf.1)

end SplitSemilinearSequence

end LanglandsSpectral

end
