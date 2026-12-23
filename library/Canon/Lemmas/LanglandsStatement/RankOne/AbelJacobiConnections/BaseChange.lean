import Canon.Lemmas.ClassicalLanglands.Connection.FrameConnection
import Canon.Lemmas.ClassicalLanglands.Connection.UnitConnection
import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.ChainRule

/-!
# Base change of connections along a factor

Let `g : T' ⟶ T` and let `N'` be the pullback of an invertible module `N` along
`1 × g : X × T' ⟶ X × T`. A connection along `X` on `N` has exactly one pullback to `N'`: the
connection making the adjunction map horizontal.

## Main results

* `ClassicalLanglands.functionAct_baseChange`: the connections on functions are compatible.
* `ClassicalLanglands.existsUnique_baseChangeConnection`: existence and uniqueness.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X T T' : Over (Spec (CommRingCat.of k))} (g : T' ⟶ T)

/-- An open over `U` has its preimage over `U`. -/
theorem le_preimage_fst_of_le {U : X.left.Opens} {W : (X ⊗ T).left.Opens}
    {V : (X ⊗ T').left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U) (hV : V ≤ (X ◁ g).left ⁻¹ᵁ W) :
    V ≤ (fst X T').left ⁻¹ᵁ U := fun z hz => by
  have h' : ((X ◁ g) ≫ fst X T).left z ∈ U := h (hV hz)
  rwa [whiskerLeft_fst] at h'

variable (C₀ : ConnectionAlong (fst X T) (snd X T) (Scheme.Modules.structureModule (X ⊗ T).left))
  (C₀' : ConnectionAlong (fst X T') (snd X T')
    (Scheme.Modules.structureModule (X ⊗ T').left))

/-- The two ways of differentiating a pulled back function. -/
def baseDefect {U : X.left.Opens} (P : vectorFields X U) {W : (X ⊗ T).left.Opens}
    {V : (X ⊗ T').left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U) (hV : V ≤ (X ◁ g).left ⁻¹ᵁ W) :
    Γ((X ⊗ T).left, W) →+ Γ((X ⊗ T').left, V) :=
  AddMonoidHom.comp (functionAct C₀' (le_preimage_fst_of_le g h hV) P)
      (pullSection (X ◁ g) hV).toAddMonoidHom -
    (pullSection (X ◁ g) hV).toAddMonoidHom.comp (functionAct C₀ h P)

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Its values. -/
theorem baseDefect_apply {U : X.left.Opens} (P : vectorFields X U) {W : (X ⊗ T).left.Opens}
    {V : (X ⊗ T').left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U) (hV : V ≤ (X ◁ g).left ⁻¹ᵁ W)
    (r : Γ((X ⊗ T).left, W)) :
    baseDefect g C₀ C₀' P h hV r =
      functionAct C₀' (le_preimage_fst_of_le g h hV) P (pullSection (X ◁ g) hV r) -
        pullSection (X ◁ g) hV (functionAct C₀ h P r) :=
  rfl

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- It commutes with restriction. -/
theorem res_baseDefect {U : X.left.Opens} (P : vectorFields X U) {W W₁ : (X ⊗ T).left.Opens}
    {V V₁ : (X ⊗ T').left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U)
    (hV : V ≤ (X ◁ g).left ⁻¹ᵁ W) (hV₁ : V₁ ≤ (X ◁ g).left ⁻¹ᵁ W₁) (l : V₁ ≤ V) (m : W₁ ≤ W)
    (r : Γ((X ⊗ T).left, W)) :
    (X ⊗ T').left.presheaf.map (homOfLE l).op (baseDefect g C₀ C₀' P h hV r) =
      baseDefect g C₀ C₀' P (m.trans h) hV₁ ((X ⊗ T).left.presheaf.map (homOfLE m).op r) := by
  have hp : ∀ x : Γ((X ⊗ T).left, W),
      (X ⊗ T').left.presheaf.map (homOfLE l).op (pullSection (X ◁ g) hV x) =
      pullSection (X ◁ g) hV₁ ((X ⊗ T).left.presheaf.map (homOfLE m).op x) := fun x =>
    (InvariantFrame.map_pullSection (X ◁ g) hV l x).trans
      (InvariantFrame.pullSection_restrictSections (X ◁ g) m hV₁ x).symm
  rw [baseDefect_apply, baseDefect_apply, map_sub]
  exact congrArg₂ (· - ·) ((C₀'.act_map _ l P _).trans (congrArg (C₀'.act _ P) (hp r)))
    ((hp _).trans (congrArg (pullSection (X ◁ g) hV₁) (C₀.act_map h m P r)))

variable (hleibniz : ∀ (U : X.left.Opens) (W : (X ⊗ T).left.Opens)
    (h : W ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T).left, W)),
    functionAct C₀ h P (r * r') = functionAct C₀ h P r * r' + r * functionAct C₀ h P r')
  (hleibniz' : ∀ (U : X.left.Opens) (W : (X ⊗ T').left.Opens)
    (h : W ≤ (fst X T').left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T').left, W)),
    functionAct C₀' h P (r * r') = functionAct C₀' h P r * r' + r * functionAct C₀' h P r')
  (hone : ∀ (U : X.left.Opens) (W : (X ⊗ T).left.Opens) (h : W ≤ (fst X T).left ⁻¹ᵁ U)
    (P : vectorFields X U), functionAct C₀ h P 1 = 0)
  (hone' : ∀ (U : X.left.Opens) (W : (X ⊗ T').left.Opens) (h : W ≤ (fst X T').left ⁻¹ᵁ U)
    (P : vectorFields X U), functionAct C₀' h P 1 = 0)

/-- The identity behind the product rule. -/
private theorem derivation_baseDefect {R : Type u} [CommRing R] (a a' u u' v v' : R) :
    u * a' + a * u' - (v * a' + a * v') = a * (u' - v') + a' * (u - v) := by
  ring

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hleibniz hleibniz' in
/-- It is a derivation. -/
theorem baseDefect_mul {U : X.left.Opens} (P : vectorFields X U) {W : (X ⊗ T).left.Opens}
    {V : (X ⊗ T').left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U) (hV : V ≤ (X ◁ g).left ⁻¹ᵁ W)
    (r r' : Γ((X ⊗ T).left, W)) :
    baseDefect g C₀ C₀' P h hV (r * r') =
      pullSection (X ◁ g) hV r * baseDefect g C₀ C₀' P h hV r' +
        pullSection (X ◁ g) hV r' * baseDefect g C₀ C₀' P h hV r := by
  let hU := le_preimage_fst_of_le g h hV
  let u := pullSection (X ◁ g) hV
  have e₁ : functionAct C₀' hU P (u (r * r')) =
      functionAct C₀' hU P (u r) * u r' + u r * functionAct C₀' hU P (u r') :=
    (congrArg (functionAct C₀' hU P) (_root_.map_mul u r r')).trans
      (hleibniz' U V hU P (u r) (u r'))
  have e₂ : u (functionAct C₀ h P (r * r')) =
      u (functionAct C₀ h P r) * u r' + u r * u (functionAct C₀ h P r') :=
    (congrArg u (hleibniz U W h P r r')).trans ((map_add u _ _).trans
      (congrArg₂ (· + ·) (_root_.map_mul u _ _) (_root_.map_mul u _ _)))
  exact (congrArg₂ (· - ·) e₁ e₂).trans
    (derivation_baseDefect (R := Γ((X ⊗ T').left, V)) _ _ _ _ _ _)

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hone hone' in
/-- It vanishes on the functions of `X`. -/
theorem baseDefect_fst {U U' : X.left.Opens} (P : vectorFields X U) {W : (X ⊗ T).left.Opens}
    {V : (X ⊗ T').left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U) (hV : V ≤ (X ◁ g).left ⁻¹ᵁ W)
    (hW : W ≤ (fst X T).left ⁻¹ᵁ U') (a : Γ(X.left, U')) :
    baseDefect g C₀ C₀' P h hV (pullSection (fst X T) hW a) = 0 := by
  let P₁ := restrictVectorField (inf_le_left : U ⊓ U' ≤ U) P
  let a₁ := restrictSections X (inf_le_right : U ⊓ U' ≤ U') a
  have h₁ : W ≤ (fst X T).left ⁻¹ᵁ (U ⊓ U') := fun z hz => ⟨h hz, hW hz⟩
  have h₁' := le_preimage_fst_of_le g h₁ hV
  have key : ∀ {S : Over (Spec (CommRingCat.of k))}
      (D : ConnectionAlong (fst X S) (snd X S) (Scheme.Modules.structureModule (X ⊗ S).left))
      (_ : ∀ (U : X.left.Opens) (W : (X ⊗ S).left.Opens) (h : W ≤ (fst X S).left ⁻¹ᵁ U)
        (P : vectorFields X U), functionAct D h P 1 = 0) {W : (X ⊗ S).left.Opens}
      (hu : W ≤ (fst X S).left ⁻¹ᵁ U) (hu₁ : W ≤ (fst X S).left ⁻¹ᵁ (U ⊓ U')),
      functionAct D hu P (pullSection (fst X S) hu₁ a₁) =
        pullSection (fst X S) hu₁ (vectorFieldApply P₁ a₁) := fun {S} D hD {W} hu hu₁ => by
    have e₁ : functionAct D hu P (pullSection (fst X S) hu₁ a₁ * 1) =
        functionAct D hu₁ P₁ (pullSection (fst X S) hu₁ a₁ * 1) :=
      (D.act_restrict inf_le_left hu₁ P _).symm
    rw [functionAct_pullSection_mul D hu₁ a₁ P₁ 1, hD, mul_zero, add_zero, _root_.mul_one,
      _root_.mul_one] at e₁
    exact e₁
  have hpull : ∀ c : Γ(X.left, U ⊓ U'), pullSection (X ◁ g) hV (pullSection (fst X T) h₁ c) =
      pullSection (fst X T') h₁' c :=
    pullSection_comp (X ◁ g) (fst X T) (whiskerLeft_fst X g) h₁ hV h₁'
  rw [show pullSection (fst X T) hW a = pullSection (fst X T) h₁ a₁ from
      (InvariantFrame.pullSection_restrictSections (fst X T) inf_le_right h₁ a).symm,
    baseDefect_apply, hpull, key C₀' hone', key C₀ hone h h₁, hpull, sub_self]

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hone hone' in
/-- It vanishes on the functions of `T`. -/
theorem baseDefect_snd {U : X.left.Opens} {R : T.left.Opens} (P : vectorFields X U)
    {W : (X ⊗ T).left.Opens} {V : (X ⊗ T').left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U)
    (hV : V ≤ (X ◁ g).left ⁻¹ᵁ W) (hW : W ≤ (snd X T).left ⁻¹ᵁ R) (a : Γ(T.left, R)) :
    baseDefect g C₀ C₀' P h hV (pullSection (snd X T) hW a) = 0 := by
  have hR : V ≤ (snd X T').left ⁻¹ᵁ (g.left ⁻¹ᵁ R) := fun z hz => by
    have h' : ((X ◁ g) ≫ snd X T).left z ∈ R := hW (hV hz)
    rwa [whiskerLeft_snd] at h'
  have hpull : pullSection (X ◁ g) hV (pullSection (snd X T) hW a) =
      pullSection (snd X T') hR (pullSection g (le_refl (g.left ⁻¹ᵁ R)) a) :=
    (pullSection_comp (X ◁ g) (snd X T) (whiskerLeft_snd X g) hW hV hR a).trans
      (pullSection_comp (snd X T') g rfl le_rfl hR _ a).symm
  have e₁ := functionAct_const_mul C₀ h hW a P 1
  have e₂ := functionAct_const_mul C₀' (le_preimage_fst_of_le g h hV) hR
    (pullSection g (le_refl (g.left ⁻¹ᵁ R)) a) P 1
  rw [hone, mul_zero, _root_.mul_one] at e₁
  rw [hone', mul_zero, _root_.mul_one] at e₂
  rw [baseDefect_apply, hpull, e₁, e₂, map_zero, sub_self]

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hone hone' hleibniz hleibniz' in
/-- **The connections on functions commute with base change.** -/
theorem functionAct_baseChange {U : X.left.Opens} (P : vectorFields X U)
    {W : (X ⊗ T).left.Opens} {V : (X ⊗ T').left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U)
    (hV : V ≤ (X ◁ g).left ⁻¹ᵁ W) (r : Γ((X ⊗ T).left, W)) :
    functionAct C₀' (le_preimage_fst_of_le g h hV) P (pullSection (X ◁ g) hV r) =
      pullSection (X ◁ g) hV (functionAct C₀ h P r) := by
  rw [← sub_eq_zero, ← baseDefect_apply g C₀ C₀' P h hV r]
  let V₀ : (X ⊗ T').left.Opens := (fst X T').left ⁻¹ᵁ U
  let F : (V₀ : Scheme) ⟶ (X ⊗ T).left := V₀.ι ≫ (X ◁ g).left
  let O : (X ⊗ T).left.Opens := (fst X T).left ⁻¹ᵁ U
  have hO : ∀ z, z ∈ V₀ → (X ◁ g).left z ∈ O := fun z hz => by
    change ((X ◁ g) ≫ fst X T).left z ∈ U
    rw [whiskerLeft_fst]
    exact hz
  have hw : ∀ W' : (X ⊗ T).left.Opens, V₀.ι ''ᵁ (F ⁻¹ᵁ W') ≤ (X ◁ g).left ⁻¹ᵁ (W' ⊓ O) :=
    fun W' z ⟨y, hy, e⟩ => e ▸ ⟨hy, hO _ y.2⟩
  let δ := fun W' : (X ⊗ T).left.Opens => (baseDefect g C₀ C₀' P inf_le_right (hw W')).comp
    ((X ⊗ T).left.presheaf.map (homOfLE (inf_le_left : W' ⊓ O ≤ W')).op).hom.toAddMonoidHom
  have hzero := eq_zero_of_derivation_factors F δ
    (fun {W' W''} m r => by
      refine (res_baseDefect g C₀ C₀' P inf_le_right (hw W') (hw W'')
        (V₀.ι.image_mono (F.preimage_mono m)) (inf_le_inf_right O m) _).trans ?_
      refine congrArg (baseDefect g C₀ C₀' P _ _) ?_
      exact (restrictSections_restrictSections (X ⊗ T) _ _ r).trans
        (restrictSections_restrictSections (X ⊗ T) _ _ r).symm)
    (fun W' r r' => by
      have happ : ∀ x, F.app W' x = pullSection (X ◁ g) (hw W')
          ((X ⊗ T).left.presheaf.map (homOfLE (inf_le_left : W' ⊓ O ≤ W')).op x) := fun x => by
        refine Eq.trans ?_ (InvariantFrame.pullSection_restrictSections (X ◁ g) inf_le_left
          (hw W') x).symm
        rw [Scheme.Hom.comp_app, Scheme.Opens.ι_app]
        rfl
      rw [happ, happ]
      exact (congrArg (baseDefect g C₀ C₀' P _ _)
        (_root_.map_mul (restrictSections (X ⊗ T) (inf_le_left : W' ⊓ O ≤ W')) r r')).trans
        (baseDefect_mul g C₀ C₀' hleibniz hleibniz' P inf_le_right (hw W') _ _))
    (fun {U' W'} h' a => (congrArg (baseDefect g C₀ C₀' P _ _)
      (InvariantFrame.map_pullSection (fst X T) h' inf_le_left a)).trans
      (baseDefect_fst g C₀ C₀' hone hone' P _ _ _ a))
    (fun {R W'} h' a => (congrArg (baseDefect g C₀ C₀' P _ _)
      (InvariantFrame.map_pullSection (snd X T) h' inf_le_left a)).trans
      (baseDefect_snd g C₀ C₀' hone hone' P _ _ _ a)) W r
  have hV₁ : V ≤ V₀.ι ''ᵁ (F ⁻¹ᵁ W) := fun z hz =>
    ⟨⟨z, le_preimage_fst_of_le g h hV hz⟩, hV hz, rfl⟩
  have e := res_baseDefect g C₀ C₀' P inf_le_right (hw W) hV hV₁ (le_inf le_rfl h)
    ((X ⊗ T).left.presheaf.map (homOfLE (inf_le_left : W ⊓ O ≤ W)).op r)
  rw [show baseDefect g C₀ C₀' P inf_le_right (hw W)
    ((X ⊗ T).left.presheaf.map (homOfLE (inf_le_left : W ⊓ O ≤ W)).op r) = 0 from hzero,
    map_zero] at e
  refine Eq.trans ?_ e.symm
  exact congrArg (baseDefect g C₀ C₀' P h hV) ((restrictSections_self (X ⊗ T) W r).symm.trans
    (restrictSections_restrictSections (X ⊗ T) _ _ r).symm)

/-- The identity behind the curvature of a connection in a generator. -/
private theorem lie_cancel {R : Type u} [CommRing R] (u v x y : R) :
    u + x * y - (v + y * x) = u - v := by
  ring

/-- The rule for a change of generator after a map of rings. -/
private theorem map_change {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
    {x r d y : R} {d' x' y' : R'} (h : x * r = d + r * y) (hd : φ d = d') (hx : φ x = x')
    (hy : φ y = y') : x' * φ r = d' + φ r * y' := by
  rw [← hd, ← hx, ← hy, ← map_mul, ← map_mul, ← map_add, h]

/-- The curvature rule after a map of rings. -/
private theorem map_lie {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
    {x p q : R} {p' q' : R'} (h : x = p - q) (hp : φ p = p') (hq : φ q = q') :
    φ x = p' - q' := by
  rw [h, map_sub, hp, hq]

/-- A pulled back derivative of a multiple of a generator. -/
private theorem map_leibniz {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
    {d t y : R} {d' y' : R'} (hd : φ d = d') (hy : φ y = y') :
    φ (d + t * y) = d' + φ t * y' := by
  rw [map_add, map_mul, hd, hy]

section coefficients

variable {N : (X ⊗ T).left.Modules}

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- The form of a connection in a generator. -/
theorem exists_generatorForm {U₀ : (X ⊗ T).left.Opens} {e : Γ(N, U₀)} (he : IsGenerator N e)
    (C : ConnectionAlong (fst X T) (snd X T) N) (U : X.left.Opens) :
    ∃ a : vectorFields X U →+ Γ((X ⊗ T).left, U₀ ⊓ (fst X T).left ⁻¹ᵁ U),
      ∀ (P : vectorFields X U) {V : (X ⊗ T).left.Opens} (h : V ≤ (fst X T).left ⁻¹ᵁ U)
        (hi : V ≤ U₀), C.act h P (N.res hi e) =
          (X ⊗ T).left.presheaf.map (homOfLE (le_inf hi h)).op (a P) • N.res hi e := by
  choose a ha using fun P : vectorFields X U =>
    (he (U₀ ⊓ (fst X T).left ⁻¹ᵁ U) inf_le_left).2 (C.act inf_le_right P (N.res inf_le_left e))
  refine ⟨AddMonoidHom.mk' a fun P Q => (he _ inf_le_left).1 ?_, fun P V h hi => ?_⟩
  · exact (ha (P + Q)).trans (((DFunLike.congr_fun (map_add (C.act inf_le_right) P Q) _).trans
      (congrArg₂ (· + ·) (ha P).symm (ha Q).symm)).trans (add_smul _ _ _).symm)
  · refine (congrArg (C.act h P) (res_res
      (inf_le_left : U₀ ⊓ (fst X T).left ⁻¹ᵁ U ≤ U₀) (le_inf hi h) e)).symm.trans ?_
    refine (C.act_map inf_le_right (le_inf hi h) P _).symm.trans ?_
    refine (congrArg (restrictModuleSection N (le_inf hi h)) (ha P).symm).trans ?_
    exact (res_smul (le_inf hi h) _ _).trans (congrArg (_ • ·) (res_res _ _ e))

variable {U₀ : (X ⊗ T).left.Opens} {e : Γ(N, U₀)} (he : IsGenerator N e)
  (C : ConnectionAlong (fst X T) (snd X T) N)
  (C₀ : ConnectionAlong (fst X T) (snd X T) (Scheme.Modules.structureModule (X ⊗ T).left))
  (a : ∀ U : X.left.Opens, vectorFields X U →+ Γ((X ⊗ T).left, U₀ ⊓ (fst X T).left ⁻¹ᵁ U))
  (ha : ∀ (U : X.left.Opens) (P : vectorFields X U) {V : (X ⊗ T).left.Opens}
    (h : V ≤ (fst X T).left ⁻¹ᵁ U) (hi : V ≤ U₀), C.act h P (N.res hi e) =
      restrictSections (X ⊗ T) (le_inf hi h) (a U P) • N.res hi e)
  (huniv : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens) (h : V ≤ (fst X T).left ⁻¹ᵁ U)
    (P : vectorFields X U) (r : Γ((X ⊗ T).left, V)) (s : Γ(N, V)),
    C.act h P (r • s) = functionAct C₀ h P r • s + r • C.act h P s)

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include ha in
/-- The action on the generator itself. -/
theorem act_generator (U : X.left.Opens) (P : vectorFields X U) :
    C.act inf_le_right P (N.res inf_le_left e) = a U P • N.res inf_le_left e :=
  (ha U P inf_le_right inf_le_left).trans (congrArg (· • N.res inf_le_left e)
    (restrictSections_self (X ⊗ T) _ (a U P)))

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include ha huniv in
/-- The action on a multiple of the generator. -/
theorem act_smul_generator {U : X.left.Opens} {W : (X ⊗ T).left.Opens}
    (h : W ≤ (fst X T).left ⁻¹ᵁ U) (hW : W ≤ U₀) (P : vectorFields X U)
    (t : Γ((X ⊗ T).left, W)) : C.act h P (t • N.res hW e) = (functionAct C₀ h P t +
      t * restrictSections (X ⊗ T) (le_inf hW h) (a U P)) • N.res hW e :=
  (huniv U W h P t _).trans ((congrArg (fun y => functionAct C₀ h P t • N.res hW e + t • y)
    (ha U P h hW)).trans ((congrArg (functionAct C₀ h P t • N.res hW e + ·) (smul_smul t _ _)).trans
      (add_smul _ _ _).symm))

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include he ha in
/-- The form commutes with restriction of vector fields. -/
theorem generatorForm_restrict {U U' : X.left.Opens} (hU : U' ≤ U) (P : vectorFields X U) :
    a U' (restrictVectorField hU P) = restrictSections (X ⊗ T)
      (inf_le_inf_left U₀ ((fst X T).left.preimage_mono hU)) (a U P) :=
  (he _ inf_le_left).1 <| (act_generator C a ha U' (restrictVectorField hU P)).symm.trans
    ((C.act_restrict hU inf_le_right P _).trans (ha U P _ inf_le_left))

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include he ha in
/-- The form is linear over the functions of `X`. -/
theorem generatorForm_smul {U : X.left.Opens} (c : Γ(X.left, U)) (P : vectorFields X U) :
    a U (c • P) = pullSection (fst X T) inf_le_right c * a U P :=
  (he _ inf_le_left).1 <| (act_generator C a ha U (c • P)).symm.trans
    ((C.act_smul inf_le_right c P _).trans
      ((congrArg (pullSection (fst X T) inf_le_right c • ·) (act_generator C a ha U P)).trans
        (smul_smul _ _ _)))

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include he ha huniv in
/-- The form is closed. -/
theorem generatorForm_lie {U : X.left.Opens} (P Q : vectorFields X U) :
    a U ⁅P, Q⁆ = functionAct C₀ inf_le_right P (a U Q) - functionAct C₀ inf_le_right Q (a U P) := by
  have h₂ : ∀ R S : vectorFields X U,
      C.act inf_le_right R (C.act inf_le_right S (N.res inf_le_left e)) =
        (functionAct C₀ inf_le_right R (a U S) + a U S * a U R) • N.res inf_le_left e := fun R S =>
    (congrArg (C.act inf_le_right R) (act_generator C a ha U S)).trans
      ((act_smul_generator C C₀ a ha huniv inf_le_right inf_le_left R (a U S)).trans
        (congrArg (fun z => (functionAct C₀ inf_le_right R (a U S) + a U S * z) •
          N.res inf_le_left e) (restrictSections_self (X ⊗ T) _ (a U R))))
  exact (he _ inf_le_left).1 <| (act_generator C a ha U ⁅P, Q⁆).symm.trans
    ((C.act_lie inf_le_right P Q _).trans ((congrArg₂ (· - ·) (h₂ P Q) (h₂ Q P)).trans
      ((sub_smul _ _ _).symm.trans (congrArg (· • N.res inf_le_left e) (lie_cancel
        (R := Γ((X ⊗ T).left, U₀ ⊓ (fst X T).left ⁻¹ᵁ U)) _ _ _ _)))))

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include he ha huniv in
/-- The rule for a change of generator. -/
theorem generatorForm_change {U : X.left.Opens} {W U₁ : (X ⊗ T).left.Opens} {e₁ : Γ(N, U₁)}
    (a₁ : ∀ U : X.left.Opens, vectorFields X U →+ Γ((X ⊗ T).left, U₁ ⊓ (fst X T).left ⁻¹ᵁ U))
    (ha₁ : ∀ (U : X.left.Opens) (P : vectorFields X U) {V : (X ⊗ T).left.Opens}
      (h : V ≤ (fst X T).left ⁻¹ᵁ U) (hi : V ≤ U₁), C.act h P (N.res hi e₁) =
        restrictSections (X ⊗ T) (le_inf hi h) (a₁ U P) • N.res hi e₁)
    (h : W ≤ (fst X T).left ⁻¹ᵁ U) (hW : W ≤ U₀) (hW₁ : W ≤ U₁) (r : Γ((X ⊗ T).left, W))
    (hr : r • N.res hW e = N.res hW₁ e₁) (P : vectorFields X U) :
    restrictSections (X ⊗ T) (le_inf hW₁ h) (a₁ U P) * r =
      functionAct C₀ h P r + r * restrictSections (X ⊗ T) (le_inf hW h) (a U P) :=
  (he W hW).1 <| Eq.trans
    ((mul_smul _ _ _).trans ((congrArg (restrictSections (X ⊗ T) (le_inf hW₁ h) (a₁ U P) • ·)
      hr).trans ((ha₁ U P h hW₁).symm.trans (congrArg (C.act h P) hr.symm))))
    (act_smul_generator C C₀ a ha huniv h hW P r)

end coefficients

variable {N : (X ⊗ T).left.Modules} {N' : (X ⊗ T').left.Modules}
  (χ : N ⟶ (Scheme.Modules.pushforward (X ◁ g).left).obj N')

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- A base change is unique. -/
theorem eq_of_isHorizontal_baseChange (hN : N.IsInvertible)
    [IsIso (((pullbackPushforwardAdjunction (X ◁ g).left).homEquiv N N').symm χ)]
    {C : ConnectionAlong (fst X T) (snd X T) N}
    {C' C'' : ConnectionAlong (fst X T') (snd X T') N'}
    (h' : IsHorizontal C C' (X ◁ g) (whiskerLeft_fst X g) χ)
    (h'' : IsHorizontal C C'' (X ◁ g) (whiskerLeft_fst X g) χ) : C' = C'' := by
  obtain ⟨C₀', -, huniv'⟩ := exists_connectionAlong_unit X T'
  choose U₀ hxU e he using fun x => hN.exists_isGenerator (X := (X ⊗ T).left) x
  refine ConnectionAlong.eq_of_act ?_
  funext U V hV
  refine AddMonoidHom.ext fun P => AddMonoidHom.ext fun s => eq_of_res_eq_cover
    (fun x => (X ◁ g).left ⁻¹ᵁ U₀ x) (fun z => ⟨(X ◁ g).left z, hxU ((X ◁ g).left z)⟩)
    fun x V' l hx => ?_
  refine (C'.act_map hV l P s).trans (Eq.trans ?_ (C''.act_map hV l P s).symm)
  obtain ⟨r, hr⟩ := (isGenerator_app_of_adjoint_isIso (X ◁ g).left χ hN (he x) V' hx).2
    (restrictModuleSection N' l s)
  have hb : V' ≤ (X ◁ g).left ⁻¹ᵁ (U₀ x ⊓ (fst X T).left ⁻¹ᵁ U) := fun z hz => ⟨hx hz, by
    change ((X ◁ g) ≫ fst X T).left z ∈ U
    rw [whiskerLeft_fst]
    exact hV (l hz)⟩
  have hgen : ∀ D : ConnectionAlong (fst X T') (snd X T') N',
      IsHorizontal C D (X ◁ g) (whiskerLeft_fst X g) χ →
        D.act (l.trans hV) P (N'.res hx (pushApp (X ◁ g).left χ (U₀ x) (e x))) = N'.res hb
          (pushApp (X ◁ g).left χ _ (C.act inf_le_right P (N.res inf_le_left (e x)))) :=
      fun D hD => by
    refine Eq.trans ?_ (congrArg (N'.res hb) (hD.2 U _ inf_le_right P _)).symm
    refine Eq.trans ?_ (D.act_map _ hb P _).symm
    refine congrArg (D.act (l.trans hV) P) ?_
    exact ((congrArg (N'.res hb) (res_app_pushforward (X ◁ g).left χ _ (e x)).symm).trans
      (res_res _ _ _)).symm
  rw [← hr]
  refine (huniv' C' U V' _ P r _).trans (Eq.trans ?_ (huniv' C'' U V' _ P r _).symm)
  exact congrArg (fun y => _ + r • y) ((hgen C' h').trans (hgen C'' h'').symm)

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- **Base change of a connection.** -/
theorem existsUnique_baseChangeConnection (hN : N.IsInvertible)
    [IsIso (((pullbackPushforwardAdjunction (X ◁ g).left).homEquiv N N').symm χ)]
    (C : ConnectionAlong (fst X T) (snd X T) N) :
    ∃! C' : ConnectionAlong (fst X T') (snd X T') N',
      IsHorizontal C C' (X ◁ g) (whiskerLeft_fst X g) χ := by
  obtain ⟨C₀, hone, huniv⟩ := exists_connectionAlong_unit X T
  obtain ⟨C₀', hone', huniv'⟩ := exists_connectionAlong_unit X T'
  have hleibniz : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens)
      (h : V ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T).left, V)),
      functionAct C₀ h P (r * r') = functionAct C₀ h P r * r' + r * functionAct C₀ h P r' :=
    fun U V h P r r' => huniv C₀ U V h P r r'
  have hleibniz' : ∀ (U : X.left.Opens) (V : (X ⊗ T').left.Opens)
      (h : V ≤ (fst X T').left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T').left, V)),
      functionAct C₀' h P (r * r') = functionAct C₀' h P r * r' + r * functionAct C₀' h P r' :=
    fun U V h P r r' => huniv' C₀' U V h P r r'
  let G := (X ◁ g).left
  choose U₀ hxU e he using fun x => hN.exists_isGenerator (X := (X ⊗ T).left) x
  choose a ha using fun x U => exists_generatorForm (he x) C U
  let O : (X ⊗ T).left → (X ⊗ T').left.Opens := fun x => G ⁻¹ᵁ U₀ x
  have hO : ∀ z, ∃ x, z ∈ O x := fun z => ⟨G z, hxU (G z)⟩
  let e' : ∀ x, Γ(N', O x) := fun x => pushApp G χ (U₀ x) (e x)
  have he' : ∀ x, IsGenerator N' (e' x) := fun x =>
    isGenerator_app_of_adjoint_isIso G χ hN (he x)
  have hbox : ∀ x {U : X.left.Opens} {V : (X ⊗ T').left.Opens}
      (_ : V ≤ (fst X T').left ⁻¹ᵁ U) (_ : V ≤ O x),
      V ≤ G ⁻¹ᵁ (U₀ x ⊓ (fst X T).left ⁻¹ᵁ U) := fun x U V h hi z hz => ⟨hi hz, by
    change ((X ◁ g) ≫ fst X T).left z ∈ U
    rw [whiskerLeft_fst]
    exact h hz⟩
  let γ : ∀ x {U : X.left.Opens} {V : (X ⊗ T').left.Opens},
      V ≤ (fst X T').left ⁻¹ᵁ U → V ≤ O x → vectorFields X U →+ Γ((X ⊗ T').left, V) :=
    fun x {U V} h hi => (pullSection (X ◁ g) (hbox x h hi)).toAddMonoidHom.comp (a x U)
  have hpush : ∀ x {W : (X ⊗ T).left.Opens} (hW : W ≤ U₀ x) {V : (X ⊗ T').left.Opens}
      (hV : V ≤ G ⁻¹ᵁ W) (t : Γ((X ⊗ T).left, W)),
      N'.res hV (pushApp G χ W (t • N.res hW (e x))) =
        pullSection (X ◁ g) hV t • N'.res (hV.trans (G.preimage_mono hW)) (e' x) :=
    fun x {W} hW {V} hV t => by
    rw [app_smul_pushforward, res_smul, ← res_app_pushforward G χ hW, res_res]
    rfl
  have hu := fun (U : X.left.Opens) (V : (X ⊗ T).left.Opens) (h : V ≤ (fst X T).left ⁻¹ᵁ U)
    (P : vectorFields X U) (r : Γ((X ⊗ T).left, V)) (s : Γ(N, V)) => huniv C U V h P r s
  have hact := fun x {U : X.left.Opens} {W : (X ⊗ T).left.Opens}
    (h : W ≤ (fst X T).left ⁻¹ᵁ U) (hW : W ≤ U₀ x) (P : vectorFields X U) =>
      act_smul_generator C C₀ (a x) (fun U P {V} h hi => ha x U P h hi) hu h hW P
  obtain ⟨C', hC'⟩ := exists_connectionAlong_of_generators C₀' O hO e' he' γ
    (fun x {U V V'} h hi l P => InvariantFrame.map_pullSection (X ◁ g) (hbox x h hi) l _)
    (fun x {U U' V} hU h hi P => (congrArg (pullSection (X ◁ g) _)
      (generatorForm_restrict (he x) C (a x) (fun U P {V} h hi => ha x U P h hi) hU P)).trans
      (InvariantFrame.pullSection_restrictSections (X ◁ g) _ _ _))
    (fun x {U V} h hi c P => (congrArg (pullSection (X ◁ g) _)
      (generatorForm_smul (he x) C (a x) (fun U P {V} h hi => ha x U P h hi) c P)).trans
      ((_root_.map_mul _ _ _).trans (congrArg (· * _)
        (pullSection_comp (X ◁ g) (fst X T) (whiskerLeft_fst X g) _ _ h c))))
    (fun i j {U V} h hi hj r hr P => by
      let W := U₀ i ⊓ U₀ j ⊓ (fst X T).left ⁻¹ᵁ U
      have hWi : W ≤ U₀ i := inf_le_left.trans inf_le_left
      have hWj : W ≤ U₀ j := inf_le_left.trans inf_le_right
      obtain ⟨r₀, hr₀⟩ := (he i W hWi).2 (N.res hWj (e j))
      dsimp only at hr₀
      have hV : V ≤ G ⁻¹ᵁ W := fun z hz => ⟨⟨hi hz, hj hz⟩, (hbox i h hi hz).2⟩
      have h1 : N'.res hj (e' j) = pullSection (X ◁ g) hV r₀ • N'.res hi (e' i) := by
        rw [← hpush i hWi hV r₀, hr₀, ← res_app_pushforward G χ, res_res]
      obtain rfl : r = pullSection (X ◁ g) hV r₀ := (he' i V hi).1 (hr.symm.trans h1)
      have hrule := generatorForm_change (he i) C C₀ (a i) (fun U P {V} h hi => ha i U P h hi) hu
        (a j) (fun U P {V} h hi => ha j U P h hi) (W := W) inf_le_right hWi hWj r₀ hr₀ P
      exact map_change (pullSection (X ◁ g) hV) hrule
        (functionAct_baseChange g C₀ C₀' hleibniz hleibniz' hone hone' P inf_le_right hV r₀).symm
        (InvariantFrame.pullSection_restrictSections (X ◁ g) _ hV _)
        (InvariantFrame.pullSection_restrictSections (X ◁ g) _ hV _))
    (fun x {U V} h hi P Q => map_lie (pullSection (X ◁ g) (hbox x h hi))
      (generatorForm_lie (he x) C C₀ (a x) (fun U P {V} h hi => ha x U P h hi) hu P Q)
      (functionAct_baseChange g C₀ C₀' hleibniz hleibniz' hone hone' P inf_le_right _ _).symm
      (functionAct_baseChange g C₀ C₀' hleibniz hleibniz' hone hone' Q inf_le_right _ _).symm)
    hleibniz'
  have hhor : IsHorizontal C C' (X ◁ g) (whiskerLeft_fst X g) χ := by
    refine ⟨⟨g, whiskerLeft_snd X g⟩, fun U W hW P s => ?_⟩
    change pushApp G χ W (C.act hW P s) = C'.act _ P (pushApp G χ W s)
    refine eq_of_res_eq_cover O hO fun x V l hx => ?_
    let W₁ := W ⊓ U₀ x
    obtain ⟨t, ht⟩ := (he x W₁ inf_le_right).2 (N.res inf_le_left s)
    dsimp only at ht
    have hV : V ≤ G ⁻¹ᵁ W₁ := fun z hz => ⟨l hz, hx hz⟩
    have hres : ∀ u : Γ(N, W), N'.res l (pushApp G χ W u) =
        N'.res hV (pushApp G χ W₁ (N.res inf_le_left u)) := fun u => by
      rw [← res_app_pushforward G χ, res_res]
    refine Eq.trans ?_ (C'.act_map _ l P _).symm
    change N'.res l (pushApp G χ W (C.act hW P s)) = C'.act _ P (N'.res l (pushApp G χ W s))
    have hCs : N.res inf_le_left (C.act hW P s) = (functionAct C₀ (inf_le_left.trans hW) P t +
        t * restrictSections (X ⊗ T) (le_inf inf_le_right (inf_le_left.trans hW)) (a x U P)) •
          N.res inf_le_right (e x) :=
      ((C.act_map hW inf_le_left P s).trans (congrArg (C.act _ P) ht.symm)).trans
        (hact x (inf_le_left.trans hW) inf_le_right P t)
    refine ((hres _).trans ((congrArg (fun y => N'.res hV (pushApp G χ W₁ y)) hCs).trans
      (hpush x inf_le_right hV _))).trans ?_
    refine Eq.trans ?_ (congrArg (C'.act (le_preimage_fst_of_le g hW l) P) ((hres s).trans
      ((congrArg (fun y => N'.res hV (pushApp G χ W₁ y)) ht.symm).trans
        (hpush x inf_le_right hV t)))).symm
    refine Eq.trans ?_ (hC' x (le_preimage_fst_of_le g hW l) hx P _).symm
    exact congrArg (· • N'.res hx (e' x)) (map_leibniz (pullSection (X ◁ g) hV)
      (functionAct_baseChange g C₀ C₀' hleibniz hleibniz' hone hone' P _ hV t).symm
      (InvariantFrame.pullSection_restrictSections (X ◁ g) _ hV _))
  exact ⟨C', hhor, fun C'' h'' => eq_of_isHorizontal_baseChange g χ hN h'' hhor⟩

end ClassicalLanglands

end
