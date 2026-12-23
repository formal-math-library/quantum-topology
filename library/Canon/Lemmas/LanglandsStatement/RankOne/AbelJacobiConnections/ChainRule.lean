import Canon.Lemmas.ClassicalLanglands.Connection.FrameConnection
import Canon.Lemmas.ClassicalLanglands.Connection.UnitConnection
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.FrameCoefficients
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.LocalConnection

/-!
# The chain rule along a map into a group scheme

Let `f : X ⟶ G` and let `d` be the connection on the functions of `X × T` along `X`. The derivative
along a vector field `P` of a function pulled back along `f × 1` is the combination, by the
coefficients of `P`, of the pullbacks of its derivatives along the lifted frame of `G`.

## Main results

* `ClassicalLanglands.functionAct_pullSection`: the chain rule.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules


attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) {X : Over (Spec (CommRingCat.of k))} (f : X ⟶ G)
  {T : Over (Spec (CommRingCat.of k))}

/-- Pulling back along a composite is pulling back twice. -/
theorem pullSection_comp {A Y Z : Over (Spec (CommRingCat.of k))} (g : Z ⟶ Y) (p : Y ⟶ A)
    {p' : Z ⟶ A} (e : g ≫ p = p') {U : A.left.Opens} {V : Y.left.Opens} {V' : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (h' : V' ≤ g.left ⁻¹ᵁ V) (h'' : V' ≤ p'.left ⁻¹ᵁ U)
    (a : Γ(A.left, U)) :
    pullSection g h' (pullSection p h a) = pullSection p' h'' a := by
  subst e
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE g.left p.left U V V' h h') a

variable (C₀ : ConnectionAlong (fst X T) (snd X T) (Scheme.Modules.structureModule (X ⊗ T).left))

/-- The difference of the two sides of the chain rule, as an operator on the functions of
`G × T`. -/
def chainDefect {U : X.left.Opens} (P : vectorFields X U) (W : (G ⊗ T).left.Opens)
    (V : (X ⊗ T).left.Opens) (hU : V ≤ (fst X T).left ⁻¹ᵁ U) (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W) :
    Γ((G ⊗ T).left, W) →+ Γ((X ⊗ T).left, V) :=
  AddMonoidHom.comp (functionAct C₀ hU P) (pullSection (f ▷ T) hW).toAddMonoidHom -
    ∑ l : Fin n, (AddMonoidHom.mulLeft (pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l))).comp
      ((pullSection (f ▷ T) hW).toAddMonoidHom.comp
        (globalDerivation ((cotangentFrame b j₀ h₀).lift T l) W))

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Its values. -/
theorem chainDefect_apply {U : X.left.Opens} (P : vectorFields X U) (W : (G ⊗ T).left.Opens)
    (V : (X ⊗ T).left.Opens) (hU : V ≤ (fst X T).left ⁻¹ᵁ U) (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W)
    (r : Γ((G ⊗ T).left, W)) :
    chainDefect b j₀ h₀ f C₀ P W V hU hW r =
      functionAct C₀ hU P (pullSection (f ▷ T) hW r) -
        ∑ l, pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l) * pullSection (f ▷ T) hW
          (globalDerivation ((cotangentFrame b j₀ h₀).lift T l) W r) := by
  rw [chainDefect, AddMonoidHom.sub_apply, AddMonoidHom.finsetSum_apply]
  rfl

variable (hone : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens) (h : V ≤ (fst X T).left ⁻¹ᵁ U)
    (P : vectorFields X U), functionAct C₀ h P 1 = 0)

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hone in
/-- It vanishes on the functions of `G`. -/
theorem chainDefect_fst {U : X.left.Opens} (P : vectorFields X U) {U' : G.left.Opens}
    {W : (G ⊗ T).left.Opens} {V : (X ⊗ T).left.Opens} (hU : V ≤ (fst X T).left ⁻¹ᵁ U)
    (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W) (h : W ≤ (fst G T).left ⁻¹ᵁ U') (a : Γ(G.left, U')) :
    chainDefect b j₀ h₀ f C₀ P W V hU hW (pullSection (fst G T) h a) = 0 := by
  let U₁ : X.left.Opens := U ⊓ f.left ⁻¹ᵁ U'
  have e : (f ▷ T) ≫ fst G T = fst X T ≫ f := whiskerRight_fst f T
  have hf : V ≤ (fst X T).left ⁻¹ᵁ (f.left ⁻¹ᵁ U') := fun z hz => by
    have h' : ((f ▷ T) ≫ fst G T).left z ∈ U' := h (hW hz)
    rwa [e] at h'
  have h₁ : V ≤ (fst X T).left ⁻¹ᵁ U₁ := fun z hz => ⟨hU hz, hf hz⟩
  have hle : U₁ ≤ f.left ⁻¹ᵁ U' := inf_le_right
  have hpull : ∀ c : Γ(G.left, U'), pullSection (f ▷ T) hW (pullSection (fst G T) h c) =
      pullSection (fst X T) h₁ (pullSection f hle c) := fun c =>
    (pullSection_comp (f ▷ T) (fst G T) e h hW hf c).trans
      (pullSection_comp (fst X T) f rfl hle h₁ hf c).symm
  have hact : ∀ c : Γ(X.left, U₁), functionAct C₀ hU P (pullSection (fst X T) h₁ c) =
      pullSection (fst X T) h₁ (P.1.1 ⟨U₁, inf_le_left⟩ c) := fun c => by
    let P₁ := restrictVectorField (inf_le_left : U₁ ≤ U) P
    have e₁ : functionAct C₀ hU P (pullSection (fst X T) h₁ c * 1) =
        functionAct C₀ h₁ P₁ (pullSection (fst X T) h₁ c * 1) :=
      (C₀.act_restrict inf_le_left h₁ P _).symm
    rw [functionAct_pullSection_mul C₀ h₁ c P₁ 1, hone U₁ V h₁ P₁, mul_zero, add_zero, _root_.mul_one,
      _root_.mul_one] at e₁
    exact e₁
  rw [chainDefect_apply, hpull, sub_eq_zero]
  refine (hact _).trans ?_
  refine (congrArg (pullSection (fst X T) h₁)
    (isFrameDifferential_frameCoeff b j₀ h₀ f P U' U₁ inf_le_left hle a)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [_root_.map_mul, InvariantFrame.pullSection_restrictSections,
    ((cotangentFrame b j₀ h₀).isLiftedField_lift T l).fst, hpull]

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hone in
/-- It vanishes on the functions of `T`. -/
theorem chainDefect_snd {U : X.left.Opens} (P : vectorFields X U) {R : T.left.Opens}
    {W : (G ⊗ T).left.Opens} {V : (X ⊗ T).left.Opens} (hU : V ≤ (fst X T).left ⁻¹ᵁ U)
    (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W) (h : W ≤ (snd G T).left ⁻¹ᵁ R) (a : Γ(T.left, R)) :
    chainDefect b j₀ h₀ f C₀ P W V hU hW (pullSection (snd G T) h a) = 0 := by
  have e : (f ▷ T) ≫ snd G T = snd X T := whiskerRight_snd f T
  have hR : V ≤ (snd X T).left ⁻¹ᵁ R := fun z hz => by
    have h' : ((f ▷ T) ≫ snd G T).left z ∈ R := h (hW hz)
    rwa [e] at h'
  rw [chainDefect_apply, pullSection_comp (f ▷ T) (snd G T) e h hW hR, sub_eq_zero]
  have e₁ := functionAct_const_mul C₀ hU hR a P 1
  rw [hone U V hU P, mul_zero, _root_.mul_one] at e₁
  refine e₁.trans ?_
  refine (Finset.sum_eq_zero fun l _ => ?_).symm
  rw [((cotangentFrame b j₀ h₀).isLiftedField_lift T l).snd, _root_.map_zero, mul_zero]

variable (hleibniz : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens)
    (h : V ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T).left, V)),
    functionAct C₀ h P (r * r') = functionAct C₀ h P r * r' + r * functionAct C₀ h P r')

/-- The identity behind the product rule for the defect. -/
private theorem derivation_defect {R : Type u} [CommRing R] {m : ℕ} (a a' u u' : R)
    (c x x' : Fin m → R) :
    u * a' + a * u' - ∑ l, c l * (a * x' l + a' * x l) =
      a * (u' - ∑ l, c l * x' l) + a' * (u - ∑ l, c l * x l) := by
  simp only [mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_left_comm (c _)]
  ring

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
omit hone in
include hleibniz in
/-- It is a derivation. -/
theorem chainDefect_mul {U : X.left.Opens} (P : vectorFields X U) {W : (G ⊗ T).left.Opens}
    {V : (X ⊗ T).left.Opens} (hU : V ≤ (fst X T).left ⁻¹ᵁ U)
    (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W) (r r' : Γ((G ⊗ T).left, W)) :
    chainDefect b j₀ h₀ f C₀ P W V hU hW (r * r') =
      pullSection (f ▷ T) hW r * chainDefect b j₀ h₀ f C₀ P W V hU hW r' +
        pullSection (f ▷ T) hW r' * chainDefect b j₀ h₀ f C₀ P W V hU hW r := by
  have hD : ∀ l, pullSection (f ▷ T) hW
      (globalDerivation ((cotangentFrame b j₀ h₀).lift T l) W (r * r')) =
      pullSection (f ▷ T) hW r *
          pullSection (f ▷ T) hW (globalDerivation ((cotangentFrame b j₀ h₀).lift T l) W r') +
        pullSection (f ▷ T) hW r' *
          pullSection (f ▷ T) hW (globalDerivation ((cotangentFrame b j₀ h₀).lift T l) W r) :=
    fun l => by
    rw [(isSheafDerivation_globalDerivation _).leibniz, map_add, _root_.map_mul, _root_.map_mul]
  rw [chainDefect_apply, chainDefect_apply, chainDefect_apply, _root_.map_mul, hleibniz]
  simp only [hD]
  exact derivation_defect (R := Γ((X ⊗ T).left, V)) _ _ _ _ _ _ _

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- It commutes with restriction. -/
theorem res_chainDefect {U : X.left.Opens} (P : vectorFields X U) {W W' : (G ⊗ T).left.Opens}
    {V V' : (X ⊗ T).left.Opens} (hU : V ≤ (fst X T).left ⁻¹ᵁ U)
    (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W) (hW' : V' ≤ (f ▷ T).left ⁻¹ᵁ W') (l : V' ≤ V) (m : W' ≤ W)
    (r : Γ((G ⊗ T).left, W)) :
    (X ⊗ T).left.presheaf.map (homOfLE l).op (chainDefect b j₀ h₀ f C₀ P W V hU hW r) =
      chainDefect b j₀ h₀ f C₀ P W' V' (l.trans hU) hW'
        ((G ⊗ T).left.presheaf.map (homOfLE m).op r) := by
  have hp : ∀ x : Γ((G ⊗ T).left, W),
      (X ⊗ T).left.presheaf.map (homOfLE l).op (pullSection (f ▷ T) hW x) =
      pullSection (f ▷ T) hW' ((G ⊗ T).left.presheaf.map (homOfLE m).op x) := fun x =>
    (InvariantFrame.map_pullSection (f ▷ T) hW l x).trans
      (InvariantFrame.pullSection_restrictSections (f ▷ T) m hW' x).symm
  rw [chainDefect_apply, chainDefect_apply, map_sub, map_sum]
  refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · exact (C₀.act_map hU l P _).trans (congrArg (C₀.act (l.trans hU) P) (hp r))
  · rw [_root_.map_mul, InvariantFrame.map_pullSection, hp,
      (isSheafDerivation_globalDerivation _).res]

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hone hleibniz in
/-- **The chain rule.** -/
theorem functionAct_pullSection {U : X.left.Opens} (P : vectorFields X U)
    {W : (G ⊗ T).left.Opens} {V : (X ⊗ T).left.Opens} (hU : V ≤ (fst X T).left ⁻¹ᵁ U)
    (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W) (r : Γ((G ⊗ T).left, W)) :
    functionAct C₀ hU P (pullSection (f ▷ T) hW r) =
      ∑ l, pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l) * pullSection (f ▷ T) hW
        (globalDerivation ((cotangentFrame b j₀ h₀).lift T l) W r) := by
  rw [← sub_eq_zero, ← chainDefect_apply b j₀ h₀ f C₀ P W V hU hW r]
  let V₀ : (X ⊗ T).left.Opens := (fst X T).left ⁻¹ᵁ U
  let g : (V₀ : Scheme) ⟶ (G ⊗ T).left := V₀.ι ≫ (f ▷ T).left
  have hu : ∀ W' : (G ⊗ T).left.Opens, V₀.ι ''ᵁ (g ⁻¹ᵁ W') ≤ V₀ := fun W' =>
    V₀.ι_image_le _
  have hw : ∀ W' : (G ⊗ T).left.Opens, V₀.ι ''ᵁ (g ⁻¹ᵁ W') ≤ (f ▷ T).left ⁻¹ᵁ W' :=
    fun W' z ⟨y, hy, e⟩ => e ▸ hy
  have h := eq_zero_of_derivation_factors g
    (fun W' => chainDefect b j₀ h₀ f C₀ P W' _ (hu W') (hw W'))
    (fun m r => res_chainDefect b j₀ h₀ f C₀ P (hu _) (hw _) (hw _)
      (V₀.ι.image_mono (g.preimage_mono m)) m r)
    (fun W' r r' => (chainDefect_mul b j₀ h₀ f C₀ hleibniz P (hu W') (hw W') r r').trans (by
      have happ : ∀ x, g.app W' x = pullSection (f ▷ T) (hw W') x := fun x => by
        rw [Scheme.Hom.comp_app, Scheme.Opens.ι_app]
        rfl
      rw [happ, happ]
      rfl))
    (fun h a => chainDefect_fst b j₀ h₀ f C₀ hone P (hu _) (hw _) h a)
    (fun h a => chainDefect_snd b j₀ h₀ f C₀ hone P (hu _) (hw _) h a) W r
  have hV : V ≤ V₀.ι ''ᵁ (g ⁻¹ᵁ W) := fun z hz => ⟨⟨z, hU hz⟩, hW hz, rfl⟩
  have e := res_chainDefect b j₀ h₀ f C₀ P (hu W) (hw W) hW hV le_rfl r
  rw [show chainDefect b j₀ h₀ f C₀ P W _ (hu W) (hw W) r = 0 from h, map_zero] at e
  refine Eq.trans ?_ e.symm
  exact congrArg (chainDefect b j₀ h₀ f C₀ P W V hU hW)
    (ConcreteCategory.congr_hom ((G ⊗ T).left.presheaf.map_id _) r).symm

end ClassicalLanglands

end
