import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.ChainRule

/-!
# Pullback of a connection along a map into a commutative group scheme

Let `L` be an invertible module on `G × T` with a connection along `G` and `φ` identify `N` with
its pullback along `f × 1 : X × T ⟶ G × T`. There is exactly one connection along `X` on `N` under
which a vector field `P` acts on pulled back sections as the combination, by the coefficients of
`P`, of the derivatives along the invariant frame of `G`.

## Main definitions

* `ClassicalLanglands.IsPullbackConnection`: the condition.

## Main results

* `ClassicalLanglands.existsUnique_pullbackConnection`: existence and uniqueness.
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

variable {k : Type u} [Field k]

/-- The identity behind closedness of a pulled back connection form. -/
private theorem closed_identity {R : Type u} [CommRing R] {m : ℕ} (x y x' y' g : Fin m → R)
    (d : Fin m → Fin m → R) (hd : ∀ i j, d i j = d j i) :
    ∑ l, (y' l - x' l) * g l =
      ∑ l, (y' l * g l + y l * ∑ i, x i * d i l) - ∑ l, (x' l * g l + x l * ∑ i, y i * d i l) := by
  simp only [Finset.sum_add_distrib, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun l i => x l * (y i * d i l))]
  simp only [hd, mul_left_comm (x _)]
  abel

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) {X : Over (Spec (CommRingCat.of k))} (f : X ⟶ G)
  {T : Over (Spec (CommRingCat.of k))} {L : (G ⊗ T).left.Modules} {N : (X ⊗ T).left.Modules}
  (φ : L ⟶ (Scheme.Modules.pushforward (f ▷ T).left).obj N)

/-- The vector fields act on pulled back sections by their coefficients in the frame. -/
def IsPullbackConnection (C : ConnectionAlong (fst G T) (snd G T) L)
    (C' : ConnectionAlong (fst X T) (snd X T) N) : Prop :=
  ∀ {U : X.left.Opens} {W : (G ⊗ T).left.Opens} {V : (X ⊗ T).left.Opens}
    (hU : V ≤ (fst X T).left ⁻¹ᵁ U) (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W) (P : vectorFields X U)
    (s : Γ(L, W)), C'.act hU P (N.res hW (pushApp (f ▷ T).left φ W s)) =
      ∑ l : Fin n, pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l) •
        N.res hW (pushApp (f ▷ T).left φ W ((cotangentFrame b j₀ h₀).frameAct C l W s))

variable (C₀ : ConnectionAlong (fst X T) (snd X T) (Scheme.Modules.structureModule (X ⊗ T).left))
  (hone : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens) (h : V ≤ (fst X T).left ⁻¹ᵁ U)
    (P : vectorFields X U), functionAct C₀ h P 1 = 0)

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hone in
/-- The connection on functions acts by the vector field on the functions of `X`. -/
theorem functionAct_fst {U : X.left.Opens} {V : (X ⊗ T).left.Opens}
    (h : V ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) (c : Γ(X.left, U)) :
    functionAct C₀ h P (pullSection (fst X T) h c) =
      pullSection (fst X T) h (vectorFieldApply P c) := by
  have e := functionAct_pullSection_mul C₀ h c P 1
  rwa [hone U V h P, mul_zero, add_zero, _root_.mul_one, _root_.mul_one] at e

variable {W₀ : (G ⊗ T).left.Opens} (c : Fin n → Γ((G ⊗ T).left, W₀))

/-- The form of the pulled back connection in a generator with logarithmic derivatives `c`. -/
def pullbackForm {U : X.left.Opens} {V : (X ⊗ T).left.Opens} (h : V ≤ (fst X T).left ⁻¹ᵁ U)
    (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W₀) : vectorFields X U →+ Γ((X ⊗ T).left, V) :=
  AddMonoidHom.mk' (fun P => ∑ l, pullSection (fst X T) h (frameCoeff b j₀ h₀ f P l) *
    pullSection (f ▷ T) hW (c l)) fun P Q => by
      simp only [frameCoeff_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Its values. -/
theorem pullbackForm_apply {U : X.left.Opens} {V : (X ⊗ T).left.Opens}
    (h : V ≤ (fst X T).left ⁻¹ᵁ U) (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W₀) (P : vectorFields X U) :
    pullbackForm b j₀ h₀ f c h hW P = ∑ l, pullSection (fst X T) h (frameCoeff b j₀ h₀ f P l) *
      pullSection (f ▷ T) hW (c l) :=
  rfl

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- It commutes with restriction. -/
theorem res_pullbackForm {U : X.left.Opens} {V V' : (X ⊗ T).left.Opens}
    (h : V ≤ (fst X T).left ⁻¹ᵁ U) (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W₀) (l : V' ≤ V)
    (P : vectorFields X U) :
    (X ⊗ T).left.presheaf.map (homOfLE l).op (pullbackForm b j₀ h₀ f c h hW P) =
      pullbackForm b j₀ h₀ f c (l.trans h) (l.trans hW) P := by
  rw [pullbackForm_apply, pullbackForm_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => (_root_.map_mul _ _ _).trans (congrArg₂ (· * ·)
    (InvariantFrame.map_pullSection _ h l _) (InvariantFrame.map_pullSection _ hW l _))

/-- It commutes with restriction of vector fields. -/
theorem pullbackForm_restrict {U U' : X.left.Opens} {V : (X ⊗ T).left.Opens} (hU : U' ≤ U)
    (h : V ≤ (fst X T).left ⁻¹ᵁ U') (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W₀) (P : vectorFields X U) :
    pullbackForm b j₀ h₀ f c h hW (restrictVectorField hU P) =
      pullbackForm b j₀ h₀ f c (h.trans fun _ hz => hU hz) hW P := by
  rw [pullbackForm_apply, pullbackForm_apply]
  exact Finset.sum_congr rfl fun m _ => by
    rw [frameCoeff_restrict, InvariantFrame.pullSection_restrictSections]

/-- It is linear over the functions. -/
theorem pullbackForm_smul {U : X.left.Opens} {V : (X ⊗ T).left.Opens}
    (h : V ≤ (fst X T).left ⁻¹ᵁ U) (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W₀) (a : Γ(X.left, U))
    (P : vectorFields X U) : pullbackForm b j₀ h₀ f c h hW (a • P) =
      pullSection (fst X T) h a * pullbackForm b j₀ h₀ f c h hW P := by
  rw [pullbackForm_apply, pullbackForm_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [frameCoeff_smul, _root_.map_mul, _root_.mul_assoc]

variable (hleibniz : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens)
    (h : V ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T).left, V)),
    functionAct C₀ h P (r * r') = functionAct C₀ h P r * r' + r * functionAct C₀ h P r')

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hone hleibniz in
/-- The form is closed when the derivatives of `c` are symmetric. -/
theorem pullbackForm_lie [IsCommMonObj G]
    (hsymm : ∀ i j : Fin n, globalDerivation ((cotangentFrame b j₀ h₀).lift T i) W₀ (c j) =
      globalDerivation ((cotangentFrame b j₀ h₀).lift T j) W₀ (c i))
    {U : X.left.Opens} {V : (X ⊗ T).left.Opens} (h : V ≤ (fst X T).left ⁻¹ᵁ U)
    (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W₀) (P Q : vectorFields X U) :
    pullbackForm b j₀ h₀ f c h hW ⁅P, Q⁆ =
      functionAct C₀ h P (pullbackForm b j₀ h₀ f c h hW Q) -
        functionAct C₀ h Q (pullbackForm b j₀ h₀ f c h hW P) := by
  have key : ∀ (R S : vectorFields X U), functionAct C₀ h R (pullbackForm b j₀ h₀ f c h hW S) =
      ∑ l, (pullSection (fst X T) h (vectorFieldApply R (frameCoeff b j₀ h₀ f S l)) *
          pullSection (f ▷ T) hW (c l) + pullSection (fst X T) h (frameCoeff b j₀ h₀ f S l) *
        ∑ i, pullSection (fst X T) h (frameCoeff b j₀ h₀ f R i) * pullSection (f ▷ T) hW
          (globalDerivation ((cotangentFrame b j₀ h₀).lift T i) W₀ (c l))) := fun R S => by
    rw [pullbackForm_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hleibniz, functionAct_fst C₀ hone, functionAct_pullSection b j₀ h₀ f C₀ hone hleibniz]
  have hl : pullbackForm b j₀ h₀ f c h hW ⁅P, Q⁆ =
      ∑ l, (pullSection (fst X T) h (vectorFieldApply P (frameCoeff b j₀ h₀ f Q l)) -
          pullSection (fst X T) h (vectorFieldApply Q (frameCoeff b j₀ h₀ f P l))) *
        pullSection (f ▷ T) hW (c l) := by
    rw [pullbackForm_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [frameCoeff_lie, map_sub]
  rw [hl, key, key]
  exact closed_identity (R := Γ((X ⊗ T).left, V)) _ _ _ _ _ _
    fun i j => congrArg (pullSection (f ▷ T) hW) (hsymm i j)

variable {b j₀ h₀}

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- The logarithmic derivatives of a generator have symmetric derivatives. -/
theorem derivation_symm_of_generator [IsCommMonObj G] (C : ConnectionAlong (fst G T) (snd G T) L)
    {e : Γ(L, W₀)} (he : IsGenerator L e)
    (hc : ∀ l : Fin n, (cotangentFrame b j₀ h₀).frameAct C l W₀ e = c l • e) (i j : Fin n) :
    globalDerivation ((cotangentFrame b j₀ h₀).lift T i) W₀ (c j) =
      globalDerivation ((cotangentFrame b j₀ h₀).lift T j) W₀ (c i) := by
  let F := cotangentFrame b j₀ h₀
  have ha : ∀ i j : Fin n, F.frameAct C i W₀ (F.frameAct C j W₀ e) =
      (globalDerivation (F.lift T i) W₀ (c j) + c j * c i) • e := fun i j => by
    rw [hc, (F.isDerivativeAlong_frameAct C i).smul, hc, add_smul, smul_smul]
  have h := (ha i j).symm.trans ((F.frameAct_comm C i j W₀ e).trans (ha j i))
  have h' := (he W₀ le_rfl).1 (a₁ := _) (a₂ := _) (by simpa only [res_self] using h)
  rw [mul_comm (c j)] at h'
  exact add_right_cancel h'

variable (b j₀ h₀)

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- **The pullback of a connection along a map into a commutative group scheme.** -/
theorem existsUnique_pullbackConnection [IsCommMonObj G] (hL : L.IsInvertible)
    [IsIso (((pullbackPushforwardAdjunction (f ▷ T).left).homEquiv L N).symm φ)]
    (C : ConnectionAlong (fst G T) (snd G T) L) :
    ∃! C' : ConnectionAlong (fst X T) (snd X T) N,
      IsPullbackConnection b j₀ h₀ f φ C C' := by
  obtain ⟨C₀, hone, huniv⟩ := exists_connectionAlong_unit X T
  have hleibniz : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens)
      (h : V ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T).left, V)),
      functionAct C₀ h P (r * r') = functionAct C₀ h P r * r' + r * functionAct C₀ h P r' :=
    fun U V h P r r' => huniv C₀ U V h P r r'
  let F := cotangentFrame b j₀ h₀
  let g := (f ▷ T).left
  choose U₀ hxU e he using fun x => hL.exists_isGenerator (X := (G ⊗ T).left) x
  choose c hc using fun x (l : Fin n) =>
    (he x (U₀ x) le_rfl).2 (F.frameAct C l (U₀ x) (e x))
  simp only [res_self] at hc
  let O : (G ⊗ T).left → (X ⊗ T).left.Opens := fun x => g ⁻¹ᵁ U₀ x
  have hO : ∀ z, ∃ x, z ∈ O x := fun z => ⟨g z, hxU (g z)⟩
  let e' : ∀ x, Γ(N, O x) := fun x => pushApp g φ (U₀ x) (e x)
  have he' : ∀ x, IsGenerator N (e' x) := fun x =>
    isGenerator_app_of_adjoint_isIso g φ hL (he x)
  have hD := fun x => derivation_symm_of_generator (b := b) (j₀ := j₀) (h₀ := h₀) (c x) C (he x)
    (fun l => (hc x l).symm)
  have hact : ∀ x (W : (G ⊗ T).left.Opens) (hW : W ≤ U₀ x) (l : Fin n) (t : Γ((G ⊗ T).left, W)),
      F.frameAct C l W (t • L.res hW (e x)) = (globalDerivation (F.lift T l) W t +
        t * restrictSections (G ⊗ T) hW (c x l)) • L.res hW (e x) := fun x W hW l t => by
    rw [(F.isDerivativeAlong_frameAct C l).smul, ← (F.isDerivativeAlong_frameAct C l).res, ← hc,
      res_smul, smul_smul, add_smul]
    rfl
  have hpush : ∀ {x} {W : (G ⊗ T).left.Opens} (hW : W ≤ U₀ x) {V : (X ⊗ T).left.Opens}
      (hV : V ≤ g ⁻¹ᵁ W) (t : Γ((G ⊗ T).left, W)),
      N.res hV (pushApp g φ W (t • L.res hW (e x))) =
        pullSection (f ▷ T) hV t • N.res (hV.trans (g.preimage_mono hW)) (e' x) :=
    fun {x W} hW {V} hV t => by
    rw [app_smul_pushforward, res_smul, ← res_app_pushforward g φ hW, res_res]
    rfl
  have hchange : ∀ (i j : (G ⊗ T).left) {U : X.left.Opens} {V : (X ⊗ T).left.Opens}
      (h : V ≤ (fst X T).left ⁻¹ᵁ U) (hi : V ≤ O i) (hj : V ≤ O j) (r : Γ((X ⊗ T).left, V)),
      N.res hj (e' j) = r • N.res hi (e' i) → ∀ P : vectorFields X U,
        pullbackForm b j₀ h₀ f (c j) h hj P * r =
          functionAct C₀ h P r + r * pullbackForm b j₀ h₀ f (c i) h hi P := by
    intro i j U V h hi hj r hr P
    let W := U₀ i ⊓ U₀ j
    obtain ⟨r₀, hr₀⟩ := (he i W inf_le_left).2 (L.res inf_le_right (e j))
    dsimp only at hr₀
    have hV : V ≤ g ⁻¹ᵁ W := fun z hz => ⟨hi hz, hj hz⟩
    have h1 : N.res hj (e' j) = pullSection (f ▷ T) hV r₀ • N.res hi (e' i) := by
      rw [← hpush inf_le_left hV r₀, hr₀, ← res_app_pushforward g φ, res_res]
    obtain rfl : r = pullSection (f ▷ T) hV r₀ := (he' i V hi).1 (hr.symm.trans h1)
    have hrule : ∀ l, restrictSections (G ⊗ T) inf_le_right (c j l) * r₀ =
        globalDerivation (F.lift T l) W r₀ + r₀ * restrictSections (G ⊗ T) inf_le_left (c i l) :=
      fun l => (he i W inf_le_left).1 <| by
        dsimp only
        rw [← hact, hr₀, mul_smul, hr₀, ← (F.isDerivativeAlong_frameAct C l).res, ← hc, res_smul]
        rfl
    rw [functionAct_pullSection b j₀ h₀ f C₀ hone hleibniz P h hV]
    rw [pullbackForm_apply, pullbackForm_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [_root_.mul_assoc, mul_left_comm (pullSection (f ▷ T) hV r₀), ← mul_add]
    refine congrArg (_ * ·) ?_
    have e₁ := congrArg (pullSection (f ▷ T) hV) (hrule l)
    rw [_root_.map_mul, map_add, _root_.map_mul, InvariantFrame.pullSection_restrictSections,
      InvariantFrame.pullSection_restrictSections] at e₁
    exact e₁
  obtain ⟨C', hC'⟩ := exists_connectionAlong_of_generators C₀ O hO e' he'
    (fun x {U V} h hi => pullbackForm b j₀ h₀ f (c x) h hi)
    (fun x {U V V'} h hi l P => res_pullbackForm b j₀ h₀ f (c x) h hi l P)
    (fun x {U U' V} hU h hi P => pullbackForm_restrict b j₀ h₀ f (c x) hU h hi P)
    (fun x {U V} h hi a P => pullbackForm_smul b j₀ h₀ f (c x) h hi a P)
    hchange
    (fun x {U V} h hi P Q =>
      pullbackForm_lie b j₀ h₀ f C₀ hone (c x) hleibniz (hD x) h hi P Q)
    hleibniz
  have hpull : IsPullbackConnection b j₀ h₀ f φ C C' := by
    intro U W V hU hW P s
    refine eq_of_res_eq_cover O hO fun x V' l hx => ?_
    let W₁ := W ⊓ U₀ x
    obtain ⟨t, ht⟩ := (he x W₁ inf_le_right).2 (L.res inf_le_left s)
    dsimp only at ht
    have hV' : V' ≤ g ⁻¹ᵁ W₁ := fun z hz => ⟨hW (l hz), hx hz⟩
    have hres : ∀ u : Γ(L, W), N.res l (N.res hW (pushApp g φ W u)) =
        N.res hV' (pushApp g φ W₁ (L.res inf_le_left u)) := fun u => by
      rw [← res_app_pushforward g φ, res_res, res_res]
    refine (C'.act_map hU l P _).trans ?_
    change C'.act _ P (N.res l (N.res hW (pushApp g φ W s))) = _
    rw [hres, ← ht, hpush inf_le_right hV', hC' x (l.trans hU) hx P]
    refine Eq.trans ?_ (map_sum (restrictModuleSection N l) _ _).symm
    rw [functionAct_pullSection b j₀ h₀ f C₀ hone hleibniz P (l.trans hU) hV',
      pullbackForm_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => Eq.trans ?_ (res_smul l _ _).symm
    rw [InvariantFrame.map_pullSection, hres,
      show L.res inf_le_left ((cotangentFrame b j₀ h₀).frameAct C m W s) =
        F.frameAct C m W₁ (L.res inf_le_left s) from (F.isDerivativeAlong_frameAct C m).res _ s,
      ← ht,
      hact, hpush inf_le_right hV', map_add, _root_.map_mul,
      InvariantFrame.pullSection_restrictSections, smul_smul, mul_add,
      mul_left_comm (pullSection (fst X T) _ _)]
  refine ⟨C', hpull, fun C'' h'' => ?_⟩
  have hgen : ∀ x {U : X.left.Opens} {V : (X ⊗ T).left.Opens} (h : V ≤ (fst X T).left ⁻¹ᵁ U)
      (hx : V ≤ O x) (P : vectorFields X U) (r : Γ((X ⊗ T).left, V)),
      C''.act h P (r • N.res hx (e' x)) = C'.act h P (r • N.res hx (e' x)) :=
    fun x {U V} h hx P r => (huniv C'' U V h P r _).trans
      ((congrArg (fun y => _ + r • y) ((h'' h hx P (e x)).trans (hpull h hx P (e x)).symm)).trans
        (huniv C' U V h P r _).symm)
  refine ConnectionAlong.eq_of_act ?_
  funext U V hV
  refine AddMonoidHom.ext fun P => AddMonoidHom.ext fun s => eq_of_res_eq_cover O hO
    fun x V' l hx => ?_
  refine (C''.act_map hV l P s).trans (Eq.trans ?_ (C'.act_map hV l P s).symm)
  obtain ⟨r, hr⟩ := (he' x V' hx).2 (restrictModuleSection N l s)
  rw [← hr]
  exact hgen x (l.trans hV) hx P r

end ClassicalLanglands

end
