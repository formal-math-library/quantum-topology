/-
Chain maps of diagrams side by side and the split product.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.HomologyProduct
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# Chain maps and the split product

A chain map of diagrams side by side whose components put those of maps of the two sides side by
side commutes with the split product; when the two sides are exchanged it does so with the sign
of the homological degrees.

* `FurtherProofs.SplitProduct.homologyMap_splitMul_both`: maps on both sides.
* `FurtherProofs.SplitProduct.homologyMap_splitMul_swap`: exchanged sides.
* `FurtherProofs.SplitProduct.homologyMap_splitMul_left`,
  `FurtherProofs.SplitProduct.homologyMap_splitMul_right`: a map on one side.
-/

namespace FurtherProofs.SplitProduct

open GlFoam FoamCat
open scoped TensorProduct DirectSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' D'' E E' E'' : DrawnDiagram} {N : ℕ} {d e : ℤ}

/-- The values of the image of a chain at one state are the components. -/
theorem chainAt_toFun_single (f : GradedChainMap N D E d) {i : ℤ}
    (r : {r : D.State // D.stateDegree r = i}) (u : E.State)
    (a : StateSpace N ℤ (D.resolution r.1)) :
    chainAt E N i u (f.toFun i (Pi.single r a)) = f.component r.1 u a := by
  classical
  obtain ⟨r, rfl⟩ := r
  unfold chainAt GradedChainMap.component
  split_ifs with h
  · rfl
  · rfl

/-- Bilinear maps that agree on classes of confined foams agree. -/
theorem ext_confined {M : Type*} [AddCommGroup M] [Module (SymPoly N ℤ) M] {Γ Δ : PlaneWeb}
    (hΓ : ∀ e, 0 < (-1 : ℝ) * (Γ.tail e).1 ∧ 0 < (-1 : ℝ) * (Γ.head e).1)
    (hΔ : ∀ e, 0 < (1 : ℝ) * (Δ.tail e).1 ∧ 0 < (1 : ℝ) * (Δ.head e).1)
    {L L' : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] M}
    (h : ∀ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween PlaneWeb.empty Δ),
      InHalf (-1) F → InHalf 1 G → F.toFoam.HasUpperCollar Γ (1 / 12) →
      G.toFoam.HasUpperCollar Δ (1 / 12) →
      L (StateSpace.foamClass N ℤ F) (StateSpace.foamClass N ℤ G) =
        L' (StateSpace.foamClass N ℤ F) (StateSpace.foamClass N ℤ G)) : L = L' := by
  refine StateSpace.linearMap_ext fun F₀ => StateSpace.linearMap_ext fun G₀ => ?_
  obtain ⟨F, hF, hFc, hFe⟩ := exists_confined_into (by norm_num) hΓ N ℤ F₀
  obtain ⟨G, hG, hGc, hGe⟩ := exists_confined_into (by norm_num) hΔ N ℤ G₀
  rw [← hFe, ← hGe]
  exact h F G hF hG hFc hGc

/-- Squares of a bilinear map with others are checked on classes of confined foams. -/
theorem square_ext {M P Q R : Type*} [AddCommGroup M] [Module (SymPoly N ℤ) M] [AddCommGroup P]
    [Module (SymPoly N ℤ) P] [AddCommGroup Q] [Module (SymPoly N ℤ) Q] [AddCommGroup R]
    [Module (SymPoly N ℤ) R] {Γ Δ : PlaneWeb}
    (hΓ : ∀ e, 0 < (-1 : ℝ) * (Γ.tail e).1 ∧ 0 < (-1 : ℝ) * (Γ.head e).1)
    (hΔ : ∀ e, 0 < (1 : ℝ) * (Δ.tail e).1 ∧ 0 < (1 : ℝ) * (Δ.head e).1)
    (J : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] R)
    (φ : R →ₗ[SymPoly N ℤ] M) (J' : P →ₗ[SymPoly N ℤ] Q →ₗ[SymPoly N ℤ] M) (c : ℤ)
    (f : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] P) (g : StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] Q)
    (h : ∀ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween PlaneWeb.empty Δ),
      InHalf (-1) F → InHalf 1 G → F.toFoam.HasUpperCollar Γ (1 / 12) →
      G.toFoam.HasUpperCollar Δ (1 / 12) →
      φ (J (StateSpace.foamClass N ℤ F) (StateSpace.foamClass N ℤ G)) =
        c • J' (f (StateSpace.foamClass N ℤ F)) (g (StateSpace.foamClass N ℤ G)))
    (a : StateSpace N ℤ Γ) (b : StateSpace N ℤ Δ) : φ (J a b) = c • J' (f a) (g b) := by
  suffices e : J.compr₂ φ = c • J'.compl₁₂ f g from
    LinearMap.congr_fun (LinearMap.congr_fun e a) b
  exact ext_confined hΓ hΔ fun F G hF hG hFc hGc => h F G hF hG hFc hGc

theorem flip_comp_apply {R' M P Q : Type*} [CommRing R'] [AddCommGroup M] [Module R' M]
    [AddCommGroup P] [Module R' P] [AddCommGroup Q] [Module R' Q]
    (J : Q →ₗ[R'] P →ₗ[R'] M) (x : P) (y : Q) : J.flip x y = J y x := rfl

variable (B : Beside D D' D'')

/-- **Components side by side, for every chain.** -/
theorem Beside.component_join (B' : Beside E E' E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'')
    (comp : ∀ (r : D.State) (r' : D'.State) (t : D''.State) (u : E.State) (u' : E'.State)
      (v : E''.State) (F : FoamBetween PlaneWeb.empty (D.resolution r))
      (G : FoamBetween PlaneWeb.empty (D'.resolution r'))
      (W : FoamBetween PlaneWeb.empty (D''.resolution t))
      (_ : IsJointState r r' t) (_ : IsJointState u u' v) (_ : IsFoamUnion F G W)
      (V : WebUnion (E.resolution u) (E'.resolution u') (E''.resolution v)),
      h.component t v (StateSpace.foamClass N ℤ W) =
        joinMap V (E.hasIntegralSplitting_resolution N u) (E'.hasIntegralSplitting_resolution N u')
          (f.component r u (StateSpace.foamClass N ℤ F))
          (g.component r' u' (StateSpace.foamClass N ℤ G)))
    (r : D.State) (r' : D'.State) (u : E.State) (u' : E'.State)
    (a : StateSpace N ℤ (D.resolution r)) (b : StateSpace N ℤ (D'.resolution r')) :
    h.component (B.joint (r, r')) (B'.joint (u, u')) (B.joinAt N r r' a b) =
      B'.joinAt N u u' (f.component r u a) (g.component r' u' b) := by
  refine (square_ext (B.webUnion r r').neg_left (B.webUnion r r').pos_right (B.joinAt N r r')
    (h.component (B.joint (r, r')) (B'.joint (u, u'))) (B'.joinAt N u u') 1 (f.component r u)
    (g.component r' u') (fun F G hF hG hFc hGc => ?_) a b).trans (one_zsmul _)
  have hU := isFoamUnion_intoUnion (B.webUnion r r') hF hG ⟨1 / 12, by norm_num, hFc, hGc⟩
  refine ((congrArg _ (foamClass_isFoamUnion (B.webUnion r r') _ _ hU).symm).trans
    (comp r r' _ u u' _ F G _ ((B.isJointState_iff _ _ _).2 rfl)
      ((B'.isJointState_iff _ _ _).2 rfl) hU (B'.webUnion u u'))).trans (one_zsmul _).symm

/-- **Components exchanged, for every chain.** -/
theorem Beside.component_join_swap (B' : Beside E' E E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'')
    (comp : ∀ (r : D.State) (r' : D'.State) (t : D''.State) (u : E.State) (u' : E'.State)
      (v : E''.State) (F : FoamBetween PlaneWeb.empty (D.resolution r))
      (G : FoamBetween PlaneWeb.empty (D'.resolution r'))
      (W : FoamBetween PlaneWeb.empty (D''.resolution t))
      (_ : IsJointState r r' t) (_ : IsJointState u' u v) (_ : IsFoamUnion F G W)
      (V : WebUnion (E'.resolution u') (E.resolution u) (E''.resolution v)),
      h.component t v (StateSpace.foamClass N ℤ W) =
        ((D.stateDegree r * D'.stateDegree r').negOnePow : ℤ) •
          joinMap V (E'.hasIntegralSplitting_resolution N u')
            (E.hasIntegralSplitting_resolution N u)
            (g.component r' u' (StateSpace.foamClass N ℤ G))
            (f.component r u (StateSpace.foamClass N ℤ F)))
    (r : D.State) (r' : D'.State) (u : E.State) (u' : E'.State)
    (a : StateSpace N ℤ (D.resolution r)) (b : StateSpace N ℤ (D'.resolution r')) :
    h.component (B.joint (r, r')) (B'.joint (u', u)) (B.joinAt N r r' a b) =
      ((D.stateDegree r * D'.stateDegree r').negOnePow : ℤ) •
        B'.joinAt N u' u (g.component r' u' b) (f.component r u a) := by
  refine (square_ext (B.webUnion r r').neg_left (B.webUnion r r').pos_right (B.joinAt N r r')
    (h.component (B.joint (r, r')) (B'.joint (u', u))) (B'.joinAt N u' u).flip
    (D.stateDegree r * D'.stateDegree r').negOnePow (f.component r u)
    (g.component r' u') (fun F G hF hG hFc hGc => ?_) a b).trans
      (congrArg (_ • ·) (flip_comp_apply _ _ _))
  have hU := isFoamUnion_intoUnion (B.webUnion r r') hF hG ⟨1 / 12, by norm_num, hFc, hGc⟩
  exact (congrArg _ (foamClass_isFoamUnion (B.webUnion r r') _ _ hU).symm).trans
    ((comp r r' _ u u' _ F G _ ((B.isJointState_iff _ _ _).2 rfl)
      ((B'.isJointState_iff _ _ _).2 rfl) hU (B'.webUnion u' u)).trans
      (congrArg (_ • ·) (flip_comp_apply _ _ _).symm))

/-- A chain map commutes with the products of chains when its components do. -/
theorem Beside.toFun_chainMul (B' : Beside E E' E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'')
    (hcomp : ∀ r r' u u' a b, h.component (B.joint (r, r')) (B'.joint (u, u'))
      (B.joinAt N r r' a b) = B'.joinAt N u u' (f.component r u a) (g.component r' u' b))
    {i i' n : ℤ} (hn : i + i' = n) (x : D.Chain N ℤ i) (y : D'.Chain N ℤ i') :
    h.toFun n (B.chainMul N hn x y) = B'.chainMul N hn (f.toFun i x) (g.toFun i' y) := by
  let L : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ E''.Chain N ℤ n :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => h.toFun n (B.chainMul N hn x y)) fun y y' => by rw [map_add, map_add])
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply]
  let L' : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ E''.Chain N ℤ n :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => B'.chainMul N hn (f.toFun i x) (g.toFun i' y))
      fun y y' => by rw [map_add, map_add])
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply]
  have key : L = L' := ext_single₂ fun r a r' b => funext fun ⟨v, hv⟩ => by
    obtain ⟨⟨u, u'⟩, rfl⟩ := B'.joint.surjective v
    show h.toFun n (B.chainMul N hn (Pi.single r a) (Pi.single r' b)) ⟨_, hv⟩ =
      B'.chainMul N hn (f.toFun i (Pi.single r a)) (g.toFun i' (Pi.single r' b)) ⟨_, hv⟩
    rw [B.chainMul_single hn r r', B'.chainMul_apply hn _ _ u u' hv, chainAt_toFun_single,
      chainAt_toFun_single, ← hcomp, joinSingle, LinearMap.single_apply]
    exact (chainAt_of_eq (D := E'') ⟨B'.joint (u, u'), hv⟩ _).symm.trans
      (chainAt_toFun_single h ⟨B.joint (r.1, r'.1), _⟩ (B'.joint (u, u')) _)
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

theorem Beside.toFun_chainMul_swap_single (B' : Beside E' E E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'')
    (hcomp : ∀ r r' u u' a b, h.component (B.joint (r, r')) (B'.joint (u', u))
      (B.joinAt N r r' a b) = ((D.stateDegree r * D'.stateDegree r').negOnePow : ℤ) •
        B'.joinAt N u' u (g.component r' u' b) (f.component r u a))
    {i i' n : ℤ} (hn : i + i' = n) (hn' : i' + i = n) (r : {r : D.State // D.stateDegree r = i})
    (r' : {r : D'.State // D'.stateDegree r = i'}) (a : StateSpace N ℤ (D.resolution r.1))
    (b : StateSpace N ℤ (D'.resolution r'.1)) (u : E.State) (u' : E'.State)
    (hv : E''.stateDegree (B'.joint (u', u)) = n) :
    h.toFun n (B.chainMul N hn (Pi.single r a) (Pi.single r' b)) ⟨B'.joint (u', u), hv⟩ =
      ((i * i').negOnePow : ℤ) • B'.chainMul N hn' (g.toFun i' (Pi.single r' b))
        (f.toFun i (Pi.single r a)) ⟨B'.joint (u', u), hv⟩ := by
  have hs : ((i * i').negOnePow : ℤ) =
      (D.stateDegree r.1 * D'.stateDegree r'.1).negOnePow := by rw [r.2, r'.2]
  rw [B'.chainMul_apply hn' _ _ u' u hv, chainAt_toFun_single, chainAt_toFun_single, hs, ← hcomp,
    B.chainMul_single hn r r', joinSingle, LinearMap.single_apply]
  exact (chainAt_of_eq (D := E'') ⟨B'.joint (u', u), hv⟩ _).symm.trans
    (chainAt_toFun_single h ⟨B.joint (r.1, r'.1), _⟩ (B'.joint (u', u)) _)

/-- A chain map that exchanges the sides commutes with the products of chains up to the sign. -/
theorem Beside.toFun_chainMul_swap (B' : Beside E' E E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'')
    (hcomp : ∀ r r' u u' a b, h.component (B.joint (r, r')) (B'.joint (u', u))
      (B.joinAt N r r' a b) = ((D.stateDegree r * D'.stateDegree r').negOnePow : ℤ) •
        B'.joinAt N u' u (g.component r' u' b) (f.component r u a))
    {i i' n : ℤ} (hn : i + i' = n) (hn' : i' + i = n) (x : D.Chain N ℤ i)
    (y : D'.Chain N ℤ i') :
    h.toFun n (B.chainMul N hn x y) =
      ((i * i').negOnePow : ℤ) • B'.chainMul N hn' (g.toFun i' y) (f.toFun i x) := by
  let L : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ E''.Chain N ℤ n :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => h.toFun n (B.chainMul N hn x y)) fun y y' => by rw [map_add, map_add])
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply]
  let L' : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ E''.Chain N ℤ n :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => ((i * i').negOnePow : ℤ) • B'.chainMul N hn' (g.toFun i' y) (f.toFun i x))
      fun y y' => by simp only [map_add, LinearMap.add_apply, smul_add])
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, smul_add]
  have key : L = L' := ext_single₂ fun r a r' b => funext fun ⟨v, hv⟩ => by
    obtain ⟨⟨u', u⟩, rfl⟩ := B'.joint.surjective v
    exact B.toFun_chainMul_swap_single B' f g h hcomp hn hn' r r' a b u u' hv
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-! ### Homology -/

variable (k : Type) [CommRing k]

theorem tmul_mk_zsmul {R' M : Type*} [CommRing R'] [AddCommGroup M] [Module R' M]
    (p : Submodule R' M) (c : ℤ) (x : M) (a : k) :
    a ⊗ₜ[ℤ] (Submodule.Quotient.mk (c • x) : M ⧸ p) = c • (a ⊗ₜ[ℤ] Submodule.Quotient.mk x) := by
  rw [Submodule.Quotient.mk_smul, TensorProduct.tmul_smul]

theorem Beside.specialMap_specialMul (B' : Beside E E' E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'')
    (hcomp : ∀ r r' u u' a b, h.component (B.joint (r, r')) (B'.joint (u, u'))
      (B.joinAt N r r' a b) = B'.joinAt N u u' (f.component r u a) (g.component r' u' b))
    {i i' n : ℤ} (hn : i + i' = n) (x : D.SpecialChain N ℤ k i)
    (y : D'.SpecialChain N ℤ k i') :
    h.specialMap k n (B.specialMul N k hn x y) =
      B'.specialMul N k hn (f.specialMap k i x) (g.specialMap k i' y) := by
  induction x using specialChain_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | tmul a x =>
    induction y using specialChain_induction with
    | zero => simp only [map_zero]
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul b y =>
      rw [B.specialMul_tmul, GradedChainMap.specialMap_tmul_mk,
        GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk, B'.specialMul_tmul,
        B.toFun_chainMul B' f g h hcomp]

set_option maxHeartbeats 400000 in
-- the instances of modules of chains at zero and their quotients are long to compare
theorem Beside.specialMap_specialMul_swap (B' : Beside E' E E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'')
    (hcomp : ∀ r r' u u' a b, h.component (B.joint (r, r')) (B'.joint (u', u))
      (B.joinAt N r r' a b) = ((D.stateDegree r * D'.stateDegree r').negOnePow : ℤ) •
        B'.joinAt N u' u (g.component r' u' b) (f.component r u a))
    {i i' n : ℤ} (hn : i + i' = n) (hn' : i' + i = n) (x : D.SpecialChain N ℤ k i)
    (y : D'.SpecialChain N ℤ k i') :
    h.specialMap k n (B.specialMul N k hn x y) = ((i * i').negOnePow : ℤ) •
      B'.specialMul N k hn' (g.specialMap k i' y) (f.specialMap k i x) := by
  induction x using specialChain_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, smul_add, ha, ha']
  | tmul a x =>
    induction y using specialChain_induction with
    | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
    | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, smul_add, hb, hb']
    | tmul b y =>
      rw [B.specialMul_tmul, GradedChainMap.specialMap_tmul_mk,
        GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk,
        B'.specialMul_tmul, mul_comm b a, B.toFun_chainMul_swap B' f g h hcomp hn hn']
      exact tmul_mk_zsmul k _ _ _ _

/-- A cycle with the product of two cycles as its chain has the product of their classes as its
class, whatever its degrees are called. -/
theorem Beside.classOf_eq_mul {i j i' j' n m : ℤ} (hn : i + i' = n) (hm : j + j' = m)
    (cx : cycles k D N i j) (cy : cycles k D' N i' j') (cz : cycles k D'' N n m)
    (h : cz.1 = B.specialMul N k hn cx.1 cy.1) :
    classOf k cz = B.mul N k (classOf k cx) (classOf k cy) := by
  subst hn hm
  rw [B.mul_classOf k cx cy]
  exact congrArg (classOf k) (Subtype.ext h)

theorem Beside.classOf_eq_zsmul_mul {i j i' j' n m : ℤ} (c : ℤ) (hn : i + i' = n)
    (hm : j + j' = m) (cx : cycles k D N i j) (cy : cycles k D' N i' j') (cz : cycles k D'' N n m)
    (h : cz.1 = (c.negOnePow : ℤ) • B.specialMul N k hn cx.1 cy.1) :
    classOf k cz = (c.negOnePow : ℤ) • B.mul N k (classOf k cx) (classOf k cy) := by
  subst hn hm
  rw [B.mul_classOf k cx cy]
  refine Eq.trans ?_
    (map_zsmul ((KhR.of N k D'' (i + i') (j + j')).comp (Submodule.mkQ _)) _ _)
  exact congrArg (classOf k) (Subtype.ext h)

theorem homologyMap_classOf (f : GradedChainMap N D E d) {i j : ℤ} (c : cycles k D N i j) :
    f.homologyMap k (classOf k c) = classOf k (f.cycleMap k i j c) :=
  f.homologyMap_of i j _

/-- A property of pairs of classes is checked on classes of one bidegree each. -/
theorem classOf_induction {P : KhR N k D → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ (i j : ℤ) (c : cycles k D N i j), P (classOf k c)) (x : KhR N k D) : P x := by
  induction x using KhR.induction_on with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | of i j z =>
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact single i j c

set_option maxHeartbeats 400000 in
-- the instances of modules of chains at zero and their quotients are long to compare
theorem Beside.homologyMap_mul_swap (B' : Beside E' E E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'') (hd : d + e = d'')
    (hcomp : ∀ r r' u u' a b, h.component (B.joint (r, r')) (B'.joint (u', u))
      (B.joinAt N r r' a b) = ((D.stateDegree r * D'.stateDegree r').negOnePow : ℤ) •
        B'.joinAt N u' u (g.component r' u' b) (f.component r u a))
    {i j i' j' : ℤ} (cx : cycles k D N i j) (cy : cycles k D' N i' j') :
    h.homologyMap k (B.mul N k (classOf k cx) (classOf k cy)) = ((i * i').negOnePow : ℤ) •
      B'.mul N k (g.homologyMap k (classOf k cy)) (f.homologyMap k (classOf k cx)) := by
  rw [homologyMap_classOf, homologyMap_classOf, B.mul_classOf, homologyMap_classOf]
  exact B'.classOf_eq_zsmul_mul k (i * i') (add_comm i' i) (by omega) _ _ _
    (B.specialMap_specialMul_swap k B' f g h hcomp rfl (add_comm i' i) cx.1 cy.1)

set_option maxHeartbeats 400000 in
-- the instances of modules of chains at zero and their quotients are long to compare
theorem Beside.homologyMap_mul (B' : Beside E E' E'') (f : GradedChainMap N D E d)
    (g : GradedChainMap N D' E' e) {d'' : ℤ} (h : GradedChainMap N D'' E'' d'') (hd : d + e = d'')
    (hcomp : ∀ r r' u u' a b, h.component (B.joint (r, r')) (B'.joint (u, u'))
      (B.joinAt N r r' a b) = B'.joinAt N u u' (f.component r u a) (g.component r' u' b))
    (x : KhR N k D) (y : KhR N k D') :
    h.homologyMap k (B.mul N k x y) = B'.mul N k (f.homologyMap k x) (g.homologyMap k y) := by
  induction x using classOf_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single i j cx =>
    induction y using classOf_induction with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single i' j' cy =>
      rw [homologyMap_classOf, homologyMap_classOf, B.mul_classOf, homologyMap_classOf]
      exact B'.classOf_eq_mul k rfl (by omega) _ _ _
        (B.specialMap_specialMul k B' f g h hcomp rfl cx.1 cy.1)

variable (N)

theorem homologyMap_splitMul_both (hs : IsSideBySide D D' D'') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) (hs' : IsSideBySide E E' E'')
    (hE : E.IsUncoloured) (hE' : E'.IsUncoloured) (hE'' : E''.IsUncoloured)
    (f : GradedChainMap N D E d) (g : GradedChainMap N D' E' e) {d'' : ℤ} (hd : d + e = d'')
    (h : GradedChainMap N D'' E'' d'')
    (comp : ∀ (r : D.State) (r' : D'.State) (t : D''.State) (u : E.State) (u' : E'.State)
      (v : E''.State) (F : FoamBetween PlaneWeb.empty (D.resolution r))
      (G : FoamBetween PlaneWeb.empty (D'.resolution r'))
      (W : FoamBetween PlaneWeb.empty (D''.resolution t))
      (_ : IsJointState r r' t) (_ : IsJointState u u' v) (_ : IsFoamUnion F G W)
      (V : WebUnion (E.resolution u) (E'.resolution u') (E''.resolution v)),
      h.component t v (StateSpace.foamClass N ℤ W) =
        joinMap V (E.hasIntegralSplitting_resolution N u) (E'.hasIntegralSplitting_resolution N u')
          (f.component r u (StateSpace.foamClass N ℤ F))
          (g.component r' u' (StateSpace.foamClass N ℤ G)))
    (x : KhR N k D) (y : KhR N k D') :
    h.homologyMap k (splitMul N k hs x y) =
      splitMul N k hs' (f.homologyMap k x) (g.homologyMap k y) := by
  obtain ⟨B, eB⟩ := exists_splitMul_eq N k hs hD hD' hD''
  obtain ⟨B', eB'⟩ := exists_splitMul_eq N k hs' hE hE' hE''
  rw [eB, eB']
  exact B.homologyMap_mul k B' f g h hd (B.component_join B' f g h comp) x y

/-- **Exchanged sides**: the sign is that of the homological degrees. -/
theorem homologyMap_splitMul_swap (hs : IsSideBySide D D' D'') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) (hs' : IsSideBySide E' E E'')
    (hE : E.IsUncoloured) (hE' : E'.IsUncoloured) (hE'' : E''.IsUncoloured)
    (f : GradedChainMap N D E d) (g : GradedChainMap N D' E' e) {d'' : ℤ} (hd : d + e = d'')
    (h : GradedChainMap N D'' E'' d'')
    (comp : ∀ (r : D.State) (r' : D'.State) (t : D''.State) (u : E.State) (u' : E'.State)
      (v : E''.State) (F : FoamBetween PlaneWeb.empty (D.resolution r))
      (G : FoamBetween PlaneWeb.empty (D'.resolution r'))
      (W : FoamBetween PlaneWeb.empty (D''.resolution t))
      (_ : IsJointState r r' t) (_ : IsJointState u' u v) (_ : IsFoamUnion F G W)
      (V : WebUnion (E'.resolution u') (E.resolution u) (E''.resolution v)),
      h.component t v (StateSpace.foamClass N ℤ W) =
        ((D.stateDegree r * D'.stateDegree r').negOnePow : ℤ) •
          joinMap V (E'.hasIntegralSplitting_resolution N u')
            (E.hasIntegralSplitting_resolution N u)
            (g.component r' u' (StateSpace.foamClass N ℤ G))
            (f.component r u (StateSpace.foamClass N ℤ F)))
    {p q : ℤ × ℤ} {x : KhR N k D} (hx : x ∈ KhR.part N k D p) {y : KhR N k D'}
    (hy : y ∈ KhR.part N k D' q) :
    h.homologyMap k (splitMul N k hs x y) =
      ((p.1 * q.1).negOnePow : ℤ) •
        splitMul N k hs' (g.homologyMap k y) (f.homologyMap k x) := by
  obtain ⟨B, eB⟩ := exists_splitMul_eq N k hs hD hD' hD''
  obtain ⟨B', eB'⟩ := exists_splitMul_eq N k hs' hE' hE hE''
  obtain ⟨cx, rfl⟩ := exists_classOf k hx
  obtain ⟨cy, rfl⟩ := exists_classOf k hy
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  rw [eB, eB']
  exact B.homologyMap_mul_swap k B' f g h hd (B.component_join_swap B' f g h comp) cx cy

/-- The identity chain map. -/
noncomputable def idChainMap (D : DrawnDiagram) : GradedChainMap N D D 0 where
  toFun _ := LinearMap.id
  comm _ _ := rfl
  shifts _ _ x hx := by rwa [add_zero]

theorem idChainMap_component (D : DrawnDiagram) (r u : D.State)
    (a : StateSpace N ℤ (D.resolution r)) :
    (idChainMap N D).component r u a =
      chainAt D N (D.stateDegree r) u (Pi.single ⟨r, rfl⟩ a) :=
  (chainAt_toFun_single (idChainMap N D) ⟨r, rfl⟩ u a).symm

theorem homologyMap_idChainMap (D : DrawnDiagram) (x : KhR N k D) :
    (idChainMap N D).homologyMap k x = x := by
  suffices key : (idChainMap N D).homologyMap k = LinearMap.id from LinearMap.congr_fun key x
  refine KhR.hom_ext fun i j z => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  show (idChainMap N D).homologyMap k (classOf k (i := i) (j := j) c) = classOf k c
  rw [homologyMap_classOf]
  have e : ∀ {m : ℤ} (hm : m = j) (c' : cycles k D N i m), c'.1 = c.1 →
      classOf k c' = classOf k (i := i) (j := j) c := by
    rintro m rfl c' h
    exact congrArg (classOf k) (Subtype.ext h)
  refine e (add_zero j) _ ?_
  show (idChainMap N D).specialMap k i c.1 = c.1
  generalize c.1 = a
  induction a using specialChain_induction with
  | zero => rw [map_zero]
  | add a a' ha ha' => rw [map_add, ha, ha']
  | tmul a x => rfl

theorem homologyMap_splitMul_left (hs : IsSideBySide D D' D'') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) (hs' : IsSideBySide E D' E'')
    (hE : E.IsUncoloured) (hE'' : E''.IsUncoloured) (f : GradedChainMap N D E d)
    (f'' : GradedChainMap N D'' E'' d)
    (zero : ∀ (r : D.State) (r' : D'.State) (t : D''.State) (u : E.State) (u' : D'.State)
      (v : E''.State), IsJointState r r' t → IsJointState u u' v → u' ≠ r' →
      f''.component t v = 0)
    (comp : ∀ (r : D.State) (r' : D'.State) (t : D''.State) (u : E.State) (v : E''.State)
      (F : FoamBetween PlaneWeb.empty (D.resolution r))
      (G : FoamBetween PlaneWeb.empty (D'.resolution r'))
      (W : FoamBetween PlaneWeb.empty (D''.resolution t))
      (_ : IsJointState r r' t) (_ : IsJointState u r' v) (_ : IsFoamUnion F G W)
      (V : WebUnion (E.resolution u) (D'.resolution r') (E''.resolution v)),
      f''.component t v (StateSpace.foamClass N ℤ W) =
        joinMap V (E.hasIntegralSplitting_resolution N u) (D'.hasIntegralSplitting_resolution N r')
          (f.component r u (StateSpace.foamClass N ℤ F)) (StateSpace.foamClass N ℤ G))
    (x : KhR N k D) (y : KhR N k D') :
    f''.homologyMap k (splitMul N k hs x y) = splitMul N k hs' (f.homologyMap k x) y := by
  classical
  rw [homologyMap_splitMul_both N k hs hD hD' hD'' hs' hE hD' hE'' f (idChainMap N D') (add_zero d)
    f'' ?_ x y, homologyMap_idChainMap]
  intro r r' t u u' v F G W ht hv hW V
  by_cases hu : u' = r'
  · subst hu
    rw [comp r u' t u v F G W ht hv hW V, idChainMap_component,
      chainAt_of_eq (i := D'.stateDegree u') ⟨u', rfl⟩, Pi.single_eq_same]
  · rw [zero r r' t u u' v ht hv hu, LinearMap.zero_apply, idChainMap_component,
      chainAt_single_ne _ hu, map_zero]

theorem homologyMap_splitMul_right (hs : IsSideBySide D D' D'') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) (hs' : IsSideBySide D E' E'')
    (hE' : E'.IsUncoloured) (hE'' : E''.IsUncoloured) (f : GradedChainMap N D' E' d)
    (f'' : GradedChainMap N D'' E'' d)
    (zero : ∀ (r : D.State) (r' : D'.State) (t : D''.State) (u : D.State) (u' : E'.State)
      (v : E''.State), IsJointState r r' t → IsJointState u u' v → u ≠ r →
      f''.component t v = 0)
    (comp : ∀ (r : D.State) (r' : D'.State) (t : D''.State) (u : E'.State) (v : E''.State)
      (F : FoamBetween PlaneWeb.empty (D.resolution r))
      (G : FoamBetween PlaneWeb.empty (D'.resolution r'))
      (W : FoamBetween PlaneWeb.empty (D''.resolution t))
      (_ : IsJointState r r' t) (_ : IsJointState r u v) (_ : IsFoamUnion F G W)
      (V : WebUnion (D.resolution r) (E'.resolution u) (E''.resolution v)),
      f''.component t v (StateSpace.foamClass N ℤ W) =
        joinMap V (D.hasIntegralSplitting_resolution N r) (E'.hasIntegralSplitting_resolution N u)
          (StateSpace.foamClass N ℤ F) (f.component r' u (StateSpace.foamClass N ℤ G)))
    (x : KhR N k D) (y : KhR N k D') :
    f''.homologyMap k (splitMul N k hs x y) = splitMul N k hs' x (f.homologyMap k y) := by
  classical
  rw [homologyMap_splitMul_both N k hs hD hD' hD'' hs' hD hE' hE'' (idChainMap N D) f (zero_add d)
    f'' ?_ x y, homologyMap_idChainMap]
  intro r r' t u u' v F G W ht hv hW V
  by_cases hu : u = r
  · subst hu
    rw [comp u r' t u' v F G W ht hv hW V, idChainMap_component,
      chainAt_of_eq (i := D.stateDegree u) ⟨u, rfl⟩, Pi.single_eq_same]
  · rw [zero r r' t u u' v ht hv hu, LinearMap.zero_apply, idChainMap_component,
      chainAt_single_ne _ hu, map_zero, LinearMap.zero_apply]

end FurtherProofs.SplitProduct
