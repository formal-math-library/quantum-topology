import Canon.Lemmas.Algebra.Lie.Bialgebra.OfAbelian
import Canon.Lemmas.Lie.Cohomology.Basic
import Canon.Lemmas.Quantization.DrinfeldYetter.Tensor
import Canon.Published.LieBialgebra.DrinfeldYetter

/-!
# Drinfeld–Yetter modules with two conventions of sign

A dimodule `LieBialgebra.Dimodule` and a Drinfeld–Yetter module
`Published.LieBialgebra.DrinfeldYetterModule` of a Lie bialgebra with cobracket `δ` have an action
and a coaction, and the laws that involve `δ` have opposite signs. So the dimodules of a Lie
bialgebra are the Drinfeld–Yetter modules of the Lie bialgebra with the opposite cobracket `-δ`,
with the same action and coaction. Trivial modules, morphisms and the infinitesimal braiding agree.

Over one Lie bialgebra the two notions correspond when the coaction is negated, and this negates the
infinitesimal braiding. An example shows that the sign cannot be left out.

## Main results

* `Published.Links.DrinfeldYetter.equiv`: the two kinds of modules.
* `Published.Links.DrinfeldYetter.equiv_trivial`, `isHom_iff`, `casimir_eq`: trivial modules,
  morphisms and the infinitesimal braiding.
* `Published.Links.DrinfeldYetter.neg`, `casimir_neg`: the same over one Lie bialgebra.
* `Published.Links.DrinfeldYetter.exists_forall_coact_ne`: the sign matters.
-/

open TensorProduct LieBialgebra

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable section

namespace Published.Links.DrinfeldYetter

open Published.LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W] [Module k W]

/-- The Lie bialgebra with the opposite cobracket. -/
def opposite (L : LieBialgebra k g) : LieBialgebra k g where
  cobracket := -L.cobracket
  cobracket_mem_span x := neg_mem (L.cobracket_mem_span x)
  coJacobi := by
    simpa only [LinearMap.lTensor_neg, LinearMap.rTensor_neg, LinearMap.neg_comp,
      LinearMap.comp_neg, neg_neg] using L.coJacobi
  cocycle := (LieModule.Cohomology.d₁₂_eq_zero_iff _).2 fun x y => by
    have h := (LieModule.Cohomology.d₁₂_eq_zero_iff _).1 L.cocycle x y
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, h, lie_neg, lie_neg]
    abel

@[simp]
theorem opposite_cobracket (L : LieBialgebra k g) : (opposite L).cobracket = -L.cobracket := rfl

/-! ### The modules -/

section Action

variable [LieRingModule g V] [LieModule k g V]

variable (k g V) in
/-- The action of a Lie algebra on a Lie module as a linear map to the endomorphisms. -/
def act : g →ₗ[k] Module.End k V := (LieModule.toEnd k g V : g →ₗ[k] Module.End k V)

@[simp]
theorem act_apply (x : g) (v : V) : act k g V x v = ⁅x, v⁆ := rfl

/-- The map `p ⊗ q ⊗ v ↦ p ⊗ q v`, written in two ways. -/
theorem insertAct_act (t : g ⊗[k] g) (v : V) :
    insertAct (act k g V) t v =
      (actionMap k g V).lTensor g (TensorProduct.assoc k g g V (t ⊗ₜ[k] v)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [actionMap]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_tmul, hs, ht]

/-- The action on `g ⊗ V` is the sum of the actions on the two factors. -/
theorem lie_eq (x : g) (t : g ⊗[k] V) :
    ⁅x, t⁆ = ((LieModule.toEnd k g g x).rTensor V + (act k g V x).lTensor g) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [TensorProduct.LieModule.lie_tmul_right]
  | add s t hs ht => rw [lie_add, hs, ht, map_add]

/-- A Drinfeld–Yetter module over the Lie bialgebra with the opposite cobracket as a dimodule, with
the same action and coaction. -/
def toDimodule {L : LieBialgebra k g} (M : DrinfeldYetterModule (opposite L) V) :
    Dimodule L V where
  act := act k g V
  coact := M.coaction
  act_lie x y := by
    ext v
    simp
  coact_act x := by
    ext v
    have h := M.coaction_lie x v
    rw [lie_eq, opposite_cobracket, LinearMap.neg_apply, neg_tmul, map_neg, map_neg, sub_neg_eq_add,
      ← insertAct_act] at h
    exact h
  coassoc := by
    have h := M.comodule
    rw [opposite_cobracket, LinearMap.rTensor_neg, LinearMap.neg_comp, LinearMap.comp_neg] at h
    linear_combination (norm := abel) h

/-- A dimodule whose action is that of a Lie module as a Drinfeld–Yetter module over the Lie
bialgebra with the opposite cobracket. -/
def ofDimodule {L : LieBialgebra k g} (a : Dimodule L V) (ha : ∀ x v, a.act x v = ⁅x, v⁆) :
    DrinfeldYetterModule (opposite L) V where
  coaction := a.coact
  comodule := by
    have h := a.coassoc
    rw [opposite_cobracket, LinearMap.rTensor_neg, LinearMap.neg_comp, LinearMap.comp_neg]
    linear_combination (norm := abel) h
  coaction_lie x v := by
    have h := LinearMap.congr_fun (a.coact_act x) v
    rw [show a.act = act k g V from LinearMap.ext fun x => LinearMap.ext (ha x)] at h
    rw [lie_eq, opposite_cobracket, LinearMap.neg_apply, neg_tmul, map_neg, map_neg, sub_neg_eq_add,
      ← insertAct_act]
    exact h

end Action

/-- The action of a dimodule as the action of a Lie module. -/
@[reducible]
def lieRingModule {L : LieBialgebra k g} (a : Dimodule L V) : LieRingModule g V where
  bracket x v := a.act x v
  add_lie x y v := by simp
  lie_add x v w := by simp
  leibniz_lie x y v := by simp [a.act_lie]

/-- The action of a dimodule is linear over the ground ring. -/
theorem lieModule {L : LieBialgebra k g} (a : Dimodule L V) :
    letI := lieRingModule a
    LieModule k g V :=
  letI := lieRingModule a
  { smul_lie := fun c x v => LinearMap.congr_fun (map_smul a.act c x) v
    lie_smul := fun c x v => map_smul (a.act x) c v }

/-- **Drinfeld–Yetter modules.** The dimodules `LieBialgebra.Dimodule L V` on a module `V` are the
actions of `g` on `V` with a Drinfeld–Yetter module `Published.LieBialgebra.DrinfeldYetterModule`
over the Lie bialgebra with the opposite cobracket; the action and the coaction are the same. -/
def equiv (L : LieBialgebra k g) (V : Type w) [AddCommGroup V] [Module k V] :
    (Σ' (_ : LieRingModule g V) (_ : LieModule k g V), DrinfeldYetterModule (opposite L) V) ≃
      Dimodule L V where
  toFun p :=
    letI := p.1
    haveI := p.2.1
    toDimodule p.2.2
  invFun a :=
    letI := lieRingModule a
    haveI := lieModule a
    ⟨lieRingModule a, lieModule a, ofDimodule a fun _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Operations

variable {L : LieBialgebra k g} [LieRingModule g V] [LieModule k g V] [LieRingModule g W]
  [LieModule k g W]

@[simp]
theorem equiv_act (M : DrinfeldYetterModule (opposite L) V) (x : g) (v : V) :
    (equiv L V ⟨_, ‹_›, M⟩).act x v = ⁅x, v⁆ := rfl

@[simp]
theorem equiv_coact (M : DrinfeldYetterModule (opposite L) V) :
    (equiv L V ⟨_, ‹_›, M⟩).coact = M.coaction := rfl

/-- **Trivial Drinfeld–Yetter modules.** `LieBialgebra.Dimodule.trivial` is
`Published.LieBialgebra.DrinfeldYetterModule.trivial`. -/
theorem equiv_trivial [LieModule.IsTrivial g V] :
    equiv L V ⟨_, ‹_›, .trivial (opposite L) V⟩ = Dimodule.trivial L V := by
  have h : act k g V = 0 := by
    ext x v
    exact trivial_lie_zero g V x v
  change toDimodule (.trivial (opposite L) V) = _
  simp only [toDimodule, Dimodule.trivial, h]
  rfl

/-- **Morphisms of Drinfeld–Yetter modules.** Over a homomorphism of Lie algebras the morphisms
`LieBialgebra.Dimodule.IsHom` are `Published.LieBialgebra.DrinfeldYetterModule.IsHom`. -/
theorem isHom_iff {g' : Type*} [LieRing g'] [LieAlgebra k g'] {L' : LieBialgebra k g'}
    {V' : Type*} [AddCommGroup V'] [Module k V'] [LieRingModule g' V'] [LieModule k g' V']
    (φ : g →ₗ⁅k⁆ g') (M : DrinfeldYetterModule (opposite L) V)
    (M' : DrinfeldYetterModule (opposite L') V') (f : V →ₗ[k] V') :
    M.IsHom φ M' f ↔
      Dimodule.IsHom (φ : g →ₗ[k] g') (equiv L V ⟨_, ‹_›, M⟩) (equiv L' V' ⟨_, ‹_›, M'⟩) f :=
  ⟨fun h => ⟨fun x => LinearMap.ext (h.map_lie x), h.map_coaction⟩,
    fun h => ⟨fun x => LinearMap.congr_fun (h.map_act x), h.map_coact⟩⟩

/-- **The infinitesimal braiding of Drinfeld–Yetter modules.** The operator
`Published.LieBialgebra.DrinfeldYetterModule.casimir` of a tensor product is
`LieBialgebra.Dimodule.casimir` for the structures of the two factors. -/
theorem casimir_eq (M : DrinfeldYetterModule (opposite L) V)
    (N : DrinfeldYetterModule (opposite L) W) :
    M.casimir N = Dimodule.casimir ((equiv L V ⟨_, ‹_›, M⟩).rTensor W)
      ((equiv L W ⟨_, ‹_›, N⟩).lTensor V) := by
  have h1 : ((toDimodule N).lTensor V).actMap =
      (actionMap k g W).lTensor V ∘ₗ (TensorProduct.leftComm k g V W).toLinearMap :=
    TensorProduct.ext' fun x t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp [toDimodule, actionMap]
      | add s t hs ht => rw [tmul_add, map_add, map_add, hs, ht]
  have h2 : ((toDimodule M).rTensor W).actMap =
      (actionMap k g V).rTensor W ∘ₗ (TensorProduct.assoc k g V W).symm.toLinearMap :=
    TensorProduct.ext' fun x t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp [toDimodule, actionMap]
      | add s t hs ht => rw [tmul_add, map_add, map_add, hs, ht]
  change _ = Dimodule.casimir ((toDimodule M).rTensor W) ((toDimodule N).lTensor V)
  rw [Dimodule.casimir, add_comm, Dimodule.contract, Dimodule.contract, h1, h2]
  rfl

/-! ### The sign -/

/-- A Drinfeld–Yetter module with the negated coaction is one over the Lie bialgebra with the
opposite cobracket. With `equiv` this makes it a dimodule over the same Lie bialgebra. -/
def neg (M : DrinfeldYetterModule L V) : DrinfeldYetterModule (opposite L) V where
  coaction := -M.coaction
  comodule := by
    simpa only [opposite_cobracket, LinearMap.lTensor_neg, LinearMap.rTensor_neg,
      LinearMap.neg_comp, LinearMap.comp_neg, neg_neg] using M.comodule
  coaction_lie x v := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, M.coaction_lie, lie_neg, opposite_cobracket,
      LinearMap.neg_apply, neg_tmul, map_neg, map_neg]
    abel

/-- Negating the coactions negates the infinitesimal braiding. -/
theorem casimir_neg (M : DrinfeldYetterModule L V) (N : DrinfeldYetterModule L W) :
    (neg M).casimir (neg N) = -M.casimir N := by
  simp only [DrinfeldYetterModule.casimir, neg, LinearMap.lTensor_neg, LinearMap.rTensor_neg,
    LinearMap.comp_neg, neg_add]

end Operations

/-- The sign cannot be left out: on the abelian Lie algebra `ℚ²` with `δ a = a ⊗ b - b ⊗ a` and
`δ b = 0` the coaction `-δ` makes `ℚ²`, with the zero action, a Drinfeld–Yetter module, and it is
not the coaction of a dimodule over the same Lie bialgebra. -/
theorem exists_forall_coact_ne :
    ∃ (L : LieBialgebra ℚ (ℚ × ℚ)) (M : DrinfeldYetterModule L (ℚ × ℚ)),
      ∀ a : Dimodule L (ℚ × ℚ), a.coact ≠ M.coaction := by
  let a : ℚ × ℚ := (1, 0)
  let b : ℚ × ℚ := (0, 1)
  have : IsLieAbelian (ℚ × ℚ) := isMulCommutative_iff_isLieAbelian.1 inferInstance
  let L : LieBialgebra ℚ (ℚ × ℚ) := ofAbelian (LinearMap.fst ℚ ℚ ℚ) a b rfl
  have hL : ∀ x, L.cobracket x = x.1 • (a ⊗ₜ b - b ⊗ₜ a) := fun x => rfl
  have ha : L.cobracket a = a ⊗ₜ b - b ⊗ₜ a := (hL a).trans (one_smul ℚ _)
  have hb : L.cobracket b = 0 := (hL b).trans (zero_smul ℚ _)
  have h0 : actionMap ℚ (ℚ × ℚ) (ℚ × ℚ) = 0 := TensorProduct.ext' fun x y => by
    simp [actionMap, trivial_lie_zero]
  have h1 : ∀ (x : ℚ × ℚ) (t : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)), ⁅x, t⁆ = 0 := fun x t => by
    induction t using TensorProduct.induction_on with
    | zero => exact lie_zero x
    | tmul u v => simp [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero]
    | add s t hs ht => rw [lie_add, hs, ht, add_zero]
  refine ⟨L, ⟨-L.cobracket, LinearMap.ext fun x => ?_, fun x v => ?_⟩, fun M hM => ?_⟩
  · simp [hL x, ha, hb, tmul_sub, sub_tmul]
    module
  · rw [h0, h1, trivial_lie_zero, map_zero, LinearMap.lTensor_zero, LinearMap.zero_apply, sub_zero]
  · have h := LinearMap.congr_fun M.coassoc a
    rw [hM] at h
    simp [ha, hb, tmul_sub, sub_tmul] at h
    have h2 := congrArg (TensorProduct.lift (LinearMap.lsmul ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) ∘ₗ
      LinearMap.lTensor _ (TensorProduct.lift (LinearMap.lsmul ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) ∘ₗ
        LinearMap.lTensor _ (LinearMap.snd ℚ ℚ ℚ))) h
    norm_num [a, b] at h2

end Published.Links.DrinfeldYetter
