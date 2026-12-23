/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Product

/-!
# The exchange of the factors of an exterior product

A pairing with exchanged factors has the exchanged tensor product and products of frames, and the
classes commute: a product of `x` and `y` is one of `y` and `x`.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exchange`: the pairing with exchanged factors.
* `KTheory.CompactOperatorBundle.Pairing.IsProduct.comm`: the product is symmetric.
-/

noncomputable section

namespace KTheory

/-- A map of unital algebras takes a lift to the lift of any map with the values of the
composite. -/
theorem algHom_lift_eq {W W' A : Type*} [Semiring W] [Algebra ℂ W] [Semiring W'] [Algebra ℂ W']
    [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (F : W →ₐ[ℂ] W')
    (k : A →ₙₐ[ℂ] W) (k' : A →ₙₐ[ℂ] W') (h : ∀ a, F (k a) = k' a) (u : Unitization ℂ A) :
    F (Unitization.lift k u) = Unitization.lift k' u := by
  simp [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, h]

/-- A map that takes a product of commuting maps to their exchanged pair takes solutions of the
equation to solutions of the exchanged one. -/
theorem map_cross_eq_exchange {G R S T D D' : Type*} [Group G] [TopologicalSpace G] [Semiring R]
    [Algebra ℂ R] [Semiring S] [Algebra ℂ S] [Semiring T] [Algebra ℂ T] [Semiring D] [Algebra ℂ D]
    [Semiring D'] [Algebra ℂ D'] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}
    {γ : G →* (T →ₐ[ℂ] T)} {δ : G →* (D →ₐ[ℂ] D)} {δ' : G →* (D' →ₐ[ℂ] D')}
    (i : CommutingMaps α β δ) (i' : CommutingMaps β α δ') {t : T →ₐ[ℂ] D}
    (ht : ∀ g u, t (γ g u) = δ g (t u)) {t' : T →ₐ[ℂ] D'} (ht' : ∀ g u, t' (γ g u) = δ' g (t' u))
    {Φ : D →ₐ[ℂ] D'} (hΦ : ∀ g u, Φ (δ g u) = δ' g (Φ u))
    (hl : ∀ u, Φ (i.left u) = i'.right u) (hr : ∀ u, Φ (i.right u) = i'.left u)
    (hc : ∀ u, Φ (t u) = t' u) {x : equivariantK0 α} {y : equivariantK0 β} {z : equivariantK0 γ}
    (h : equivariantK0.map t ht z = equivariantK0.cross i x y) :
    equivariantK0.map t' ht' z = equivariantK0.cross i' y x := by
  have hk : ∀ g u, Φ.comp t (γ g u) = δ' g (Φ.comp t u) := fun g u => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ht, hΦ]
  have hp : IsCommutingPair α β δ' (Φ.comp i.left) (Φ.comp i.right) :=
    ⟨fun a b => (i.commute a b).map Φ,
      fun g a => by rw [AlgHom.comp_apply, AlgHom.comp_apply, i.left_comm, hΦ],
      fun g b => by rw [AlgHom.comp_apply, AlgHom.comp_apply, i.right_comm, hΦ]⟩
  have hp' : IsCommutingPair α β δ' i'.right i'.left :=
    ⟨fun a b => (i'.commute b a).symm, i'.right_comm, i'.left_comm⟩
  calc equivariantK0.map t' ht' z = equivariantK0.map (Φ.comp t) hk z := by
        rw [k0_map_congr (AlgHom.ext fun u => (hc u).symm) ht' hk]
    _ = equivariantK0.map Φ hΦ (equivariantK0.map t ht z) := (k0_map_map t ht Φ hΦ hk z).symm
    _ = k0Product hp x y := by rw [h, i.cross_eq_k0Product, map_k0Product _ Φ hΦ hp]
    _ = k0Product hp' x y := by rw [k0Product_congr (AlgHom.ext hl) (AlgHom.ext hr) hp hp']
    _ = equivariantK0.cross i' y x := by
      rw [i'.cross_eq_k0Product, ← k0Product_comm hp' i'.isCommutingPair]

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {f' : EquivariantMap G (X₂ × X₁) X}

/-- The pairing with exchanged factors. -/
def exchange (μ : Pairing τ₁ τ₂ τ f) (hf : ∀ x y, f'.1 (y, x) = f.1 (x, y)) :
    Pairing τ₂ τ₁ τ f' where
  tensor := μ.tensor.flip
  inner_tensor v v' w w' := (μ.inner_tensor w w' v v').trans (mul_comm _ _)
  dense_tensor := by
    have h : (Set.range fun q : H₂ × H₁ => μ.tensor.flip q.1 q.2) =
        Set.range fun q : H₁ × H₂ => μ.tensor q.1 q.2 :=
      (Equiv.prodComm H₂ H₁).surjective.range_comp fun q : H₁ × H₂ => μ.tensor q.1 q.2
    rw [h]
    exact μ.dense_tensor
  left := μ.right
  left_tensor T v w := μ.right_tensor T w v
  right := μ.left
  right_tensor T v w := μ.left_tensor T w v
  frame q p := μ.frame p q
  continuous_frame := μ.continuous_frame.comp continuous_swap
  proj_frame q p := (μ.proj_frame p q).trans (hf _ _).symm
  frame_smul g q p := μ.frame_smul g p q
  frame_act_left q p u := μ.frame_act_right p q u
  frame_act_right q p v := μ.frame_act_left p q v

variable (H τ₁ τ₂) in
/-- The exchange of the two factors in the ambient algebras. -/
def ambientExchange : Ambient H τ₁ τ₂ →ₐ[ℂ] Ambient H τ₂ τ₁ where
  toFun x := (x.2.1, x.1, fun q p => x.2.2 p q)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₂ τ₁ τ f'}

/-- **The exterior product is symmetric.** -/
theorem IsProduct.comm {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z : equivariantK0 τ.action} (h : μ.IsProduct x y z)
    (hframe : ∀ p q, μ'.frame q p = μ.frame p q)
    (hl : μ'.left = μ.right) (hr : μ'.right = μ.left) : μ'.IsProduct y x z := by
  have hL := algHom_lift_eq (ambientExchange H τ₁ τ₂) μ.ofLeft μ'.ofRight fun a =>
    Prod.ext rfl (Prod.ext rfl (funext fun q => funext fun p =>
      (DFunLike.congr_fun hr (a.1 p)).symm))
  have hR := algHom_lift_eq (ambientExchange H τ₁ τ₂) μ.ofRight μ'.ofLeft fun b =>
    Prod.ext rfl (Prod.ext rfl (funext fun q => funext fun p =>
      (DFunLike.congr_fun hl (b.1 q)).symm))
  have hT := algHom_lift_eq (ambientExchange H τ₁ τ₂) μ.ofTarget μ'.ofTarget fun c =>
    Prod.ext rfl (Prod.ext rfl (funext fun q => funext fun p =>
      congrArg c.1 (hframe p q).symm))
  have hle : μ.productAlgebra.map (ambientExchange H τ₁ τ₂) ≤ μ'.productAlgebra := by
    simp only [productAlgebra, Algebra.map_sup, ← AlgHom.range_comp]
    refine sup_le (sup_le ?_ ?_) ?_ <;> rintro _ ⟨u, rfl⟩
    · exact (hL u).symm ▸ (μ'.commutingMaps.right u).2
    · exact (hR u).symm ▸ (μ'.commutingMaps.left u).2
    · exact (hT u).symm ▸ (μ'.targetMap u).2
  let Φ : μ.productAlgebra →ₐ[ℂ] μ'.productAlgebra :=
    ((ambientExchange H τ₁ τ₂).comp μ.productAlgebra.val).codRestrict _
      fun e => hle ⟨e.1, e.2, rfl⟩
  have hΦ : ∀ g e, Φ (μ.productAction g e) = μ'.productAction g (Φ e) := fun _ _ => Subtype.ext rfl
  have hf : ⇑f'.1 = f.1 ∘ Homeomorph.prodComm X₂ X₁ := funext fun q => by
    obtain ⟨p, hp⟩ := τ₁.surjective_proj q.2
    obtain ⟨r, hr⟩ := τ₂.surjective_proj q.1
    rw [← Prod.mk.eta (p := q), ← hp, ← hr, ← μ'.proj_frame, hframe, μ.proj_frame]
    rfl
  exact ⟨hf ▸ h.isHomeomorph.comp (Homeomorph.prodComm X₂ X₁).isHomeomorph, h.augmentation_right,
    h.augmentation_left, h.augmentation_product,
    map_cross_eq_exchange μ.commutingMaps μ'.commutingMaps μ.targetMap_action
      μ'.targetMap_action hΦ (fun u => Subtype.ext (hL u)) (fun u => Subtype.ext (hR u))
      (fun u => Subtype.ext (hT u)) h.map_eq_cross⟩

end CompactOperatorBundle.Pairing

end KTheory
