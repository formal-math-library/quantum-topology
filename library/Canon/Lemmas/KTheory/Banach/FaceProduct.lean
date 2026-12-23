/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SplitFaces
import Canon.Lemmas.KTheory.Banach.TensorAssoc

/-!
# Products supported away from the faces

Two commuting maps to an algebra with face maps, each face map scalar on one of them and fixed on
the other, multiply classes of rank zero to a class of the common scalar values of the faces.  If
an algebra embeds over the subalgebra that the maps span, the product there is the image of this
class.

## Main results

* `KTheory.exists_map_faceKernel_eq_k0Product`: the class of a product.
* `KTheory.map_transfer_eq_k0Product`: its image in an algebra that embeds.
* `KTheory.eq_of_bracketings`: the two bracketings of three factors give one class.
-/

noncomputable section

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
/-- A commuting pair followed by an equivariant map is a commuting pair. -/
theorem IsCommutingPair.map {A B R S : Type*} [Semiring A] [Algebra ℂ A] [Semiring B]
    [Algebra ℂ B] [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
    {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)} {ρ : G →* (R →ₐ[ℂ] R)}
    {ρ' : G →* (S →ₐ[ℂ] S)} {f : A →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} (h : IsCommutingPair α β ρ f g)
    (q : R →ₐ[ℂ] S) (hq : ∀ k r, q (ρ k r) = ρ' k (q r)) :
    IsCommutingPair α β ρ' (q.comp f) (q.comp g) :=
  ⟨fun a b => (h.commute a b).map q,
    fun k a => by rw [AlgHom.comp_apply, AlgHom.comp_apply, h.equivariant_left, hq],
    fun k b => by rw [AlgHom.comp_apply, AlgHom.comp_apply, h.equivariant_right, hq]⟩

/-- A product vanishes when the first map factors through an augmentation that kills the first
class. -/
theorem k0Product_eq_zero_of_left {A B R : Type*} [Semiring A] [Algebra ℂ A] [Semiring B]
    [Algebra ℂ B] [Semiring R] [Algebra ℂ R] {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)}
    {ρ : G →* (R →ₐ[ℂ] R)} {f : A →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} (h : IsCommutingPair α β ρ f g)
    {η : A →ₐ[ℂ] ℂ} (hη : ∀ k a, η (α k a) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) k (η a))
    (hf : ∀ a, f a = algebraMap ℂ R (η a)) {x : equivariantK0 α}
    (hx : equivariantK0.map η hη x = 0) (y : equivariantK0 β) : k0Product h x y = 0 := by
  have h' : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) β ρ (Algebra.ofId ℂ R) g :=
    ⟨fun c b => Algebra.commute_algebraMap_left c (g b),
      fun k c => ((ρ k).commutes c).symm, h.equivariant_right⟩
  have h'' : IsCommutingPair α β ρ ((Algebra.ofId ℂ R).comp η) (g.comp (AlgHom.id ℂ B)) :=
    ⟨fun a b => Algebra.commute_algebraMap_left _ _,
      fun k a => by simp [Algebra.ofId_apply, ← hf, h.equivariant_left],
      fun k b => h.equivariant_right k b⟩
  rw [k0Product_congr (AlgHom.ext hf) (AlgHom.comp_id g).symm h h'',
    ← k0Product_map h' η hη (AlgHom.id ℂ B) (fun _ _ => rfl), hx, map_zero, AddMonoidHom.zero_apply]

/-- A product vanishes when the second map factors through an augmentation that kills the second
class. -/
theorem k0Product_eq_zero_of_right {A B R : Type*} [Semiring A] [Algebra ℂ A] [Semiring B]
    [Algebra ℂ B] [Semiring R] [Algebra ℂ R] {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)}
    {ρ : G →* (R →ₐ[ℂ] R)} {f : A →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} (h : IsCommutingPair α β ρ f g)
    {η : B →ₐ[ℂ] ℂ} (hη : ∀ k b, η (β k b) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) k (η b))
    (hg : ∀ b, g b = algebraMap ℂ R (η b)) (x : equivariantK0 α) {y : equivariantK0 β}
    (hy : equivariantK0.map η hη y = 0) : k0Product h x y = 0 := by
  have h' : IsCommutingPair β α ρ g f :=
    ⟨fun b a => (h.commute a b).symm, h.equivariant_right, h.equivariant_left⟩
  rw [k0Product_comm h' h y x]
  exact k0Product_eq_zero_of_left h' hη hg hy x

/-- The product is natural in the first factor alone. -/
theorem k0Product_map_left {A A' B R : Type*} [Semiring A] [Algebra ℂ A] [Semiring A']
    [Algebra ℂ A'] [Semiring B] [Algebra ℂ B] [Semiring R] [Algebra ℂ R]
    {α : G →* (A →ₐ[ℂ] A)} {α' : G →* (A' →ₐ[ℂ] A')} {β : G →* (B →ₐ[ℂ] B)}
    {ρ : G →* (R →ₐ[ℂ] R)} {f : A →ₐ[ℂ] R} {f' : A' →ₐ[ℂ] R} {g : B →ₐ[ℂ] R}
    (h : IsCommutingPair α β ρ f g) (h' : IsCommutingPair α' β ρ f' g) (p : A' →ₐ[ℂ] A)
    (hp : ∀ k a, p (α' k a) = α k (p a)) (he : ∀ a, f (p a) = f' a) (x : equivariantK0 α')
    (y : equivariantK0 β) : k0Product h (equivariantK0.map p hp x) y = k0Product h' x y := by
  obtain rfl : f.comp p = f' := AlgHom.ext he
  have hid : ∀ k b, AlgHom.id ℂ B (β k b) = β k (AlgHom.id ℂ B b) := fun _ _ => rfl
  have h'' : IsCommutingPair α' β ρ (f.comp p) (g.comp (AlgHom.id ℂ B)) :=
    ⟨h'.commute, h'.equivariant_left, h'.equivariant_right⟩
  rw [k0Product_congr rfl (AlgHom.comp_id g).symm h' h'',
    ← k0Product_map h p hp (AlgHom.id ℂ B) hid h'', k0_map_id hid]

/-- The product is natural in the second factor alone. -/
theorem k0Product_map_right {A B B' R : Type*} [Semiring A] [Algebra ℂ A] [Semiring B]
    [Algebra ℂ B] [Semiring B'] [Algebra ℂ B'] [Semiring R] [Algebra ℂ R]
    {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)} {β' : G →* (B' →ₐ[ℂ] B')}
    {ρ : G →* (R →ₐ[ℂ] R)} {f : A →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} {g' : B' →ₐ[ℂ] R}
    (h : IsCommutingPair α β ρ f g) (h' : IsCommutingPair α β' ρ f g') (q : B' →ₐ[ℂ] B)
    (hq : ∀ k b, q (β' k b) = β k (q b)) (he : ∀ b, g (q b) = g' b) (x : equivariantK0 α)
    (y : equivariantK0 β') : k0Product h x (equivariantK0.map q hq y) = k0Product h' x y := by
  have hs : IsCommutingPair β α ρ g f :=
    ⟨fun b a => (h.commute a b).symm, h.equivariant_right, h.equivariant_left⟩
  have hs' : IsCommutingPair β' α ρ g' f :=
    ⟨fun b a => (h'.commute a b).symm, h'.equivariant_right, h'.equivariant_left⟩
  rw [k0Product_comm hs h, k0Product_map_left hs hs' q hq he, ← k0Product_comm hs' h']

variable {W : Type*} [Ring W] [Algebra ℂ W] {σ : G →* (W →ₐ[ℂ] W)} {ε : W →ₐ[ℂ] ℂ}
  {A B : Type*} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]
  {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)} {u : A →ₐ[ℂ] W} {v : B →ₐ[ℂ] W}

omit [TopologicalSpace G] in
/-- A commuting pair into an invariant subalgebra. -/
theorem isCommutingPair_codRestrict (hp : IsCommutingPair α β σ u v) {R : Subalgebra ℂ W}
    (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) (hu : ∀ a, u a ∈ R) (hv : ∀ b, v b ∈ R) :
    IsCommutingPair α β (subalgebraAction σ R hR) (u.codRestrict R hu) (v.codRestrict R hv) :=
  ⟨fun a b => Subtype.ext (hp.commute a b).eq, fun k a => Subtype.ext (hp.equivariant_left k a),
    fun k b => Subtype.ext (hp.equivariant_right k b)⟩

omit [TopologicalSpace G] in
/-- The algebra spanned by the images of two maps is preserved by an endomorphism that preserves
both images. -/
theorem mem_sup_range_of_map_mem (Φ : W →ₐ[ℂ] W) (hu : ∀ a, Φ (u a) ∈ u.range ⊔ v.range)
    (hv : ∀ b, Φ (v b) ∈ u.range ⊔ v.range) {x : W} (hx : x ∈ u.range ⊔ v.range) :
    Φ x ∈ u.range ⊔ v.range :=
  (sup_le (a := u.range) (b := v.range) (c := (u.range ⊔ v.range).comap Φ)
    (by rintro _ ⟨a, rfl⟩; exact hu a) (by rintro _ ⟨b, rfl⟩; exact hv b)) hx

/-- **A product of classes of rank zero comes from the common scalar values of the faces.** -/
theorem exists_map_faceKernel_eq_k0Product (hε : ∀ g x, ε (σ g x) = ε x)
    {l : List (W →ₐ[ℂ] W)} (hl : ∀ e ∈ l, IsFaceMap σ ε e)
    (hcomm : ∀ e ∈ l, ∀ e' ∈ l, ∀ x, e (e' x) = e' (e x)) {ηA : A →ₐ[ℂ] ℂ} {ηB : B →ₐ[ℂ] ℂ}
    (hηA : ∀ k a, ηA (α k a) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) k (ηA a))
    (hηB : ∀ k b, ηB (β k b) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) k (ηB b))
    (hεu : ∀ a, ε (u a) = ηA a)
    (hface : ∀ e ∈ l, (∀ a, e (u a) = algebraMap ℂ W (ηA a)) ∨
      ∀ b, e (v b) = algebraMap ℂ W (ηB b))
    {R : Subalgebra ℂ W} (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) (hRe : ∀ e ∈ l, ∀ x ∈ R, e x ∈ R)
    (hu : ∀ a, u a ∈ R) (hv : ∀ b, v b ∈ R) (hp : IsCommutingPair α β σ u v)
    {x : equivariantK0 α} {y : equivariantK0 β} (hx : equivariantK0.map ηA hηA x = 0)
    (hy : equivariantK0.map ηB hηB y = 0) :
    ∃ z : equivariantK0 (subalgebraAction σ (R ⊓ faceKernel l) (inf_faceKernel_mem hR hl)),
      equivariantK0.map _ (aug_val_action (inf_faceKernel_mem hR hl) hε) z = 0 ∧
      equivariantK0.map _ (inclusion_action (inf_faceKernel_mem hR hl) hR inf_le_left) z =
        k0Product (isCommutingPair_codRestrict hp hR hu hv) x y := by
  have hp' := isCommutingPair_codRestrict hp hR hu hv
  refine exists_map_faceKernel_eq hε hl hcomm hR hRe ?_ fun e he => ?_
  · have h₁ : IsCommutingPair α β (1 : G →* (ℂ →ₐ[ℂ] ℂ))
        ((ε.comp R.val).comp (u.codRestrict R hu)) ((ε.comp R.val).comp (v.codRestrict R hv)) :=
      hp'.map (ε.comp R.val) (aug_val_action hR hε)
    rw [map_k0Product hp' _ (aug_val_action hR hε) h₁]
    exact k0Product_eq_zero_of_left h₁ hηA hεu hx y
  · have h₁ : IsCommutingPair α β (subalgebraAction σ R hR)
        ((subalgebraEnd e R (hRe e he)).comp (u.codRestrict R hu))
        ((subalgebraEnd e R (hRe e he)).comp (v.codRestrict R hv)) :=
      hp'.map _ (subalgebraEnd_action hR (hRe e he) (hl e he))
    rw [map_k0Product hp' _ (subalgebraEnd_action hR (hRe e he) (hl e he)) h₁]
    rcases hface e he with h | h
    · exact k0Product_eq_zero_of_left h₁ hηA (fun a => Subtype.ext (h a)) hx y
    · exact k0Product_eq_zero_of_right h₁ hηB (fun b => Subtype.ext (h b)) x hy

/-- **A product in an algebra that embeds over a subalgebra** is the image of a class that gives
the product in the subalgebra. -/
theorem map_transfer_eq_k0Product {D J : Type*} [Ring D] [Algebra ℂ D] [Semiring J] [Algebra ℂ J]
    {δ : G →* (D →ₐ[ℂ] D)} {γ : G →* (J →ₐ[ℂ] J)} (ψ : D →ₐ[ℂ] W) (hψ : Function.Injective ψ)
    (hψσ : ∀ g d, ψ (δ g d) = σ g (ψ d)) {f : A →ₐ[ℂ] D} {f' : B →ₐ[ℂ] D}
    (hp : IsCommutingPair α β δ f f') (hfu : ∀ a, ψ (f a) = u a) (hfv : ∀ b, ψ (f' b) = v b)
    {R : Subalgebra ℂ W} (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) (hle : R ≤ ψ.range)
    (hu : ∀ a, u a ∈ R) (hv : ∀ b, v b ∈ R) (hpR : IsCommutingPair α β σ u v)
    {t : J →ₐ[ℂ] D} (ht : ∀ g j, t (γ g j) = δ g (t j)) {K : Subalgebra ℂ W}
    (hK : ∀ g, ∀ x ∈ K, σ g x ∈ K) (hKR : K ≤ R) {p : K →ₐ[ℂ] J}
    (hp₀ : ∀ g k, p (subalgebraAction σ K hK g k) = γ g (p k)) (hψt : ∀ k, ψ (t (p k)) = (k : W))
    {x : equivariantK0 α} {y : equivariantK0 β}
    {z : equivariantK0 (subalgebraAction σ K hK)}
    (hz : equivariantK0.map _ (inclusion_action hK hR hKR) z =
      k0Product (isCommutingPair_codRestrict hpR hR hu hv) x y) :
    equivariantK0.map t ht (equivariantK0.map p hp₀ z) = k0Product hp x y := by
  let Φ : R →ₐ[ℂ] D :=
    (AlgEquiv.ofInjective ψ hψ).symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have hval : ∀ r : R, ψ (Φ r) = (r : W) := fun r => by
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    exact congrArg Subtype.val
      ((AlgEquiv.ofInjective ψ hψ).apply_symm_apply (Subalgebra.inclusion hle r))
  have hΦ : ∀ g r, Φ (subalgebraAction σ R hR g r) = δ g (Φ r) := fun g r => hψ <| by
    rw [hval, hψσ, hval]
    rfl
  have hk : ∀ g k, t.comp p (subalgebraAction σ K hK g k) = δ g (t.comp p k) := fun g k => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hp₀, ht]
  have h₁ : IsCommutingPair α β δ (Φ.comp (u.codRestrict R hu)) (Φ.comp (v.codRestrict R hv)) :=
    (isCommutingPair_codRestrict hpR hR hu hv).map Φ hΦ
  rw [k0_map_map p hp₀ t ht hk, ← k0_map_map_eq _ (inclusion_action hK hR hKR) Φ hΦ _ hk
      fun k => hψ (by rw [hval, AlgHom.comp_apply, hψt]; rfl),
    hz, map_k0Product _ Φ hΦ h₁]
  rw [k0Product_congr (AlgHom.ext fun a => hψ ?_) (AlgHom.ext fun b => hψ ?_) h₁ hp]
  · rw [AlgHom.comp_apply, hval, hfu]
    rfl
  · rw [AlgHom.comp_apply, hval, hfv]
    rfl

omit [TopologicalSpace G] in
/-- The algebra spanned by the images of two equivariant maps is invariant. -/
theorem action_mem_sup_range (hp : IsCommutingPair α β σ u v) :
    ∀ g, ∀ x ∈ u.range ⊔ v.range, σ g x ∈ u.range ⊔ v.range :=
  fun g _ hx => mem_sup_range_of_map_mem (σ g)
    (fun a => le_sup_left (b := v.range) ⟨α g a, hp.equivariant_left g a⟩)
    (fun b => le_sup_right (a := u.range) ⟨β g b, hp.equivariant_right g b⟩) hx

/-- The inverse of an injective map on a subalgebra inside its range. -/
def rangeInverse {J : Type*} [Semiring J] [Algebra ℂ J] (w : J →ₐ[ℂ] W)
    (hw : Function.Injective w) (K : Subalgebra ℂ W) (hK : K ≤ w.range) : K →ₐ[ℂ] J :=
  (AlgEquiv.ofInjective w hw).symm.toAlgHom.comp (Subalgebra.inclusion hK)

omit [TopologicalSpace G] in
/-- The inverse is one. -/
theorem apply_rangeInverse {J : Type*} [Semiring J] [Algebra ℂ J] (w : J →ₐ[ℂ] W)
    (hw : Function.Injective w) (K : Subalgebra ℂ W) (hK : K ≤ w.range) (k : K) :
    w (rangeInverse w hw K hK k) = (k : W) := by
  rw [rangeInverse, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  exact congrArg Subtype.val
    ((AlgEquiv.ofInjective w hw).apply_symm_apply (Subalgebra.inclusion hK k))

omit [TopologicalSpace G] in
/-- The inverse of an equivariant map is equivariant. -/
theorem rangeInverse_action {J : Type*} [Semiring J] [Algebra ℂ J] {γ : G →* (J →ₐ[ℂ] J)}
    (w : J →ₐ[ℂ] W) (hw : Function.Injective w) (hwσ : ∀ g j, w (γ g j) = σ g (w j))
    {K : Subalgebra ℂ W} (hK : K ≤ w.range) (hKσ : ∀ g, ∀ x ∈ K, σ g x ∈ K) (g : G) (k : K) :
    rangeInverse w hw K hK (subalgebraAction σ K hKσ g k) = γ g (rangeInverse w hw K hK k) :=
  hw (by rw [apply_rangeInverse, hwσ, apply_rangeInverse]; rfl)

/-- **The product of two classes in an algebra that embeds** in one with face maps, through a
class on a subalgebra of the common scalar values of the faces that gives the product in each
invariant subalgebra around it. -/
theorem exists_product_class (hε : ∀ g x, ε (σ g x) = ε x) {l : List (W →ₐ[ℂ] W)}
    (hl : ∀ e ∈ l, IsFaceMap σ ε e) (hcomm : ∀ e ∈ l, ∀ e' ∈ l, ∀ x, e (e' x) = e' (e x))
    {ηA : A →ₐ[ℂ] ℂ} {ηB : B →ₐ[ℂ] ℂ}
    (hηA : ∀ k a, ηA (α k a) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) k (ηA a))
    (hηB : ∀ k b, ηB (β k b) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) k (ηB b))
    (hεu : ∀ a, ε (u a) = ηA a)
    (hface : ∀ e ∈ l, ((∀ a, e (u a) = algebraMap ℂ W (ηA a)) ∧ ∀ b, e (v b) = v b) ∨
      ((∀ a, e (u a) = u a) ∧ ∀ b, e (v b) = algebraMap ℂ W (ηB b)))
    {D J : Type*} [Ring D] [Algebra ℂ D] [Semiring J] [Algebra ℂ J] {δ : G →* (D →ₐ[ℂ] D)}
    {γ : G →* (J →ₐ[ℂ] J)} (ψ : D →ₐ[ℂ] W) (hψ : Function.Injective ψ)
    (hψσ : ∀ g d, ψ (δ g d) = σ g (ψ d)) {f : A →ₐ[ℂ] D} {f' : B →ₐ[ℂ] D}
    (hp : IsCommutingPair α β δ f f') (hfu : ∀ a, ψ (f a) = u a) (hfv : ∀ b, ψ (f' b) = v b)
    {t : J →ₐ[ℂ] D} (ht : ∀ g j, t (γ g j) = δ g (t j)) {w : J →ₐ[ℂ] W}
    (hw : Function.Injective w) (hwσ : ∀ g j, w (γ g j) = σ g (w j))
    (hψt : ∀ j, ψ (t j) = w j) {K : Subalgebra ℂ W} (hKσ : ∀ g, ∀ x ∈ K, σ g x ∈ K)
    (hsub : (u.range ⊔ v.range) ⊓ faceKernel l ≤ K) (hKw : K ≤ w.range) {x : equivariantK0 α}
    {y : equivariantK0 β} (hx : equivariantK0.map ηA hηA x = 0)
    (hy : equivariantK0.map ηB hηB y = 0) :
    ∃ z : equivariantK0 (subalgebraAction σ K hKσ),
      equivariantK0.map _ (aug_val_action hKσ hε) z = 0 ∧
      equivariantK0.map t ht
        (equivariantK0.map _ (rangeInverse_action w hw hwσ hKw hKσ) z) = k0Product hp x y ∧
      ∀ (R : Subalgebra ℂ W) (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R) (hKR : K ≤ R) (hu : ∀ a, u a ∈ R)
        (hv : ∀ b, v b ∈ R) (hpW : IsCommutingPair α β σ u v),
        equivariantK0.map _ (inclusion_action hKσ hR hKR) z =
          k0Product (isCommutingPair_codRestrict hpW hR hu hv) x y := by
  have hpW : IsCommutingPair α β σ u v :=
    ⟨fun a b => by rw [← hfu, ← hfv]; exact (hp.commute a b).map ψ,
      fun k a => by rw [← hfu, ← hfu, hp.equivariant_left, hψσ],
      fun k b => by rw [← hfv, ← hfv, hp.equivariant_right, hψσ]⟩
  set R₀ := u.range ⊔ v.range
  have hR₀ := action_mem_sup_range hpW
  have hu₀ : ∀ a, u a ∈ R₀ := fun a => le_sup_left (b := v.range) ⟨a, rfl⟩
  have hv₀ : ∀ b, v b ∈ R₀ := fun b => le_sup_right (a := u.range) ⟨b, rfl⟩
  have hRe : ∀ e ∈ l, ∀ x ∈ R₀, e x ∈ R₀ := fun e he x hx => by
    rcases hface e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mem_sup_range_of_map_mem e (fun a => by rw [h₁]; exact Subalgebra.algebraMap_mem _ _)
        (fun b => by rw [h₂]; exact hv₀ b) hx
    · exact mem_sup_range_of_map_mem e (fun a => by rw [h₁]; exact hu₀ a)
        (fun b => by rw [h₂]; exact Subalgebra.algebraMap_mem _ _) hx
  have hle : R₀ ≤ ψ.range := sup_le (by rintro _ ⟨a, rfl⟩; exact ⟨f a, hfu a⟩)
    (by rintro _ ⟨b, rfl⟩; exact ⟨f' b, hfv b⟩)
  obtain ⟨z₀, hz₀, hz⟩ := exists_map_faceKernel_eq_k0Product hε hl hcomm hηA hηB hεu
    (fun e he => (hface e he).imp And.left And.right) hR₀ hRe hu₀ hv₀ hpW hx hy
  have hK₀ := inf_faceKernel_mem hR₀ hl
  have hp₀ : ∀ g k, (rangeInverse w hw K hKw).comp (Subalgebra.inclusion hsub)
      (subalgebraAction σ _ hK₀ g k) =
        γ g ((rangeInverse w hw K hKw).comp (Subalgebra.inclusion hsub) k) := fun g k =>
    rangeInverse_action w hw hwσ hKw hKσ g (Subalgebra.inclusion hsub k)
  refine ⟨equivariantK0.map _ (inclusion_action hK₀ hKσ hsub) z₀, ?_, ?_,
    fun R hR hKR hu hv _ => ?_⟩
  · rw [k0_map_map_eq _ _ _ _ _ (aug_val_action hK₀ hε) fun _ => rfl, hz₀]
  · rw [k0_map_map _ (inclusion_action hK₀ hKσ hsub) _ (rangeInverse_action w hw hwσ hKw hKσ) hp₀]
    exact map_transfer_eq_k0Product ψ hψ hψσ hp hfu hfv hR₀ hle hu₀ hv₀ hpW ht hK₀ inf_le_left
      hp₀ (fun k => (hψt _).trans (apply_rangeInverse w hw K hKw _)) hz
  · have hRR : R₀ ≤ R := sup_le (by rintro _ ⟨a, rfl⟩; exact hu a)
      (by rintro _ ⟨b, rfl⟩; exact hv b)
    rw [k0_map_map_eq _ _ _ _ _ (inclusion_action hK₀ hR (inf_le_left.trans hRR)) fun _ => rfl,
      ← k0_map_map_eq _ (inclusion_action hK₀ hR₀ inf_le_left) _ (inclusion_action hR₀ hR hRR) _ _
        fun _ => rfl, hz,
      map_k0Product (isCommutingPair_codRestrict hpW hR₀ hu₀ hv₀) _ (inclusion_action hR₀ hR hRR)
        (isCommutingPair_codRestrict hpW hR hu hv)]
    rfl

/-- **The classes of the two bracketings of three factors are equal.** -/
theorem eq_of_bracketings (hε : ∀ g x, ε (σ g x) = ε x) {l : List (W →ₐ[ℂ] W)}
    (hl : ∀ e ∈ l, IsFaceMap σ ε e) (hcomm : ∀ e ∈ l, ∀ e' ∈ l, ∀ x, e (e' x) = e' (e x))
    {C : Type*} [Semiring C] [Algebra ℂ C] {γ : G →* (C →ₐ[ℂ] C)} {w : C →ₐ[ℂ] W}
    {R R₁ R₂ K₁ K₂ : Subalgebra ℂ W} (hR : ∀ g, ∀ x ∈ R, σ g x ∈ R)
    (hRe : ∀ e ∈ l, ∀ x ∈ R, e x ∈ R) (hR₁ : ∀ g, ∀ x ∈ R₁, σ g x ∈ R₁)
    (hR₂ : ∀ g, ∀ x ∈ R₂, σ g x ∈ R₂) (hK₁ : ∀ g, ∀ x ∈ K₁, σ g x ∈ K₁)
    (hK₂ : ∀ g, ∀ x ∈ K₂, σ g x ∈ K₂) (h₁ : R₁ ≤ R) (h₂ : R₂ ≤ R) (k₁ : K₁ ≤ R₁) (k₂ : K₂ ≤ R₂)
    (hu : ∀ a, u a ∈ R₁) (hv₁ : ∀ b, v b ∈ R₁) (hv₂ : ∀ b, v b ∈ R₂) (hw : ∀ c, w c ∈ R₂)
    (huv : IsCommutingPair α β σ u v) (hvw : IsCommutingPair β γ σ v w)
    (huR : IsCommutingPair α (subalgebraAction σ R₂ hR₂) σ u R₂.val)
    (hRw : IsCommutingPair (subalgebraAction σ R₁ hR₁) γ σ R₁.val w)
    (hKw : IsCommutingPair (subalgebraAction σ K₁ hK₁) γ σ K₁.val w)
    (huK : IsCommutingPair α (subalgebraAction σ K₂ hK₂) σ u K₂.val)
    {x : equivariantK0 α} {y : equivariantK0 β} {c : equivariantK0 γ}
    {z₁ : equivariantK0 (subalgebraAction σ K₁ hK₁)}
    {z₂ : equivariantK0 (subalgebraAction σ K₂ hK₂)}
    (e₁ : equivariantK0.map _ (inclusion_action hK₁ hR₁ k₁) z₁ =
      k0Product (isCommutingPair_codRestrict huv hR₁ hu hv₁) x y)
    (e₂ : equivariantK0.map _ (inclusion_action hK₂ hR₂ k₂) z₂ =
      k0Product (isCommutingPair_codRestrict hvw hR₂ hv₂ hw) y c)
    {z z' : equivariantK0 (subalgebraAction σ (R ⊓ faceKernel l) (inf_faceKernel_mem hR hl))}
    (hz : equivariantK0.map _ (aug_val_action (inf_faceKernel_mem hR hl) hε) z = 0)
    (hz' : equivariantK0.map _ (aug_val_action (inf_faceKernel_mem hR hl) hε) z' = 0)
    (e : equivariantK0.map _ (inclusion_action (inf_faceKernel_mem hR hl) hR inf_le_left) z =
      k0Product (isCommutingPair_codRestrict hKw hR (fun k => h₁ (k₁ k.2)) fun d => h₂ (hw d)) z₁ c)
    (e' : equivariantK0.map _ (inclusion_action (inf_faceKernel_mem hR hl) hR inf_le_left) z' =
      k0Product (isCommutingPair_codRestrict huK hR (fun a => h₁ (hu a)) fun k => h₂ (k₂ k.2))
        x z₂) :
    z = z' := by
  have hu' : ∀ a, u a ∈ R := fun a => h₁ (hu a)
  have hw' : ∀ d, w d ∈ R := fun d => h₂ (hw d)
  have pL := isCommutingPair_codRestrict hRw hR (fun k => h₁ k.2) hw'
  have pR := isCommutingPair_codRestrict huR hR hu' fun k => h₂ k.2
  have eL : k0Product (isCommutingPair_codRestrict hKw hR (fun k => h₁ (k₁ k.2)) hw') z₁ c =
      k0Product pL (equivariantK0.map _ (inclusion_action hK₁ hR₁ k₁) z₁) c := by
    exact (k0Product_map_left pL _ _ (inclusion_action hK₁ hR₁ k₁) (fun _ => rfl) z₁ c).symm
  have eR : k0Product (isCommutingPair_codRestrict huK hR hu' fun k => h₂ (k₂ k.2)) x z₂ =
      k0Product pR x (equivariantK0.map _ (inclusion_action hK₂ hR₂ k₂) z₂) :=
    (k0Product_map_right pR _ _ (inclusion_action hK₂ hR₂ k₂) (fun _ => rfl) x z₂).symm
  refine sub_eq_zero.1 (eq_zero_of_map_faceKernel hε hl hcomm hR hRe ?_ ?_)
  · rw [map_sub, hz, hz', sub_zero]
  · have key := k0Product_assoc (isCommutingPair_codRestrict huv hR₁ hu hv₁)
      (isCommutingPair_codRestrict hvw hR₂ hv₂ hw) pL pR (fun a => Subtype.ext rfl)
      (fun b => Subtype.ext rfl) (fun d => Subtype.ext rfl) x y c
    have eq₁ : k0Product pL (equivariantK0.map _ (inclusion_action hK₁ hR₁ k₁) z₁) c =
        k0Product pL (k0Product (isCommutingPair_codRestrict huv hR₁ hu hv₁) x y) c :=
      congrArg (fun t => k0Product pL t c) e₁
    have eq₂ : k0Product pR x (equivariantK0.map _ (inclusion_action hK₂ hR₂ k₂) z₂) =
        k0Product pR x (k0Product (isCommutingPair_codRestrict hvw hR₂ hv₂ hw) y c) :=
      congrArg (k0Product pR x) e₂
    exact (map_sub _ z z').trans (sub_eq_zero.2 (e.trans (eL.trans (eq₁.trans (key.trans
      (eq₂.symm.trans (eR.symm.trans e'.symm)))))))

end KTheory
