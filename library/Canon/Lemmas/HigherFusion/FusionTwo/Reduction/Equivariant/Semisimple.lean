/-
Averaging equivariant 2-morphisms over a finite group.
-/
import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Averaging
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.HomCategory

/-!
# Semisimplicity of equivariant 1-morphisms

Let a finite group `K` act weakly by linear pseudofunctors, with order invertible in the field.
As the 1-morphisms `b ⟶ T g b` of an equivariant object are equivalences, a 2-morphism between
equivariant 1-morphisms has a conjugate under each element of the group, multiplicatively, and
the average of the conjugates is compatible, so the category of equivariant 1-morphisms is finite
semisimple if the one downstairs is.

* `HigherFusion.Reduction.legsPreimage`: the conjugate.
* `HigherFusion.Reduction.MergeData.Equivariant.isFiniteSemisimple_hom`: the conclusion.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

/-- Postcomposition with an equivalence is an equivalence of categories. -/
theorem isEquivalence_postcomp {y z : M} {e : y ⟶ z} (he : IsEquivalence e) (x : M) :
    ((postcomposing x y z).obj e).IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := he
  exact (postcompEquivalenceOfIso η ε x).isEquivalence_functor

/-- Squares that commute with a pair of cells transfer commuting legs. -/
theorem legsComm_of_squareComm {a b a' b' : M} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {n' : u ≫ y' ≅ y ≫ v}
    {m : u₂ ≫ x' ≅ x ≫ v₂} {m' : u₂ ≫ y' ≅ y ≫ v₂} {σ : x ≅ y} {σ' : x' ≅ y'}
    (h : SquareComm n n' σ.hom σ'.hom) (h₂ : SquareComm m m' σ.hom σ'.hom) {s : u ⟶ u₂}
    {t : v ⟶ v₂} (hs : LegsComm n m s t) : LegsComm n' m' s t := by
  unfold SquareComm at h h₂
  unfold LegsComm at hs ⊢
  rw [← cancel_epi (u ◁ σ'.hom), whisker_exchange_assoc, h₂, reassoc_of% hs, reassoc_of% h,
    whisker_exchange]

section Preimage

variable {a b a' b' : M} {x : a ⟶ b} {x' : a' ⟶ b'} (hx' : IsEquivalence x') {u u₂ u₃ : a ⟶ a'}
  {v v₂ v₃ : b ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (m : u₂ ≫ x' ≅ x ≫ v₂) (t : v ⟶ v₂)

/-- The 2-cell between the first legs of two squares that commutes with a given one between the
second legs. -/
def legsPreimage : u ⟶ u₂ :=
  haveI := isEquivalence_postcomp hx' a
  ((postcomposing a a' b').obj x').preimage (n.hom ≫ x ◁ t ≫ m.inv)

/-- It commutes. -/
theorem legsComm_legsPreimage : LegsComm n m (legsPreimage hx' n m t) t := by
  have := isEquivalence_postcomp hx' a
  have h : legsPreimage hx' n m t ▷ x' = n.hom ≫ x ◁ t ≫ m.inv :=
    ((postcomposing a a' b').obj x').map_preimage _
  unfold LegsComm
  rw [h, Category.assoc, Category.assoc, m.inv_hom_id, Category.comp_id]

include hx' in
variable {n m t} in
/-- It is the only one. -/
theorem legsComm_unique {s s' : u ⟶ u₂} (h : LegsComm n m s t) (h' : LegsComm n m s' t) :
    s = s' := by
  have := isEquivalence_postcomp hx' a
  exact ((postcomposing a a' b').obj x').map_injective ((cancel_mono m.hom).1 (h.trans h'.symm))

end Preimage

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

/-- The conjugate along two squares over an equivalence, as a linear map, for the images under
a linear pseudofunctor. -/
def conjLinearMap (P : M ⥤ᵖ M) [P.IsLinear k] {a b : M} {a' b' : M} {x : a ⟶ P.obj a'}
    {x' : b ⟶ P.obj b'} (hx' : IsEquivalence x') {u u₂ : a ⟶ b} {h h₂ : a' ⟶ b'}
    (n : u ≫ x' ≅ x ≫ P.map h) (m : u₂ ≫ x' ≅ x ≫ P.map h₂) : (h ⟶ h₂) →ₗ[k] (u ⟶ u₂) where
  toFun t := legsPreimage hx' n m (P.map₂ t)
  map_add' s t := by
    refine legsComm_unique hx' (legsComm_legsPreimage hx' n m _) ?_
    have := Pseudofunctor.IsLinear.additive (k := k) (F := P) a' b'
    have e : P.map₂ (s + t) = P.map₂ s + P.map₂ t := (P.mapFunctor a' b').map_add
    unfold LegsComm
    rw [e, LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k),
      Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ (· + ·) (legsComm_legsPreimage hx' n m _) (legsComm_legsPreimage hx' n m _)
  map_smul' c t := by
    refine legsComm_unique hx' (legsComm_legsPreimage hx' n m _) ?_
    have := Pseudofunctor.IsLinear.additive (k := k) (F := P) a' b'
    have := Pseudofunctor.IsLinear.linear (k := k) (F := P) a' b'
    have e : P.map₂ (c • t) = c • P.map₂ t := Functor.map_smul (P.mapFunctor a' b') c t
    unfold LegsComm
    rw [RingHom.id_apply, e, LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]
    exact congrArg (c • ·) (legsComm_legsPreimage hx' n m _)

namespace MergeData.Equivariant

variable {K : Type} {a : M}

section Conj

variable [Mul K] {D : MergeData K M} {a b : D.Equivariant}
  (hb : ∀ g, IsEquivalence (b.pt g))

/-- The conjugate of a 2-morphism between underlying 1-morphisms. -/
abbrev conj [∀ g, (D.T g).IsLinear k] (f f' : a ⟶ b) (g : K) :
    (f.1.hom ⟶ f'.1.hom) →ₗ[k] (f.1.hom ⟶ f'.1.hom) :=
  conjLinearMap (D.T g) (hb g) (f.1.sq g) (f'.1.sq g)

variable [∀ g, (D.T g).IsLinear k]

/-- Conjugation fixes compatible 2-morphisms. -/
theorem conj_eq_self {f f' : a ⟶ b} (η : f ⟶ f') (g : K) :
    conj (k := k) hb f f' g η.1 = η.1 :=
  legsComm_unique (hb g) (legsComm_legsPreimage (hb g) _ _ _) (η.2 g)

/-- Conjugation is multiplicative. -/
theorem conj_mul {f f' : a ⟶ b} {g h u : K} (p : g * h = u) (γ : f.1.hom ⟶ f'.1.hom) :
    conj (k := k) hb f f' h (conj (k := k) hb f f' g γ) = conj (k := k) hb f f' u γ := by
  refine legsComm_unique (hb u) ?_ (legsComm_legsPreimage (hb u) _ _ _)
  have h₁ := sqPaste2_legs (legsComm_legsPreimage (hb h) (f.1.sq h) (f'.1.sq h)
      ((D.T h).map₂ (conj (k := k) hb f f' g γ)))
    ((D.T h).mapSquare_legsComm
      (legsComm_legsPreimage (hb g) (f.1.sq g) (f'.1.sq g) ((D.T g).map₂ γ)))
  have h₂ := sqPaste2_legs h₁ ((D.m p).naturality_naturality γ)
  exact legsComm_of_squareComm (σ := a.μ p) (σ' := b.μ p) (f.2 p) (f'.2 p) h₂

end Conj

variable [Group K] [Fintype K] {D : MergeData K M} [∀ g, (D.T g).IsLinear k]
  {a b : D.Equivariant} (hb : ∀ g, IsEquivalence (b.pt g)) (hK : (Fintype.card K : k) ≠ 0)

/-- The average of the conjugates. -/
abbrev average (f f' : a ⟶ b) : (f.1.hom ⟶ f'.1.hom) →ₗ[k] (f.1.hom ⟶ f'.1.hom) :=
  (Fintype.card K : k)⁻¹ • ∑ g, conj (k := k) hb f f' g

/-- The average is compatible. -/
theorem isCompat_average (f f' : a ⟶ b) (γ : f.1.hom ⟶ f'.1.hom) :
    Pointed.IsCompat f.1 f'.1 (average (k := k) hb f f' γ) := fun h => by
  have e : conj (k := k) hb f f' h (average (k := k) hb f f' γ) =
      average (k := k) hb f f' γ := by
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_)
    exact conj_mul hb rfl γ
  have h' := legsComm_legsPreimage (hb h) (f.1.sq h) (f'.1.sq h)
    ((D.T h).map₂ (average (k := k) hb f f' γ))
  change LegsComm _ _ (conj (k := k) hb f f' h (average (k := k) hb f f' γ)) _ at h'
  rwa [e] at h'

include hK in
/-- **Categories of equivariant 1-morphisms are finite semisimple.** -/
theorem isFiniteSemisimple_hom (hM : Linear.IsFiniteSemisimple k (a.obj ⟶ b.obj)) :
    letI := homPreadditive k a b
    letI := homLinear k a b
    Linear.IsFiniteSemisimple k (a ⟶ b) := by
  have hb := b.pt_isEquivalence
  let := homPreadditive k a b
  let := homLinear k a b
  have := hM.1.toHasFiniteBiproducts
  have := hM.1.toIsIdempotentComplete
  have := hasFiniteBiproducts_hom k a b
  have := isIdempotentComplete_hom k a b
  let U : (a ⟶ b) ⥤ (a.obj ⟶ b.obj) :=
    { obj := fun f => f.1.hom
      map := fun η => η.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have : U.Additive := { map_add := rfl }
  have : U.Linear k := { map_smul := fun _ _ => rfl }
  have : U.Faithful := { map_injective := fun h => Pointed.hom₂_ext h }
  let avg {f f' : a ⟶ b} : (U.obj f ⟶ U.obj f') →ₗ[k] (f ⟶ f') :=
    { toFun := fun γ => ⟨average (k := k) hb f f' γ, isCompat_average hb f f' γ⟩
      map_add' := fun γ δ => Pointed.hom₂_ext ((average (k := k) hb f f').map_add γ δ)
      map_smul' := fun c γ => Pointed.hom₂_ext ((average (k := k) hb f f').map_smul c γ) }
  have havg {f f' : a ⟶ b} (γ : f.1.hom ⟶ f'.1.hom) :
      average (k := k) hb f f' γ =
        (Fintype.card K : k)⁻¹ • ∑ g, conj (k := k) hb f f' g γ := by
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply]
  have hcomp {f f' f'' : a ⟶ b} (γ : f.1.hom ⟶ f'.1.hom) (δ : f'.1.hom ⟶ f''.1.hom) (g : K) :
      conj (k := k) hb f f'' g (γ ≫ δ) =
        conj (k := k) hb f f' g γ ≫ conj (k := k) hb f' f'' g δ := by
    refine legsComm_unique (hb g) (legsComm_legsPreimage (hb g) _ _ _) ?_
    rw [(D.T g).map₂_comp]
    exact (legsComm_legsPreimage (hb g) _ _ _).comp (legsComm_legsPreimage (hb g) _ _ _)
  refine Linear.IsFiniteSemisimple.of_averaging U avg (fun {f f' f''} η γ => ?_)
    (fun {f f' f''} γ η => ?_) (fun f => ?_) hM fun T => ?_
  · refine Pointed.hom₂_ext ?_
    change average (k := k) hb f f'' (η.1 ≫ γ) = η.1 ≫ average (k := k) hb f' f'' γ
    simp only [havg, hcomp, conj_eq_self hb η, ← Preadditive.comp_sum, Linear.comp_smul]
  · refine Pointed.hom₂_ext ?_
    change average (k := k) hb f f'' (γ ≫ η.1) = average (k := k) hb f f' γ ≫ η.1
    simp only [havg, hcomp, conj_eq_self hb η, ← Preadditive.sum_comp, Linear.smul_comp]
  · refine Pointed.hom₂_ext ?_
    change average (k := k) hb f f (𝟙 f : f ⟶ f).1 = (𝟙 f : f ⟶ f).1
    simp only [havg, conj_eq_self hb (𝟙 f : f ⟶ f), Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hK, one_smul]
  have hS (g : K) : ∃ S : a.obj ⟶ b.obj,
      Nonempty (S ≫ b.pt g ≅ a.pt g ≫ (D.T g).map T) := by
    have := isEquivalence_postcomp (hb g) a.obj
    exact ⟨_, ⟨((postcomposing a.obj b.obj _).obj (b.pt g)).objObjPreimageIso _⟩⟩
  choose S hn using hS
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K, fun j => S (e j),
    fun {f} v j => (Fintype.card K : k)⁻¹ •
      conjLinearMap (k := k) (D.T (e j)) (hb (e j)) (f.1.sq (e j)) (hn (e j)).some v,
    fun {f} u j =>
      conjLinearMap (k := k) (D.T (e j)) (hb (e j)) (hn (e j)).some (f.1.sq (e j)) u,
    fun {f f'} v u => ?_⟩
  change average (k := k) hb f f' (v ≫ u) = _
  rw [havg, Finset.smul_sum]
  refine (Fintype.sum_equiv e _ _ fun j => ?_).symm
  dsimp only
  rw [Linear.smul_comp]
  refine congrArg _ ?_
  refine legsComm_unique (hb (e j)) ?_ (legsComm_legsPreimage (hb (e j)) _ _ _)
  rw [(D.T (e j)).map₂_comp]
  exact (legsComm_legsPreimage (hb (e j)) _ _ _).comp
    (legsComm_legsPreimage (hb (e j)) _ _ _)

end MergeData.Equivariant

end HigherFusion.Reduction
