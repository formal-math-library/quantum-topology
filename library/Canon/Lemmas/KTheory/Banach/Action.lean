/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Equivariant.Idempotent
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Compactness.Compact

/-!
# Continuous actions on Banach algebras and equivariant `K`-groups of algebras without unit

A topological group acts continuously by algebra maps on a complex normed algebra, which need
not have a unit.  The action extends to the algebra with a unit adjoined, and the group `K_0` of
the algebra is the kernel of the augmentation on the equivariant `K_0` of the extended algebra.

## Main results

* `KTheory.AlgAction`: a continuous action by algebra maps.
* `KTheory.AlgAction.k0`: the equivariant `K_0` of the algebra.
* `KTheory.AlgAction.k0Map`: the homomorphism of an equivariant map, with its functoriality.
* `KTheory.AlgAction.comap` and `KTheory.AlgAction.k0Restrict`: the change of group.
* `KTheory.AlgAction.zeroAtInfty`: the action on the functions vanishing at infinity on a space,
  which gives the suspensions.
-/

open scoped ZeroAtInfty Topology

namespace KTheory

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- A continuous action of the topological group `G` on the normed algebra `A` by algebra
maps, which need not preserve a norm or a unit. -/
structure AlgAction (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] where
  /-- The algebra map of each element of the group. -/
  toFun : G → A →ₙₐ[ℂ] A
  /-- The unit of the group acts by the identity. -/
  protected map_one : ∀ a, toFun 1 a = a
  /-- The action is multiplicative. -/
  protected map_mul : ∀ g h a, toFun (g * h) a = toFun g (toFun h a)
  /-- The action is jointly continuous. -/
  continuous : Continuous fun q : G × A => toFun q.1 q.2

namespace AlgAction

variable {G}
variable {A B C : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalNormedRing C] [NormedSpace ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
  (α : AlgAction G A) (β : AlgAction G B) (γ : AlgAction G C)

/-- An algebra map between algebras without unit extends to the algebras with a unit
adjoined. -/
def unitMap (f : A →ₙₐ[ℂ] B) : Unitization ℂ A →ₐ[ℂ] Unitization ℂ B :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ B).comp f)

/-- The scalar part is kept by the extended map. -/
@[simp]
theorem fst_unitMap (f : A →ₙₐ[ℂ] B)
    (x : Unitization ℂ A) : (unitMap f x).fst = x.fst := by
  simp [unitMap, Unitization.algebraMap_eq_inl]

/-- The part in the algebra of the extended map is the map. -/
@[simp]
theorem snd_unitMap (f : A →ₙₐ[ℂ] B) (x : Unitization ℂ A) :
    (unitMap f x).snd = f x.snd := by
  simp [unitMap, Unitization.algebraMap_eq_inl]

/-- The extension of a composite is the composite of the extensions. -/
theorem unitMap_unitMap (f : A →ₙₐ[ℂ] B) (f' : B →ₙₐ[ℂ] C) (x : Unitization ℂ A) :
    unitMap f' (unitMap f x) = unitMap (f'.comp f) x := by
  ext <;> simp

/-- The action on the algebra with a unit adjoined. -/
def unitAction : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A) where
  toFun g := unitMap (α.toFun g)
  map_one' := by
    refine AlgHom.ext fun x => ?_
    ext <;> simp [α.map_one]
  map_mul' g h := by
    refine AlgHom.ext fun x => ?_
    ext <;> simp [α.map_mul]

/-- The extended action is given by the extended maps. -/
theorem unitAction_apply (g : G) (x : Unitization ℂ A) :
    α.unitAction g x = unitMap (α.toFun g) x := rfl

/-- The augmentation commutes with the action. -/
theorem fstHom_unitAction (g : G) (x : Unitization ℂ A) :
    Unitization.fstHom ℂ A (α.unitAction g x) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (Unitization.fstHom ℂ A x) := by
  simp [unitAction_apply]

/-- The homomorphism to the representation ring that the augmentation induces. -/
def augmentation : equivariantK0 α.unitAction →+ equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.map (Unitization.fstHom ℂ A) α.fstHom_unitAction

/-- The equivariant `K_0` of an algebra without unit: the classes of rank zero over the algebra
with a unit adjoined. -/
def k0 : AddSubgroup (equivariantK0 α.unitAction) :=
  α.augmentation.ker

/-- An algebra map is equivariant when it commutes with the two actions. -/
def IsEquivariant (f : A →ₙₐ[ℂ] B) : Prop :=
  ∀ g a, f (α.toFun g a) = β.toFun g (f a)

variable {α β γ}

/-- The extension of an equivariant map is equivariant. -/
theorem IsEquivariant.unitMap {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f) (g : G)
    (x : Unitization ℂ A) :
    AlgAction.unitMap f (α.unitAction g x) = β.unitAction g (AlgAction.unitMap f x) := by
  ext <;> simp [unitAction_apply, hf g]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] in
/-- The composite of equivariant maps is equivariant. -/
theorem IsEquivariant.comp {f : A →ₙₐ[ℂ] B} {f' : B →ₙₐ[ℂ] C} (hf' : β.IsEquivariant γ f')
    (hf : α.IsEquivariant β f) : α.IsEquivariant γ (f'.comp f) := fun g a => by
  simp [hf g a, hf' g (f a)]

/-- A homomorphism on an equivariant `K_0` is determined by the classes of the idempotents. -/
theorem k0_hom_ext {R M : Type*} [Semiring R] [Algebra ℂ R] [AddCommGroup M]
    {σ : G →* (R →ₐ[ℂ] R)} {φ ψ : equivariantK0 σ →+ M}
    (h : ∀ P, φ (equivariantK0.of P) = ψ (equivariantK0.of P)) : φ = ψ :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- The homomorphism between the groups with a unit adjoined of an equivariant map. -/
def unitK0Map (f : A →ₙₐ[ℂ] B) (hf : α.IsEquivariant β f) :
    equivariantK0 α.unitAction →+ equivariantK0 β.unitAction :=
  equivariantK0.map (AlgAction.unitMap f) hf.unitMap

/-- The value of the homomorphism of a map on the class of an idempotent. -/
@[simp]
theorem unitK0Map_of (f : A →ₙₐ[ℂ] B) (hf : α.IsEquivariant β f)
    (P : EquivariantIdempotent α.unitAction) :
    unitK0Map f hf (equivariantK0.of P) =
      equivariantK0.of (P.map (AlgAction.unitMap f) hf.unitMap) := by
  simp [unitK0Map, equivariantK0.map]

/-- The homomorphism of a map commutes with the augmentations. -/
theorem augmentation_unitK0Map (f : A →ₙₐ[ℂ] B) (hf : α.IsEquivariant β f)
    (x : equivariantK0 α.unitAction) :
    β.augmentation (unitK0Map f hf x) = α.augmentation x := by
  refine DFunLike.congr_fun (k0_hom_ext (φ := β.augmentation.comp (unitK0Map f hf))
    (ψ := α.augmentation) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, unitK0Map_of, augmentation, equivariantK0.map,
    equivariantK0.lift_of]
  congr 1
  simp only [EquivariantIdempotent.map]
  congr 1
  ext i j
  simp

/-- The homomorphism of equivariant `K_0` of an equivariant map. -/
def k0Map (f : A →ₙₐ[ℂ] B) (hf : α.IsEquivariant β f) : α.k0 →+ β.k0 :=
  ((unitK0Map f hf).comp α.k0.subtype).codRestrict β.k0 fun x => by
    show β.augmentation _ = 0
    rw [AddMonoidHom.comp_apply, augmentation_unitK0Map]
    exact x.2

/-- The value of the homomorphism of `K_0` is that of the homomorphism with a unit adjoined. -/
@[simp]
theorem coe_k0Map (f : A →ₙₐ[ℂ] B) (hf : α.IsEquivariant β f) (x : α.k0) :
    (k0Map f hf x : equivariantK0 β.unitAction) = unitK0Map f hf x := rfl

/-- The homomorphism of a composite is the composite of the homomorphisms. -/
theorem k0Map_k0Map {f : A →ₙₐ[ℂ] B} {f' : B →ₙₐ[ℂ] C} (hf : α.IsEquivariant β f)
    (hf' : β.IsEquivariant γ f') (x : α.k0) :
    k0Map f' hf' (k0Map f hf x) = k0Map (f'.comp f) (hf'.comp hf) x := by
  refine Subtype.ext ?_
  simp only [coe_k0Map]
  refine DFunLike.congr_fun (k0_hom_ext (φ := (unitK0Map f' hf').comp (unitK0Map f hf))
    (ψ := unitK0Map (f'.comp f) (hf'.comp hf)) fun P => ?_) (x : equivariantK0 α.unitAction)
  simp only [AddMonoidHom.comp_apply, unitK0Map_of]
  congr 1
  simp only [EquivariantIdempotent.map]
  congr 1
  ext i j <;> simp

variable (α)

section ChangeGroup

variable {H : Type*} [Group H] [TopologicalSpace H] (φ : H →* G) (hφ : Continuous φ)

/-- The action of a group that maps continuously to `G`. -/
def comap : AlgAction H A where
  toFun h := α.toFun (φ h)
  map_one a := by rw [φ.map_one, α.map_one]
  map_mul g h a := by rw [φ.map_mul, α.map_mul]
  continuous := α.continuous.comp ((hφ.comp continuous_fst).prodMk continuous_snd)

/-- An idempotent for `G` is one for a group that maps to `G`. -/
def restrictIdempotent (P : EquivariantIdempotent α.unitAction) :
    EquivariantIdempotent (α.comap φ hφ).unitAction where
  rank := P.rank
  rep := P.rep.comp φ
  continuous_rep := P.continuous_rep.comp hφ
  matrix := P.matrix
  isIdempotentElem := P.isIdempotentElem
  equivariant h := P.equivariant (φ h)

/-- The change of group on the equivariant `K_0` with a unit adjoined. -/
def unitK0Restrict : equivariantK0 α.unitAction →+ equivariantK0 (α.comap φ hφ).unitAction :=
  equivariantK0.lift (fun P => equivariantK0.of (α.restrictIdempotent φ hφ P))
    (by
      rintro P Q ⟨u, v, hvu, huv, hu, hv⟩
      exact equivariantK0.of_eq_of_equivalent
        ⟨u, v, hvu, huv, fun h => hu (φ h), fun h => hv (φ h)⟩)
    (fun P Q => by
      rw [← equivariantK0.of_sum]
      rfl)

/-- The change of group keeps the classes of rank zero. -/
theorem unitK0Restrict_mem {x : equivariantK0 α.unitAction} (hx : x ∈ α.k0) :
    α.unitK0Restrict φ hφ x ∈ (α.comap φ hφ).k0 := by
  let r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+ equivariantK0 (1 : H →* (ℂ →ₐ[ℂ] ℂ)) :=
    equivariantK0.lift (fun P => equivariantK0.of
        { rank := P.rank, rep := P.rep.comp φ, continuous_rep := P.continuous_rep.comp hφ,
          matrix := P.matrix, isIdempotentElem := P.isIdempotentElem,
          equivariant := fun h => P.equivariant (φ h) })
      (by
        rintro P Q ⟨u, v, hvu, huv, hu, hv⟩
        exact equivariantK0.of_eq_of_equivalent
          ⟨u, v, hvu, huv, fun h => hu (φ h), fun h => hv (φ h)⟩)
      (fun P Q => by
        rw [← equivariantK0.of_sum]
        rfl)
  have h : ((α.comap φ hφ).augmentation.comp (α.unitK0Restrict φ hφ)) =
      r.comp α.augmentation := k0_hom_ext fun P => by
    simp only [AddMonoidHom.comp_apply, unitK0Restrict, augmentation, equivariantK0.map,
      equivariantK0.lift_of, r]
    rfl
  show (α.comap φ hφ).augmentation _ = 0
  have hx' : α.augmentation x = 0 := hx
  rw [← AddMonoidHom.comp_apply, h, AddMonoidHom.comp_apply, hx', map_zero]

/-- The change of group on the equivariant `K_0`. -/
def k0Restrict : α.k0 →+ (α.comap φ hφ).k0 :=
  ((α.unitK0Restrict φ hφ).comp α.k0.subtype).codRestrict _ fun x =>
    α.unitK0Restrict_mem φ hφ x.2

end ChangeGroup

section ZeroAtInfty

variable (X : Type*) [TopologicalSpace X]

/-- The image of a function vanishing at infinity under an element of the group. -/
noncomputable def mapZeroAtInfty (g : G) : C₀(X, A) →ₙₐ[ℂ] C₀(X, A) where
  toFun f :=
    { toFun := fun x => α.toFun g (f x)
      continuous_toFun := α.continuous.comp (continuous_const.prodMk (map_continuous f))
      zero_at_infty' := by
        have h : Continuous fun a => α.toFun g a :=
          α.continuous.comp (continuous_const.prodMk continuous_id)
        exact (h.tendsto' 0 0 (map_zero _)).comp (zero_at_infty f) }
  map_smul' c f := by ext x; simp
  map_zero' := by ext x; simp
  map_add' f f' := by ext x; simp
  map_mul' f f' := by ext x; simp

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of the image of a function. -/
@[simp]
theorem mapZeroAtInfty_apply (g : G) (f : C₀(X, A)) (x : X) :
    α.mapZeroAtInfty X g f x = α.toFun g (f x) := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The action depends continuously on the group element and the function, in the norm of the
supremum. -/
theorem continuous_mapZeroAtInfty :
    Continuous fun q : G × C₀(X, A) => α.mapZeroAtInfty X q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, f₀⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK : IsCompact (insert 0 (Set.range f₀)) :=
    (zero_at_infty f₀).isCompact_insert_range_of_cocompact (map_continuous f₀)
  have hP : ∀ a ∈ insert 0 (Set.range f₀), ∀ᶠ z : (G × A) × A in 𝓝 ((g₀, 0), a),
      ‖α.toFun z.1.1 (z.2 + z.1.2) - α.toFun g₀ z.2‖ < ε / 2 := by
    intro a _
    have h₁ : Continuous fun z : (G × A) × A => α.toFun z.1.1 (z.2 + z.1.2) :=
      α.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.add (continuous_snd.comp continuous_fst)))
    have h₂ : Continuous fun z : (G × A) × A => α.toFun g₀ z.2 :=
      α.continuous.comp (continuous_const.prodMk continuous_snd)
    exact ((h₁.sub h₂).norm.tendsto' _ 0 (by simp)).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (g₀, (0 : A)))
      (P := fun (p : G × A) a => ‖α.toFun p.1 (a + p.2) - α.toFun g₀ a‖ < ε / 2) hP)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  have hW : U ×ˢ Metric.ball f₀ δ ∈ 𝓝 (g₀, f₀) := prod_mem_nhds hU (Metric.ball_mem_nhds _ hδ)
  filter_upwards [hW] with q hq
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist,
    BoundedContinuousFunction.dist_le (half_pos hε).le]
  intro x
  have hd : ‖q.2 x - f₀ x‖ < δ := by
    rw [← dist_eq_norm]
    refine lt_of_le_of_lt ?_ (Metric.mem_ball.1 hq.2)
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := q.2.toBCF) (g := f₀.toBCF) x
  have := hUV (Set.mk_mem_prod hq.1 (hδV (show q.2 x - f₀ x ∈ Metric.ball 0 δ by
    simpa using hd))) (f₀ x) (Set.mem_insert_of_mem _ ⟨x, rfl⟩)
  simpa [dist_eq_norm] using this.le

/-- The action on the functions that vanish at infinity on a space, by the values; on a
Euclidean space it is the suspended action. -/
noncomputable def zeroAtInfty : AlgAction G C₀(X, A) where
  toFun := α.mapZeroAtInfty X
  map_one f := by ext x; simp [α.map_one]
  map_mul g h f := by ext x; simp [α.map_mul]
  continuous := α.continuous_mapZeroAtInfty X

end ZeroAtInfty

end AlgAction

end KTheory
