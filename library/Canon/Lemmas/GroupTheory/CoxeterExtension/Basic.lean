/-
Extensions of right-angled Coxeter groups by groups acting on their graphs.
-/
import Canon.Lemmas.GroupTheory.RFRS.Coxeter
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.End

/-!
# Extensions of right-angled Coxeter groups

Let a group `G` act on the vertices `F` of a graph `D` by automorphisms of the graph. The right-
angled Coxeter group of `D` extended by `G` is the semidirect product in which `G` permutes the
generators. For `G` the fundamental group of a 3-manifold and `F` the faces of a pattern on the
boundary of its universal cover, adjacent when they meet at a right angle, it is the group of the
mirrored orbifold.

## Main definitions

* `CoxeterExtension.Ext`: the group, with `CoxeterExtension.gen` and `CoxeterExtension.incl`.
* `CoxeterExtension.lift`: homomorphisms out of it.
* `CoxeterExtension.map`: functoriality; `CoxeterExtension.map_injective` when the graph is full.
-/

universe u v

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace CoxeterExtension

open Function

variable {G : Type v} {F : Type u} [Group G] [MulAction G F] (D : SimpleGraph F)

/-- The graph is invariant under the action. -/
def IsInvariant (G : Type v) [Group G] [MulAction G F] (D : SimpleGraph F) : Prop :=
  ∀ (g : G) ⦃x y : F⦄, D.Adj x y → D.Adj (g • x) (g • y)

variable {D} (hD : IsInvariant G D)

/-- An element of the group as an endomorphism of the Coxeter group. -/
def actHom (g : G) : D.coxeterMatrix.Group →* D.coxeterMatrix.Group :=
  D.coxeterLift (fun x => D.coxeterMatrix.toCoxeterSystem.simple (g • x)) (fun _ => CoxeterSystem.simple_mul_simple_self _ _)
    fun _ _ h => D.commute_simple (hD g h)

/-- The endomorphism moves the generator of a vertex to that of the moved vertex. -/
@[simp] theorem actHom_simple (g : G) (x : F) : actHom hD g (D.coxeterMatrix.toCoxeterSystem.simple x) = D.coxeterMatrix.toCoxeterSystem.simple (g • x) :=
  D.coxeterLift_simple _ _ _ x

/-- The neutral element gives the identity endomorphism. -/
theorem actHom_one : actHom hD 1 = MonoidHom.id _ :=
  D.coxeterMatrix.toCoxeterSystem.ext_simple fun x => by simp

/-- A product gives the composite endomorphism. -/
theorem actHom_mul (g h : G) : actHom hD (g * h) = (actHom hD g).comp (actHom hD h) :=
  D.coxeterMatrix.toCoxeterSystem.ext_simple fun x => by simp [mul_smul]

/-- The action of the group on the Coxeter group. -/
def autHom : G →* MulAut D.coxeterMatrix.Group where
  toFun g := MonoidHom.toMulEquiv (actHom hD g) (actHom hD g⁻¹)
    (by rw [← actHom_mul, inv_mul_cancel, actHom_one])
    (by rw [← actHom_mul, mul_inv_cancel, actHom_one])
  map_one' := MulEquiv.ext fun w => DFunLike.congr_fun (actHom_one hD) w
  map_mul' g h := MulEquiv.ext fun w => DFunLike.congr_fun (actHom_mul hD g h) w

/-- The action moves the generator of a vertex to that of the moved vertex. -/
@[simp] theorem autHom_simple (g : G) (x : F) : autHom hD g (D.coxeterMatrix.toCoxeterSystem.simple x) = D.coxeterMatrix.toCoxeterSystem.simple (g • x) :=
  actHom_simple hD g x

/-- The right-angled Coxeter group of the graph extended by the group acting on it. -/
abbrev Ext : Type max u v := D.coxeterMatrix.Group ⋊[autHom hD] G

/-- The reflection of a vertex. -/
def gen (x : F) : Ext hD := SemidirectProduct.inl (D.coxeterMatrix.toCoxeterSystem.simple x)

/-- The acting group in the extension. -/
def incl : G →* Ext hD := SemidirectProduct.inr

/-- Reflections are involutions. -/
@[simp] theorem gen_mul_self (x : F) : gen hD x * gen hD x = 1 := by
  rw [gen, ← map_mul, CoxeterSystem.simple_mul_simple_self, map_one]

/-- A reflection is its own inverse. -/
@[simp] theorem inv_gen (x : F) : (gen hD x)⁻¹ = gen hD x :=
  inv_eq_of_mul_eq_one_right (gen_mul_self hD x)

/-- Adjacent reflections commute. -/
theorem commute_gen {x y : F} (h : D.Adj x y) : Commute (gen hD x) (gen hD y) :=
  (D.commute_simple h).map _

/-- Conjugating a reflection moves its vertex. -/
theorem incl_mul_gen_mul_inv (g : G) (x : F) :
    incl hD g * gen hD x * (incl hD g)⁻¹ = gen hD (g • x) := by
  rw [incl, gen, gen, ← autHom_simple hD, SemidirectProduct.inl_aut, map_inv]

/-- The projection to the acting group forgets the reflections. -/
@[simp] theorem right_gen (x : F) : (gen hD x).right = 1 :=
  SemidirectProduct.right_inl _

/-- The projection to the acting group is a left inverse of the inclusion. -/
@[simp] theorem right_incl (g : G) : (incl hD g).right = g :=
  SemidirectProduct.right_inr _

/-- The inclusion of the acting group is injective. -/
theorem incl_injective : Injective (incl hD) := SemidirectProduct.inr_injective

section Lift

variable {H : Type*} [Group H] (φ : G →* H) (f : F → H) (h₂ : ∀ x, f x * f x = 1)
  (hc : ∀ x y, D.Adj x y → Commute (f x) (f y)) (hφ : ∀ g x, φ g * f x * (φ g)⁻¹ = f (g • x))

/-- The homomorphism given by a homomorphism of the acting group and an equivariant family of
involutions, commuting at adjacent vertices. -/
def lift : Ext hD →* H :=
  SemidirectProduct.lift (D.coxeterLift f h₂ hc) φ fun g =>
    D.coxeterMatrix.toCoxeterSystem.ext_simple fun x => by simp [hφ]

/-- The value on a reflection. -/
@[simp] theorem lift_gen (x : F) : lift hD φ f h₂ hc hφ (gen hD x) = f x := by
  simp [lift, gen]

/-- The value on the acting group. -/
@[simp] theorem lift_incl (g : G) : lift hD φ f h₂ hc hφ (incl hD g) = φ g := by
  simp [lift, incl]

/-- A homomorphism is determined on the reflections and the acting group. -/
theorem hom_ext {φ₁ φ₂ : Ext hD →* H} (h₁ : ∀ x, φ₁ (gen hD x) = φ₂ (gen hD x))
    (h₂ : ∀ g, φ₁ (incl hD g) = φ₂ (incl hD g)) : φ₁ = φ₂ :=
  SemidirectProduct.hom_ext (D.coxeterMatrix.toCoxeterSystem.ext_simple h₁) (MonoidHom.ext h₂)

end Lift

section Map

variable {G' : Type*} {F' : Type*} [Group G'] [MulAction G' F'] {D' : SimpleGraph F'}
  (hD' : IsInvariant G' D') (ρ : G →* G') (j : F → F') (hj : ∀ g x, j (g • x) = ρ g • j x)
  (hadj : ∀ x y, D.Adj x y → D'.Adj (j x) (j y))

/-- The homomorphism induced by an equivariant map of graphs. -/
def map : Ext hD →* Ext hD' :=
  lift hD ((incl hD').comp ρ) (fun x => gen hD' (j x)) (fun _ => gen_mul_self hD' _)
    (fun x y h => commute_gen hD' (hadj x y h))
    fun g x => by rw [hj, ← incl_mul_gen_mul_inv]; rfl

/-- The value on a reflection. -/
@[simp] theorem map_gen (x : F) : map hD hD' ρ j hj hadj (gen hD x) = gen hD' (j x) :=
  lift_gen hD _ _ _ _ _ x

/-- The value on the acting group. -/
@[simp] theorem map_incl (g : G) : map hD hD' ρ j hj hadj (incl hD g) = incl hD' (ρ g) :=
  lift_incl hD _ _ _ _ _ g

/-- The Coxeter group of a full subgraph is a retract, hence embeds. -/
theorem coxeterLift_injective_of_full {F₁ F₂ : Type*} {D₁ : SimpleGraph F₁} {D₂ : SimpleGraph F₂}
    {i : F₁ → F₂} (hi : Injective i) (hto : ∀ x y, D₁.Adj x y → D₂.Adj (i x) (i y))
    (hfull : ∀ x y, D₂.Adj (i x) (i y) → D₁.Adj x y) :
    Injective (D₁.coxeterLift (fun x => D₂.coxeterMatrix.toCoxeterSystem.simple (i x))
      (fun _ => CoxeterSystem.simple_mul_simple_self _ _)
      fun x y h => D₂.commute_simple (hto x y h)) := by
  classical
  set r : F₂ → D₁.coxeterMatrix.Group :=
    extend i (fun x => D₁.coxeterMatrix.toCoxeterSystem.simple x) 1
  have hr₂ : ∀ z, r z * r z = 1 := fun z => by
    by_cases hz : ∃ x, i x = z
    · obtain ⟨x, rfl⟩ := hz
      simp [r, hi.extend_apply]
    · simp [r, extend_apply' _ _ _ hz]
  have hrc : ∀ z w, D₂.Adj z w → Commute (r z) (r w) := fun z w hzw => by
    by_cases hz : ∃ x, i x = z
    · by_cases hw : ∃ y, i y = w
      · obtain ⟨x, rfl⟩ := hz
        obtain ⟨y, rfl⟩ := hw
        simpa [r, hi.extend_apply] using D₁.commute_simple (hfull x y hzw)
      · simp [r, extend_apply' _ _ _ hw]
    · simp [r, extend_apply' _ _ _ hz]
  refine LeftInverse.injective (g := D₂.coxeterLift r hr₂ hrc) (DFunLike.congr_fun
    (D₁.coxeterMatrix.toCoxeterSystem.ext_simple (φ₁ := (D₂.coxeterLift r hr₂ hrc).comp _)
      (φ₂ := MonoidHom.id _) fun x => ?_))
  simp [r, hi.extend_apply]

/-- **Embedding.** An injective map onto a full subgraph over an injective homomorphism gives an
injective homomorphism of the extensions. -/
theorem map_injective (hρ : Injective ρ) (hinj : Injective j)
    (hfull : ∀ x y, D'.Adj (j x) (j y) → D.Adj x y) :
    Injective (map hD hD' ρ j hj hadj) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  have hr : SemidirectProduct.rightHom.comp (map hD hD' ρ j hj hadj) =
      ρ.comp SemidirectProduct.rightHom := hom_ext hD (fun x => by simp) fun g => by simp
  have hright : z.right = 1 := hρ <| by
    have := DFunLike.congr_fun hr z
    simpa [hz] using this.symm
  have hz' : z = SemidirectProduct.inl z.left := SemidirectProduct.ext rfl hright
  have hl : (map hD hD' ρ j hj hadj).comp SemidirectProduct.inl =
      SemidirectProduct.inl.comp (D.coxeterLift (fun x => D'.coxeterMatrix.toCoxeterSystem.simple
        (j x)) (fun _ => CoxeterSystem.simple_mul_simple_self _ _)
        fun x y h => D'.commute_simple (hadj x y h)) :=
    D.coxeterMatrix.toCoxeterSystem.ext_simple fun x => by simpa [gen] using map_gen hD hD' ρ j hj hadj x
  have := DFunLike.congr_fun hl z.left
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hz', hz, eq_comm, map_eq_one_iff _
    SemidirectProduct.inl_injective,
    map_eq_one_iff _ (coxeterLift_injective_of_full hinj hadj hfull)] at this
  rw [hz', this, map_one]

end Map

end CoxeterExtension

end
