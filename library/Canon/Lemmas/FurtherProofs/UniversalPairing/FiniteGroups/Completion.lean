/-
Groups with the same numbers of extensions are dense in one profinite group.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.ExtensionCount
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# A common profinite completion

Let `permKernel X k` be the intersection of the kernels of all homomorphisms from `X` to the
symmetric group on `k` letters.  For a finitely generated group `X` it has finite index, and the
limit `permLimit X` of the quotients is the profinite completion of `X`.

Let groups `L i` be mapped to finitely generated groups `X` and `Y`, so that all homomorphisms from
the `L i` to finite groups have as many extensions to `X` as to `Y`.  Then the completion of `X` is
a completion of `Y` too, and the two maps from each `L i` to it are conjugate.

## Main definitions

* `UniversalPairing.permLimit X`: the limit of the quotients of `X` by the kernels.
* `UniversalPairing.IsCompletionMap e`: `e : Y →* permLimit X` identifies the limit with the
  completion of `Y`.

## Main results

* `UniversalPairing.IsCompletionMap.exists_extension`: homomorphisms from `Y` to finite groups
  extend to the limit.
* `UniversalPairing.exists_isCompletionMap`: the common completion.
-/

open Function CategoryTheory

namespace UniversalPairing

section PermKernel

variable (X : Type*) {Y : Type*} [Group X] [Group Y]

/-- The intersection of the kernels of all homomorphisms to the symmetric group on `k` letters. -/
def permKernel (k : ℕ) : Subgroup X :=
  ⨅ ρ : X →* Equiv.Perm (Fin k), ρ.ker

instance (k : ℕ) : (permKernel X k).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

theorem finite_monoidHom [Group.FG X] (G : Type*) [Group G] [Finite G] : Finite (X →* G) := by
  obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG X)
  exact .of_injective (fun (σ : X →* G) (x : S) => σ x)
    fun σ τ h => MonoidHom.eq_of_eqOn_dense hS fun x hx => congrFun h ⟨x, hx⟩

instance [Group.FG X] (k : ℕ) : (permKernel X k).FiniteIndex :=
  have := finite_monoidHom X (Equiv.Perm (Fin k))
  Subgroup.finiteIndex_iInf fun _ => inferInstance

variable {X}

theorem mem_permKernel {k : ℕ} {x : X} :
    x ∈ permKernel X k ↔ ∀ ρ : X →* Equiv.Perm (Fin k), ρ x = 1 := by
  simp [permKernel, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- A homomorphism to a group of at most `k` elements is trivial on the `k`-th kernel. -/
theorem permKernel_le_ker {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : Nat.card G ≤ k)
    (ρ : X →* G) : permKernel X k ≤ ρ.ker := by
  intro x hx
  let e : G ↪ Fin k := (Finite.equivFin G).toEmbedding.trans (Fin.castLEEmb hk)
  have hinj : Injective ((Equiv.Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G)) :=
    (Equiv.Perm.viaEmbeddingHom_injective e).comp MulAction.toPerm_injective
  exact hinj ((mem_permKernel.1 hx
    (((Equiv.Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G)).comp ρ)).trans
      (map_one _).symm)

theorem permKernel_antitone : Antitone (permKernel X) := fun _ _ h _ hx =>
  mem_permKernel.2 fun ρ => Equiv.Perm.viaEmbeddingHom_injective _
    ((mem_permKernel.1 hx ((Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb h)).comp ρ)).trans
      (map_one _).symm)

/-- In a residually finite group the kernels have trivial intersection. -/
theorem eq_one_of_forall_mem_permKernel [Group.ResiduallyFinite X] {x : X}
    (hx : ∀ k, x ∈ permKernel X k) : x = 1 := by
  by_contra hne
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
  exact hN ((QuotientGroup.eq_one_iff _).1
    (permKernel_le_ker le_rfl (QuotientGroup.mk' N.toSubgroup) (hx _)))

/-- A homomorphism to the `k`-th quotient of another group is trivial on the `k`-th kernel. -/
theorem permKernel_le_ker_quotient {k : ℕ} (ρ : Y →* X ⧸ permKernel X k) :
    permKernel Y k ≤ ρ.ker := by
  intro y hy
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (ρ y)
  rw [MonoidHom.mem_ker, ← hx]
  refine (QuotientGroup.eq_one_iff _).2 (mem_permKernel.2 fun σ => ?_)
  have := mem_permKernel.1 hy
    ((QuotientGroup.lift (permKernel X k) σ fun z hz => mem_permKernel.1 hz σ).comp ρ)
  rwa [MonoidHom.comp_apply, ← hx] at this

/-- The order of the `k`-th quotient is monotone under surjections to a `k`-th quotient, and
strictly so when the kernel is not the `k`-th kernel. -/
theorem index_permKernel_le_of_surjective [Group.FG Y] {k : ℕ} {ρ : Y →* X ⧸ permKernel X k}
    (hρ : Surjective ρ) : (permKernel X k).index ≤ (permKernel Y k).index ∧
      (ρ.ker ≠ permKernel Y k → (permKernel X k).index < (permKernel Y k).index) := by
  have h : ρ.ker.index = (permKernel X k).index := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hρ, Subgroup.index_eq_card]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  exact ⟨h ▸ Subgroup.index_antitone (permKernel_le_ker_quotient ρ), fun hne => h ▸
    Subgroup.index_strictAnti ((permKernel_le_ker_quotient ρ).lt_of_ne hne.symm)⟩

end PermKernel

section Limit

variable (X : Type*) [Group X]

/-- The map between consecutive quotients by the kernels. -/
def permStep (k : ℕ) : X ⧸ permKernel X (k + 1) →* X ⧸ permKernel X k :=
  QuotientGroup.map _ _ (MonoidHom.id X) (permKernel_antitone k.le_succ)

/-- The limit of the quotients by the kernels: the profinite completion of `X`, when `X` is
finitely generated. -/
def permLimit : Subgroup (∀ k, X ⧸ permKernel X k) where
  carrier := {p | ∀ k, permStep X k (p (k + 1)) = p k}
  mul_mem' hp hq k := by rw [Pi.mul_apply, map_mul, hp, hq, Pi.mul_apply]
  one_mem' k := map_one _
  inv_mem' hp k := by rw [Pi.inv_apply, map_inv, hp, Pi.inv_apply]

/-- The projections of the limit. -/
def permProj (k : ℕ) : permLimit X →* X ⧸ permKernel X k :=
  (Pi.evalMonoidHom _ k).comp (permLimit X).subtype

/-- The map to the limit. -/
def toPermLimit : X →* permLimit X where
  toFun x := ⟨fun _ => x, fun _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {X}

@[simp]
theorem permProj_toPermLimit (k : ℕ) (x : X) : permProj X k (toPermLimit X x) = x :=
  rfl

theorem permStep_permProj (k : ℕ) (p : permLimit X) :
    permStep X k (permProj X (k + 1) p) = permProj X k p :=
  p.2 k

theorem ker_permProj_antitone : Antitone fun k => (permProj X k).ker :=
  antitone_nat_of_succ_le fun k p hp => by
    rw [MonoidHom.mem_ker] at hp ⊢
    rw [← permStep_permProj, hp, map_one]

/-- An element of the limit which is not trivial has non-trivial image in almost all quotients. -/
theorem exists_forall_permProj_ne_one {p : permLimit X} (hp : p ≠ 1) :
    ∃ k, ∀ l ≥ k, permProj X l p ≠ 1 := by
  by_contra! h
  refine hp (Subtype.ext (funext fun k => ?_))
  obtain ⟨l, hl, h⟩ := h k
  exact ker_permProj_antitone hl h

end Limit

section IsCompletionMap

variable {X Y : Type*} [Group X] [Group Y] {e : Y →* permLimit X}

/-- A homomorphism to the limit of the quotients of `X` that makes it the completion of `Y`. -/
structure IsCompletionMap (e : Y →* permLimit X) : Prop where
  surjective k : Surjective ((permProj X k).comp e)
  ker_eq k : ((permProj X k).comp e).ker = permKernel Y k

theorem isCompletionMap_toPermLimit : IsCompletionMap (toPermLimit X) :=
  ⟨fun _ => QuotientGroup.mk_surjective, fun _ => QuotientGroup.ker_mk' _⟩

theorem IsCompletionMap.injective [Group.ResiduallyFinite Y] (he : IsCompletionMap e) :
    Injective e :=
  (injective_iff_map_eq_one e).2 fun y hy => eq_one_of_forall_mem_permKernel fun k => by
    rw [← he.ker_eq, MonoidHom.mem_ker, MonoidHom.comp_apply, hy, map_one]

/-- **Homomorphisms to finite groups extend to the completion**, over the finite quotients. -/
theorem IsCompletionMap.exists_extension (he : IsCompletionMap e) {F : Type*} [Group F] [Finite F]
    (ρ : Y →* F) : ∃ σ : permLimit X →* F, σ.comp e = ρ ∧
      ∀ k (p : F →* X ⧸ permKernel X k), p.comp ρ = (permProj X k).comp e →
        p.comp σ = permProj X k := by
  set l := Nat.card F with hl
  have hker : ((permProj X l).comp e).ker ≤ ρ.ker := by
    rw [he.ker_eq]
    exact permKernel_le_ker hl.ge ρ
  let θ : X ⧸ permKernel X l →* F := ((permProj X l).comp e).liftOfSurjective (he.surjective l)
    ⟨ρ, hker⟩
  have hθ : ∀ y, θ (permProj X l (e y)) = ρ y := fun y =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y
  refine ⟨θ.comp (permProj X l), MonoidHom.ext hθ, fun k p hp => MonoidHom.ext fun x => ?_⟩
  obtain ⟨y, hy⟩ := he.surjective (max k l) (permProj X (max k l) x)
  have key : ∀ m ≤ max k l, permProj X m x = permProj X m (e y) := fun m hm => by
    have := ker_permProj_antitone hm (x := x * (e y)⁻¹)
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, ← hy]; exact mul_inv_cancel _)
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, key l (le_max_right _ _), hθ,
    key k (le_max_left _ _)]
  exact DFunLike.congr_fun hp y

end IsCompletionMap

section Compactness

/-- A sequence of non-empty finite sets and maps between consecutive ones has a coherent choice of
elements. -/
theorem exists_coherent {F : ℕ → Type*} [∀ k, Finite (F k)] [∀ k, Nonempty (F k)]
    (r : ∀ k, F (k + 1) → F k) : ∃ u : ∀ k, F k, ∀ k, r k (u (k + 1)) = u k := by
  let T : ℕᵒᵖ ⥤ Type _ := Functor.ofOpSequence (X := F) fun k => ↾(r k)
  have : ∀ k : ℕᵒᵖ, Finite (T.obj k) := fun k => inferInstanceAs (Finite (F k.unop))
  have : ∀ k : ℕᵒᵖ, Nonempty (T.obj k) := fun k => inferInstanceAs (Nonempty (F k.unop))
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system T
  refine ⟨fun k => u (Opposite.op k), fun k => ?_⟩
  have := hu (homOfLE k.le_succ).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

variable {ι : Type} [Finite ι] {L : ι → Type*} [∀ i, Group (L i)] {X Y : Type} [Group X] [Group Y]
  [Group.FG X] [Group.FG Y] {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y}

theorem exists_extension_surjective
    (h : ∀ (G : Type) [Group G] [Finite G] (σ : ∀ i, L i →* G),
      Nat.card (Extensions a σ) = Nat.card (Extensions b σ)) (k : ℕ) :
    ∃ f ∈ Extensions b fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i),
      Surjective f.1 := by
  have := finite_monoidHom X (X ⧸ permKernel X k)
  have := finite_monoidHom Y (X ⧸ permKernel X k)
  let σ := fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i)
  have key := card_range_eq (a := a) (b := b) (fun K τ => h K τ) σ ⊤
  have : Nonempty {f : Extensions a σ // f.1.1.range = ⊤} :=
    ⟨⟨⟨(QuotientGroup.mk' _, 1), fun i c => by simp [σ]⟩,
      MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _)⟩⟩
  have hpos := Nat.card_pos (α := {f : Extensions a σ // f.1.1.range = ⊤})
  rw [key] at hpos
  obtain ⟨⟨⟨f, hf⟩, h'⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨f, hf, MonoidHom.range_eq_top.1 h'⟩

/-- **Groups with the same numbers of extensions have the same profinite completion over the
boundary groups.**  When all homomorphisms of the groups `L i` to finite groups have as many
extensions to `X` as to `Y`, the completion of `X` is a completion of `Y`, and the maps from each
`L i` to it are conjugate. -/
theorem exists_isCompletionMap
    (h : ∀ (G : Type) [Group G] [Finite G] (σ : ∀ i, L i →* G),
      Nat.card (Extensions a σ) = Nat.card (Extensions b σ)) :
    ∃ (j : Y →* permLimit X) (q : ι → permLimit X), IsCompletionMap j ∧
      ∀ i c, j (b i c) = q i * toPermLimit X (a i c) * (q i)⁻¹ := by
  let F : ℕ → Type := fun k => {f : (Y →* X ⧸ permKernel X k) × (ι → X ⧸ permKernel X k) //
    f ∈ Extensions b (fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i)) ∧ Surjective f.1}
  have : ∀ k, Nonempty (F k) := fun k => by
    obtain ⟨f, hf⟩ := exists_extension_surjective h k
    exact ⟨⟨f, hf⟩⟩
  have : ∀ k, Finite (F k) := fun k => by
    have := finite_monoidHom Y (X ⧸ permKernel X k)
    infer_instance
  have hstep : ∀ k, Surjective (permStep X k) := fun k x => by
    induction x using QuotientGroup.induction_on with
    | _ x => exact ⟨x, rfl⟩
  obtain ⟨u, hu⟩ := exists_coherent (F := F) fun k f =>
    ⟨((permStep X k).comp f.1.1, fun i => permStep X k (f.1.2 i)), fun i c => by
      rw [MonoidHom.comp_apply, f.2.1 i c, map_mul, map_mul, map_inv]
      rfl, (hstep k).comp f.2.2⟩
  let j : Y →* permLimit X :=
    { toFun y := ⟨fun k => (u k).1.1 y, fun k =>
        DFunLike.congr_fun (congrArg (fun f : F k => f.1.1) (hu k)) y⟩
      map_one' := Subtype.ext (funext fun k => map_one _)
      map_mul' y z := Subtype.ext (funext fun k => map_mul _ _ _) }
  refine ⟨j, fun i => ⟨fun k => (u k).1.2 i, fun k =>
      congrFun (congrArg (fun f : F k => f.1.2) (hu k)) i⟩, ⟨fun k => (u k).2.2, fun k => ?_⟩,
    fun i c => Subtype.ext (funext fun k => (u k).2.1 i c)⟩
  by_contra hne
  obtain ⟨f, -, hf⟩ := exists_extension_surjective (fun G _ _ σ => (h G σ).symm) k
  exact ((index_permKernel_le_of_surjective (u k).2.2).2 hne).not_ge
    (index_permKernel_le_of_surjective hf).1

end Compactness

end UniversalPairing
