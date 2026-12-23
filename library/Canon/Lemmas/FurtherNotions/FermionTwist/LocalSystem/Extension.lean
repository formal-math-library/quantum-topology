import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Expansion

/-!
# Maps given on flat sections

A natural family of linear maps from the flat sections of a local system on `S` to the sections of a
family of topological vector spaces over `T` extends along a morphism `T → S` to all functions with
values in the local system.

## Main definitions

* `FurtherNotions.LocalSystem.FlatMap f L N W`: such a family of linear maps, to sections over open
  subsets of `W`.
* `FurtherNotions.LocalSystem.FlatMap.extend`: its extension.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold ModuleSheaf

variable {T S : Supermanifold.{u}}

/-- A natural family of linear maps from the flat sections of `L` to the sections of `N` over open
subsets of `W`. -/
structure FlatMap (f : Supermanifold.Hom T S) (L : LocalSystem S) (N : ModuleSheaf T)
    (W : Opens T.space) where
  /-- The linear maps. -/
  app : ∀ {V : Opens S.space} {O : Opens T.space}, O ≤ W → O ≤ Opens.comap f.toContinuousMap V →
    L.FlatSection V →ₗ[ℝ] N.sections O
  natural : ∀ {V V' : Opens S.space} {O O' : Opens T.space} (h : V' ≤ V) (hO : O ≤ W)
    (hV : O ≤ Opens.comap f.toContinuousMap V) (h' : O' ≤ O)
    (hV' : O' ≤ Opens.comap f.toContinuousMap V') (e : L.FlatSection V),
      N.restrict h' (app hO hV e) = app (h'.trans hO) hV' (e.restrict h)

namespace FlatMap

variable {f : Supermanifold.Hom T S} {L : LocalSystem S} {N : ModuleSheaf T}
  {W O O' : Opens T.space} {U V V' : Opens S.space} {s s' : S.space} (ψ : FlatMap f L N W)

/-- The extension near a point, by means of a basis of the fibre. -/
def near (h : V ≤ L.near s) (hO : O ≤ W) (hV : O ≤ Opens.comap f.toContinuousMap V) :
    L.sheaf.sections V →ₗ[ℝ] N.sections O :=
  ∑ k, ((LinearMap.toSpanSingleton (T.functions O) _
    (ψ.app hO hV ((L.extend s (Module.finBasis ℝ (L.fibre s) k)).restrict h))).restrictScalars
      ℝ).comp
      (((T.restrict hV).toAlgHom.comp (f.pullback V).toAlgHom).toLinearMap.comp
        (coefficient (Module.finBasis ℝ (L.fibre s)) h k))

theorem near_apply (h : V ≤ L.near s) (hO : O ≤ W) (hV : O ≤ Opens.comap f.toContinuousMap V)
    (x : L.sheaf.sections V) : ψ.near h hO hV x = ∑ k, T.restrict hV (f.pullback V
      (coefficient (Module.finBasis ℝ (L.fibre s)) h k x)) •
        ψ.app hO hV ((L.extend s (Module.finBasis ℝ (L.fibre s) k)).restrict h) :=
  LinearMap.sum_apply _ _ _

theorem restrict_near (h : V ≤ L.near s) (hO : O ≤ W) (hV : O ≤ Opens.comap f.toContinuousMap V)
    (h' : V' ≤ V) (hO' : O' ≤ O) (hV' : O' ≤ Opens.comap f.toContinuousMap V')
    (x : L.sheaf.sections V) : N.restrict hO' (ψ.near h hO hV x) =
      ψ.near (h'.trans h) (hO'.trans hO) hV' (L.sheaf.restrict h' x) := by
  rw [near_apply, near_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [N.restrict_smul, ψ.natural h' hO hV hO' hV', T.restrict_restrict, ← restrict_coefficient,
    f.pullback_restrict, T.restrict_restrict]
  rfl

theorem near_smul (h : V ≤ L.near s) (hO : O ≤ W) (hV : O ≤ Opens.comap f.toContinuousMap V)
    (a : S.functions V) (x : L.sheaf.sections V) :
    ψ.near h hO hV (a • x) = T.restrict hV (f.pullback V a) • ψ.near h hO hV x := by
  rw [near_apply, near_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coefficient_smul, ← mul_smul]
  exact congrArg (· • _) (map_mul ((T.restrict hV).toAlgHom.comp (f.pullback V).toAlgHom) _ _)

theorem near_flat (h : V ≤ L.near s) (hO : O ≤ W) (hV : O ≤ Opens.comap f.toContinuousMap V)
    (e : L.FlatSection V) : ψ.near h hO hV (L.flat e) = ψ.app hO hV e := by
  refine N.ext_near fun t ht => ?_
  obtain ⟨V', h', ht', x, he⟩ := exists_restrict_eq_extend h e (hV ht)
  have hV' : O ⊓ Opens.comap f.toContinuousMap V' ≤ Opens.comap f.toContinuousMap V' := inf_le_right
  refine ⟨O ⊓ Opens.comap f.toContinuousMap V', inf_le_left, ⟨ht, ht'⟩, ?_⟩
  rw [ψ.restrict_near h hO hV h' inf_le_left hV', ψ.natural h' hO hV inf_le_left hV', restrict_flat,
    he, near_apply]
  conv_rhs => rw [restrict_extend_eq_sum (Module.finBasis ℝ (L.fibre s)) _ x, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coefficient_extend, map_smul,
    ← algebraMap_smul (T.functions (O ⊓ Opens.comap f.toContinuousMap V'))]
  exact congrArg (· • _)
    (((T.restrict hV').toAlgHom.comp (f.pullback V').toAlgHom).commutes _)

/-- The extension near a point does not depend on the point. -/
theorem near_eq_near (h : V ≤ L.near s) (h' : V ≤ L.near s') (hO : O ≤ W)
    (hV : O ≤ Opens.comap f.toContinuousMap V) (x : L.sheaf.sections V) :
    ψ.near h hO hV x = ψ.near h' hO hV x := by
  rw [near_apply]
  conv_rhs => rw [eq_sum_flat (Module.finBasis ℝ (L.fibre s)) h x, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [near_smul, near_flat]

theorem existsUnique_extend (hO : O ≤ W) (hU : O ≤ Opens.comap f.toContinuousMap U)
    (x : L.sheaf.sections U) : ∃! y : N.sections O, ∀ (s : S.space) (V : Opens S.space)
      (O' : Opens T.space) (hV : V ≤ U) (h : V ≤ L.near s) (h' : O' ≤ O)
      (hV' : O' ≤ Opens.comap f.toContinuousMap V),
        N.restrict h' y = ψ.near h (h'.trans hO) hV' (L.sheaf.restrict hV x) := by
  refine N.existsUnique_of_near (P := fun O₁ h₁ y => ∀ (s : S.space) (V : Opens S.space)
      (O' : Opens T.space) (hV : V ≤ U) (h : V ≤ L.near s) (h' : O' ≤ O₁)
      (hV' : O' ≤ Opens.comap f.toContinuousMap V), N.restrict h' y =
        ψ.near h ((h'.trans h₁).trans hO) hV' (L.sheaf.restrict hV x))
    (fun {O₁ O₂} h₂ h₁ y hy s V O' hV h h' hV' => ?_) (fun y hy s V O' hV h h' hV' => ?_)
    fun t ht => ?_
  · rw [N.restrict_restrict]
    exact hy s V O' hV h _ hV'
  · refine N.ext_near fun t ht => ?_
    obtain ⟨O₁, h₁, ht', hy⟩ := hy t (h' ht)
    refine ⟨O' ⊓ O₁, inf_le_left, ⟨ht, ht'⟩, ?_⟩
    have := hy s V (O' ⊓ O₁) hV h inf_le_right (inf_le_left.trans hV')
    rw [N.restrict_restrict] at this ⊢
    rw [this, ψ.restrict_near h _ hV' le_rfl inf_le_left (inf_le_left.trans hV'),
      L.sheaf.restrict_refl]
  · let V₀ := U ⊓ L.near (f t)
    have hO₁ : O ⊓ Opens.comap f.toContinuousMap V₀ ≤ Opens.comap f.toContinuousMap V₀ :=
      inf_le_right
    refine ⟨O ⊓ Opens.comap f.toContinuousMap V₀, inf_le_left, ⟨ht, hU ht, L.mem_near _⟩,
      ⟨ψ.near inf_le_right (inf_le_left.trans hO) hO₁ (L.sheaf.restrict inf_le_left x),
        fun s V O' hV h h' hV' => ?_⟩, fun O' h' y z hy hz => ?_⟩
    · have hV'' : O' ≤ Opens.comap f.toContinuousMap (V₀ ⊓ V) := le_inf (h'.trans hO₁) hV'
      rw [ψ.restrict_near _ _ hO₁ inf_le_left h' hV'', L.sheaf.restrict_restrict,
        ψ.near_eq_near _ (inf_le_right.trans h)]
      have := ψ.restrict_near h ((h'.trans inf_le_left).trans hO) hV' inf_le_right le_rfl hV''
        (L.sheaf.restrict hV x)
      rw [N.restrict_refl, L.sheaf.restrict_restrict] at this
      exact this.symm
    · have h₁ := hy (f t) V₀ O' inf_le_left inf_le_right le_rfl (h'.trans hO₁)
      have h₂ := hz (f t) V₀ O' inf_le_left inf_le_right le_rfl (h'.trans hO₁)
      rw [N.restrict_refl] at h₁ h₂
      exact h₁.trans h₂.symm

/-- Sections near a point of an open set lie over a set on which the extension is known. -/
theorem exists_near (hU : O ≤ Opens.comap f.toContinuousMap U) {t : T.space} (ht : t ∈ O) :
    ∃ (V : Opens S.space) (_ : V ≤ U) (_ : V ≤ L.near (f t)) (O' : Opens T.space) (_ : O' ≤ O)
      (_ : O' ≤ Opens.comap f.toContinuousMap V), t ∈ O' :=
  ⟨U ⊓ L.near (f t), inf_le_left, inf_le_right, O ⊓ Opens.comap f.toContinuousMap _, inf_le_left,
    inf_le_right, ht, hU ht, L.mem_near _⟩

/-- The extension to all functions with values in the local system. -/
def extend (hO : O ≤ W) (hU : O ≤ Opens.comap f.toContinuousMap U) :
    L.sheaf.sections U →ₗ[ℝ] N.sections O where
  toFun x := (ψ.existsUnique_extend hO hU x).choose
  map_add' x y := ((ψ.existsUnique_extend hO hU (x + y)).choose_spec.2 _
    fun s V O' hV h h' hV' => by
      rw [map_add, (ψ.existsUnique_extend hO hU x).choose_spec.1 s V O' hV h h' hV',
        (ψ.existsUnique_extend hO hU y).choose_spec.1 s V O' hV h h' hV', map_add, map_add]).symm
  map_smul' c x := ((ψ.existsUnique_extend hO hU (c • x)).choose_spec.2 _
    fun s V O' hV h h' hV' => by
      rw [map_smul, (ψ.existsUnique_extend hO hU x).choose_spec.1 s V O' hV h h' hV', map_smul,
        map_smul, RingHom.id_apply]).symm

theorem restrict_extend_eq_near (hO : O ≤ W) (hU : O ≤ Opens.comap f.toContinuousMap U) (hV : V ≤ U)
    (h : V ≤ L.near s) (h' : O' ≤ O) (hV' : O' ≤ Opens.comap f.toContinuousMap V)
    (x : L.sheaf.sections U) : N.restrict h' (ψ.extend hO hU x) =
      ψ.near h (h'.trans hO) hV' (L.sheaf.restrict hV x) :=
  (ψ.existsUnique_extend hO hU x).choose_spec.1 s V O' hV h h' hV'

theorem restrict_extend (hO : O ≤ W) (hU : O ≤ Opens.comap f.toContinuousMap U) (hV : V ≤ U)
    (h' : O' ≤ O) (hV' : O' ≤ Opens.comap f.toContinuousMap V) (x : L.sheaf.sections U) :
    N.restrict h' (ψ.extend hO hU x) = ψ.extend (h'.trans hO) hV' (L.sheaf.restrict hV x) := by
  refine N.ext_near fun t ht => ?_
  obtain ⟨V₁, hV₁, h₁, O₁, hO₁, h₂, ht'⟩ := exists_near (L := L) hV' ht
  refine ⟨O₁, hO₁, ht', ?_⟩
  rw [N.restrict_restrict, ψ.restrict_extend_eq_near hO hU (hV₁.trans hV) h₁ _ h₂,
    ψ.restrict_extend_eq_near _ hV' hV₁ h₁ _ h₂, L.sheaf.restrict_restrict]

theorem extend_smul (hO : O ≤ W) (hU : O ≤ Opens.comap f.toContinuousMap U) (a : S.functions U)
    (x : L.sheaf.sections U) :
    ψ.extend hO hU (a • x) = T.restrict hU (f.pullback U a) • ψ.extend hO hU x := by
  refine N.ext_near fun t ht => ?_
  obtain ⟨V₁, hV₁, h₁, O₁, hO₁, h₂, ht'⟩ := exists_near (L := L) hU ht
  refine ⟨O₁, hO₁, ht', ?_⟩
  rw [N.restrict_smul, ψ.restrict_extend_eq_near hO hU hV₁ h₁ _ h₂,
    ψ.restrict_extend_eq_near hO hU hV₁ h₁ _ h₂, L.sheaf.restrict_smul, near_smul,
    f.pullback_restrict, T.restrict_restrict, T.restrict_restrict]

theorem extend_flat (hO : O ≤ W) (hU : O ≤ Opens.comap f.toContinuousMap U) (e : L.FlatSection U) :
    ψ.extend hO hU (L.flat e) = ψ.app hO hU e := by
  refine N.ext_near fun t ht => ?_
  obtain ⟨V₁, hV₁, h₁, O₁, hO₁, h₂, ht'⟩ := exists_near (L := L) hU ht
  refine ⟨O₁, hO₁, ht', ?_⟩
  rw [ψ.restrict_extend_eq_near hO hU hV₁ h₁ _ h₂, restrict_flat, near_flat, ψ.natural hV₁ hO hU]

theorem extend_congr {W' : Opens T.space} {ψ' : FlatMap f L N W'} (hO : O ≤ W) (hO' : O ≤ W')
    (hU : O ≤ Opens.comap f.toContinuousMap U)
    (h : ∀ {V : Opens S.space} {O' : Opens T.space} (h' : O' ≤ O)
      (hV : O' ≤ Opens.comap f.toContinuousMap V) (e : L.FlatSection V),
        ψ.app (h'.trans hO) hV e = ψ'.app (h'.trans hO') hV e) (x : L.sheaf.sections U) :
    ψ.extend hO hU x = ψ'.extend hO' hU x := by
  refine N.ext_near fun t ht => ?_
  obtain ⟨V₁, hV₁, h₁, O₁, hO₁, h₂, ht'⟩ := exists_near (L := L) hU ht
  refine ⟨O₁, hO₁, ht', ?_⟩
  rw [ψ.restrict_extend_eq_near hO hU hV₁ h₁ hO₁ h₂,
    ψ'.restrict_extend_eq_near hO' hU hV₁ h₁ hO₁ h₂, near_apply, near_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (h hO₁ h₂ _)

theorem continuous_extend {X : Type*} [TopologicalSpace X] {ψ : X → FlatMap f L N W}
    (hψ : ∀ {V : Opens S.space} {O : Opens T.space} (hO : O ≤ W)
      (hV : O ≤ Opens.comap f.toContinuousMap V) (e : L.FlatSection V),
        Continuous fun p => (ψ p).app hO hV e)
    {x : X → L.sheaf.sections U} (hx : Continuous x) (hO : O ≤ W)
    (hU : O ≤ Opens.comap f.toContinuousMap U) : Continuous fun p => (ψ p).extend hO hU (x p) := by
  refine N.continuous_of_near fun t ht => ?_
  obtain ⟨V₁, hV₁, h₁, O₁, hO₁, h₂, ht'⟩ := exists_near (L := L) hU ht
  refine ⟨O₁, hO₁, ht', ?_⟩
  simp only [restrict_extend_eq_near _ hO hU hV₁ h₁ hO₁ h₂, near_apply]
  refine continuous_finsetSum _ fun k _ => ?_
  let := functionsTopology T O₁
  refine (N.continuous_smul O₁).comp (Continuous.prodMk ?_ (hψ _ h₂ _))
  exact ((functionsSheaf T).continuous_restrict h₂).comp (((pullbackMap f).continuous V₁).comp
    ((continuous_value _ _).comp ((L.sheaf.continuous_restrict hV₁).comp hx)))

end FlatMap

end FurtherNotions.LocalSystem

end
