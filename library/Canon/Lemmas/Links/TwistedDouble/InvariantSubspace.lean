/-
Simple objects and invariant subspaces, for modules over the twisted quantum double and for
projective representations.
-/
import Canon.RepresentationTheory.FiniteGroup.TwistedFDRep
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleRep
import Mathlib.CategoryTheory.Simple

/-!
# Simple modules and invariant subspaces

A module over the twisted quantum double `D^ω G` is a simple object of the category of modules if
and only if it is nonzero and has no proper nonzero invariant subspace
(`Published.TwistedDouble.simple_module_iff`), and the same holds for projective representations
of a group (`Published.TwistedDouble.simple_projective_iff`).
-/

universe u v w u₁

open CategoryTheory groupCohomology RepresentationTheory TwistedQuantumDouble

noncomputable section

namespace Published.TwistedDouble

section Module

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

/-- An invariant subspace of a module over `D^ω G` is invariant under every element of `D^ω G`. -/
theorem ρ_mem {X : RepObj ω hω} {N : Submodule k X} (hN : ∀ h y, ∀ v ∈ N, X.op h y v ∈ N)
    (a : TwistedQuantumDouble k G ω) {v : X} (hv : v ∈ N) : X.ρ a v ∈ N := by
  have ha : a ∈ Submodule.span k (Set.range (e ω)) := (e ω).mem_span a
  induction ha using Submodule.span_induction with
  | mem _ hx => obtain ⟨⟨h, y⟩, rfl⟩ := hx; exact hN h y v hv
  | zero => rw [map_zero]; exact N.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact N.add_mem h₁ h₂
  | smul c _ _ h₁ => rw [map_smul]; exact N.smul_mem c h₁

/-- An invariant subspace of a module over `D^ω G`, as a module. -/
def subRep (X : RepObj ω hω) (N : Submodule k X) (hN : ∀ h y, ∀ v ∈ N, X.op h y v ∈ N) :
    RepObj ω hω where
  carrier := N
  ρ :=
    { toFun := fun a => (X.ρ a).restrict fun _ hv => ρ_mem hN a hv
      map_add' := fun a b => LinearMap.ext fun v => Subtype.ext
        (LinearMap.congr_fun (map_add X.ρ a b) v.1)
      map_smul' := fun c a => LinearMap.ext fun v => Subtype.ext
        (LinearMap.congr_fun (map_smul X.ρ c a) v.1) }
  map_mul a b := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (X.map_mul a b) v.1)
  map_unit := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun X.map_unit v.1)

/-- The inclusion of an invariant subspace. -/
def subRepι (X : RepObj ω hω) (N : Submodule k X) (hN : ∀ h y, ∀ v ∈ N, X.op h y v ∈ N) :
    subRep X N hN ⟶ X :=
  ⟨N.subtype, fun _ => rfl⟩

/-- A monomorphism of modules over `D^ω G` is injective. -/
theorem injective_of_mono {X Y : RepObj ω hω} (f : X ⟶ Y) [Mono f] : Function.Injective f.1 := by
  have hN (h y : G) (v : X) (hv : v ∈ LinearMap.ker f.1) : X.op h y v ∈ LinearMap.ker f.1 := by
    rw [LinearMap.mem_ker, RepObj.map_op, LinearMap.mem_ker.1 hv, map_zero]
  have h0 : subRepι X _ hN = 0 := by
    rw [← cancel_mono f, Limits.zero_comp]
    exact Subtype.ext (LinearMap.ext fun v => v.2)
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  exact LinearMap.congr_fun (congrArg Subtype.val h0) (⟨v, hv⟩ : LinearMap.ker f.1)

instance mono_subRepι (X : RepObj ω hω) (N : Submodule k X)
    (hN : ∀ h y, ∀ v ∈ N, X.op h y v ∈ N) : Mono (subRepι X N hN) where
  right_cancellation _ _ h := Subtype.ext (LinearMap.ext fun v =>
    Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val h) v))

/-- A morphism of modules over `D^ω G` that is bijective is an isomorphism. -/
theorem isIso_of_bijective {X Y : RepObj ω hω} (f : X ⟶ Y) (hf : Function.Bijective f.1) :
    IsIso f :=
  (RepObj.isoMk (LinearEquiv.ofBijective f.1 hf) (RepObj.map_op f)).isIso_hom

/-- A module over `D^ω G` is simple if and only if it is nonzero and has no proper nonzero invariant
subspace. -/
theorem simple_module_iff {X : RepObj ω hω} : Simple X ↔ Nontrivial X ∧
    ∀ N : Submodule k X, (∀ h y, ∀ v ∈ N, X.op h y v ∈ N) → N = ⊥ ∨ N = ⊤ := by
  constructor
  · intro hX
    constructor
    · by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact id_nonzero X (Subtype.ext (LinearMap.ext fun v => Subsingleton.elim _ _))
    · intro N hN
      by_cases h0 : subRepι X N hN = 0
      · left
        rw [eq_bot_iff]
        intro v hv
        exact LinearMap.congr_fun (congrArg Subtype.val h0) (⟨v, hv⟩ : N)
      · right
        have := isIso_of_mono_of_nonzero h0
        rw [eq_top_iff]
        intro v _
        have h := LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id (subRepι X N hN))) v
        rw [← show (subRepι X N hN).1 ((inv (subRepι X N hN)).1 v) = v from h]
        exact ((inv (subRepι X N hN)).1 v).2
  · rintro ⟨h0, h⟩
    refine ⟨fun {Y} f hf => ⟨fun hi hf0 => ?_, fun hf0 => ?_⟩⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : X)
      have := LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id f)) v
      rw [← show f.1 ((inv f).1 v) = v from this] at hv
      exact hv (LinearMap.congr_fun (congrArg Subtype.val hf0) _)
    · refine isIso_of_bijective f ⟨injective_of_mono f, LinearMap.range_eq_top.1 ?_⟩
      refine (h (LinearMap.range f.1) ?_).resolve_left fun hr => hf0 (Subtype.ext ?_)
      · rintro g y _ ⟨v, rfl⟩
        exact ⟨Y.op g y v, RepObj.map_op f g y v⟩
      · exact LinearMap.range_eq_bot.1 hr

/-- A nonzero morphism of simple modules over `D^ω G` is an isomorphism. -/
theorem isIso_of_ne_zero {X Y : RepObj ω hω} [Simple X] [Simple Y] {f : X ⟶ Y} (hf : f ≠ 0) :
    IsIso f := by
  refine isIso_of_bijective f ⟨LinearMap.ker_eq_bot.1 ?_, LinearMap.range_eq_top.1 ?_⟩
  · refine (((simple_module_iff (X := X)).1 inferInstance).2 (LinearMap.ker f.1) ?_).resolve_right
      fun h => hf (Subtype.ext (LinearMap.ker_eq_top.1 h))
    intro g y v hv
    rw [LinearMap.mem_ker, RepObj.map_op, LinearMap.mem_ker.1 hv, map_zero]
  · refine (((simple_module_iff (X := Y)).1 inferInstance).2 (LinearMap.range f.1) ?_).resolve_left
      fun h => hf (Subtype.ext (LinearMap.range_eq_bot.1 h))
    rintro g y _ ⟨v, rfl⟩
    exact ⟨X.op g y v, RepObj.map_op f g y v⟩

end Module

section Projective

variable {k : Type w} [Field k] {L : Type u₁} [Group L] {ψ : L → L → kˣ}

/-- An invariant subspace of a projective representation, as a projective representation. -/
def subProj (X : TwistedFDRep.Obj.{w, u₁, u} k L ψ) (N : Submodule k X.V)
    (hN : ∀ x, ∀ v ∈ N, (X.ρ x : X.V →ₗ[k] X.V) v ∈ N) : TwistedFDRep.Obj.{w, u₁, u} k L ψ :=
  .mk N
    (fun x => .ofLinearEquiv (.ofInjectiveEndo ((X.ρ x : X.V →ₗ[k] X.V).restrict (hN x))
      fun _ _ h => Subtype.ext ((X.ρ x).toLinearEquiv.injective (congrArg Subtype.val h))))
    fun x y => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (X.map_mul x y) v.1)

/-- The inclusion of an invariant subspace. -/
def subProjι (X : TwistedFDRep.Obj.{w, u₁, u} k L ψ) (N : Submodule k X.V)
    (hN : ∀ x, ∀ v ∈ N, (X.ρ x : X.V →ₗ[k] X.V) v ∈ N) : subProj X N hN ⟶ X :=
  ⟨N.subtype, fun _ => rfl⟩

/-- A monomorphism of projective representations is injective. -/
theorem injective_of_mono' {X Y : TwistedFDRep.Obj.{w, u₁, u} k L ψ} (f : X ⟶ Y) [Mono f] :
    Function.Injective (TwistedFDRep.toLinearMap f) := by
  have hN (x : L) (v : X.V) (hv : v ∈ LinearMap.ker (TwistedFDRep.toLinearMap f)) :
      (X.ρ x : X.V →ₗ[k] X.V) v ∈ LinearMap.ker (TwistedFDRep.toLinearMap f) := by
    have := LinearMap.congr_fun (TwistedFDRep.toLinearMap_comp_ρ f x) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero] at this
    exact this
  have h0 : subProjι X _ hN = 0 := by
    rw [← cancel_mono f, Limits.zero_comp]
    exact Subtype.ext (LinearMap.ext fun v => v.2)
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  exact LinearMap.congr_fun (congrArg Subtype.val h0) ⟨v, hv⟩

instance mono_subProjι (X : TwistedFDRep.Obj.{w, u₁, u} k L ψ) (N : Submodule k X.V)
    (hN : ∀ x, ∀ v ∈ N, (X.ρ x : X.V →ₗ[k] X.V) v ∈ N) : Mono (subProjι X N hN) where
  right_cancellation _ _ h := Subtype.ext (LinearMap.ext fun v =>
    Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val h) v))

/-- The isomorphism of an equivariant linear equivalence of projective representations. -/
def projIsoMk {X Y : TwistedFDRep.Obj.{w, u₁, u} k L ψ} (f : X.V ≃ₗ[k] Y.V)
    (h : ∀ x v, f ((X.ρ x : X.V →ₗ[k] X.V) v) = (Y.ρ x : Y.V →ₗ[k] Y.V) (f v)) : X ≅ Y where
  hom := ⟨f.toLinearMap, fun x => LinearMap.ext (h x)⟩
  inv := ⟨f.symm.toLinearMap, fun x => LinearMap.ext fun v => f.injective (by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, h])⟩
  hom_inv_id := Subtype.ext (LinearMap.ext f.symm_apply_apply)
  inv_hom_id := Subtype.ext (LinearMap.ext f.apply_symm_apply)

/-- A projective representation is simple if and only if it is nonzero and has no proper nonzero
invariant subspace. -/
theorem simple_projective_iff {X : TwistedFDRep.Obj.{w, u₁, u} k L ψ} : Simple X ↔
    Nontrivial X.V ∧ ∀ N : Submodule k X.V,
      (∀ x, ∀ v ∈ N, (X.ρ x : X.V →ₗ[k] X.V) v ∈ N) → N = ⊥ ∨ N = ⊤ := by
  constructor
  · intro hX
    constructor
    · by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact id_nonzero X (Subtype.ext (LinearMap.ext fun v => Subsingleton.elim _ _))
    · intro N hN
      by_cases h0 : subProjι X N hN = 0
      · left
        rw [eq_bot_iff]
        intro v hv
        exact LinearMap.congr_fun (congrArg Subtype.val h0) ⟨v, hv⟩
      · right
        have := isIso_of_mono_of_nonzero h0
        rw [eq_top_iff]
        intro v _
        have h := LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id (subProjι X N hN))) v
        rw [← show (subProjι X N hN).1 ((inv (subProjι X N hN)).1 v) = v from h]
        exact ((inv (subProjι X N hN)).1 v).2
  · rintro ⟨h0, h⟩
    refine ⟨fun {Y} f hf => ⟨fun hi hf0 => ?_, fun hf0 => ?_⟩⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
      have := LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id f)) v
      rw [← show f.1 ((inv f).1 v) = v from this] at hv
      exact hv (LinearMap.congr_fun (congrArg Subtype.val hf0) _)
    · have hb : Function.Bijective f.1 := by
        refine ⟨injective_of_mono' f, LinearMap.range_eq_top.1 ?_⟩
        refine (h (LinearMap.range f.1) ?_).resolve_left fun hr => hf0 (Subtype.ext ?_)
        · rintro x _ ⟨v, rfl⟩
          exact ⟨(Y.ρ x : Y.V →ₗ[k] Y.V) v, LinearMap.congr_fun (f.2 x) v⟩
        · exact LinearMap.range_eq_bot.1 hr
      exact (projIsoMk (LinearEquiv.ofBijective f.1 hb)
        fun x => LinearMap.congr_fun (f.2 x)).isIso_hom

end Projective

end Published.TwistedDouble
