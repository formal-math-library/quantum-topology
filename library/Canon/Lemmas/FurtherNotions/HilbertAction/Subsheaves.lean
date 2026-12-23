/-
Subsheaves and quotients of coherent sheaves on the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.Fractions

/-!
# Subsheaves and quotients of coherent sheaves

A subsheaf of a coherent sheaf and the quotient by it are coherent.

## Main definitions and results

* `Supplements.HilbertKTheory.IsSubsheaf F p`: the subspaces `p` are a subsheaf of `F`.
* `Supplements.HilbertKTheory.IsSubsheaf.functor`,
  `Supplements.HilbertKTheory.IsSubsheaf.quotient`: the subsheaf and the quotient as sheaves.
* `Supplements.HilbertKTheory.IsSubsheaf.isCoherent`,
  `Supplements.HilbertKTheory.IsSubsheaf.isCoherent_quotient`: they are coherent.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ} {A B : Site s}

/-- A **subsheaf** of a coherent sheaf: a family of subspaces that is stable under the maps and
local. -/
structure IsSubsheaf (F : Site s ⥤ ModuleCat.{0} ℂ) (p : ∀ A, Submodule ℂ (F.obj A)) : Prop where
  map_mem {A B : Site s} (f : A ⟶ B) {x : F.obj A} (hx : x ∈ p A) : F.map f x ∈ p B
  exists_map_mem {A B : Site s} (ρ : A ⟶ B) (hρ : Hom.fn ρ = 1) {x : F.obj A}
    (hx : F.map ρ x ∈ p B) : ∃ (A' : Site s) (k : A ⟶ A'), InvertibleOn k B ∧ F.map k x ∈ p A'

/-- A subsheaf as a sheaf. -/
def IsSubsheaf.functor {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p) :
    Site s ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (p A)
  map f := ModuleCat.ofHom ((F.map f).hom.restrict fun _ => hp.map_mem f)
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| by
    show F.map (𝟙 A) x.1 = x.1
    rw [F.map_id]
    rfl
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| by
    show F.map (f ≫ g) x.1 = F.map g (F.map f x.1)
    rw [map_map]

/-- The inclusion of a subsheaf. -/
def IsSubsheaf.incl {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p) : hp.functor ⟶ F where
  app A := ModuleCat.ofHom (p A).subtype

/-- The quotient of a sheaf by a subsheaf. -/
abbrev IsSubsheaf.quotient {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p) :
    Site s ⥤ ModuleCat.{0} ℂ :=
  quotientFunctor F p fun f _ => hp.map_mem f

/-- The projection to the quotient. -/
def IsSubsheaf.proj {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p) : F ⟶ hp.quotient where
  app A := ModuleCat.ofHom (p A).mkQ

theorem app_map {f : F ⟶ G} (k : A ⟶ B) (x : F.obj A) :
    f.app B (F.map k x) = G.map k (f.app A x) := by
  rw [← ModuleCat.comp_apply, f.naturality, ModuleCat.comp_apply]

theorem IsSubsheaf.incl_injective {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p)
    (A : Site s) : Function.Injective (hp.incl.app A) :=
  Subtype.val_injective

theorem IsSubsheaf.incl_mem {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p)
    (x : hp.functor.obj A) : hp.incl.app A x ∈ p A :=
  x.2

theorem IsSubsheaf.exists_incl_eq {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p)
    {x : F.obj A} (hx : x ∈ p A) : ∃ y, hp.incl.app A y = x :=
  ⟨⟨x, hx⟩, rfl⟩

theorem IsSubsheaf.proj_surjective {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p)
    (A : Site s) : Function.Surjective (hp.proj.app A) :=
  Submodule.Quotient.mk_surjective _

theorem IsSubsheaf.proj_eq_zero {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p)
    {x : F.obj A} : hp.proj.app A x = 0 ↔ x ∈ p A :=
  Submodule.Quotient.mk_eq_zero _

/-- A subsheaf of a coherent sheaf is coherent. -/
theorem IsSubsheaf.isCoherent (hF : IsCoherent F) {p : ∀ A, Submodule ℂ (F.obj A)}
    (hp : IsSubsheaf F p) : IsCoherent hp.functor := by
  refine isCoherent_of (fun c f g h hfg => ?_) (fun {A B} ρ hρ y => ?_) (fun {A B} ρ hρ x hx => ?_)
    fun A => ?_
  · refine ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext ?_
    show F.map h x.1 = c • F.map f x.1 + F.map g x.1
    rw [hF.linear c f g h hfg]
    rfl
  · obtain ⟨A₁, k₁, x₁, hk₁, h₁⟩ := hF.exists_eq hρ (hp.incl.app B y)
    obtain ⟨w, ρ₁, g, hsq, hρ₁, -⟩ := hk₁.exists_square ρ
    have hmem : F.map ρ₁ x₁ ∈ p _ := by
      rw [h₁ ρ₁ g hsq]
      exact hp.map_mem g (hp.incl_mem y)
    obtain ⟨A₂, k₂, hk₂, hx₂⟩ := hp.exists_map_mem ρ₁ (hρ₁.trans hρ) hmem
    obtain ⟨x₂, hx₂⟩ := hp.exists_incl_eq hx₂
    refine ⟨A₂, k₁ ≫ k₂, x₂, hk₁.comp hk₂, fun f g' h => hp.incl_injective _ ?_⟩
    rw [app_map, app_map, hx₂, map_map]
    exact h₁ _ _ (by rw [← Category.assoc, h])
  · obtain ⟨A', k, hk, h0⟩ := hF.exists_map_eq_zero hρ (x := hp.incl.app A x) (by
      rw [← app_map, hx, map_zero])
    exact ⟨A', k, hk, hp.incl_injective _ (by rw [app_map, h0, map_zero])⟩
  · obtain ⟨n, w, x, hx⟩ := hF.finite A
    obtain ⟨n, w, x, hx, h⟩ := exists_generators hF.isLinear hx fun v => p (A.up v)
    choose y hy using fun i => hp.exists_incl_eq (hx i)
    refine ⟨_, inferInstance, w, y, fun v z => ?_⟩
    obtain ⟨f, hf⟩ := h v _ (hp.incl_mem z)
    refine ⟨f, hp.incl_injective _ ?_⟩
    simp only [hf, map_sum, app_map, hy]

/-- The quotient of a coherent sheaf by a subsheaf is coherent. -/
theorem IsSubsheaf.isCoherent_quotient (hF : IsCoherent F) {p : ∀ A, Submodule ℂ (F.obj A)}
    (hp : IsSubsheaf F p) : IsCoherent hp.quotient := by
  refine isCoherent_of (fun c f g h hfg => ?_) (fun {A B} ρ hρ y => ?_) (fun {A B} ρ hρ x hx => ?_)
    fun A => ?_
  · refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := hp.proj_surjective _ x
    show hp.quotient.map h (hp.proj.app _ x) =
      c • hp.quotient.map f (hp.proj.app _ x) + hp.quotient.map g (hp.proj.app _ x)
    rw [← app_map, ← app_map, ← app_map, hF.linear c f g h hfg, ← map_smul, ← map_add]
    rfl
  · obtain ⟨y, rfl⟩ := hp.proj_surjective _ y
    obtain ⟨A', k, x, hk, h⟩ := hF.exists_eq hρ y
    exact ⟨A', k, hp.proj.app _ x, hk, fun f g hfg => by rw [← app_map, ← app_map, h f g hfg]⟩
  · obtain ⟨x, rfl⟩ := hp.proj_surjective _ x
    rw [← app_map, hp.proj_eq_zero] at hx
    obtain ⟨A', k, hk, h⟩ := hp.exists_map_mem ρ hρ hx
    exact ⟨A', k, hk, by rwa [← app_map, hp.proj_eq_zero]⟩
  · obtain ⟨n, w, x, h⟩ := hF.finite A
    refine ⟨_, inferInstance, w, fun i => hp.proj.app _ (x i), fun v y => ?_⟩
    obtain ⟨y, rfl⟩ := hp.proj_surjective _ y
    obtain ⟨f, rfl⟩ := h v y
    exact ⟨f, by simp only [map_sum, app_map]⟩

end Supplements.HilbertKTheory

end
