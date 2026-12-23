import Canon.Lemmas.FurtherTheory.StolzTeichner.DomainMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermMaps

/-!
# Germs of morphisms over a manifold

## Main definitions

* `FurtherTheory.CSManifold.Germ.IsOver`: the germ of a morphism is compatible with smooth maps to a
  manifold `X`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {L M N : CSManifold.{u}}

theorem SmoothMap.comp_comp (v : N.SmoothMap I X) (f : Hom M N) (g : Hom L M) :
    (v.comp f).comp g = v.comp (f.comp g) :=
  SmoothMap.ext (AlgHom.ext fun a => (Hom.onGlobal_comp f g (v.pullback a)).symm)

/-- The germ `φ` is compatible with the smooth maps `v'` and `v` to `X`. -/
def Germ.IsOver {A : Set M.space} {B : Set N.space} (φ : Germ A B)
    (v' : M.SmoothMap I X) (v : N.SmoothMap I X) : Prop :=
  ∃ ψ, φ = Quot.mk _ ψ ∧ v.comp ψ.1.map = v'.comp (M.incl ψ.1.domain)

/-- A morphism defined near `A` is compatible, as a germ, with the maps to `X` if it is compatible
with them near `A`. -/
theorem Germ.isOver_mk_iff {A : Set M.space} {B : Set N.space}
    {φ : {φ : LocalHom M N // A ⊆ φ.domain ∧ φ.image A ⊆ B}} {v' : M.SmoothMap I X}
    {v : N.SmoothMap I X} : Germ.IsOver (Quot.mk _ φ) v' v ↔ ∃ (U : Opens M.space)
      (h : U ≤ φ.1.domain), A ⊆ U ∧ v.comp (φ.1.map.comp (M.inclusion h)) = v'.comp (M.incl U) := by
  refine ⟨fun ⟨ψ, e, hψ⟩ => ?_, fun ⟨U, h, hA, e⟩ => ?_⟩
  · obtain ⟨U, h, h', hA, e⟩ := Germ.mk_eq_mk_iff.1 e
    exact ⟨U, h, hA, (congrArg v.comp e).trans ((v.comp_comp _ _).symm.trans
      ((congrArg (SmoothMap.comp · (M.inclusion h')) hψ).trans ((v'.comp_comp _ _).trans
        (congrArg v'.comp (incl_comp_inclusion h')))))⟩
  · refine ⟨⟨⟨U, φ.1.map.comp (M.inclusion h)⟩, hA, ?_⟩, Quot.sound ⟨U, h, le_rfl, hA, ?_⟩, e⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact φ.2.2 ⟨⟨x.1, h x.2⟩, hx, rfl⟩
    · exact congrArg (φ.1.map.comp (M.inclusion h)).comp
        (incl_comp_injective (incl_comp_inclusion le_rfl) : M.inclusion le_rfl = .id (M.sub U)).symm

theorem Germ.IsOver.comp {A : Set L.space} {B : Set M.space} {C : Set N.space} {ψ : Germ B C}
    {φ : Germ A B} {v'' : L.SmoothMap I X} {v' : M.SmoothMap I X} {v : N.SmoothMap I X}
    (hψ : ψ.IsOver v' v) (hφ : φ.IsOver v'' v') : (ψ.comp φ).IsOver v'' v := by
  obtain ⟨χ, rfl, hχ⟩ := hψ
  obtain ⟨κ, rfl, hκ⟩ := hφ
  have hd : (χ.1.comp κ.1).domain ≤ κ.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 hx).1
  let j := L.inclusion hd
  have hj : ∀ x, κ.1.map.comp j x ∈ χ.1.domain := fun x => (LocalHom.mem_domain_comp.1 x.2).2
  have hjk : (M.incl χ.1.domain).comp ((κ.1.map.comp j).lift hj) = κ.1.map.comp j :=
    incl_comp_lift _ _
  refine ⟨_, rfl, ?_⟩
  calc v.comp (χ.1.map.comp ((κ.1.map.comp j).lift hj))
      = (v.comp χ.1.map).comp ((κ.1.map.comp j).lift hj) := (SmoothMap.comp_comp _ _ _).symm
    _ = v'.comp (κ.1.map.comp j) := by rw [hχ, SmoothMap.comp_comp, hjk]
    _ = v''.comp (L.incl (χ.1.comp κ.1).domain) := by
      rw [← SmoothMap.comp_comp, hκ, SmoothMap.comp_comp, incl_comp_inclusion]

/-- The functions that are pulled back from a manifold are even. -/
theorem SmoothMap.comp_flip (v : M.SmoothMap I X) : v.comp M.flip = v :=
  SmoothMap.ext (AlgHom.ext fun a => (M.restrict_refl ⊤ _).trans (v.parity_pullback a))

theorem Germ.isOver_ofSubset (v : M.SmoothMap I X) {A A' : Set M.space} (h : A ⊆ A') :
    (Germ.ofSubset h).IsOver v v :=
  ⟨_, rfl, rfl⟩

theorem Germ.isOver_id (v : M.SmoothMap I X) (A : Set M.space) : (Germ.id A).IsOver v v :=
  isOver_ofSubset v subset_rfl

theorem Germ.isOver_flip (v : M.SmoothMap I X) (A : Set M.space) : (Germ.flip A).IsOver v v :=
  ⟨_, rfl, (v.comp_comp _ _).symm.trans (congrArg (SmoothMap.comp · _) v.comp_flip)⟩

theorem Germ.IsOver.of_comp {A : Set L.space} {B : Set M.space}
    {C : Set N.space} {ψ : Germ B C} {φ : Germ A B} {v'' : L.SmoothMap I X} {v' : M.SmoothMap I X}
    {v : N.SmoothMap I X} (h : (ψ.comp φ).IsOver v'' v) (hψ : ψ.IsOver v' v) : φ.IsOver v'' v' := by
  obtain ⟨χ, rfl, hχ⟩ := hψ
  obtain ⟨κ, rfl⟩ := Quot.exists_rep φ
  obtain ⟨ρ, e, hρ⟩ := h
  obtain ⟨U, hU, hU', hA, e⟩ := Germ.mk_eq_mk_iff.1 e
  have hd : U ≤ κ.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU hx)).1
  have hχU : ∀ x, κ.1.map.comp (L.inclusion hd) x ∈ χ.1.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU x.2)).2
  refine ⟨⟨⟨U, κ.1.map.comp (L.inclusion hd)⟩, hA, ?_⟩, Quot.sound ⟨U, hd, le_rfl, hA, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact κ.2.2 ⟨⟨x.1, hd x.2⟩, hx, rfl⟩
  · exact congrArg (κ.1.map.comp (L.inclusion hd)).comp
      (incl_comp_injective (incl_comp_inclusion le_rfl) : L.inclusion le_rfl = .id (L.sub U)).symm
  · have hk : (M.incl χ.1.domain).comp ((κ.1.map.comp (L.inclusion hd)).lift hχU) =
        κ.1.map.comp (L.inclusion hd) := incl_comp_lift _ _
    calc v'.comp (κ.1.map.comp (L.inclusion hd))
        = v.comp (χ.1.map.comp ((κ.1.map.comp (L.inclusion hd)).lift hχU)) := by
          rw [← SmoothMap.comp_comp v, hχ, SmoothMap.comp_comp, hk]
      _ = v.comp (ρ.1.map.comp (L.inclusion hU')) := by
          rw [← LocalHom.comp_map_comp_inclusion χ.1 κ.1 hU hd hχU]
          exact congrArg v.comp e
      _ = v''.comp (L.incl U) := by
          rw [← SmoothMap.comp_comp, hρ, SmoothMap.comp_comp, incl_comp_inclusion]

end FurtherTheory.CSManifold
