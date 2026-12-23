import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Equivariantization

/-!
# An action on the representations of a group of order two

Let a group `G` act on a monoidal functor `W` from `E` to the representations of the group
`{1, u₀}`. If this makes `E` the category of all representations of `{1, u₀}` with an action of `G`
in which `g₀` acts by `u₀`, then `E` is the category of representations of `G`. The exchange of
tensor factors signed by `u₀` becomes the one signed by `g₀`.

## Main result

* `FurtherProofs.EmergentFermions.exists_equivalence_of_equivariantization`
-/

universe w v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] {H : Type w} [Group H] {u₀ : H}

namespace Equivariantization

variable {hu₀ : u₀ ∈ Subgroup.center H} {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {W : E ⥤ FDRep k H} [W.Monoidal] {G : Type w} [Group G] {g₀ : G}
  (t : Equivariantization W G g₀ (FDRep.parity u₀ hu₀))

/-- The representation of `G` on a value of `W`. -/
def rep (X : E) : FDRep k G where
  V := (W.obj X).V
  ρ :=
    { toFun := fun g => (t.act g X).hom
      map_one' := congrArg Action.Hom.hom (t.act_one X)
      map_mul' := fun g h => congrArg Action.Hom.hom (t.act_mul g h X) }

/-- The functor to the representations of `G`. -/
def functor : E ⥤ FDRep k G where
  obj := t.rep
  map f := ⟨(W.map f).hom, fun g => (congrArg Action.Hom.hom (t.naturality g f)).symm⟩
  map_id X := Action.Hom.ext (congrArg Action.Hom.hom (W.map_id X) :)
  map_comp f g := Action.Hom.ext (congrArg Action.Hom.hom (W.map_comp f g) :)

/-- The functor has the tensor constraints of `W`. -/
def coreMonoidal : t.functor.CoreMonoidal where
  εIso := Action.mkIso ((Action.forget _ _).mapIso (Functor.Monoidal.εIso W)) fun g =>
    ((congrArg Action.Hom.hom (t.unit g)).trans (Category.id_comp (ε W).hom).symm).symm
  μIso X Y := Action.mkIso ((Action.forget _ _).mapIso (Functor.Monoidal.μIso W X Y)) fun g =>
    (congrArg Action.Hom.hom (t.tensor g X Y)).symm
  μIso_hom_natural_left f X := Action.Hom.ext (congrArg Action.Hom.hom (μ_natural_left W f X) :)
  μIso_hom_natural_right X f := Action.Hom.ext (congrArg Action.Hom.hom (μ_natural_right W X f) :)
  associativity X Y Z := Action.Hom.ext (congrArg Action.Hom.hom (associativity W X Y Z) :)
  left_unitality X := Action.Hom.ext (congrArg Action.Hom.hom (left_unitality W X) :)
  right_unitality X := Action.Hom.ext (congrArg Action.Hom.hom (right_unitality W X) :)

instance : t.functor.Monoidal := t.coreMonoidal.toMonoidal

instance [W.Faithful] : t.functor.Faithful where
  map_injective h := W.map_injective (Action.Hom.ext (congrArg Action.Hom.hom h :))

instance [Preadditive E] [Linear k E] [W.Linear k] : t.functor.Linear k where
  map_smul f r := Action.Hom.ext (congrArg Action.Hom.hom (W.map_smul r f) :)

/-- The element `g₀` acts by `u₀`. -/
theorem act_hom (X : E) : (t.act g₀ X).hom = Action.ρ (W.obj X) u₀ :=
  congrArg Action.Hom.hom (t.act_parity X)

/-- The functor is full, as what commutes with `g₀` commutes with `u₀`. -/
theorem full_functor (hH : ∀ h : H, h = 1 ∨ h = u₀) : t.functor.Full where
  map_surjective {X Y} φ := by
    obtain ⟨f, hf⟩ := t.exists_map (X := X) (Y := Y) ⟨φ.hom, fun h => by
      obtain rfl | rfl := hH h
      · rw [map_one, map_one]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      · rw [← t.act_hom, ← t.act_hom]
        exact φ.comm g₀⟩ fun g => Action.Hom.ext (φ.comm g).symm
    exact ⟨f, Action.Hom.ext (congrArg Action.Hom.hom hf :)⟩

/-- Every representation of `G` is a value of the functor: let `u₀` act on it by `g₀`. -/
theorem essSurj_functor (h₁ : u₀ ≠ 1) (hH : ∀ h : H, h = 1 ∨ h = u₀)
    (hg₀ : g₀ ∈ Subgroup.center G) (hg₀' : g₀ * g₀ = 1) : t.functor.EssSurj where
  mem_essImage V := by
    classical
    have hu : u₀ * u₀ = 1 := (hH _).resolve_right fun h => h₁ (mul_eq_left.1 h)
    let f : H →* G := MonoidHom.mk' (fun h => if h = 1 then 1 else g₀) fun a b => by
      obtain rfl | rfl := hH a <;> obtain rfl | rfl := hH b <;> simp [h₁, hu, hg₀']
    have hf : f u₀ = g₀ := if_neg h₁
    have hc (g : G) (h : H) : g * f h = f h * g := by
      obtain rfl | rfl := hH h
      · rw [map_one, mul_one, one_mul]
      · rw [hf, Subgroup.mem_center_iff.1 hg₀]
    obtain ⟨X, i, hi⟩ := t.exists_obj ((Action.res _ f).obj V)
      (fun g => ⟨Action.ρ V g, fun h => by
        refine ((map_mul (Action.ρ V) g (f h)).symm.trans ?_).trans (map_mul (Action.ρ V) (f h) g)
        rw [hc]⟩)
      (Action.Hom.ext (map_one (Action.ρ V))) (fun g h => Action.Hom.ext (map_mul (Action.ρ V) g h))
      (Action.Hom.ext (congrArg (Action.ρ V) hf.symm))
    exact ⟨X, ⟨Action.mkIso ((Action.forget _ _).mapIso i) fun g =>
      congrArg Action.Hom.hom (hi g)⟩⟩

/-- The exchanges signed by `g₀` and by `u₀` agree. -/
theorem superBraiding_hom (hg₀ : g₀ ∈ Subgroup.center G) (X Y : E) :
    (FDRep.superBraiding g₀ hg₀ (t.rep X) (t.rep Y)).hom =
      (FDRep.superBraiding u₀ hu₀ (W.obj X) (W.obj Y)).hom := by
  let F (a : (W.obj X).V ⟶ (W.obj X).V) (b : (W.obj Y).V ⟶ (W.obj Y).V) :
      (W.obj X).V ⊗ (W.obj Y).V ⟶ (W.obj Y).V ⊗ (W.obj X).V :=
    (2 : k)⁻¹ • ((𝟙 _ + a ▷ (W.obj Y).V + (W.obj X).V ◁ b - a ▷ _ ≫ _ ◁ b) ≫ (β_ _ _).hom)
  exact congrArg₂ F (t.act_hom X) (t.act_hom Y)

end Equivariantization

/-- **The representations of `{1, u₀}` with an action of `G` in which `g₀` acts by `u₀` are the
representations of `G`**, with the exchange of tensor factors signed by `g₀`. -/
theorem exists_equivalence_of_equivariantization (hu₀ : u₀ ∈ Subgroup.center H) (h₁ : u₀ ≠ 1)
    (hH : ∀ h : H, h = 1 ∨ h = u₀) {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [Preadditive E] [Linear k E] {W : E ⥤ FDRep k H} [W.Monoidal] [W.Faithful] [W.Linear k]
    {G : Type w} [Group G] {g₀ : G} (hg₀ : g₀ ∈ Subgroup.center G) (hg₀' : g₀ * g₀ = 1)
    (t : Equivariantization W G g₀ (FDRep.parity u₀ hu₀)) {β : ∀ X Y : E, X ⊗ Y ⟶ Y ⊗ X}
    (hβ : ∀ X Y, μ W X Y ≫ W.map (β X Y) =
      FDRep.superBraiding u₀ hu₀ (W.obj X) (W.obj Y) ≫ μ W Y X) :
    ∃ (e : E ≌ FDRep k G) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y,
      μ e.functor X Y ≫ e.functor.map (β X Y) =
        FDRep.superBraiding g₀ hg₀ (e.functor.obj X) (e.functor.obj Y) ≫ μ e.functor Y X := by
  have := t.full_functor hH
  have := t.essSurj_functor h₁ hH hg₀ hg₀'
  have : t.functor.IsEquivalence := { }
  exact ⟨t.functor.asEquivalence, inferInstanceAs t.functor.Monoidal,
    inferInstanceAs (t.functor.Linear k), fun X Y => Action.Hom.ext
      ((congrArg Action.Hom.hom (hβ X Y)).trans
        (congrArg (· ≫ (μ W Y X).hom) (t.superBraiding_hom hg₀ X Y).symm))⟩

end FurtherProofs.EmergentFermions
