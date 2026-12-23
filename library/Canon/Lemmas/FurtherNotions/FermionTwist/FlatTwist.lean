import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Universal
import Canon.Lemmas.Supergeometry.Line.BordismOver

/-!
# Twists given on fibres

A twist on the bordism category of dimension `1|1` may be given by a local system for every bordism,
with maps and products of the fibres that satisfy the laws of a twist.

## Main definitions

* `FurtherNotions.FlatTwist`: twists given on fibres.
* `FurtherNotions.FlatTwist.toLineTwist T I X`: the twist over the manifold `X`.
-/

open TopologicalSpace Set TensorProduct
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherNotions

open Supermanifold ModuleSheaf LineBordism LocalSystem

/-- A twist given on fibres: a local system for every bordism of dimension `1|1`, isomorphisms of
the fibres for maps of bordisms, and products of the fibres for gluing and for disjoint unions. -/
structure FlatTwist where
  /-- The local system of a bordism. -/
  obj : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S}, LineBordism Y₀ Y₁ → LocalSystem S
  /-- The isomorphisms of the fibres that belong to a map of bordisms. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
    {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ : LineBordism.Map f B' B},
      φ.IsFibrewise → LocalSystem.Map f (obj B) (obj B')
  bijective_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    {φ : LineBordism.Map f B' B} (h : φ.IsFibrewise) t, Function.Bijective ((map h).app t)
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
    {Y₀'' Y₁'' : LineObject S''} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
    {B'' : LineBordism Y₀'' Y₁''} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    {φ : LineBordism.Map f B' B} {ψ : LineBordism.Map g B'' B'} (hφ : φ.IsFibrewise)
    (hψ : ψ.IsFibrewise) (h : (φ.comp ψ).IsFibrewise) t x,
      (map h).app t x = (map hψ).app t ((map hφ).app (g t) x)
  map_flip : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    (h : B.flip.IsFibrewise) s x, (map h).app s x = (obj B).parity s x
  /-- The products that belong to a gluing. -/
  glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core}, IsGluing g₁ g₂ → Mul (obj B₂) (obj B₁) (obj B)
  surjective_glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) s,
      Function.Surjective (TensorProduct.lift ((glue g).app s))
  ker_glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) s,
      LinearMap.ker (TensorProduct.lift ((glue g).app s)) ≤ Submodule.span ℝ {z | ∃ x a y,
        z = (glue (isGluing_reflLeft B₂)).app s x a ⊗ₜ[ℝ] y -
          x ⊗ₜ[ℝ] (glue (isGluing_reflRight B₁)).app s a y}
  glue_assoc : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ Y₃ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B₃ : LineBordism Y₂ Y₃} {B₁₂ : LineBordism Y₀ Y₂}
    {B₂₃ : LineBordism Y₁ Y₃} {B : LineBordism Y₀ Y₃} {a₁ : Germ B₁.core B₁₂.core}
    {a₂ : Germ B₂.core B₁₂.core} {b₁ : Germ B₁₂.core B.core} {b₂ : Germ B₃.core B.core}
    {c₁ : Germ B₂.core B₂₃.core} {c₂ : Germ B₃.core B₂₃.core} {d₁ : Germ B₁.core B.core}
    {d₂ : Germ B₂₃.core B.core} (a : IsGluing a₁ a₂) (b : IsGluing b₁ b₂) (c : IsGluing c₁ c₂)
    (d : IsGluing d₁ d₂), b₁.comp a₁ = d₁ → b₁.comp a₂ = d₂.comp c₁ → b₂ = d₂.comp c₂ →
      ∀ s x y z, (glue b).app s z ((glue a).app s y x) = (glue d).app s ((glue c).app s z y) x
  map_glue : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' Y₂' : LineObject S'}
    {Y₀ Y₁ Y₂ : LineObject S} {B₁' : LineBordism Y₀' Y₁'} {B₂' : LineBordism Y₁' Y₂'}
    {B' : LineBordism Y₀' Y₂'} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B : LineBordism Y₀ Y₂} {g₁' : Germ B₁'.core B'.core} {g₂' : Germ B₂'.core B'.core}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} {φ₁ : LineBordism.Map f B₁' B₁}
    {φ₂ : LineBordism.Map f B₂' B₂} {φ : LineBordism.Map f B' B} (g' : IsGluing g₁' g₂')
    (g : IsGluing g₁ g₂) (h₁ : φ₁.IsFibrewise) (h₂ : φ₂.IsFibrewise) (h : φ.IsFibrewise),
      φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily → φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily →
        ∀ t x y, (map h).app t ((glue g).app (f t) x y) =
          (glue g').app t ((map h₂).app t x) ((map h₁).app t y)
  /-- The units of the algebras of an object. -/
  one : ∀ {S : Supermanifold.{u}} (Y : LineObject S), (obj Y.refl).FlatSection ⊤
  map_one : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S}
    {φ : LineBordism.Map f Y'.refl Y.refl} (h : φ.IsFibrewise) t,
      (map h).app t ((one Y).1 ⟨f t, trivial⟩) = (one Y').1 ⟨t, trivial⟩
  one_glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s x,
    (glue (isGluing_reflRight B)).app s ((one Y₁).1 ⟨s, trivial⟩) x = x
  glue_one : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s x,
    (glue (isGluing_reflLeft B)).app s x ((one Y₀).1 ⟨s, trivial⟩) = x
  /-- The products that belong to a disjoint union. -/
  union : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D}
    {ψ : LineBordism.Map (.id S) C D}, φ.IsUnion ψ → Mul (obj B) (obj C) (obj D)
  isTensorProduct_union : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S}
    {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
    {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ) s,
      IsTensorProduct ((union w).app s)
  union_comm : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D}
    {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ) (w' : ψ.IsUnion φ) s x y (p q : ℕ),
      (obj B).parity s x = (-1 : ℤ) ^ p • x → (obj C).parity s y = (-1 : ℤ) ^ q • y →
        (union w).app s x y = (-1 : ℤ) ^ (p * q) • (union w').app s y x
  union_assoc : ∀ {S : Supermanifold.{u}} {Y₁ Z₁ Y₂ Z₂ Y₃ Z₃ Y₁₂ Z₁₂ Y₂₃ Z₂₃ Y Z : LineObject S}
    {B₁ : LineBordism Y₁ Z₁} {B₂ : LineBordism Y₂ Z₂} {B₃ : LineBordism Y₃ Z₃}
    {B₁₂ : LineBordism Y₁₂ Z₁₂} {B₂₃ : LineBordism Y₂₃ Z₂₃} {B : LineBordism Y Z}
    {a₁ : LineBordism.Map (.id S) B₁ B₁₂} {a₂ : LineBordism.Map (.id S) B₂ B₁₂}
    {b₁ : LineBordism.Map (.id S) B₁₂ B} {b₂ : LineBordism.Map (.id S) B₃ B}
    {c₁ : LineBordism.Map (.id S) B₂ B₂₃} {c₂ : LineBordism.Map (.id S) B₃ B₂₃}
    {d₁ : LineBordism.Map (.id S) B₁ B} {d₂ : LineBordism.Map (.id S) B₂₃ B} (a : a₁.IsUnion a₂)
    (b : b₁.IsUnion b₂) (c : c₁.IsUnion c₂) (d : d₁.IsUnion d₂), b₁.comp a₁ = d₁ →
      b₁.comp a₂ = d₂.comp c₁ → b₂ = d₂.comp c₂ → ∀ s x y z,
        (union b).app s ((union a).app s x y) z = (union d).app s x ((union c).app s y z)
  map_union : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' Z₀' Z₁' W₀' W₁' : LineObject S'}
    {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {C' : LineBordism Z₀' Z₁'}
    {D' : LineBordism W₀' W₁'} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
    {D : LineBordism W₀ W₁} {a' : LineBordism.Map (.id S') B' D'}
    {b' : LineBordism.Map (.id S') C' D'} {a : LineBordism.Map (.id S) B D}
    {b : LineBordism.Map (.id S) C D} {φ : LineBordism.Map f B' B} {ψ : LineBordism.Map f C' C}
    {χ : LineBordism.Map f D' D} (w' : a'.IsUnion b') (w : a.IsUnion b) (hφ : φ.IsFibrewise)
    (hψ : ψ.IsFibrewise) (hχ : χ.IsFibrewise), χ.comp a' = a.comp φ → χ.comp b' = b.comp ψ →
      ∀ t x y, (map hχ).app t ((union w).app (f t) x y) =
        (union w').app t ((map hφ).app t x) ((map hψ).app t y)
  glue_union : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ W₀ W₁ W₂ : LineObject S}
    {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    {C₁ : LineBordism Z₀ Z₁} {C₂ : LineBordism Z₁ Z₂} {C : LineBordism Z₀ Z₂}
    {D₁ : LineBordism W₀ W₁} {D₂ : LineBordism W₁ W₂} {D : LineBordism W₀ W₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} {g₁' : Germ C₁.core C.core}
    {g₂' : Germ C₂.core C.core} {k₁ : Germ D₁.core D.core} {k₂ : Germ D₂.core D.core}
    {a₁ : LineBordism.Map (.id S) B₁ D₁} {b₁ : LineBordism.Map (.id S) C₁ D₁}
    {a₂ : LineBordism.Map (.id S) B₂ D₂} {b₂ : LineBordism.Map (.id S) C₂ D₂}
    {a : LineBordism.Map (.id S) B D} {b : LineBordism.Map (.id S) C D} (g : IsGluing g₁ g₂)
    (g' : IsGluing g₁' g₂') (k : IsGluing k₁ k₂) (w₁ : a₁.IsUnion b₁) (w₂ : a₂.IsUnion b₂)
    (w : a.IsUnion b), a.onFamily.comp g₁ = k₁.comp a₁.onFamily →
      a.onFamily.comp g₂ = k₂.comp a₂.onFamily → b.onFamily.comp g₁' = k₁.comp b₁.onFamily →
      b.onFamily.comp g₂' = k₂.comp b₂.onFamily → ∀ s x₂ y₂ x₁ y₁ (p q : ℕ),
        (obj B₁).parity s x₁ = (-1 : ℤ) ^ p • x₁ → (obj C₂).parity s y₂ = (-1 : ℤ) ^ q • y₂ →
          (glue k).app s ((union w₂).app s x₂ y₂) ((union w₁).app s x₁ y₁) = (-1 : ℤ) ^ (p * q) •
            (union w).app s ((glue g).app s x₂ x₁) ((glue g').app s y₂ y₁)
  existsUnique_smul_one : ∀ {S : Supermanifold.{u}} {Y : LineObject S}, IsEmpty Y.core.space →
    ∀ s x, ∃! c : ℝ, c • (one Y).1 ⟨s, trivial⟩ = x
  one_union : ∀ {S : Supermanifold.{u}} {Y Y₀ Y₁ Z₀ Z₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {φ : LineBordism.Map (.id S) Y.refl C} {ψ : LineBordism.Map (.id S) B C}
    (w : φ.IsUnion ψ) (h : ψ.IsFibrewise), IsEmpty Y.core.space → ∀ s x,
      (map h).app s ((union w).app s ((one Y).1 ⟨s, trivial⟩) x) = x

namespace FlatTwist

variable (T : FlatTwist.{u}) {S'' S' S : Supermanifold.{u}} {f : Hom S' S} {g : Hom S'' S'}
  {Y₀'' Y₁'' : LineObject S''} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ Y₂ : LineObject S}
  {B'' : LineBordism Y₀'' Y₁''} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}

theorem map_eq_map {φ ψ : LineBordism.Map f B' B} (e : φ = ψ) (hφ : φ.IsFibrewise)
    (hψ : ψ.IsFibrewise) (t : S'.space) (x : (T.obj B).fibre (f t)) :
    (T.map hφ).app t x = (T.map hψ).app t x := by
  subst e
  rfl

theorem glue_eq_glue {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    {g₁ g₁' : Germ B₁.core B.core} {g₂ g₂' : Germ B₂.core B.core} (h₁ : g₁ = g₁') (h₂ : g₂ = g₂')
    (g : IsGluing g₁ g₂) (g' : IsGluing g₁' g₂') : T.glue g = T.glue g' := by
  subst h₁ h₂
  rfl

theorem union_eq_union {Z₀ Z₁ W₀ W₁ : LineObject S}
    {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {φ φ' : LineBordism.Map (.id S) B D}
    {ψ ψ' : LineBordism.Map (.id S) C D} (h : φ = φ') (h' : ψ = ψ') (w : φ.IsUnion ψ)
    (w' : φ'.IsUnion ψ') : T.union w = T.union w' := by
  subst h h'
  rfl

theorem map_map {φ : LineBordism.Map f B' B} {ψ : LineBordism.Map g B'' B'}
    {χ : LineBordism.Map (f.comp g) B'' B} (e : χ = φ.comp ψ) (hφ : φ.IsFibrewise)
    (hψ : ψ.IsFibrewise) (hχ : χ.IsFibrewise) (t : S''.space) (x : (T.obj B).fibre (f (g t))) :
    (T.map hχ).app t x = (T.map hψ).app t ((T.map hφ).app (g t) x) :=
  (T.map_eq_map e hχ (e ▸ hχ) t x).trans (T.map_comp hφ hψ _ t x)

theorem map_id {φ : LineBordism.Map (.id S) B B} (h : φ.IsFibrewise) (e : φ = .id B) (s : S.space)
    (x : (T.obj B).fibre s) : (T.map h).app s x = x := by
  refine (T.bijective_map h s).1 (T.map_map ?_ h h h s x).symm
  subst e
  refine LineBordism.Map.ext ?_ ?_ ?_
  · exact (LineBordism.Map.id B).onFamily.id_comp.symm
  · exact LineObject.Map.ext (LineBordism.Map.id B).onSource.germ.id_comp.symm
  · exact LineObject.Map.ext (LineBordism.Map.id B).onTarget.germ.id_comp.symm

theorem parity_one (Y : LineObject S) (s : S.space) :
    (T.obj Y.refl).parity s ((T.one Y).1 ⟨s, trivial⟩) = (T.one Y).1 ⟨s, trivial⟩ :=
  (T.map_flip (isFibrewise_flip Y.refl) s _).symm.trans (T.map_one (isFibrewise_flip Y.refl) s)

theorem flip_one (Y : LineObject S) : (T.one Y).flip = T.one Y :=
  Subtype.ext (funext fun s => T.parity_one Y s.1)

theorem isTensorOver_glue {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) :
    (T.glue g).bilinear.IsTensorOver (T.glue (isGluing_reflLeft B₂)).bilinear
      (T.glue (isGluing_reflRight B₁)).bilinear := by
  refine Mul.isTensorOver_bilinear _ (fun s x a y => ?_) (T.surjective_glue g) (T.ker_glue g)
  refine (T.glue_assoc (isGluing_reflRight B₁) g (isGluing_reflLeft B₂) g g₁.comp_id ?_
    g₂.comp_id.symm s y a x).symm
  exact (Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) g.2.1.2.2).trans
    (Germ.comp_assoc _ _ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The twist given by its fibres. -/
def toLineTwist (I : ModelWithCorners ℝ E H) [I.Boundaryless] (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X] :
    LineTwist I X where
  obj B := (T.obj B.toLineBordism).sheaf
  map φ := (T.map φ.isFibrewise).pullback
  isPullback_map φ := Map.isPullback_pullback _ (T.bijective_map φ.isFibrewise)
  map_id φ h _ := Map.pullback_id (T.map_id φ.isFibrewise h)
  map_comp φ ψ χ h _ := Map.pullback_pullback
    (T.map_map h φ.isFibrewise ψ.isFibrewise χ.isFibrewise)
  map_flip {S _ _ B} φ h _ := Map.pullback_parity fun s x =>
    (T.map_eq_map h φ.isFibrewise (isFibrewise_flip _) s x).trans (T.map_flip _ s x)
  glue g := (T.glue g.isGluing).bilinear
  isTensorOver_glue g r l hr hl := by
    obtain rfl := LineBordism.Over.Gluing.eq_reflLeft hr
    obtain rfl := LineBordism.Over.Gluing.eq_reflRight hl
    exact T.isTensorOver_glue g.isGluing
  glue_assoc g₁₂ g g₂₃ g' h h' h'' _ x y z := Mul.bilinear_assoc
    (fun s x y z => (T.glue_assoc g₁₂.isGluing g.isGluing g₂₃.isGluing g'.isGluing h h' h'' s z y x
      ).symm) z y x |>.symm
  map_glue g' g φ₁ φ₂ φ h h' _ := Map.pullback_bilinear (T.map_glue g'.isGluing g.isGluing
    φ₁.isFibrewise φ₂.isFibrewise φ.isFibrewise h h')
  one A := (T.obj A.1.refl).flat (T.one A.1)
  map_one φ := (Map.pullback_flat _ _).trans (congrArg _ (Subtype.ext (funext fun t =>
    T.map_one φ.isFibrewise t.1)))
  one_glue g h _ := by
    obtain rfl := LineBordism.Over.Gluing.eq_reflRight h
    exact Mul.one_bilinear (T.flip_one _) (T.one_glue _)
  glue_one g h _ := by
    obtain rfl := LineBordism.Over.Gluing.eq_reflLeft h
    exact Mul.bilinear_one (T.glue_one _)
  union w := (T.union w.isUnion).bilinear
  isTensor_union w := Mul.isTensor_bilinear _ (T.isTensorProduct_union w.isUnion)
  union_comm w w' h h' _ x y p q := by
    obtain ⟨_, _, w', _, _⟩ := w'
    obtain rfl := h
    obtain rfl := h'
    exact Mul.bilinear_comm (T.union_comm w.isUnion w')
  union_assoc w₁₂ w w₂₃ w' h h' h'' _ := Mul.bilinear_assoc
    (T.union_assoc w₁₂.isUnion w.isUnion w₂₃.isUnion w'.isUnion h h' h'')
  map_union w' w φ ψ χ h h' _ := Map.pullback_bilinear (T.map_union w'.isUnion w.isUnion
    φ.isFibrewise ψ.isFibrewise χ.isFibrewise h h')
  glue_union g g' k w₁ w₂ w h₁ h₂ h₃ h₄ _ x₁ y₁ x₂ y₂ p q := Mul.bilinear_exchange
    (T.glue_union g.isGluing g'.isGluing k.isGluing w₁.isUnion w₂.isUnion w.isUnion h₁ h₂ h₃ h₄)
    x₂ y₁
  isFreeOn_one _ hA := isFreeOn_flat _ (T.existsUnique_smul_one hA)
  one_union {_ _ _ _ _ _ _ C} w φ hA h _ := Map.pullback_one_bilinear (T.flip_one _) fun s x =>
    (T.map_eq_map h φ.isFibrewise (h ▸ φ.isFibrewise) s _).trans (T.one_union w.isUnion _ hA s x)

end FlatTwist

end FurtherNotions

end
