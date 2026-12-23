import Canon.Lemmas.FurtherTheory.StolzTeichner.DisjointUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.SameDimension

/-!
# The groupoid of bordisms over a manifold

Over one parameter space, a fibrewise invertible map of bordisms has an inverse.

## Main results

* `FurtherTheory.Bordism.Map.isFibrewise_iff`: fibrewise invertible maps of bordisms over one
  parameter space are those that are bijective on the cores.
* `FurtherTheory.Bordism.Over.Map.existsUnique_inverse`: maps of bordisms over a manifold and over
  one parameter space are isomorphisms.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

namespace CSManifold

variable {L M N : CSManifold.{u}}

/-- Local morphisms that agree near a subset have the same composite with a morphism to this
subset. -/
theorem LocalHom.AgreeNear.comp_lift_eq {φ ψ : LocalHom M N} {A : Set M.space}
    (e : φ.AgreeNear A ψ) {f : Hom L M} (hf : ∀ t, f t ∈ A) (h : ∀ t, f t ∈ φ.domain)
    (h' : ∀ t, f t ∈ ψ.domain) : φ.map.comp (f.lift h) = ψ.map.comp (f.lift h') := by
  obtain ⟨U, h₁, h₂, hA, e⟩ := e
  have hU (t) : f t ∈ U := hA (hf t)
  rw [← inclusion_comp_lift f h₁ hU, ← inclusion_comp_lift f h₂ hU, ← Hom.comp_assoc, e,
    Hom.comp_assoc]

end CSManifold

variable {S : CSManifold.{0}}

namespace Collar

theorem isProperMap_range (Y : Collar S) : IsProperMap fun x : range Y.incl => Y.proj x.1 := by
  let e := Y.isEmbedding_incl.1.toHomeomorph
  refine (congrArg IsProperMap (funext fun x => ?_)).mp
    (Y.isProperMap_core.comp e.symm.isProperMap)
  exact congrArg (fun x : range Y.incl => Y.proj x.1) (e.apply_symm_apply x)

/-- A map of collars over one parameter space that is bijective on the cores is invertible. -/
theorem Map.exists_inverse {Y Y' : Collar S} (φ : Map (.id S) Y Y')
    (h : Function.Bijective φ.germ.toFun) :
    ∃ ψ : Map (.id S) Y' Y, φ.comp ψ = .id Y' ∧ ψ.comp φ = .id Y := by
  obtain ⟨κ, e, hκ⟩ := φ.exists_isMap
  obtain ⟨ψ, ⟨τ, rfl, hτ⟩, e₁, e₂⟩ := EuclideanFamily.IsIsometricGerm.exists_inverse
    ⟨κ, e, hκ.1⟩ Y.isProperMap_range h
  have e₁' := e₁
  have e₂' := e₂
  rw [e] at e₁' e₂'
  obtain ⟨U, hU, _, hYU, hκτ⟩ := Germ.mk_eq_mk_iff.1 e₁'
  have hUτ : U ≤ τ.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU hx)).1
  let τ' : LocalHom Y'.total Y.total := ⟨U, τ.1.map.comp (Y'.total.inclusion hUτ)⟩
  have hτ' : τ.1.AgreeNear (range Y'.incl) τ' :=
    ⟨U, hUτ, le_rfl, hYU, (congrArg τ.1.map.comp (inclusion_comp_inclusion le_rfl hUτ)).symm⟩
  have hs {P : Set Y.total.space} {Q : Set Y'.total.space} (h : κ.1.image P ⊆ Q) {x : U}
      (hx : x.1 ∉ Q) : τ'.map x ∉ P := fun hP => hx (h
        ⟨⟨_, (LocalHom.mem_domain_comp.1 (hU x.2)).2⟩, hP,
          congrArg (fun k : Hom (Y'.total.sub U) Y'.total => k x) hκτ⟩)
  obtain ⟨hY, k, hk⟩ := hκ.2.1
  have hτY (y) : Y'.incl y ∈ τ.1.domain := τ.2.1 ⟨y, rfl⟩
  have hκY (y) : κ.1.map.comp (Y.incl.lift hY) y ∈ τ.1.domain := hk ▸ hτY (k y)
  have h₁ (y) : Y.incl y ∈ (τ.1.comp κ.1).domain := LocalHom.mem_domain_comp.2 ⟨hY y, hκY y⟩
  have hf : (τ.1.map.comp (Y'.incl.lift hτY)).comp k = Y.incl := by
    refine (congrArg τ.1.map.comp ((Hom.lift_comp _ _ _).trans
      (Hom.lift_congr hk.symm _ hκY))).trans
        ((LocalHom.comp_map_comp_lift τ.1 κ.1 Y.incl h₁ hY hκY).symm.trans ?_)
    exact ((Germ.mk_eq_mk_iff.1 e₂').comp_lift_eq (fun y => ⟨y, rfl⟩) h₁ fun _ => trivial).trans
      (incl_comp_lift _ _)
  have hk' : range k = univ := eq_univ_of_forall fun y => by
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := h.2 ⟨Y'.incl y, y, rfl⟩
    rw [e] at hx
    exact ⟨x, Y'.isEmbedding_incl.1.injective ((congrArg (fun k : Hom Y.core Y'.total => k x)
      hk).symm.trans (congrArg Subtype.val hx))⟩
  have hm : IsMap (.id S) Y' Y τ' := by
    refine ⟨⟨hτ.restrict hUτ, rfl⟩, ⟨fun y => hYU ⟨y, rfl⟩, ?_⟩, ?_, ?_⟩
    · obtain ⟨l, hl, -⟩ := ((Hom.IsEmbedding.of_comp (hf ▸ Y.isEmbedding_incl)).isIsoOnto
        (Y.evenDim_core.trans Y'.evenDim_core.symm) (Y.oddDim_core.trans Y'.oddDim_core.symm)
        (U := ⊤) hk').2 _ (.id _) fun _ => trivial
      refine ⟨l, (hτ'.comp_lift_eq (fun y => ⟨y, rfl⟩) hτY _).symm.trans ?_⟩
      exact (congrArg (τ.1.map.comp (Y'.incl.lift hτY)).comp hl).symm.trans
        (congrArg (Hom.comp · l) hf)
    · rintro _ ⟨x, hx, rfl⟩
      exact (Y.compl_core.subset (hs hκ.mapsTo.2 (Y'.compl_core.superset (.inl hx)))).resolve_right
        (hs hκ.2.2.2 (disjoint_left.1 Y'.disjoint_sides hx))
    · rintro _ ⟨x, hx, rfl⟩
      exact (Y.compl_core.subset (hs hκ.mapsTo.2 (Y'.compl_core.superset (.inr hx)))).resolve_left
        (hs hκ.2.2.1 (disjoint_right.1 Y'.disjoint_sides hx))
  exact ⟨⟨Quot.mk _ τ, ⟨τ', hm.mapsTo⟩, Quot.sound hτ', hm⟩, Map.ext e₁, Map.ext e₂⟩

end Collar

namespace CSManifold.Germ

variable {L M : CSManifold.{0}} {A : Set L.space} {B : Set M.space} {φ : Germ A B}

/-- A germ over one parameter space is fibrewise invertible on the points if and only if it is
bijective on them. -/
theorem isFibrewise_iff {p : Hom L S} {q : Hom M S} (h : ∀ x, q (φ.toFun x) = p x) :
    φ.IsFibrewise p q (.id S) ↔ Function.Bijective φ.toFun := by
  refine ⟨fun hφ => ⟨fun x y e => ?_, fun y => ?_⟩, fun hφ s =>
    ⟨fun x hx => (h x).trans hx, hφ.1.injOn, fun y hy => ?_⟩⟩
  · exact (hφ _).injOn (x₁ := x) rfl ((h y).symm.trans ((congrArg (fun z => q z.1) e).symm.trans
      (h x))) e
  · obtain ⟨x, -, hx⟩ := (hφ (q y)).surjOn (a := y) rfl
    exact ⟨x, hx⟩
  · obtain ⟨x, rfl⟩ := hφ.2 y
    exact ⟨x, (h x).symm.trans hy, rfl⟩

theorem bijective_of_comp_eq_id {ψ : Germ B A} (h : φ.comp ψ = .id B) (h' : ψ.comp φ = .id A) :
    Function.Bijective φ.toFun :=
  Function.bijective_iff_has_inverse.2 ⟨ψ.toFun,
    fun x => (toFun_comp _ _ _).symm.trans (congrArg (toFun · x) h'),
    fun x => (toFun_comp _ _ _).symm.trans (congrArg (toFun · x) h)⟩

end CSManifold.Germ

namespace Bordism

variable {Y₀ Y₁ Z₀ Z₁ : Collar S} {B : Bordism Y₀ Y₁} {B' : Bordism Z₀ Z₁}

/-- A map of bordisms over one parameter space is fibrewise invertible if and only if it is
bijective on the cores of the bordisms and of their collars. -/
theorem Map.isFibrewise_iff (φ : Map (.id S) B B') : φ.IsFibrewise ↔
    Function.Bijective φ.onSource.germ.toFun ∧ Function.Bijective φ.onTarget.germ.toFun ∧
      Function.Bijective φ.onSurface.toFun :=
  and_congr (Germ.isFibrewise_iff φ.onSource.proj_toFun)
    (and_congr (Germ.isFibrewise_iff φ.onTarget.proj_toFun)
      (Germ.isFibrewise_iff φ.isIsometric.proj_toFun))

/-- A map of bordisms over one parameter space that is bijective on the cores is invertible. -/
theorem Map.exists_inverse (φ : Map (.id S) B B') (h : φ.IsFibrewise) :
    ∃ ψ : Map (.id S) B' B, ψ.IsFibrewise ∧ φ.comp ψ = .id B' ∧ ψ.comp φ = .id B := by
  obtain ⟨hφ₀, hφ₁, hφ⟩ := φ.isFibrewise_iff.1 h
  obtain ⟨ψ, hψ, e, e'⟩ := φ.isIsometric.exists_inverse B.isProperMap_core hφ
  obtain ⟨ψ₀, h₀, h₀'⟩ := φ.onSource.exists_inverse hφ₀
  obtain ⟨ψ₁, h₁, h₁'⟩ := φ.onTarget.exists_inverse hφ₁
  have key {Y Y' : Collar S} {φ₀ : Collar.Map (.id S) Y Y'} {ψ₀ : Collar.Map (.id S) Y' Y}
      (h₀ : φ₀.comp ψ₀ = .id Y') {i : Germ (range Y.incl) B.core}
      {i' : Germ (range Y'.incl) B'.core} (hi : i'.comp φ₀.germ = φ.onSurface.comp i) :
      i.comp ψ₀.germ = ψ.comp i' := by
    have h : φ₀.germ.comp ψ₀.germ = .id _ := congrArg Collar.Map.germ h₀
    rw [← Germ.id_comp i, ← e', Germ.comp_assoc ψ, ← hi, Germ.comp_assoc, Germ.comp_assoc, h,
      Germ.comp_id]
  have hb {Y Y' : Collar S} {φ₀ : Collar.Map (.id S) Y Y'} {ψ₀ : Collar.Map (.id S) Y' Y}
      (h₀ : φ₀.comp ψ₀ = .id Y') (h₀' : ψ₀.comp φ₀ = .id Y) : Function.Bijective ψ₀.germ.toFun :=
    Germ.bijective_of_comp_eq_id (congrArg Collar.Map.germ h₀') (congrArg Collar.Map.germ h₀)
  refine ⟨⟨ψ, hψ, ψ₀, ψ₁, key h₀ φ.incoming_comp, key h₁ φ.outgoing_comp⟩, ?_,
    Map.ext_onSurface e, Map.ext_onSurface e'⟩
  exact (Map.isFibrewise_iff _).2 ⟨hb h₀ h₀', hb h₁ h₁', Germ.bijective_of_comp_eq_id e' e⟩

end Bordism

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

namespace Bordism.Over

variable {A₀ A₁ C₀ C₁ : Collar.Over I X S} {B : Over A₀ A₁} {B' : Over C₀ C₁}

/-- **Bordisms over a manifold and their maps form a groupoid**, over one parameter space. -/
theorem Map.existsUnique_inverse (φ : Map (.id S) B B') : ∃! ψ : Map (.id S) B' B,
    φ.toMap.comp ψ.toMap = .id _ ∧ ψ.toMap.comp φ.toMap = .id _ := by
  obtain ⟨ψ, hψ, h, h'⟩ := φ.toMap.exists_inverse φ.isFibrewise
  have e : φ.onSurface.comp ψ.onSurface = .id _ := congrArg Bordism.Map.onSurface h
  refine ⟨⟨ψ, hψ, .of_comp (e ▸ Germ.isOver_id _ _) φ.isOver⟩, ⟨h, h'⟩, fun ⟨χ, _, _⟩ hχ => ?_⟩
  have e' : χ.onSurface.comp φ.onSurface = .id _ := congrArg Bordism.Map.onSurface hχ.2
  obtain rfl : χ = ψ := Bordism.Map.ext_onSurface (by
    rw [← Germ.comp_id χ.onSurface, ← e, ← Germ.comp_assoc, e', Germ.id_comp])
  rfl

end Bordism.Over

end

end FurtherTheory
