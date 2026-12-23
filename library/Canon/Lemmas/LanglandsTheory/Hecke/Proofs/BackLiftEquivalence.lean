import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre

/-!
# Transports with backward lifts

In a category cofibred in groupoids over operations and algebras let every object over the target
of a map of operations be the end of a map over it, through which those over the same map factor
uniquely.  Then transport along it is an equivalence of the groupoids over each algebra.

## Main definitions and results

* `LanglandsTheory.Hecke.IsMapOver`: maps over a map of operations and equal algebras.
* `LanglandsTheory.Hecke.isEquivalence_fiber_operationTransport_of_backLift`
-/

universe u v

open CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)

/-- A map of objects lies over a map of operations and fixes the algebra. -/
def IsMapOver {ρ σ : B} (f : ρ ⟶ σ) {a b : C} (m : a ⟶ b) : Prop :=
  ∃ (ha : (p.obj a).1 = ρ) (hb : (p.obj b).1 = σ) (h : (p.obj a).2 = (p.obj b).2),
    p.map m = Prod.mkHom (eqToHom ha ≫ f ≫ eqToHom hb.symm) (eqToHom h)

variable {p}

/-- Maps over maps of operations compose. -/
theorem IsMapOver.comp {ρ σ τ : B} {f : ρ ⟶ σ} {g : σ ⟶ τ} {a b c : C} {m : a ⟶ b} {n : b ⟶ c}
    (hm : IsMapOver p f m) (hn : IsMapOver p g n) : IsMapOver p (f ≫ g) (m ≫ n) := by
  obtain ⟨ha, hb, h, e⟩ := hm
  obtain ⟨hb', hc, h', e'⟩ := hn
  exact ⟨ha, hc, h.trans h', (p.map_comp m n).trans ((congrArg₂ (· ≫ ·) e e').trans
    (Prod.ext (by simp) (by simp)))⟩

/-- A map over a map of operations lies over an equal one. -/
theorem IsMapOver.congr {ρ σ : B} {f g : ρ ⟶ σ} (e : f = g) {a b : C} {m : a ⟶ b}
    (hm : IsMapOver p f m) : IsMapOver p g m :=
  e ▸ hm

variable (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

include hfac in
/-- A map over an identity is an isomorphism, with inverse over the identity. -/
theorem IsMapOver.exists_inverse {ρ : B} {a b : C} {m : a ⟶ b} (hm : IsMapOver p (𝟙 ρ) m) :
    ∃ n : b ⟶ a, IsMapOver p (𝟙 ρ) n ∧ m ≫ n = 𝟙 a ∧ n ≫ m = 𝟙 b := by
  obtain ⟨ha, hb, h, e⟩ := hm
  obtain ⟨n, ⟨hn, hn'⟩, -⟩ := hfac m (𝟙 a)
    (Prod.mkHom (eqToHom hb ≫ 𝟙 ρ ≫ eqToHom ha.symm) (eqToHom h.symm)) (by
    rw [e, p.map_id]
    exact Prod.ext (by simp) (by simp))
  refine ⟨n, ⟨hb, ha, h.symm, hn⟩, hn', (hfac m m (𝟙 _) (Category.comp_id _)).unique ⟨?_, ?_⟩
    ⟨p.map_id _, Category.comp_id _⟩⟩
  · rw [p.map_comp, hn, e]
    exact Prod.ext (by simp) (by simp)
  · rw [← Category.assoc, hn', Category.id_comp]

include hfac in
/-- Maps out of the source of a map factor uniquely through it. -/
theorem IsMapOver.existsUnique_factor {ρ σ τ : B} {f : ρ ⟶ σ} {g : σ ⟶ τ} {a b c : C}
    {m : a ⟶ b} {l : a ⟶ c} (hm : IsMapOver p f m) (hl : IsMapOver p (f ≫ g) l) :
    ∃! χ : b ⟶ c, IsMapOver p g χ ∧ m ≫ χ = l := by
  obtain ⟨ha, hb, h, e⟩ := hm
  obtain ⟨ha', hc, h', e'⟩ := hl
  obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := hfac m l
    (Prod.mkHom (eqToHom hb ≫ g ≫ eqToHom hc.symm) (eqToHom (h.symm.trans h'))) (by
    rw [e, e']
    exact Prod.ext (by simp) (by simp))
  exact ⟨χ, ⟨⟨hb, hc, h.symm.trans h', hχ⟩, hχ'⟩, fun χ' ⟨⟨_, _, _, hχ₁⟩, hχ₂⟩ =>
    hu χ' ⟨hχ₁, hχ₂⟩⟩

/-- The map to a chosen image lies over the map of operations. -/
theorem isMapOver_transportHom {ρ σ : B} (f : ρ ⟶ σ)
    (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    IsMapOver p f (transportHom p hlift f a) :=
  ⟨a.2, (transportObj p hlift f a).2, transportObj_snd p hlift f a, map_transportHom p hlift f a⟩

/-- A map in the groupoid over an operation and an algebra lies over the identity. -/
theorem isMapOver_of_fiber {ρ : B} {R : CommAlgCat.{u} k}
    {a b : (operationFibre p hlift hfac ρ).p.Fiber R} (φ : a ⟶ b) :
    IsMapOver p (𝟙 ρ) φ.1.1 := by
  refine ⟨a.1.2, b.1.2, a.2.trans b.2.symm, Prod.ext ((fiber_map_fst p φ.1).trans (by simp)) ?_⟩
  have := φ.2
  exact (IsHomLift.fac' (operationFibre p hlift hfac ρ).p (𝟙 R) φ.1).trans (by simp; rfl)

/-- A map over the identity is a map in the groupoid over an operation and an algebra. -/
theorem exists_fiberHom {ρ : B} {R : CommAlgCat.{u} k}
    {a b : (operationFibre p hlift hfac ρ).p.Fiber R} {m : a.1.1 ⟶ b.1.1}
    (hm : IsMapOver p (𝟙 ρ) m) : ∃ φ : a ⟶ b, φ.1.1 = m := by
  obtain ⟨_, _, _, e⟩ := hm
  exact ⟨⟨⟨m, IsHomLift.of_fac' _ _ _ a.1.2 b.1.2 ((congrArg Prod.fst e).trans (by simp))⟩,
    IsHomLift.of_fac' _ _ _ a.2 b.2 ((congrArg Prod.snd e).trans (by simp; rfl))⟩, rfl⟩

variable {ρ σ : B} (f : ρ ⟶ σ)

include hlift hfac in
/-- **Transport along a map of operations with backward lifts is an equivalence** over each
algebra. -/
theorem isEquivalence_fiber_operationTransport_of_backLift (R : CommAlgCat.{u} k)
    (hback : ∀ b : C, (p.obj b).1 = σ → (p.obj b).2 = R →
      ∃ (a : C) (m : a ⟶ b), IsMapOver p f m ∧ ∀ (a' : C) (g : a' ⟶ b), IsMapOver p f g →
        ∃! χ : a' ⟶ a, IsMapOver p (𝟙 ρ) χ ∧ χ ≫ m = g) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport p hlift hfac f) R)).IsEquivalence := by
  let T := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
    (operationTransport p hlift hfac f) R)
  let t := fun a : (operationFibre p hlift hfac ρ).p.Fiber R => transportHom p hlift f a.1
  have ht : ∀ a, IsMapOver p f (t a) := fun a => isMapOver_transportHom hlift f a.1
  have spec : ∀ {a b} (φ : a ⟶ b), t a ≫ (T.map φ).1.1 = φ.1.1 ≫ t b := fun φ =>
    (existsUnique_transportMap p hlift hfac f φ.1).choose_spec.1.2
  -- maps over the map of operations into an image come from the source
  have factor : ∀ (b : (operationFibre p hlift hfac ρ).p.Fiber R) (a' : C)
      (g : a' ⟶ (transportObj p hlift f b.1).1), IsMapOver p f g →
        ∃! φ : a' ⟶ b.1.1, IsMapOver p (𝟙 ρ) φ ∧ φ ≫ t b = g := fun b a' g hg => by
    obtain ⟨b₀, m, -, hu⟩ := hback (transportObj p hlift f b.1).1 (transportObj p hlift f b.1).2
      ((transportObj_snd p hlift f b.1).symm.trans b.2)
    obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := hu _ (t b) (ht b)
    obtain ⟨n, hn, hn₁, hn₂⟩ := hχ.exists_inverse hfac
    obtain ⟨ξ, ⟨hξ, hξ'⟩, huξ⟩ := hu a' g hg
    refine ⟨ξ ≫ n, ⟨(hξ.comp hn).congr (Category.comp_id _), ?_⟩, fun φ ⟨hφ, hφ'⟩ => ?_⟩
    · rw [← hχ', Category.assoc, ← Category.assoc n, hn₂, Category.id_comp, hξ']
    · rw [← huξ (φ ≫ χ) ⟨(hφ.comp hχ).congr (Category.comp_id _),
        (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) hχ').trans hφ')⟩,
        Category.assoc, hn₁, Category.comp_id]
  have : T.Faithful := ⟨fun {a b φ ψ} e => by
    refine Subtype.ext (Subtype.ext ((factor b a.1.1 (φ.1.1 ≫ t b)
      (((isMapOver_of_fiber hlift hfac φ).comp (ht b)).congr (Category.id_comp f))).unique
        ⟨isMapOver_of_fiber hlift hfac φ, rfl⟩ ⟨isMapOver_of_fiber hlift hfac ψ, ?_⟩))
    rw [← spec φ, ← spec ψ, e]⟩
  have : T.Full := ⟨fun {a b} g => by
    obtain ⟨m, ⟨hm, hm'⟩, -⟩ := factor b a.1.1 (t a ≫ g.1.1)
      (((ht a).comp (isMapOver_of_fiber hlift hfac g)).congr (Category.comp_id f))
    obtain ⟨φ, rfl⟩ := exists_fiberHom hlift hfac hm
    exact ⟨φ, Subtype.ext (Subtype.ext ((IsMapOver.existsUnique_factor hfac (g := 𝟙 σ) (ht a)
      (((isMapOver_of_fiber hlift hfac φ).comp (ht b)).congr
        ((Category.id_comp f).trans (Category.comp_id f).symm))).unique
      ⟨isMapOver_of_fiber hlift hfac _, spec φ⟩ ⟨isMapOver_of_fiber hlift hfac g, hm'.symm⟩))⟩⟩
  have : T.EssSurj := ⟨fun y => by
    obtain ⟨a, m, hm, -⟩ := hback y.1.1 y.1.2 y.2
    obtain ⟨ha, hb, h, e⟩ := hm
    let A : (operationFibre p hlift hfac ρ).p.Fiber R := ⟨⟨a, ha⟩, h.trans y.2⟩
    obtain ⟨ξ, ⟨hξ, -⟩, -⟩ := IsMapOver.existsUnique_factor hfac (g := 𝟙 σ) (ht A)
      (l := m) (by rw [Category.comp_id]; exact ⟨ha, hb, h, e⟩)
    obtain ⟨n, hn, hn₁, hn₂⟩ := hξ.exists_inverse hfac
    obtain ⟨φ, hφ⟩ := exists_fiberHom hlift hfac (a := T.obj A) (b := y) hξ
    obtain ⟨ψ, hψ⟩ := exists_fiberHom hlift hfac (a := y) (b := T.obj A) hn
    refine ⟨A, ⟨⟨φ, ψ, Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩⟩⟩
    · exact (congrArg₂ (· ≫ ·) hφ hψ).trans hn₁
    · exact (congrArg₂ (· ≫ ·) hψ hφ).trans hn₂⟩
  exact { }

end LanglandsTheory.Hecke

end
