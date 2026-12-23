import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RightFactor
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps

/-!
# Morphisms of chains with roots of two steps

When the runs of a chain are two steps and their union, the root of the second step is the
quotient of the root of the union by that of the first.  So a morphism of such chains with roots is
a morphism of chains with maps of the roots of the first step and of the union, and the latter map
may be prescribed by a morphism from a third chain with roots over an image with one run.

## Main results

* `LanglandsTheory.Hecke.existsUnique_hom_of_step_roots`
* `LanglandsTheory.Hecke.existsUnique_hom_over_step`
* `LanglandsTheory.Hecke.comp_eq_iff_root_eq`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory.Hecke

section RootSets

variable {ρ : FactorisationOperation.{w}} {D₁ D₂ D₃ : RootSet ρ} (h : RootSet.IsSplit D₁ D₂ D₃)
include h

/-- The parts of a split are different from each other and from their union. -/
theorem ne_of_isSplit : D₁ ≠ D₂ ∧ D₁ ≠ D₃ ∧ D₂ ≠ D₃ := by
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact Set.disjoint_left.1 h.disjoint ha ha
  · exact Set.disjoint_left.1 h.disjoint (h.subset_right hb) hb
  · exact Set.disjoint_left.1 h.disjoint ha (h.subset_left ha)

/-- Values at the three runs of a split that are all runs give a family. -/
theorem exists_family_of_three {F : RootSet ρ → Type*}
    (hall : ∀ D, D = D₁ ∨ D = D₂ ∨ D = D₃) (x₁ : F D₁) (x₂ : F D₂) (x₃ : F D₃) :
    ∃ s : ∀ D, F D, s D₁ = x₁ ∧ s D₂ = x₂ ∧ s D₃ = x₃ := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := ne_of_isSplit h
  refine ⟨fun D => if e : D = D₁ then e ▸ x₁ else if e' : D = D₂ then e' ▸ x₂ else
    (((hall D).resolve_left e).resolve_left e') ▸ x₃, ?_, ?_, ?_⟩
  · simp
  · simp [h₁₂.symm]
  · simp [h₁₃.symm, h₂₃.symm]

end RootSets

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)
  {A B : RootedChainPoint.{u, w} k H X} (g : A.chain ⟶ B.chain)
  {E₁ E₂ E₃ : RootSet B.chain.operation}

section Products

variable (h : RootSet.IsSplit E₁ E₂ E₃)
  {r₁ : A.root (RootSet.comap (ChainPoint.Hom.operation g) E₁) →ₛₗ[
    (ChainPoint.Hom.map g).hom.toRingHom] B.root E₁}
  {r₂ : A.root (RootSet.comap (ChainPoint.Hom.operation g) E₂) →ₛₗ[
    (ChainPoint.Hom.map g).hom.toRingHom] B.root E₂}
  {r₃ : A.root (RootSet.comap (ChainPoint.Hom.operation g) E₃) →ₛₗ[
    (ChainPoint.Hom.map g).hom.toRingHom] B.root E₃}
  (hr₁ : ∀ x y, B.square E₁ (r₁ x ⊗ₜ r₁ y) =
    runPush hpush g (RootSet.isComap_comap _ E₁) (A.square _ (x ⊗ₜ y)))
  (hr₃ : ∀ x y, B.square E₃ (r₃ x ⊗ₜ r₃ y) =
    runPush hpush g (RootSet.isComap_comap _ E₃) (A.square _ (x ⊗ₜ y)))

include hinv hmul hcomp hr₁ hr₃ in
/-- A map of the roots of the second step that keeps products squares to images. -/
theorem square_second_root
    (hr₂ : ∀ x y, r₃ (A.mul (h.comap (RootSet.isComap_comap _ E₁) (RootSet.isComap_comap _ E₂)
      (RootSet.isComap_comap _ E₃)) (x ⊗ₜ y)) = B.mul h (r₁ x ⊗ₜ r₂ y))
    (x y : A.root (RootSet.comap (ChainPoint.Hom.operation g) E₂)) :
    B.square E₂ (r₂ x ⊗ₜ r₂ y) =
      runPush hpush g (RootSet.isComap_comap _ E₂) (A.square _ (x ⊗ₜ y)) := by
  have hD := h.comap (RootSet.isComap_comap (ChainPoint.Hom.operation g) E₁)
    (RootSet.isComap_comap _ E₂) (RootSet.isComap_comap _ E₃)
  obtain ⟨mA, -, hmA⟩ := hmul A.chain hD
  obtain ⟨mB, hmB, hmB'⟩ := hmul B.chain h
  have := hinv B.chain E₁
  refine tmul_left_cancel (span_runPush hpush g (RootSet.isComap_comap _ E₁)) fun z => ?_
  obtain ⟨t, rfl⟩ := (A.square_bijective _).surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul a b =>
    apply hmB.injective
    have e := (hmB' _ _ _).1 (B.square_mul h (r₁ a) (r₁ b) (r₂ x) (r₂ y))
    rw [← hr₂, ← hr₂, hr₃, hr₁] at e
    refine e.symm.trans ((hmB' _ _ _).1 ?_)
    exact hcomp g (RootSet.isComap_comap _ E₁) (RootSet.isComap_comap _ E₂)
      (RootSet.isComap_comap _ E₃) hD h ((isRunPushed_iff hpush g _).2 rfl)
      ((isRunPushed_iff hpush g _).2 rfl) ((isRunPushed_iff hpush g _).2 rfl)
      (A.square_mul hD a b x y)

include hinv hmul hcomp h hr₁ hr₃ in
/-- **A morphism of chains with roots of two steps is given by the first step and the union.** -/
theorem existsUnique_hom_of_step_roots (hall : ∀ E, E = E₁ ∨ E = E₂ ∨ E = E₃)
    (honly : ∀ {a b c : RootSet B.chain.operation}, RootSet.IsSplit a b c →
      a = E₁ ∧ b = E₂ ∧ c = E₃) :
    ∃! χ : A ⟶ B, RootedChainPoint.Hom.chain χ = g ∧
      (∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation g) E₁) E₁) (x), χ.root e x = r₁ x) ∧
      ∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation g) E₃) E₃) (x), χ.root e x = r₃ x := by
  have := fun D => A.invertible D
  have := fun D => B.invertible D
  have := hinv B.chain E₁
  have hD := h.comap (RootSet.isComap_comap (ChainPoint.Hom.operation g) E₁)
    (RootSet.isComap_comap _ E₂) (RootSet.isComap_comap _ E₃)
  have hspan : Submodule.span B.chain.algebra (Set.range r₁) = ⊤ :=
    span_range_of_square (A.square_bijective _).surjective (B.square_bijective E₁).surjective
      (span_runPush hpush g (RootSet.isComap_comap _ E₁)) hr₁
  let μ := LinearEquiv.ofBijective (B.mul h) (B.mul_bijective h)
  obtain ⟨r₂, hr₂, hr₂u⟩ := existsUnique_right_factor hspan
    (semilinearComp μ.symm.toLinearMap
      (semilinearComp (ν := (ChainPoint.Hom.map g).hom.toRingHom) r₃ (A.mul hD) (fun _ => rfl))
      (fun _ => rfl))
  replace hr₂ : ∀ x y, r₃ (A.mul hD (x ⊗ₜ y)) = B.mul h (r₁ x ⊗ₜ r₂ y) := fun x y =>
    (μ.apply_symm_apply _).symm.trans (congrArg (B.mul h) (hr₂ x y))
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := exists_family_of_three h hall
    (F := fun E => A.root (RootSet.comap (ChainPoint.Hom.operation g) E) →ₛₗ[
      (ChainPoint.Hom.map g).hom.toRingHom] B.root E) r₁ r₂ r₃
  obtain ⟨χ, hχ, hχr⟩ := exists_rootedHom hinv hpush g
    (fun {D E} e => semilinearComp (ν := (ChainPoint.Hom.map g).hom.toRingHom) (s E)
      (A.rootCast e.eq_comap) (fun _ => rfl))
    (fun {D E} e x y => by
      obtain rfl := e.eq_comap
      change B.square E (s E x ⊗ₜ s E y) = _
      rcases hall E with rfl | rfl | rfl
      · rw [hs₁]
        exact hr₁ x y
      · rw [hs₂]
        exact square_second_root hinv hpush hmul hcomp g h hr₁ hr₃ hr₂ x y
      · rw [hs₃]
        exact hr₃ x y)
    (fun {D₁ D₂ D₃ F₁ F₂ F₃} e₁ e₂ e₃ d e x y => by
      obtain rfl := e₁.eq_comap
      obtain rfl := e₂.eq_comap
      obtain rfl := e₃.eq_comap
      obtain ⟨rfl, rfl, rfl⟩ := honly e
      change s F₃ _ = B.mul e (s F₁ x ⊗ₜ s F₂ y)
      rw [hs₁, hs₂, hs₃]
      exact hr₂ x y)
  refine ⟨χ, ⟨hχ, fun e x => (hχr (RootSet.isComap_comap _ E₁) e x).trans
    (LinearMap.congr_fun hs₁ x), fun e x => (hχr (RootSet.isComap_comap _ E₃) e x).trans
      (LinearMap.congr_fun hs₃ x)⟩, ?_⟩
  rintro χ' ⟨hc, h₁, h₃⟩
  subst hc
  refine RootedChainPoint.Hom.ext' hχ.symm fun {D E} e e' x => ?_
  obtain rfl := e.eq_comap
  rw [hχr e e' x]
  change _ = s E x
  rcases hall E with rfl | rfl | rfl
  · rw [hs₁]
    exact h₁ e x
  · rw [hs₂]
    refine LinearMap.congr_fun (hr₂u _ fun a b => μ.injective
      ((μ.apply_symm_apply _).trans ?_)) x
    refine ((h₃ (RootSet.isComap_comap _ _) _).symm.trans ?_)
    refine (RootedChainPoint.Hom.root_mul χ' (RootSet.isComap_comap _ _) e
      (RootSet.isComap_comap _ _) hD h a b).trans ?_
    exact congrArg (fun u => B.mul h (u ⊗ₜ χ'.root e b)) (h₁ _ a)
  · rw [hs₃]
    exact h₃ e x

end Products

section Transport

variable {v TA TB : RootedChainPoint.{u, w} k H X} (t : A ⟶ TA) (t' : B ⟶ TB)
  [IsIso (RootedChainPoint.Hom.chain t).map] [IsIso (RootedChainPoint.Hom.chain t').map]
  (G : TA.chain ⟶ TB.chain)
  (hG : ChainPoint.Hom.comp (RootedChainPoint.Hom.chain t) G =
    ChainPoint.Hom.comp g (RootedChainPoint.Hom.chain t'))
  (m : v ⟶ TA) (m' : v ⟶ TB)
  (hm : ChainPoint.Hom.comp (RootedChainPoint.Hom.chain m) G = RootedChainPoint.Hom.chain m')

include hG in
omit [IsIso (RootedChainPoint.Hom.chain t).map] [IsIso (RootedChainPoint.Hom.chain t').map] in
/-- The run of the image over a run under an image. -/
theorem isComap_step_run {F : RootSet TB.chain.operation} {E : RootSet B.chain.operation}
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E F) :
    RootSet.IsComap (RootedChainPoint.Hom.chain t).operation
      (RootSet.comap (ChainPoint.Hom.operation g) E)
      (RootSet.comap (ChainPoint.Hom.operation G) F) := by
  refine RootSet.IsComap.of_comp (g := ChainPoint.Hom.operation G) ?_
  rw [show (RootedChainPoint.Hom.chain t).operation ≫ ChainPoint.Hom.operation G =
    ChainPoint.Hom.operation g ≫ (RootedChainPoint.Hom.chain t').operation from
      congrArg ChainPoint.Hom.operation hG]
  exact (RootSet.isComap_comap _ E).comp hE

include hm in
omit [IsIso (RootedChainPoint.Hom.chain t).map] [IsIso (RootedChainPoint.Hom.chain t').map] in
/-- The run under both images. -/
theorem isComap_step_source {F : RootSet TB.chain.operation} {D : RootSet v.chain.operation}
    (hD : RootSet.IsComap (RootedChainPoint.Hom.chain m').operation D F) :
    RootSet.IsComap (RootedChainPoint.Hom.chain m).operation D
      (RootSet.comap (ChainPoint.Hom.operation G) F) := by
  refine RootSet.IsComap.of_comp (g := ChainPoint.Hom.operation G) ?_
  rw [show (RootedChainPoint.Hom.chain m).operation ≫ ChainPoint.Hom.operation G =
    (RootedChainPoint.Hom.chain m').operation from congrArg ChainPoint.Hom.operation hm]
  exact hD

/-- A map of roots over `g` is compatible with the morphisms from `v`: images of equal elements
are equal. -/
def IsUnderRoot {E : RootSet B.chain.operation} (F : RootSet TB.chain.operation)
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E F)
    (r : A.root (RootSet.comap (ChainPoint.Hom.operation g) E) →ₛₗ[
      (ChainPoint.Hom.map g).hom.toRingHom] B.root E) : Prop :=
  ∀ {D} (hD : RootSet.IsComap (RootedChainPoint.Hom.chain m').operation D F) (x : v.root D) (z),
    t.root (isComap_step_run g t t' G hG hE) z = m.root (isComap_step_source G m m' hm hD) x →
      t'.root hE (r z) = m'.root hD x

include hinv hG hm in
/-- **The morphisms from `v` prescribe the map of roots of the union.** -/
theorem existsUnique_underRoot {E : RootSet B.chain.operation} (F : RootSet TB.chain.operation)
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E F) :
    ∃! r : A.root (RootSet.comap (ChainPoint.Hom.operation g) E) →ₛₗ[
        (ChainPoint.Hom.map g).hom.toRingHom] B.root E,
      IsUnderRoot g t t' G hG m m' hm F hE r ∧
        ∀ x y, B.square E (r x ⊗ₜ r y) =
          runPush hpush g (RootSet.isComap_comap _ E) (A.square _ (x ⊗ₜ y)) := by
  let D := RootSet.comap (RootedChainPoint.Hom.chain m').operation F
  have hD : RootSet.IsComap (RootedChainPoint.Hom.chain m').operation D F :=
    RootSet.isComap_comap _ F
  let p := isComap_step_run g t t' G hG hE
  let q := isComap_step_source G m m' hm hD
  have := A.invertible (RootSet.comap (ChainPoint.Hom.operation g) E)
  have := TA.invertible (RootSet.comap (ChainPoint.Hom.operation G) F)
  have := B.invertible E
  have := TB.invertible F
  have := v.invertible D
  obtain ⟨a, ha', ha⟩ := exists_inverse_of_span
    (τ := (inv (RootedChainPoint.Hom.chain t).map).hom.toRingHom)
    (fun r => congrArg (fun e : A.chain.algebra ⟶ A.chain.algebra => e.hom r)
      (IsIso.hom_inv_id (RootedChainPoint.Hom.chain t).map))
    (fun s => congrArg (fun e : TA.chain.algebra ⟶ TA.chain.algebra => e.hom s)
      (IsIso.inv_hom_id (RootedChainPoint.Hom.chain t).map))
    (RootedChainPoint.Hom.span_root t p)
  obtain ⟨b, -, hb⟩ := exists_inverse_of_span
    (τ := (inv (RootedChainPoint.Hom.chain t').map).hom.toRingHom)
    (fun r => congrArg (fun e : B.chain.algebra ⟶ B.chain.algebra => e.hom r)
      (IsIso.hom_inv_id (RootedChainPoint.Hom.chain t').map))
    (fun s => congrArg (fun e : TB.chain.algebra ⟶ TB.chain.algebra => e.hom s)
      (IsIso.inv_hom_id (RootedChainPoint.Hom.chain t').map))
    (RootedChainPoint.Hom.span_root t' hE)
  let ι := semilinearComp (ν := ((RootedChainPoint.Hom.chain m).map ≫
    inv (RootedChainPoint.Hom.chain t).map).hom.toRingHom) a (m.root q) (fun _ => rfl)
  let ι' := semilinearComp (ν := ((RootedChainPoint.Hom.chain m').map ≫
    inv (RootedChainPoint.Hom.chain t').map).hom.toRingHom) b (m'.root hD) (fun _ => rfl)
  have hι : Submodule.span A.chain.algebra (Set.range ι) = ⊤ :=
    span_range_comp (f := (m.root q).toAddMonoidHom) (RootedChainPoint.Hom.span_root m q)
      (g := a.toAddMonoidHom) (fun r z => a.map_smulₛₗ r z)
      (top_unique fun z _ => Submodule.subset_span ⟨t.root p z, ha' z⟩)
  have hmap : (RootedChainPoint.Hom.chain m').map ≫ inv (RootedChainPoint.Hom.chain t').map =
      ((RootedChainPoint.Hom.chain m).map ≫ inv (RootedChainPoint.Hom.chain t).map) ≫
        ChainPoint.Hom.map g := by
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc,
      show ChainPoint.Hom.map g ≫ (RootedChainPoint.Hom.chain t').map =
        (RootedChainPoint.Hom.chain t).map ≫ ChainPoint.Hom.map G from
          (congrArg ChainPoint.Hom.map hG).symm, IsIso.inv_hom_id_assoc]
    exact (congrArg ChainPoint.Hom.map hm).symm
  obtain ⟨r, hr, hru⟩ := existsUnique_semilinear_extension hι
    (fun x => congrArg (fun e : v.chain.algebra ⟶ B.chain.algebra => e.hom x) hmap) ι'
  have hunder : IsUnderRoot g t t' G hG m m' hm F hE r := fun {D'} hD' x z e => by
    obtain rfl : D' = D := hD'.eq_comap
    obtain rfl : z = ι x := (ha' z).symm.trans (congrArg a e)
    exact (congrArg (t'.root hE) (hr x)).trans (hb _)
  refine ⟨r, ⟨hunder, fun x y => ?_⟩, fun r' hr' => hru r' fun x =>
    injective_root t' inferInstance hE ((hr'.1 hD x (ι x) (ha _)).trans (hb _).symm)⟩
  have push : ∀ w, runPush hpush G (RootSet.isComap_comap _ F)
      (runPush hpush (RootedChainPoint.Hom.chain t) p w) =
        runPush hpush (RootedChainPoint.Hom.chain t') hE
          (runPush hpush g (RootSet.isComap_comap _ E) w) := fun w =>
    (runPush_comp hpush (f := RootedChainPoint.Hom.chain t) (h := p) G (RootSet.isComap_comap _ F)
      (fg := ChainPoint.Hom.comp g (RootedChainPoint.Hom.chain t')) hG
      ((RootSet.isComap_comap _ E).comp hE) w).trans
    (runPush_comp hpush (RootedChainPoint.Hom.chain t') hE rfl
      ((RootSet.isComap_comap _ E).comp hE) w).symm
  have push' : ∀ w, runPush hpush G (RootSet.isComap_comap _ F)
      (runPush hpush (RootedChainPoint.Hom.chain m) q w) =
        runPush hpush (RootedChainPoint.Hom.chain m') hD w := fun w =>
    runPush_comp hpush (f := RootedChainPoint.Hom.chain m) (h := q) G (RootSet.isComap_comap _ F)
      hm hD w
  have hι₁ : ∀ x, t.root p (ι x) = m.root q x := fun x => ha _
  have hr₁ : ∀ x, t'.root hE (r (ι x)) = m'.root hD x := fun x =>
    (congrArg (t'.root hE) (hr x)).trans (hb _)
  have key : (B.square E).comp (TensorProduct.map r r) =
      (runPush hpush g (RootSet.isComap_comap _ E)).comp (A.square _) := by
    refine tensor_ext_of_span hι hι fun x y => ?_
    apply injective_runPush hinv hpush (f := RootedChainPoint.Hom.chain t') (h := hE) inferInstance
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      ← square_root hpush t' hE, hr₁, hr₁, square_root hpush m' hD, ← push,
      ← square_root hpush t p, hι₁, hι₁, square_root hpush m q, push']
  exact LinearMap.congr_fun key (x ⊗ₜ y)

include hinv hmul hcomp hG hm in
/-- **A morphism over two steps under a morphism from `v`** is a morphism of chains with a map of
the roots of the first step. -/
theorem existsUnique_hom_over_step (h : RootSet.IsSplit E₁ E₂ E₃)
    (hall : ∀ E, E = E₁ ∨ E = E₂ ∨ E = E₃)
    (honly : ∀ {a b c : RootSet B.chain.operation}, RootSet.IsSplit a b c →
      a = E₁ ∧ b = E₂ ∧ c = E₃)
    (F : RootSet TB.chain.operation)
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E₃ F)
    {D₁ : RootSet A.chain.operation}
    (h₁ : RootSet.IsComap (ChainPoint.Hom.operation g) D₁ E₁)
    (r₁ : A.root D₁ →ₛₗ[(ChainPoint.Hom.map g).hom.toRingHom] B.root E₁)
    (hr₁ : ∀ x y, B.square E₁ (r₁ x ⊗ₜ r₁ y) =
      runPush hpush g h₁ (A.square _ (x ⊗ₜ y))) :
    ∃! χ : A ⟶ B, RootedChainPoint.Hom.chain χ = g ∧
      (∀ (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation D₁ E₁) (x),
          χ.root e x = r₁ x) ∧
      ∀ {D} (hD : RootSet.IsComap (RootedChainPoint.Hom.chain m').operation D F) (x : v.root D)
        (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation g) E₃) E₃) (z),
        t.root (isComap_step_run g t t' G hG hE) z = m.root (isComap_step_source G m m' hm hD) x →
          t'.root hE (χ.root e z) = m'.root hD x := by
  obtain rfl := h₁.eq_comap
  obtain ⟨r₃, ⟨hr₃, hr₃'⟩, hr₃u⟩ := existsUnique_underRoot hinv hpush g t t' G hG m m' hm F hE
  obtain ⟨χ, ⟨hχ, h₁, h₃⟩, hu⟩ :=
    existsUnique_hom_of_step_roots hinv hpush hmul hcomp g h hr₁ hr₃' hall honly
  refine ⟨χ, ⟨hχ, h₁, fun hD x e z he => (congrArg (t'.root hE) (h₃ e z)).trans
    (hr₃ hD x z he)⟩, ?_⟩
  rintro χ' ⟨hc, h₁', h₃'⟩
  subst hc
  refine hu χ' ⟨rfl, h₁', fun e z => LinearMap.congr_fun (hr₃u (χ'.root e)
    ⟨fun {D} hD x z' => h₃' hD x e z', fun x y => square_root hpush χ' e x y⟩) z⟩

include hm in
omit [IsIso (RootedChainPoint.Hom.chain t').map] in
/-- **Compatibility with the morphisms from `v` is seen on the roots of the union** when the
image has one run. -/
theorem comp_eq_iff_root_eq {χ : A ⟶ B} (hχ : RootedChainPoint.Hom.chain χ = g) (χT : TA ⟶ TB)
    (hχT : RootedChainPoint.Hom.chain χT = G) (sq : t ≫ χT = χ ≫ t')
    (F : RootSet TB.chain.operation) (hone : ∀ p, p = F) {E : RootSet B.chain.operation}
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E F) :
    m ≫ χT = m' ↔
      ∀ {D} (hD : RootSet.IsComap (RootedChainPoint.Hom.chain m').operation D F) (x : v.root D)
        (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation
          (RootSet.comap (ChainPoint.Hom.operation g) E) E) (z),
        t.root (isComap_step_run g t t' G hG hE) z = m.root (isComap_step_source G m m' hm hD) x →
          t'.root hE (χ.root e z) = m'.root hD x := by
  subst hχ hχT
  let p := isComap_step_run _ t t' _ hG hE
  let e₀ := RootSet.isComap_comap (RootedChainPoint.Hom.chain χ).operation E
  let eT := RootSet.isComap_comap (RootedChainPoint.Hom.chain χT).operation F
  have hsq : ∀ z, χT.root eT (t.root p z) = t'.root hE (χ.root e₀ z) := fun z =>
    ((RootedChainPoint.Hom.comp_root t χT (p.comp eT) p eT z).symm.trans
      (rootedHom_root_congr sq (p.comp eT) (e₀.comp hE) z)).trans
        (RootedChainPoint.Hom.comp_root χ t' (e₀.comp hE) e₀ hE z)
  constructor
  · intro hmm D hD x e z hz
    refine (hsq z).symm.trans ((congrArg (χT.root eT) hz).trans ?_)
    exact (RootedChainPoint.Hom.comp_root m χT ((isComap_step_source _ m m' hm hD).comp eT)
      _ eT x).symm.trans (rootedHom_root_congr hmm _ hD x)
  · intro hx
    refine RootedChainPoint.Hom.ext' hm fun {D E'} e e' x => ?_
    obtain rfl := hone E'
    have := A.invertible (RootSet.comap (RootedChainPoint.Hom.chain χ).operation E)
    have := TA.invertible (RootSet.comap (RootedChainPoint.Hom.chain χT).operation E')
    obtain ⟨a, -, ha⟩ := exists_inverse_of_span
      (τ := (inv (RootedChainPoint.Hom.chain t).map).hom.toRingHom)
      (fun r => congrArg (fun e : A.chain.algebra ⟶ A.chain.algebra => e.hom r)
        (IsIso.hom_inv_id (RootedChainPoint.Hom.chain t).map))
      (fun s => congrArg (fun e : TA.chain.algebra ⟶ TA.chain.algebra => e.hom s)
        (IsIso.inv_hom_id (RootedChainPoint.Hom.chain t).map))
      (RootedChainPoint.Hom.span_root t p)
    let q := isComap_step_source _ m m' hm e'
    refine (RootedChainPoint.Hom.comp_root m χT e q eT x).trans ?_
    refine Eq.trans ?_ (hx e' x e₀ _ (ha (m.root q x)))
    exact (congrArg (χT.root eT) (ha (m.root q x)).symm).trans (hsq _)

include hinv hpush hG hm in
/-- **Morphisms over one morphism of chains compatible with those from `v` agree on the union.** -/
theorem root_eq_of_comp_eq {χ χ' : A ⟶ B} (hχ : RootedChainPoint.Hom.chain χ = g)
    (hχ' : RootedChainPoint.Hom.chain χ' = g) {χT χT' : TA ⟶ TB}
    (hχT : RootedChainPoint.Hom.chain χT = G) (hχT' : RootedChainPoint.Hom.chain χT' = G)
    (sq : t ≫ χT = χ ≫ t') (sq' : t ≫ χT' = χ' ≫ t') (hmm : m ≫ χT = m') (hmm' : m ≫ χT' = m')
    (F : RootSet TB.chain.operation) (hone : ∀ p, p = F) {E : RootSet B.chain.operation}
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain t').operation E F)
    {D : RootSet A.chain.operation}
    (e : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation D E)
    (e' : RootSet.IsComap (RootedChainPoint.Hom.chain χ').operation D E) (x : A.root D) :
    χ.root e x = χ'.root e' x := by
  have h := comp_eq_iff_root_eq g t t' G hG m m' hm hχ χT hχT sq F hone hE
  have h' := comp_eq_iff_root_eq g t t' G hG m m' hm hχ' χT' hχT' sq' F hone hE
  subst hχ
  obtain rfl := e.eq_comap
  obtain ⟨r, -, hru⟩ :=
    existsUnique_underRoot hinv hpush (RootedChainPoint.Hom.chain χ) t t' G hG m m' hm F hE
  let s' := semilinearComp (ν := (RootedChainPoint.Hom.chain χ).map.hom.toRingHom) LinearMap.id
    (χ'.root e') (fun a => congrArg (fun c => (ChainPoint.Hom.map c).hom.toRingHom a) hχ'.symm)
  exact LinearMap.congr_fun ((hru (χ.root e) ⟨fun hD y z => h.1 hmm hD y e z,
    fun a b => square_root hpush χ e a b⟩).trans (hru s' ⟨fun hD y z => h'.1 hmm' hD y e' z,
      fun a b => (square_root hpush χ' e' a b).trans (runPush_congr hpush hχ' _ _)⟩).symm) x

end Transport

end LanglandsTheory.Hecke
