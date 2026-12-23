/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Disjoint
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Equation
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Regular
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedDeformation
import Canon.Lemmas.FurtherProofs.BasicBundle.TransitionUnit
import Canon.Lemmas.FurtherProofs.BasicBundle.WordValue

/-!
# Values of words on the bundles of a stack

Values of words have inverse images and glue on disjoint unions, and two values of words on one
bundle differ by the powers of one unit.

## Main results

* `HopfAlgebra.CellDatum.IsWordValue.appTop`: inverse images.
* `HopfAlgebra.CellDatum.exists_isWordValue`: disjoint unions.
* `HopfAlgebra.CellDatum.IsWordValue.exists_unit`: the unit between two values of words.
* `HopfAlgebra.CellDatum.exists_frameCocycle`: the units of an atlas.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

universe u

/-- Functions on the pieces of a disjoint union glue. -/
theorem CategoryTheory.Functor.IsDisjointCover.exists_appTop_eq {ι : Type u} {S : Scheme.{u}}
    {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ S} (hf : IsDisjointCover f) (s : ∀ i, Γ(U i, ⊤)) :
    ∃ v : Γ(S, ⊤), ∀ i, (f i).appTop v = s i := by
  have := hf.isOpenImmersion
  obtain ⟨v, hv, -⟩ := S.sheaf.existsUnique_gluing' (fun i => f i ''ᵁ ⊤) ⊤ (fun _ => homOfLE le_top)
    (fun x _ => by
      obtain ⟨i, a, rfl⟩ := hf.exists_mem x
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, a, trivial, rfl⟩)
    (fun i => ((f i).appIso ⊤).inv (s i)) fun i j => by
      obtain rfl | hij := eq_or_ne i j
      · rfl
      · refine TopCat.Presheaf.section_ext S.sheaf _ _ _ fun x hx => ?_
        obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := hx
        exact (hij (hf.eq_of_mem (ha.trans hb.symm))).elim
  refine ⟨v, fun i => ?_⟩
  have key : S.presheaf.map (homOfLE (le_top : f i ''ᵁ ⊤ ≤ ⊤)).op v =
      ((f i).appIso ⊤).inv ((f i).appTop v) := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (ConcreteCategory.congr_hom ((f i).appLE_appIso_inv (U := ⊤) (V := ⊤) le_top) v).symm
  exact (ConcreteCategory.bijective_of_isIso ((f i).appIso ⊤).inv).1 (key.symm.trans (hv i))

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Near each point of the base a bundle is the bundle of a family over an affine open part. -/
theorem exists_model_openImmersion (C : TwoChartCover X.hom)
    (z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) {s : z.base.left} {V : z.base.left.Opens}
    (hs : s ∈ V) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (T : TwoChartTorsor H C.toTwoChartCurve R)
      (M : Model T) (j : M.obj ⟶ z), IsOpenImmersion j.base.left ∧ s ∈ Set.range j.base.left ∧
        Set.range j.base.left ⊆ V := by
  obtain ⟨W, hW, hsW, hWV⟩ := exists_isAffineOpen_mem_and_subset hs
  obtain ⟨_, i, hi⟩ := exists_algebra_hom (S := z.base) hW.fromSpec
  obtain ⟨T, M, j, rfl⟩ := exists_model_hom C z i
  have hr : Set.range j.base.left = W :=
    (congrArg (fun f : Spec (.of Γ(z.base.left, W)) ⟶ z.base.left => Set.range f) hi).trans
      hW.range_fromSpec
  exact ⟨_, _, _, T, M, j, (congrArg (fun f : Spec (.of Γ(z.base.left, W)) ⟶ z.base.left =>
    IsOpenImmersion f) hi).mpr inferInstance, hr ▸ hsW, hr ▸ hWV⟩

/-- A parameter as a function on the base of a model. -/
def Model.function {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T) : R →+* Γ(M.obj.base.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

/-- The inverse image of a parameter. -/
theorem Model.appTop_function {C : TwoChartCover X.hom} {R R' : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] {T : TwoChartTorsor H C.toTwoChartCurve R}
    {T' : TwoChartTorsor H C.toTwoChartCurve R'} (M : Model T) (M' : Model T') {f : R →ₐ[k] R'}
    (φ : TwoChartTorsor.Hom f T T') (r : R) :
    (M.map M' φ).base.left.appTop (M.function r) = M'.function (f r) :=
  (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)) r).symm

/-- The parameters of an open part of a smooth base are smooth. -/
theorem Model.smooth {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C.toTwoChartCurve R} {M : Model T}
    {z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (j : M.obj ⟶ z) [IsOpenImmersion j.base.left]
    [Smooth z.base.hom] : Algebra.Smooth k R := by
  have h : Smooth (j.base.left ≫ z.base.hom) := inferInstance
  rw [Over.w j.base] at h
  exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h)

end ClassicalLanglands.BunG

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- A bundle that maps to a bundle glued by a word is glued by a word with the same values. -/
theorem WordBundle.exists_word (W : D.WordBundle C) (E : C.toTwoChartCurve.Disc) {R : Type}
    [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor H C.toTwoChartCurve R} {M : Model T}
    (χ : M.obj ⟶ W.M.obj) :
    ∃ w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A), T.IsGluedBy (D.word w) ∧
      ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) (φ : Module.Dual ℂ N.V),
        χ.base.left.appTop (W.function E N φ) = M.function (N.value E φ w) := by
  obtain ⟨f, ψ, rfl⟩ := W.M.exists_map M χ
  refine ⟨W.w.map (Prod.map id (Algebra.TensorProduct.map f (AlgHom.id ℂ _))), ?_, ?_⟩
  · obtain ⟨s₀, s₁, h⟩ := TwoChartTorsor.isGluedBy_iff.1 W.isGluedBy
    rw [← D.map_word]
    exact TwoChartTorsor.isGluedBy_iff.2 ⟨_, _, h.map ψ⟩
  · intro ℓ N φ
    rw [N.value_map]
    exact W.M.appTop_function M ψ (N.value E φ W.w)

variable {E : C.toTwoChartCurve.Disc}
  {z z' : Bun Z ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))}
  {v v' : ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), Module.Dual ℂ N.V → Γ(z.base.left, ⊤)}

/-- Near each point of its base a bundle that maps to one with values of words is glued by a word,
with the inverse images of the values. -/
theorem IsWordValue.exists_wordBundle (h : IsWordValue E z v) (g : z' ⟶ z) {s : z'.base.left}
    {V : z'.base.left.Opens} (hs : s ∈ V) :
    ∃ (W : D.WordBundle C) (u : W.M.obj ⟶ z'), IsOpenImmersion u.base.left ∧
      s ∈ Set.range u.base.left ∧ Set.range u.base.left ⊆ V ∧
      ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) (χ : Module.Dual ℂ N.V),
        u.base.left.appTop (g.base.left.appTop (v ℓ N χ)) = W.function E N χ := by
  obtain ⟨W, u, hu, hsu, hv⟩ := h (g.base.left s)
  obtain ⟨R, _, _, T, M, j, hj, hsj, hjV⟩ := exists_model_openImmersion C z'
    (V := V ⊓ g.base.left ⁻¹ᵁ u.base.left.opensRange) ⟨hs, hsu⟩
  have : IsOpenImmersion (Bun.toBase.map u).left := hu
  obtain ⟨l, hl⟩ := Functor.exists_lift_of_range_subset (p := Bun.toBase) u (j ≫ g) (by
    rintro _ ⟨x, rfl⟩
    exact (hjV ⟨x, rfl⟩).2)
  obtain ⟨w, hw, hv'⟩ := W.exists_word (hκ := hκ) (hκs := hκs) E l
  refine ⟨⟨R, w, T, hw, M⟩, j, hj, hsj, hjV.trans fun _ h => h.1, fun ℓ N χ => ?_⟩
  have h1 := congrArg (fun m : M.obj ⟶ z => m.base.left.appTop (v ℓ N χ)) hl
  exact h1.symm.trans ((congrArg l.base.left.appTop (hv ℓ N χ)).trans (hv' ℓ N χ))

/-- **Values of words have inverse images.** -/
theorem IsWordValue.appTop (h : IsWordValue E z v) (g : z' ⟶ z) :
    IsWordValue E z' fun ℓ N χ => g.base.left.appTop (v ℓ N χ) := fun s => by
  obtain ⟨W, u, hu, hs, -, hv⟩ := h.exists_wordBundle g (s := s) (V := ⊤) trivial
  exact ⟨W, u, hu, hs, hv⟩

/-- **Values of words on a disjoint union.** -/
theorem exists_isWordValue {I : Type} (W : I → D.WordBundle C) (m : ∀ i, (W i).M.obj ⟶ z)
    (hm : Functor.IsDisjointCover fun i => (m i).base.left) :
    ∃ v : ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), Module.Dual ℂ N.V → Γ(z.base.left, ⊤),
      IsWordValue E z v ∧ ∀ i (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) χ,
        (m i).base.left.appTop (v ℓ N χ) = (W i).function E N χ := by
  choose v hv using fun (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) (χ : Module.Dual ℂ N.V) =>
    hm.exists_appTop_eq fun i => (W i).function E N χ
  refine ⟨v, fun s => ?_, fun i ℓ N χ => hv ℓ N χ i⟩
  obtain ⟨i, a, rfl⟩ := hm.exists_mem s
  exact ⟨W i, m i, hm.isOpenImmersion i, ⟨a, rfl⟩, fun ℓ N χ => hv ℓ N χ i⟩

/-- Near each point two values of words on one smooth bundle differ by the powers of a unit. -/
theorem IsWordValue.exists_unit_near [Smooth z.base.hom]
    (hfac : ∀ w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A),
      C.toTwoChartCurve.GluesSame (D.word w) (D.word w') →
      ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
        N.value E χ w = c ^ ℓ * N.value E χ w')
    (h : IsWordValue E z v) (h' : IsWordValue E z v') (N₁ : D.VacuumModule hκ hκs 1)
    {φ : Module.Dual ℂ N₁.V} (hφ : φ ∈ N₁.vacua E) (hφ₀ : Scheme.IsRegularFunction (v' 1 N₁ φ))
    {m : ℕ} (hm : m ≠ 0) (N : D.VacuumModule hκ hκs m) {ψ : Module.Dual ℂ N.V}
    (hψ : N.IsTheta E ψ) (hψ₀ : Scheme.IsRegularFunction (v' m N ψ)) (s : z.base.left) :
    ∃ (U : Scheme) (j : U ⟶ z.base.left) (_ : IsOpenImmersion j) (_ : s ∈ Set.range j)
      (c : Γ(U, ⊤)ˣ), ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
        j.appTop (v ℓ N χ) = c.val ^ ℓ * j.appTop (v' ℓ N χ) := by
  obtain ⟨W', u', hu', ⟨t, rfl⟩, hv'⟩ := h' s
  obtain ⟨W, u, hu, ⟨r, rfl⟩, -, hv⟩ := h.exists_wordBundle u' (s := t) (V := ⊤) trivial
  obtain ⟨w, hw, hv''⟩ := W'.exists_word (hκ := hκ) (hκs := hκs) E u
  have hj : IsOpenImmersion (u ≫ u').base.left :=
    inferInstanceAs (IsOpenImmersion (u.base.left ≫ u'.base.left))
  have : Algebra.Smooth ℂ W.R := Model.smooth (u ≫ u')
  have hg : C.toTwoChartCurve.GluesSame (D.word W.w) (D.word w) := by
    have h1 := (W.isGluedBy.nonempty_hom_iff hw).1 ⟨TwoChartTorsor.Hom.id W.T⟩
    rwa [paramMap_id] at h1
  have hw' (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) (χ : Module.Dual ℂ N.V) :
      (u ≫ u').base.left.appTop (v' ℓ N χ) = W.M.function (N.value E χ w) :=
    (congrArg u.base.left.appTop (hv' ℓ N χ)).trans (hv'' ℓ N χ)
  have hreg {ℓ : ℕ} {N : D.VacuumModule hκ hκs ℓ} {χ : Module.Dual ℂ N.V}
      (h : Scheme.IsRegularFunction (v' ℓ N χ)) : N.value E χ w ∈ nonZeroDivisors W.R := by
    have h1 := (h.appTop (u ≫ u').base.left).mem_nonZeroDivisors
    rw [hw'] at h1
    exact mem_nonZeroDivisors_of_injective (f := W.M.function)
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of W.R)).inv).1 h1
  obtain ⟨a, ha⟩ := hψ.2 W.R W.w w hg
  obtain ⟨c, -, hc⟩ := exists_unit_of_factor E hfac hg N₁ hφ (hreg hφ₀) hm N hψ.1 (hreg hψ₀) ha
  refine ⟨_, (u ≫ u').base.left, hj, ⟨r, rfl⟩, Units.map W.M.function c, fun ℓ N χ hχ => ?_⟩
  rw [hw']
  refine (hv ℓ N χ).trans ((congrArg W.M.function (hc ℓ N χ hχ)).trans ?_)
  rw [map_mul, map_pow]
  rfl

/-- **Two values of words on a smooth bundle differ by the powers of one unit**, if this is so over
the complex numbers. -/
theorem IsWordValue.exists_unit [Smooth z.base.hom]
    (hfac : ∀ w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A),
      C.toTwoChartCurve.GluesSame (D.word w) (D.word w') →
      ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
        N.value E χ w = c ^ ℓ * N.value E χ w')
    (h : IsWordValue E z v) (h' : IsWordValue E z v') (N₁ : D.VacuumModule hκ hκs 1)
    {φ : Module.Dual ℂ N₁.V} (hφ : φ ∈ N₁.vacua E) (hφ₀ : Scheme.IsRegularFunction (v' 1 N₁ φ))
    {m : ℕ} (hm : m ≠ 0) (N : D.VacuumModule hκ hκs m) {ψ : Module.Dual ℂ N.V}
    (hψ : N.IsTheta E ψ) (hψ₀ : Scheme.IsRegularFunction (v' m N ψ)) :
    ∃ c : Γ(z.base.left, ⊤)ˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
      v ℓ N χ = c.val ^ ℓ * v' ℓ N χ := by
  choose U j hj hs c hc using h.exists_unit_near hfac h' N₁ hφ hφ₀ hm N hψ hψ₀
  obtain ⟨a, ha⟩ := hφ₀.exists_units_of_cover (φ := v 1 N₁ φ) fun s =>
    ⟨U s, j s, hj s, hs s, c s, by rw [hc s 1 N₁ φ hφ, pow_one]⟩
  have hac (s : z.base.left) : (j s).appTop a.val = c s :=
    (hφ₀.appTop (j s)).eq_of_mul_eq (by
      rw [← map_mul, ← ha, hc s 1 N₁ φ hφ, pow_one])
  exact ⟨a, fun ℓ N χ hχ => Scheme.OpenCover.ext_elem _ _
    (Scheme.Cover.mkOfCovers _ U j (fun s => ⟨s, hs s⟩) hj) fun s : z.base.left =>
      show (j s).appTop _ = (j s).appTop _ by rw [map_mul, map_pow, hac, hc s ℓ N χ hχ]⟩

open FrameCocycle in
/-- **The units of an atlas**: values of words on it change by the powers of a cocycle. -/
theorem exists_frameCocycle
    (hfac : ∀ w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A),
      C.toTwoChartCurve.GluesSame (D.word w) (D.word w') →
      ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
        N.value E χ w = c ^ ℓ * N.value E χ w')
    {a : Bun Z ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))}
    (ha : Functor.IsSchematicAt Bun.toBase (@Smooth ⊓ @Surjective) a) [Smooth a.base.hom]
    {v : ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), Module.Dual ℂ N.V → Γ(a.base.left, ⊤)}
    (hv : IsWordValue E a v) (N₁ : D.VacuumModule hκ hκs 1) {φ : Module.Dual ℂ N₁.V}
    (hφ : φ ∈ N₁.vacua E) (hφ₀ : Scheme.IsRegularFunction (v 1 N₁ φ)) {m : ℕ} (hm : m ≠ 0)
    (N : D.VacuumModule hκ hκs m) {ψ : Module.Dual ℂ N.V} (hψ : N.IsTheta E ψ)
    (hψ₀ : Scheme.IsRegularFunction (v m N ψ)) :
    ∃ c : FrameCocycle (Bun.toBase : Bun Z _ ⥤ _) a, ∀ (z) (g g' : z ⟶ a) (ℓ : ℕ)
      (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E, g.base.left.appTop (v ℓ N χ) =
        (show Γ(z.base.left, ⊤) from (c.unit g g').val) ^ ℓ * g'.base.left.appTop (v ℓ N χ) := by
  have hp : Smooth (proj ha a).base.left := smooth_proj ha a
  have hs : Smooth (cover ha a).base.hom := by
    rw [← Over.w (proj ha a).base]
    infer_instance
  obtain ⟨u, hu⟩ := (hv.appTop (frame ha a)).exists_unit hfac (hv.appTop (proj ha a)) N₁ hφ
    (hφ₀.appTop _) hm N hψ (hψ₀.appTop _)
  obtain ⟨c, hc, -⟩ := exists_of_isRegularFunction ha hφ₀ (u := u)
    ((hu 1 N₁ φ hφ).trans (by rw [pow_one]; rfl))
  refine ⟨c, fun z g g' ℓ N χ hχ => ?_⟩
  let l := coverLift ha g g'
  have h₁ : l ≫ frame ha a = g := coverLift_frame ha g g'
  have h₂ : l ≫ proj ha a = g' := coverLift_proj ha g g'
  have h₃ : l.base.left.appTop u.val = (c.unit g g').val := by
    have h := c.map_unit l (frame ha a) (proj ha a)
    rwa [hc, h₁, h₂] at h
  have h₄ (q : z ⟶ a) {q' : cover ha a ⟶ a} (h : l ≫ q' = q) : q.base.left.appTop (v ℓ N χ) =
      l.base.left.appTop (q'.base.left.appTop (v ℓ N χ)) := h ▸ rfl
  rw [h₄ g h₁, h₄ g' h₂, ← h₃, ← map_pow, ← map_mul]
  exact congrArg l.base.left.appTop (hu ℓ N χ hχ)

end HopfAlgebra.CellDatum
