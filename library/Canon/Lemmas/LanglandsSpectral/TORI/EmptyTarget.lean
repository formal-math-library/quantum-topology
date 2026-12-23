import Canon.Lemmas.LanglandsSpectral.TORI.PullbackValues

/-!
# Families on correspondences over chains that end in tuples without positions

A part of a chain of operators needs a position at its last level.  If no level after the first
has a position, the parts are those of the first tuple, so a simplex of a family on
correspondences over such a chain is determined by its first vertex and every vertex extends.

## Main results

* `LanglandsSpectral.correspondenceFamily_isDeterminedAtStart`: uniqueness.
* `LanglandsSpectral.correspondenceFamily_hasExtensionsFromStart`: existence.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {n : ℕ}

/-- The inclusion of the first level of a chain. -/
abbrev firstLevel (n : ℕ) : Fin 1 →o Fin (n + 1) :=
  OrderHom.const _ 0

/-- Where only the first level has positions every part has it as its output. -/
theorem last_eq_zero {σ : ComposableArrows O n}
    (hσ : ∀ i, i ≠ 0 → (π.obj (σ.obj i)).card = 0) (x : SubOperation π σ) : x.last = 0 := by
  by_contra h
  exact Fin.elim0 (Fin.cast (hσ _ h) x.root)

/-- Then the parts are those of the first tuple: collapsing a chain to it is an inverse of the
restriction. -/
def toFirstLevel {σ : ComposableArrows O n} (hσ : ∀ i, i ≠ 0 → (π.obj (σ.obj i)).card = 0) :
    SubOperation π σ ⥤ SubOperation π (σ.whiskerLeft (firstLevel n).monotone.functor) where
  obj x := ⟨0, 0, 0, le_rfl, le_rfl,
    Fin.cast (congrArg (fun i => (π.obj (σ.obj i)).card) (last_eq_zero hσ x)) x.root⟩
  map {x y} f := by
    have hr := f.map_root
    refine ⟨le_rfl, le_rfl, le_rfl, ?_⟩
    obtain ⟨xf, xl, xla, h₁, h₂, xr⟩ := x
    obtain ⟨yf, yl, yla, h₃, h₄, yr⟩ := y
    obtain rfl : xla = 0 := last_eq_zero hσ ⟨xf, xl, xla, h₁, h₂, xr⟩
    obtain rfl : yla = 0 := last_eq_zero hσ ⟨yf, yl, yla, h₃, h₄, yr⟩
    exact hr
  map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The restriction after the collapse is the identity. -/
theorem toFirstLevel_restrict {σ : ComposableArrows O n}
    (hσ : ∀ i, i ≠ 0 → (π.obj (σ.obj i)).card = 0) :
    toFirstLevel hσ ⋙ SubOperation.restrict σ (firstLevel n) = 𝟭 (SubOperation π σ) := by
  refine CategoryTheory.Functor.ext (fun x => ?_)
    fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  obtain ⟨xf, xl, xla, h₁, h₂, xr⟩ := x
  obtain rfl : xla = 0 := last_eq_zero hσ ⟨xf, xl, xla, h₁, h₂, xr⟩
  obtain rfl : xl = 0 := le_antisymm h₂ (Fin.zero_le _)
  obtain rfl : xf = 0 := le_antisymm h₁ (Fin.zero_le _)
  rfl

/-- The collapse after the restriction is the identity. -/
theorem restrict_toFirstLevel {σ : ComposableArrows O n}
    (hσ : ∀ i, i ≠ 0 → (π.obj (σ.obj i)).card = 0) :
    SubOperation.restrict σ (firstLevel n) ⋙ toFirstLevel hσ =
      𝟭 (SubOperation π (σ.whiskerLeft (firstLevel n).monotone.functor)) := by
  refine CategoryTheory.Functor.ext (fun x => ?_)
    fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  obtain ⟨xf, xl, xla, h₁, h₂, xr⟩ := x
  obtain rfl : xla = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : xl = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : xf = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- The points over the parts go to those over the parts of the first tuple. -/
def partPointsToFirstLevel (ω : W ⟶ nerve (Operation π)) {σ : ComposableArrows O n}
    (hσ : ∀ i, i ≠ 0 → (π.obj (σ.obj i)).card = 0) :
    partPoints ω σ ⟶ partPoints ω (σ.whiskerLeft (firstLevel n).monotone.functor) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (toFirstLevel hσ)) (pullback.snd _ _) (by
    refine ((Category.assoc _ _ _).trans ?_).trans pullback.condition
    refine congrArg (_ ≫ ·) ?_
    change nerveMap (toFirstLevel hσ ⋙ SubOperation.toOperation _) = _
    rw [← SubOperation.restrict_toOperation, ← CategoryTheory.Functor.assoc,
      toFirstLevel_restrict, CategoryTheory.Functor.id_comp])

/-- It is a section of the restriction. -/
theorem partPointsToFirstLevel_restrict (ω : W ⟶ nerve (Operation π)) {σ : ComposableArrows O n}
    (hσ : ∀ i, i ≠ 0 → (π.obj (σ.obj i)).card = 0) :
    partPointsToFirstLevel ω hσ ≫ partPoints.restrict ω σ (firstLevel n) = 𝟙 _ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := ω) ?_ ?_
  · rw [partPointsToFirstLevel, partPoints.restrict, Category.assoc, pullback.lift_fst]
    erw [pullback.lift_fst_assoc]
    refine (Category.assoc _ _ _).trans ?_
    change _ ≫ nerveMap (toFirstLevel hσ ⋙ SubOperation.restrict σ (firstLevel n)) = _
    rw [toFirstLevel_restrict]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [partPointsToFirstLevel, partPoints.restrict, Category.assoc, pullback.lift_snd]
    erw [pullback.lift_snd]
    exact (Category.id_comp _).symm

/-- It is a retraction of the restriction. -/
theorem restrict_partPointsToFirstLevel (ω : W ⟶ nerve (Operation π)) {σ : ComposableArrows O n}
    (hσ : ∀ i, i ≠ 0 → (π.obj (σ.obj i)).card = 0) :
    partPoints.restrict ω σ (firstLevel n) ≫ partPointsToFirstLevel ω hσ = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [partPointsToFirstLevel, partPoints.restrict, Category.assoc, pullback.lift_fst]
    erw [pullback.lift_fst_assoc]
    refine (Category.assoc _ _ _).trans ?_
    change _ ≫ nerveMap (SubOperation.restrict σ (firstLevel n) ⋙ toFirstLevel hσ) = _
    rw [restrict_toFirstLevel]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [partPointsToFirstLevel, partPoints.restrict, Category.assoc, pullback.lift_snd]
    erw [pullback.lift_snd]
    exact (Category.id_comp _).symm

/-- Two simplices over one chain with no positions after the first level agree if their first
vertices do, or if the first level has no position either. -/
theorem correspondenceSimplex_ext {d : SimplexCategoryᵒᵖ}
    {x y : CorrespondenceSimplex ω β p d} (h : x.1 = y.1)
    (hσ : ∀ i, i ≠ 0 → (π.obj (x.1.obj i)).card = 0)
    (hv : (π.obj (x.1.obj 0)).card = 0 ∨
      (correspondenceFamily ω β p).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x =
        (correspondenceFamily ω β p).map (SimplexCategory.const ⦋0⦌ d.unop 0).op y) :
    x = y := by
  obtain ⟨σ, s⟩ := x
  obtain ⟨σ', s'⟩ := y
  obtain rfl : σ = σ' := h
  refine congrArg (Sigma.mk σ) (Subtype.ext ?_)
  rcases hv with h0 | hv
  · ext d x
    have r := ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d x).obj 0
    exact Fin.elim0 (Fin.cast
      ((congrArg (fun i => (π.obj (σ.obj i)).card) (last_eq_zero hσ r)).trans h0) r.root)
  · have e : partPoints.restrict ω σ (firstLevel _) ≫ s.1 =
        partPoints.restrict ω σ (firstLevel _) ≫ s'.1 :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 hv).2)
    simpa only [← Category.assoc, partPointsToFirstLevel_restrict, Category.id_comp] using
      congrArg (partPointsToFirstLevel ω hσ ≫ ·) e

/-- A vertex extends over a chain with no positions after the first level. -/
theorem exists_correspondenceSimplex {d : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows O d.unop.len) (hσ : ∀ i, i ≠ 0 → (π.obj (σ.obj i)).card = 0)
    (v : CorrespondenceSimplex ω β p (op ⦋0⦌))
    (hv : v.1 = σ.whiskerLeft (firstLevel _).monotone.functor) :
    ∃ x : CorrespondenceSimplex ω β p d, x.1 = σ ∧
      (correspondenceFamily ω β p).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x = v := by
  obtain ⟨σ₀, s, hs, he⟩ := v
  obtain rfl : σ₀ = σ.whiskerLeft (firstLevel _).monotone.functor := hv
  refine ⟨⟨σ, partPointsToFirstLevel ω hσ ≫ s, ?_, fun e _ => he _ ?_⟩, rfl, ?_⟩
  · rw [Category.assoc, hs, ← partPoints.restrict_base ω β σ, ← Category.assoc,
      partPointsToFirstLevel_restrict, Category.id_comp]
  · exact Subsingleton.elim (α := Fin 1) _ _
  · refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    change partPoints.restrict ω σ (firstLevel _) ≫ _ ≫ s = s
    rw [← Category.assoc, restrict_partPointsToFirstLevel, Category.id_comp]

/-- A vertex of a chain of operators. -/
theorem app_vertex_eq {X : SSet.{w}} {m : ℕ} (z : Δ[m] ⟶ X) (i : Fin (m + 1)) :
    z.app _ (stdSimplex.obj₀Equiv.symm i) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op (SSet.yonedaEquiv z) := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply z]
  rfl

/-- **Simplices over chains ending in tuples without positions are determined at the start.** -/
theorem correspondenceFamily_isDeterminedAtStart :
    IsDeterminedAtStart (correspondenceFamily.proj ω β p)
      (fun t => (π.obj (t.obj 0)).card = 0) := by
  intro m z z' h hσ hv
  refine SSet.yonedaEquiv.injective (correspondenceSimplex_ext ?_ (fun i hi => ?_) ?_)
  · exact congrArg SSet.yonedaEquiv h
  · have h' := hσ i hi
    rw [app_vertex_eq] at h'
    exact h'
  · refine hv.imp (fun h' => ?_) fun h' => ?_
    · rw [app_vertex_eq] at h'
      exact h'
    · rwa [app_vertex_eq, app_vertex_eq] at h'

/-- **Vertices extend over chains ending in tuples without positions.** -/
theorem correspondenceFamily_hasExtensionsFromStart :
    HasExtensionsFromStart (correspondenceFamily.proj ω β p)
      (fun t => (π.obj (t.obj 0)).card = 0) := by
  intro m t v hσ hv
  obtain ⟨x, hx, hxv⟩ := exists_correspondenceSimplex (d := op ⦋m⦌) (SSet.yonedaEquiv t)
    (fun i hi => by
      have h' := hσ i hi
      rw [app_vertex_eq] at h'
      exact h')
    v (by rw [app_vertex_eq] at hv; exact hv)
  let z : Δ[m] ⟶ correspondenceFamily ω β p :=
    SSet.yonedaEquiv.symm (x : (correspondenceFamily ω β p).obj (op ⦋m⦌))
  have hz : SSet.yonedaEquiv z = x := SSet.yonedaEquiv.apply_symm_apply _
  refine ⟨z, SSet.yonedaEquiv.injective ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg
      ((correspondenceFamily.proj ω β p).app _) hz).trans hx)
  · exact (app_vertex_eq z 0).trans ((congrArg
      ((correspondenceFamily ω β p).map _) hz).trans hxv)

end LanglandsSpectral
