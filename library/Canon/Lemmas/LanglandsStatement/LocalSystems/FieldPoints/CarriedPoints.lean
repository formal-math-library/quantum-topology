import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.PointPresentations

/-!
# Points of torsors given at the classical points

Let torsors on `Spec (R ⊗ B)` be given functorially at the classical points `(B, x)` of a curve.
If two classical points map to close points with values in an algebra `T`, their torsors have the
same points over the two maps to `Spec T`: a common image of the two classical points identifies
them, and any two common images do so in the same way.

## Main definitions

* `LanglandsStatement.PointwiseTorsors`: torsors at the classical points.
* `LanglandsStatement.PointwiseTorsors.IsCarried`: the identification.

## Main results

* `LanglandsStatement.PointwiseTorsors.exists_mapOver_isCarried`
* `LanglandsStatement.PointwiseTorsors.IsCarried.unique`,
  `LanglandsStatement.PointwiseTorsors.IsCarried.trans`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open DerivedGeometry DeRhamCrystal
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The map of spectra of a map of points, with the parameters. -/
@[reducible] def parametersMap (R : CommAlgCat.{u} k) {x y : ReductionPoint X} (f : x ⟶ y) :
    parameters (pointValues y R) ⟶ parameters (pointValues x R) :=
  algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom)

/-- Torsors on the tensor products with the algebras of classical points, functorial in the
point. -/
structure PointwiseTorsors (X : Over (Spec (CommRingCat.of k)))
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] (R : CommAlgCat.{u} k) where
  /-- The torsor at a point. -/
  obj : ∀ x : ReductionPoint X, SchemeTorsor G (parameters (pointValues x R))
  /-- The map of a map of points. -/
  map : ∀ {x y : ReductionPoint X} (f : x ⟶ y),
    SchemeTorsor.MapOver (parametersMap R f) (obj y) (obj x)
  /-- Identities act trivially. -/
  map_id : ∀ x, (map (𝟙 x)).hom = 𝟙 (obj x).tot
  /-- Maps compose. -/
  map_comp : ∀ {x y z : ReductionPoint X} (f : x ⟶ y) (g : y ⟶ z),
    (map (f ≫ g)).hom = (map g).hom ≫ (map f).hom

variable {R : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T]
  {x x' x'' : ReductionPoint X}

/-- The map of algebras of a parameter and a point. -/
abbrev valuesHom (ρ : R →ₐ[k] T) (β : x.1.obj →ₐ[k] T) : R ⊗[k] x.1.obj →ₐ[k] T :=
  Algebra.TensorProduct.lift ρ β fun _ _ => .all _ _

/-- The maps of a parameter and points compose with changes of values. -/
theorem comp_valuesHom {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (ρ : R →ₐ[k] T) (β : x.1.obj →ₐ[k] T) :
    φ.comp (valuesHom ρ β) = valuesHom (φ.comp ρ) (φ.comp β) :=
  Algebra.TensorProduct.ext (AlgHom.ext fun r => by simp) (AlgHom.ext fun b => by simp)

/-- The maps of a parameter and points compose with maps of points. -/
theorem valuesHom_comp_map (ρ : R →ₐ[k] T) (γ : x'.1.obj →ₐ[k] T) (f : x ⟶ x') :
    (valuesHom ρ γ).comp (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom) =
      valuesHom ρ (γ.comp f.1.hom.hom) :=
  Algebra.TensorProduct.ext (AlgHom.ext fun r => by simp) (AlgHom.ext fun b => by simp)

/-- A map out of a tensor product is that of its parameter and its point. -/
theorem valuesHom_eq (ψ : R ⊗[k] x.1.obj →ₐ[k] T) :
    valuesHom (ψ.comp Algebra.TensorProduct.includeLeft)
      (ψ.comp Algebra.TensorProduct.includeRight) = ψ :=
  Algebra.TensorProduct.ext (AlgHom.ext fun r => by simp) (AlgHom.ext fun b => by simp)

namespace PointwiseTorsors

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (F : PointwiseTorsors X G R)

/-- Points of the torsors at two classical points over a common one. -/
def IsCarried (ρ : R →ₐ[k] T) (β : x.1.obj →ₐ[k] T) (β' : x'.1.obj →ₐ[k] T)
    {N : Over (Spec (CommRingCat.of k))} (g : N ⟶ (Spec (.of T)).asOver (Spec (.of k)))
    (p : N ⟶ (F.obj x).tot) (p' : N ⟶ (F.obj x').tot) : Prop :=
  ∃ (y : ReductionPoint X) (f : x ⟶ y) (f' : x' ⟶ y) (γ : y.1.obj →ₐ[k] T)
    (q : N ⟶ (F.obj y).tot), γ.comp f.1.hom.hom = β ∧ γ.comp f'.1.hom.hom = β' ∧
      q ≫ (F.obj y).proj = g ≫ algHomEquivSpec (valuesHom ρ γ) ∧
        q ≫ (F.map f).hom = p ∧ q ≫ (F.map f').hom = p'

variable {F} {ρ : R →ₐ[k] T} {β : x.1.obj →ₐ[k] T} {β' : x'.1.obj →ₐ[k] T}
  {β'' : x''.1.obj →ₐ[k] T} {N : Over (Spec (CommRingCat.of k))}
  {g : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {p : N ⟶ (F.obj x).tot}
  {p' : N ⟶ (F.obj x').tot} {p'' : N ⟶ (F.obj x'').tot}

/-- Carried points lie over the maps of their classical points. -/
theorem IsCarried.proj (h : F.IsCarried ρ β β' g p p') :
    p' ≫ (F.obj x').proj = g ≫ algHomEquivSpec (valuesHom ρ β') := by
  obtain ⟨y, f, f', γ, q, -, rfl, hq, -, rfl⟩ := h
  rw [Category.assoc, (F.map f').isPullback.w, ← Category.assoc, hq, Category.assoc,
    ← algHomEquivSpec_comp, valuesHom_comp_map]

/-- Carrying is symmetric. -/
theorem IsCarried.symm (h : F.IsCarried ρ β β' g p p') : F.IsCarried ρ β' β g p' p := by
  obtain ⟨y, f, f', γ, q, hf, hf', hq, hp, hp'⟩ := h
  exact ⟨y, f', f, γ, q, hf', hf, hq, hp', hp⟩

/-- A point of the torsor at the target of a map is carried to its image. -/
theorem isCarried_map (f : x ⟶ x') (γ : x'.1.obj →ₐ[k] T) (q : N ⟶ (F.obj x').tot)
    (hq : q ≫ (F.obj x').proj = g ≫ algHomEquivSpec (valuesHom ρ γ)) :
    F.IsCarried ρ (γ.comp f.1.hom.hom) γ g (q ≫ (F.map f).hom) q :=
  ⟨x', f, 𝟙 x', γ, q, rfl, AlgHom.comp_id γ, hq, rfl, by rw [F.map_id, Category.comp_id]⟩

/-- Carrying commutes with changes of the points and of the values. -/
theorem IsCarried.comp (h : F.IsCarried ρ β β' g p p') {T' : Type u} [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') {N' : Over (Spec (CommRingCat.of k))} (l : N' ⟶ N)
    (g' : N' ⟶ (Spec (.of T')).asOver (Spec (.of k))) (hl : l ≫ g = g' ≫ algHomEquivSpec φ) :
    F.IsCarried (φ.comp ρ) (φ.comp β) (φ.comp β') g' (l ≫ p) (l ≫ p') := by
  obtain ⟨y, f, f', γ, q, rfl, rfl, hq, rfl, rfl⟩ := h
  exact ⟨y, f, f', φ.comp γ, l ≫ q, AlgHom.comp_assoc _ _ _, AlgHom.comp_assoc _ _ _,
    by rw [Category.assoc, hq, reassoc_of% hl, ← algHomEquivSpec_comp, comp_valuesHom],
    Category.assoc _ _ _, Category.assoc _ _ _⟩

/-- Carrying commutes with the action. -/
theorem IsCarried.act (h : F.IsCarried ρ β β' g p p') (a : N ⟶ G) :
    F.IsCarried ρ β β' g (lift p a ≫ (F.obj x).act) (lift p' a ≫ (F.obj x').act) := by
  obtain ⟨y, f, f', γ, q, hf, hf', hq, rfl, rfl⟩ := h
  refine ⟨y, f, f', γ, lift q a ≫ (F.obj y).act, hf, hf', ?_, ?_, ?_⟩
  · rw [Category.assoc, (F.obj y).act_proj, lift_fst_assoc, hq]
  all_goals
    rw [Category.assoc, SchemeTorsor.MapOver.act_hom, comp_lift_assoc]
    simp

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- **Carried points are unique.** -/
theorem IsCarried.unique (h : F.IsCarried ρ β β' g p p') {p₁ : N ⟶ (F.obj x').tot}
    (h₁ : F.IsCarried ρ β β' g p p₁) : p' = p₁ := by
  obtain ⟨y, f, f', γ, q, hf, hf', hq, hp, rfl⟩ := h
  obtain ⟨y₁, f₁, f₁', γ₁, q₁, hf₁, hf₁', hq₁, hp₁, rfl⟩ := h₁
  obtain ⟨z, e, e₁, δ, hδ, he, he₁, hfe⟩ := exists_refinement_comp f f₁ γ γ₁ (hf.trans hf₁.symm)
  let n := (F.map e).isPullback.lift q (g ≫ algHomEquivSpec (valuesHom ρ δ))
    (by rw [hq, Category.assoc, ← algHomEquivSpec_comp, valuesHom_comp_map, he])
  have hn₁ : n ≫ (F.map e).hom = q := IsPullback.lift_fst _ _ _ _
  have hn₂ : n ≫ (F.map e₁).hom = q₁ := by
    refine (F.map f₁).isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ← F.map_comp, ← hfe, F.map_comp, reassoc_of% hn₁, hp, hp₁]
    · rw [Category.assoc, (F.map e₁).isPullback.w, ← Category.assoc, IsPullback.lift_snd, hq₁,
        Category.assoc, ← algHomEquivSpec_comp, valuesHom_comp_map, he₁]
  have hfe' : f' ≫ e = f₁' ≫ e₁ := by
    refine hom_ext_of_comp_injective hδ ?_
    change δ.comp (e.1.hom.hom.comp f'.1.hom.hom) = δ.comp (e₁.1.hom.hom.comp f₁'.1.hom.hom)
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, he, he₁, hf', hf₁']
  rw [← hn₁, ← hn₂, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, hfe']

/-- **Carrying is transitive.** -/
theorem IsCarried.trans (h : F.IsCarried ρ β β' g p p') (h' : F.IsCarried ρ β' β'' g p' p'') :
    F.IsCarried ρ β β'' g p p'' := by
  obtain ⟨y, f, f', γ, q, hf, hf', hq, hp, hp'⟩ := h
  obtain ⟨y₁, f₁, f₁', γ₁, q₁, hf₁, hf₁', hq₁, hp₁, hp₁'⟩ := h'
  obtain ⟨z, e, e₁, δ, hδ, he, he₁, hfe⟩ := exists_refinement_comp f' f₁ γ γ₁ (hf'.trans hf₁.symm)
  let n := (F.map e).isPullback.lift q (g ≫ algHomEquivSpec (valuesHom ρ δ))
    (by rw [hq, Category.assoc, ← algHomEquivSpec_comp, valuesHom_comp_map, he])
  have hn₁ : n ≫ (F.map e).hom = q := IsPullback.lift_fst _ _ _ _
  have hn₂ : n ≫ (F.map e₁).hom = q₁ := by
    refine (F.map f₁).isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ← F.map_comp, ← hfe, F.map_comp, reassoc_of% hn₁, hp', hp₁]
    · rw [Category.assoc, (F.map e₁).isPullback.w, ← Category.assoc, IsPullback.lift_snd, hq₁,
        Category.assoc, ← algHomEquivSpec_comp, valuesHom_comp_map, he₁]
  refine ⟨z, f ≫ e, f₁' ≫ e₁, δ, n, ?_, ?_, IsPullback.lift_snd _ _ _ _, ?_, ?_⟩
  · change δ.comp (e.1.hom.hom.comp f.1.hom.hom) = β
    rw [← AlgHom.comp_assoc, he, hf]
  · change δ.comp (e₁.1.hom.hom.comp f₁'.1.hom.hom) = β''
    rw [← AlgHom.comp_assoc, he₁, hf₁']
  · rw [F.map_comp, reassoc_of% hn₁, hp]
  · rw [F.map_comp, reassoc_of% hn₂, hp₁']

variable (F) in
/-- **Close classical points carry points.** -/
theorem exists_isCarried
    (hc : IsClose (algHomEquivSpec β ≫ pointLift x) (algHomEquivSpec β' ≫ pointLift x'))
    (p : N ⟶ (F.obj x).tot) (hp : p ≫ (F.obj x).proj = g ≫ algHomEquivSpec (valuesHom ρ β)) :
    ∃ p', F.IsCarried ρ β β' g p p' := by
  obtain ⟨y, f, f', γ, -, hf, hf'⟩ := exists_refinement β β' hc
  let q := (F.map f).isPullback.lift p (g ≫ algHomEquivSpec (valuesHom ρ γ))
    (by rw [hp, Category.assoc, ← algHomEquivSpec_comp, valuesHom_comp_map, hf])
  exact ⟨q ≫ (F.map f').hom, y, f, f', γ, q, hf, hf', IsPullback.lift_snd _ _ _ _,
    IsPullback.lift_fst _ _ _ _, rfl⟩

variable (F) in
/-- **Close classical points carry maps of torsors.** -/
theorem exists_mapOver_isCarried {W : SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k)))}
    (m : SchemeTorsor.MapOver (algHomEquivSpec (valuesHom ρ β)) W (F.obj x))
    (hc : IsClose (algHomEquivSpec β ≫ pointLift x) (algHomEquivSpec β' ≫ pointLift x')) :
    ∃ m' : SchemeTorsor.MapOver (algHomEquivSpec (valuesHom ρ β')) W (F.obj x'),
      F.IsCarried ρ β β' W.proj m.hom m'.hom := by
  obtain ⟨y, f, f', γ, -, hf, hf'⟩ := exists_refinement β β' hc
  let n := (F.map f).lift m (algHomEquivSpec (valuesHom ρ γ))
    (by rw [← algHomEquivSpec_comp, valuesHom_comp_map, hf])
  exact ⟨n.compOver (F.map f') (by rw [← algHomEquivSpec_comp, valuesHom_comp_map, hf']),
    y, f, f', γ, n.hom, hf, hf', n.isPullback.w, SchemeTorsor.MapOver.lift_hom_fst _ _ _ _, rfl⟩

end PointwiseTorsors

end LanglandsStatement

end
