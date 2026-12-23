import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Lemmas.InfinityTwo.NerveUnit

/-!
# Coproducts of quasicategories

A coproduct of quasicategories is a quasicategory, since a horn is connected. The summands used
here are the powers `X ^ P` of a simplicial set by a proposition: `X` if `P` holds, and a point
otherwise.

## Main definitions and results

* `AdditionalLemmas.quasicategory_sigmaSSet`: coproducts of quasicategories.
* `AdditionalLemmas.propPower`: the power of a simplicial set by a proposition.
* `AdditionalLemmas.sigma_propPower_ext`: equality in a coproduct of such powers.
-/

universe u

open CategoryTheory Simplicial Opposite SSet HigherCat InfinityCat

namespace AdditionalLemmas

/-- A map to a discrete simplicial set takes one value on isomorphic vertices. -/
theorem app_eq_of_vertexIso {S : Type u} {K : SSet.{u}} (φ : K ⟶ discrete.obj S) {a b : K _⦋0⦌}
    (h : K.VertexIso a b) : φ.app _ a = φ.app _ b := by
  obtain ⟨i⟩ := h
  let F : ((truncation 2).obj K).HomotopyCategory ⥤ Discrete S :=
    Truncated.HomotopyCategory.lift (fun x => ⟨φ.app _ x⟩)
      (fun e => Discrete.eqToHom (discrete_app_edge φ (Edge.ofTruncated e)))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  exact Discrete.eq_of_hom (F.map i.hom)

section Sigma

variable {ι : Type u} {A : ι → SSet.{u}} {K : SSet.{u}}

/-- The inclusion of a summand is injective. -/
theorem sigmaInj_app_injective (i : ι) (U : SimplexCategoryᵒᵖ) :
    Function.Injective ((sigmaInj A i).app U) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

/-- A map to a coproduct with its values in one summand factors through it. -/
theorem exists_comp_sigmaInj (f : K ⟶ sigmaSSet A) (i : ι) (h : ∀ U x, (f.app U x).1 = i) :
    ∃ g : K ⟶ A i, g ≫ sigmaInj A i = f := by
  have h' (U) (x : K.obj U) : ∃ y, (sigmaInj A i).app U y = f.app U x := by
    have hx := h U x
    generalize f.app U x = z at hx
    obtain ⟨j, y⟩ := z
    obtain rfl : j = i := hx
    exact ⟨y, rfl⟩
  choose g hg using h'
  refine ⟨{ app := fun U => ↾(g U), naturality := fun U V θ => ?_ }, ?_⟩
  · ext x
    apply sigmaInj_app_injective i
    refine (hg V _).trans ((NatTrans.naturality_apply f θ x).trans ?_)
    rw [← hg U x]
    exact (NatTrans.naturality_apply (sigmaInj A i) θ _).symm
  · ext U x
    exact hg U x

/-- A map from a simplex to a discrete simplicial set is constant. -/
theorem discrete_app_stdSimplex {n : ℕ} (g : Δ[n] ⟶ discrete.obj ι) {U : SimplexCategoryᵒᵖ}
    (x : Δ[n].obj U) : g.app U x = SSet.yonedaEquiv g := by
  have hx : x = Δ[n].map (stdSimplex.objEquiv x).op (SSet.yonedaEquiv (𝟙 Δ[n])) := by
    rw [stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]
    rfl
  rw [hx, discrete_app_map, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- A coproduct of quasicategories is a quasicategory. -/
theorem quasicategory_sigmaSSet (hA : ∀ i, (A i).Quasicategory) : (sigmaSSet A).Quasicategory where
  hornFilling' n i σ h₀ hn := by
    let p : sigmaSSet A ⟶ discrete.obj ι :=
      { app := fun _ => ↾Sigma.fst, naturality := fun _ _ _ => rfl }
    have := discrete_kanComplex ι
    obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling (σ ≫ p)
    obtain ⟨τ, rfl⟩ := exists_comp_sigmaInj σ (SSet.yonedaEquiv g) fun U x =>
      (congrArg (fun f => f.app U x) hg).trans (discrete_app_stdSimplex g x.1)
    obtain ⟨τ', rfl⟩ := (hA _).hornFilling' τ h₀ hn
    exact ⟨τ' ≫ sigmaInj A _, rfl⟩

end Sigma

section Power

variable {P : Prop} {K X : SSet.{u}}

/-- The power of a simplicial set by a proposition: the simplicial set itself if the proposition
holds, and a point otherwise. -/
def propPower (P : Prop) (X : SSet.{u}) : SSet.{u} where
  obj U := P → X.obj U
  map θ := ↾fun x h => X.map θ (x h)

/-- The power by a true proposition is the simplicial set itself. -/
theorem exists_isIso_propPower (hP : P) : ∃ c : X ⟶ propPower P X, IsIso c :=
  ⟨{ app := fun _ => ↾fun x _ => x, naturality := fun _ _ _ => rfl },
    { app := fun _ => ↾fun x => x hP, naturality := fun _ _ _ => rfl }, rfl, rfl⟩

/-- There is exactly one map to the power by a false proposition. -/
theorem nonempty_unique_hom_propPower (hP : ¬ P) : Nonempty (Unique (K ⟶ propPower P X)) := by
  have (U) (x y : (propPower P X).obj U) : x = y := funext fun h => (hP h).elim
  exact ⟨⟨⟨{ app := fun _ => ↾fun _ h => (hP h).elim
             naturality := fun _ _ _ => by ext; exact this _ _ _ }⟩,
    fun _ => by ext; exact this _ _ _⟩⟩

/-- The power of a quasicategory by a proposition is a quasicategory. -/
theorem quasicategory_propPower (P : Prop) (X : SSet.{u}) [X.Quasicategory] :
    (propPower P X).Quasicategory := by
  by_cases hP : P
  · obtain ⟨c, _⟩ := exists_isIso_propPower (X := X) hP
    exact quasicategory_of_iso (asIso c)
  · refine ⟨fun n i σ _ _ => ?_⟩
    obtain ⟨h₁⟩ := nonempty_unique_hom_propPower (K := Δ[n + 2]) (X := X) hP
    obtain ⟨h₂⟩ := nonempty_unique_hom_propPower (K := Λ[n + 2, i]) (X := X) hP
    exact ⟨h₁.default, (h₂.uniq _).trans (h₂.uniq _).symm⟩

/-- The power of a quasicategory by a false proposition is equivalent to the nerve of its homotopy
category. -/
theorem isCategoricalEquivalence_unit_propPower_of_not (hP : ¬ P) [X.Quasicategory] :
    IsCategoricalEquivalence (nerveAdjunction.unit.app (propPower P X)) := by
  have := quasicategory_propPower P X
  refine isCategoricalEquivalence_unit_of_boundary fun n β => ?_
  obtain ⟨h₁⟩ := nonempty_unique_hom_propPower (K := Δ[n + 3]) (X := X) hP
  obtain ⟨h₂⟩ := nonempty_unique_hom_propPower (K := ∂Δ[n + 3]) (X := X) hP
  exact ⟨h₁.default, (h₂.uniq _).trans (h₂.uniq _).symm⟩

/-- Two simplices of a coproduct of such powers are equal when their components are. -/
theorem sigma_propPower_ext {S : Type u} {P : S → Prop} {U : SimplexCategoryᵒᵖ}
    {z z' : (sigmaSSet fun s => propPower (P s) X).obj U} (h : z.1 = z'.1)
    (h' : ∀ a b, z.2 a = z'.2 b) : z = z' := by
  obtain ⟨s, x⟩ := z
  obtain ⟨s', x'⟩ := z'
  obtain rfl : s = s' := h
  exact congrArg (Sigma.mk s) (funext fun a => h' a a)

/-- The second components of equal simplices of a coproduct of such powers. -/
theorem snd_eq_of_eq {S : Type u} {P : S → Prop} {U : SimplexCategoryᵒᵖ}
    {z z' : (sigmaSSet fun s => propPower (P s) X).obj U} (h : z = z') (a b) : z.2 a = z'.2 b := by
  subst h
  rfl

end Power

end AdditionalLemmas
