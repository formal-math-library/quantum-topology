import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Cubes that split a transformation

For a transformation `k : P ⟶ Q` of functors `J ⥤ D`, a section `e : P ⟶ P'` of two
transformations `f m : P' ⟶ P` that agree after `k` gives a cube on the nerve of `J`: its first
end is the square of `k` along the minimum of the two coordinates, its last end the square with
sides `f`, `m` and twice `k`, and the sides are moved along `e` or kept.

## Main definitions and results

* `InfinityCat.nerveSquare_congr`, `InfinityCat.nerveSquare_whiskerRight`.
* `InfinityCat.nerveSquare_self`, `InfinityCat.nerveSquare_min`.
* `InfinityCat.splittingCube` with its faces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The map of the square of the minimum of two coordinates. -/
def minMap : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun p => min p.1 p.2, fun _ _ h => min_le_min h.1 h.2⟩

variable {J D D' : Type u} [Category.{0} J] [Category.{0} D] [Category.{0} D']

/-- Functors on the two ends of an interval times `J` given by transformations with the same ends
and components are equal. -/
theorem transformationFunctor_congr {F G F' G' : J ⥤ D} {α : F ⟶ G} {β : F' ⟶ G'} (hF : F = F')
    (hG : G = G') (h : ∀ j, HEq (α.app j) (β.app j)) :
    transformationFunctor α = transformationFunctor β := by
  subst hF hG
  exact congrArg transformationFunctor (NatTrans.ext (funext fun j => eq_of_heq (h j)))

/-- Squares with the same corners and sides are equal. -/
theorem nerveSquare_congr {A B C E A' B' C' E' : J ⥤ D} {α : A ⟶ B} {β : C ⟶ E} {θ₀ : A ⟶ C}
    {θ₁ : B ⟶ E} {h : α ≫ θ₁ = θ₀ ≫ β} {α' : A' ⟶ B'} {β' : C' ⟶ E'} {θ₀' : A' ⟶ C'}
    {θ₁' : B' ⟶ E'} {h' : α' ≫ θ₁' = θ₀' ≫ β'} (hA : A = A') (hB : B = B') (hC : C = C')
    (hE : E = E') (hα : ∀ j, HEq (α.app j) (α'.app j)) (hβ : ∀ j, HEq (β.app j) (β'.app j))
    (h₀ : ∀ j, HEq (θ₀.app j) (θ₀'.app j)) (h₁ : ∀ j, HEq (θ₁.app j) (θ₁'.app j)) :
    nerveSquare α β θ₀ θ₁ h = nerveSquare α' β' θ₀' θ₁' h' := by
  subst hA hB hC hE
  obtain rfl : α = α' := NatTrans.ext (funext fun j => eq_of_heq (hα j))
  obtain rfl : β = β' := NatTrans.ext (funext fun j => eq_of_heq (hβ j))
  obtain rfl : θ₀ = θ₀' := NatTrans.ext (funext fun j => eq_of_heq (h₀ j))
  obtain rfl : θ₁ = θ₁' := NatTrans.ext (funext fun j => eq_of_heq (h₁ j))
  rfl

section

variable {F₀₀ F₁₀ F₀₁ F₁₁ : J ⥤ D} (α : F₀₀ ⟶ F₁₀) (β : F₀₁ ⟶ F₁₁) (θ₀ : F₀₀ ⟶ F₀₁)
  (θ₁ : F₁₀ ⟶ F₁₁) (h : α ≫ θ₁ = θ₀ ≫ β)

/-- A square followed by a functor. -/
theorem nerveSquare_whiskerRight (P : D ⥤ D') :
    nerveSquare α β θ₀ θ₁ h ≫ nerveMap P =
      nerveSquare (Functor.whiskerRight α P) (Functor.whiskerRight β P)
        (Functor.whiskerRight θ₀ P) (Functor.whiskerRight θ₁ P)
        (by rw [← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp]) := by
  rw [nerveSquare, Category.assoc, nerveHomotopy_whiskerRight, nerveSquare]
  have key : ∀ {A B : J ⥤ D} (γ : A ⟶ B),
      transformationFunctor γ ⋙ P = transformationFunctor (Functor.whiskerRight γ P) := by
    intro A B γ
    refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact heq_of_eq ((congrArg P.map (Category.id_comp _)).trans (Category.id_comp _).symm)
    · exact heq_of_eq (P.map_comp _ _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact heq_of_eq ((congrArg P.map (Category.id_comp _)).trans (Category.id_comp _).symm)
  refine congrArg (prismMap J 1 ▷ Δ[1] ≫ ·) (nerveHomotopy_congr (key α) (key β) fun ⟨b, j⟩ => ?_)
  fin_cases b <;> exact HEq.rfl

/-- A square that does not depend on its second coordinate. -/
theorem nerveSquare_self :
    nerveSquare α α (𝟙 F₀₀) (𝟙 F₁₀) ((Category.comp_id α).trans (Category.id_comp α).symm) =
      fst (nerve J ⊗ Δ[1]) Δ[1] ≫ nerveHomotopy α := by
  have e : squareTransformation α α (𝟙 F₀₀) (𝟙 F₁₀)
      ((Category.comp_id α).trans (Category.id_comp α).symm) = 𝟙 (transformationFunctor α) := by
    refine NatTrans.ext (funext fun ⟨b, j⟩ => ?_)
    fin_cases b <;> rfl
  rw [nerveSquare, e, nerveHomotopy_id, whiskerRight_fst_assoc, nerveHomotopy_eq_prismMap]

end

/-- The square of a transformation along the minimum of the two coordinates. -/
theorem nerveSquare_min {F G : J ⥤ D} (k : F ⟶ G) :
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap) ≫ nerveHomotopy k =
      nerveSquare (𝟙 F) k (𝟙 F) k rfl := by
  let Ψ : Fin 2 × (Fin 2 × J) ⥤ Fin 2 × J :=
    { obj := fun x => (min x.2.1 x.1, x.2.2)
      map := fun g => (homOfLE (min_le_min (leOfHom g.2.1) (leOfHom g.1)), g.2.2)
      map_id := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
      map_comp := fun _ _ => Prod.ext (Subsingleton.elim _ _) rfl }
  have e₁ : lift (fst (nerve J ⊗ Δ[1]) Δ[1] ≫ fst (nerve J) Δ[1])
      (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap) ≫ prismMap J 1 =
        prismMap J 1 ▷ Δ[1] ≫ prismMap (Fin 2 × J) 1 ≫ nerveMap Ψ := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine CategoryTheory.Functor.hext (fun i => rfl) fun i i' g => heq_of_eq ?_
    exact Prod.ext (Subsingleton.elim _ _) rfl
  have e₂ : Ψ ⋙ transformationFunctor k =
      transformationFunctor (squareTransformation (𝟙 F) k (𝟙 F) k rfl) := by
    refine CategoryTheory.Functor.hext
      (fun ⟨c, b, i⟩ => by fin_cases c <;> fin_cases b <;> rfl) ?_
    rintro ⟨c, b, i⟩ ⟨c', b', i'⟩ ⟨g, g', f⟩
    have hle := leOfHom g
    have hle' := leOfHom g'
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    obtain rfl : g' = homOfLE hle' := Subsingleton.elim _ _
    fin_cases c <;> fin_cases c' <;> fin_cases b <;> fin_cases b' <;>
      first
      | exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
      | exact absurd (show (1 : Fin 2) ≤ 0 from hle') (by decide)
      | exact heq_of_eq (Category.id_comp _).symm
      | exact heq_of_eq rfl
      | exact heq_of_eq (congrArg (k.app _ ≫ ·) (Category.id_comp _).symm)
  rw [nerveHomotopy_eq_prismMap, ← Category.assoc, e₁, nerveSquare, nerveHomotopy_eq_prismMap,
    ← e₂, Category.assoc, Category.assoc]
  rfl

section Cube

variable {P P' Q : J ⥤ D} (k : P ⟶ Q) (e : P ⟶ P') (f m : P' ⟶ P) (hf : e ≫ f = 𝟙 P)
  (hm : e ≫ m = 𝟙 P) (hfm : f ≫ k = m ≫ k)

/-- The cube that splits `k` along `e`. -/
def splittingCube : ((nerve J ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D :=
  prismMap J 1 ▷ Δ[1] ▷ Δ[1] ≫
    nerveSquare (squareTransformation (𝟙 P) k (𝟙 P) k rfl)
      (squareTransformation m k f k hfm.symm)
      (squareTransformation (𝟙 P) m e (𝟙 P) ((Category.comp_id _).trans hm.symm))
      (squareTransformation k k (𝟙 P) (𝟙 Q) ((Category.comp_id k).trans (Category.id_comp k).symm))
      (by
        refine NatTrans.ext (funext fun ⟨b, j⟩ => ?_)
        fin_cases b
        · exact (Category.comp_id _).trans (congrArg (fun t => t.app j) hf).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The first end of the cube. -/
@[reassoc]
theorem ι₀_splittingCube :
    ι₀ ≫ splittingCube k e f m hf hm hfm = nerveSquare (𝟙 P) k (𝟙 P) k rfl := by
  rw [splittingCube, ι₀_comp_assoc, ι₀_nerveSquare]
  rfl

/-- The last end of the cube. -/
@[reassoc]
theorem ι₁_splittingCube :
    ι₁ ≫ splittingCube k e f m hf hm hfm = nerveSquare m k f k hfm.symm := by
  rw [splittingCube, ι₁_comp_assoc, ι₁_nerveSquare]
  rfl

/-- The face at the end of the second coordinate. -/
@[reassoc]
theorem one_splittingCube :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫
        splittingCube k e f m hf hm hfm =
      fst _ _ ≫ nerveHomotopy k := by
  rw [splittingCube, ← comp_whiskerRight_assoc,
    show lift (𝟙 (nerve J ⊗ Δ[1])) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        prismMap J 1 ▷ Δ[1] =
      prismMap J 1 ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), comp_whiskerRight_assoc,
    one_nerveSquare]
  exact nerveSquare_self k

/-- The face at the end of the first coordinate. -/
@[reassoc]
theorem fstOne_splittingCube :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ▷ Δ[1] ≫
        splittingCube k e f m hf hm hfm =
      fst _ _ ≫ nerveHomotopy k := by
  rw [splittingCube, ← comp_whiskerRight_assoc, ← comp_whiskerRight, lift_const_prismMap,
    nerveMap_whiskerRight_nerveSquare, ← nerveSquare_self k]
  refine nerveSquare_congr ?_ ?_ ?_ ?_ (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    fun _ => HEq.rfl
  all_goals exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _)

/-- The face at the start of the first coordinate. -/
@[reassoc]
theorem fstZero_splittingCube :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ▷ Δ[1] ≫
        splittingCube k e f m hf hm hfm =
      nerveSquare (𝟙 P) f e (𝟙 P) ((Category.comp_id _).trans hf.symm) := by
  rw [splittingCube, ← comp_whiskerRight_assoc, ← comp_whiskerRight, lift_const_prismMap,
    nerveMap_whiskerRight_nerveSquare]
  refine nerveSquare_congr ?_ ?_ ?_ ?_ (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    fun _ => HEq.rfl
  all_goals exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _)

end Cube

end InfinityCat
