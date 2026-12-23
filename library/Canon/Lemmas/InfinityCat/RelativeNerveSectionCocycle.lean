import Canon.InfinityCat.Cofinal
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.Tactic.Abel

/-!
# Two-cochains of sections of a relative nerve

Let `q` send the two-simplices of a diagram `F` naturally to a diagram of abelian groups so that
the alternating sum over the faces of a three-simplex is zero.  A section of the relative nerve of
`F` gives the two-cochain of its values on the pairs of composable arrows.  The cochains of two
sections joined by a homotopy differ by a coboundary, by the three prisms over a triangle.

## Main definitions

* `InfinityCat.RelativeNerve.faceValue`
* `InfinityCat.RelativeNerve.sectionVertex`, `InfinityCat.RelativeNerve.sectionValue`

## Main results

* `InfinityCat.RelativeNerve.exists_coboundary_of_π₀_eq`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {M : I ⥤ AddCommGrpCat.{v}}
  (q : ∀ i, (F.obj i) _⦋2⦌ → M.obj i)

/-- The value of a family over a cylinder on a triangle, at the last object of a chain. -/
def faceValue (φ : Family (fst (nerve I) (Δ[1] : SSet.{u})) F) {n : ℕ} (A : ComposableArrows I n)
    (θ : ⦋2⦌ ⟶ ⦋n⦌) (w : (Δ[1] : SSet.{u}) _⦋2⦌) : M.obj (A.obj (Fin.last n)) :=
  M.map (A.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last 2)))))
    (q _ (φ.val ⦋2⦌ ((nerve I).map θ.op A, w)))

variable (hq : ∀ {i j : I} (f : i ⟶ j) (x : (F.obj i) _⦋2⦌),
    q j ((F.map f).app _ x) = M.map f (q i x))
  (hd : ∀ (i : I) (x : (F.obj i) _⦋3⦌), q i ((F.obj i).δ 0 x) - q i ((F.obj i).δ 1 x) +
    q i ((F.obj i).δ 2 x) - q i ((F.obj i).δ 3 x) = 0)
  (φ : Family (fst (nerve I) (Δ[1] : SSet.{u})) F)

include hq hd in
/-- The alternating sum of the values on the faces of a prism is zero. -/
theorem sum_faceValue {n : ℕ} (A : ComposableArrows I n) (π : ⦋3⦌ ⟶ ⦋n⦌)
    (w : (Δ[1] : SSet.{u}) _⦋3⦌) :
    faceValue q φ A (SimplexCategory.δ 0 ≫ π) ((Δ[1] : SSet.{u}).δ 0 w) -
        faceValue q φ A (SimplexCategory.δ 1 ≫ π) ((Δ[1] : SSet.{u}).δ 1 w) +
        faceValue q φ A (SimplexCategory.δ 2 ≫ π) ((Δ[1] : SSet.{u}).δ 2 w) -
        faceValue q φ A (SimplexCategory.δ 3 ≫ π) ((Δ[1] : SSet.{u}).δ 3 w) = 0 := by
  let P : (nerve I ⊗ Δ[1] : SSet.{u}) _⦋3⦌ := ((nerve I).map π.op A, w)
  let h := M.map (A.map (homOfLE (Fin.le_last (π.toOrderHom (Fin.last 3)))))
  have e : ∀ j : Fin 4, faceValue q φ A (SimplexCategory.δ j ≫ π) ((Δ[1] : SSet.{u}).δ j w) =
      h (q _ ((F.obj _).δ j (φ.val ⦋3⦌ P))) := fun j => by
    refine Eq.trans ?_ (congrArg h ((hq _ _).symm.trans
      (congrArg (q _) (φ.compat (SimplexCategory.δ j) P))))
    have hc : A.map (homOfLE (Fin.le_last
        ((SimplexCategory.δ j ≫ π).toOrderHom (Fin.last 2)))) =
        lastTransition (fst (nerve I) (Δ[1] : SSet.{u})) (SimplexCategory.δ j) P ≫
          A.map (homOfLE (Fin.le_last (π.toOrderHom (Fin.last 3)))) := by
      refine Eq.trans ?_ (congrArg (· ≫ _) (Category.id_comp _)).symm
      exact (congrArg A.map (Subsingleton.elim _ _)).trans (A.map_comp _ _)
    refine (congrArg (fun f => M.map f (q _ (φ.val ⦋2⦌
      ((nerve I ⊗ Δ[1] : SSet.{u}).δ j P)))) hc).trans ?_
    exact ConcreteCategory.congr_hom (M.map_comp _ _) _
  rw [e, e, e, e, ← map_sub, ← map_add, ← map_sub]
  exact (congrArg (fun x => h x) (hd _ _)).trans (map_zero h.hom)

/-- The values along an edge of a chain are those of the edge, pushed to the last object. -/
theorem faceValue_comp {n : ℕ} (A : ComposableArrows I n) {m : ℕ} (η : ⦋m⦌ ⟶ ⦋n⦌)
    (θ : ⦋2⦌ ⟶ ⦋m⦌) (w : (Δ[1] : SSet.{u}) _⦋2⦌) :
    faceValue q φ A (θ ≫ η) w = M.map (A.map (homOfLE (Fin.le_last (η.toOrderHom (Fin.last m)))))
      (faceValue q φ ((nerve I).map η.op A) θ w) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (M.map_comp _ _) _)
  exact congrArg (fun f => M.map f (q _ (φ.val ⦋2⦌ ((nerve I).map (θ ≫ η).op A, w))))
    ((congrArg A.map (Subsingleton.elim _ _)).trans (A.map_comp _ _))

/-- Values at equal chains. -/
theorem faceValue_congr {n : ℕ} {A B : ComposableArrows I n} (h : A = B) (θ : ⦋2⦌ ⟶ ⦋n⦌)
    (w : (Δ[1] : SSet.{u}) _⦋2⦌) {z : I} (f : A.obj (Fin.last n) ⟶ z)
    (g : B.obj (Fin.last n) ⟶ z) (hfg : eqToHom (by rw [h]) ≫ g = f) :
    M.map f (faceValue q φ A θ w) = M.map g (faceValue q φ B θ w) := by
  subst h
  rw [← hfg, eqToHom_refl, Category.id_comp]

/-- The arrow cochain bounding the difference of the ends. -/
def arrowValue {x y : I} (f : x ⟶ y) : M.obj y :=
  faceValue q φ (ComposableArrows.mk₁ f) (SimplexCategory.σ (0 : Fin 2))
      (stdSimplex.objMk₁ (1 : Fin 4)) -
    faceValue q φ (ComposableArrows.mk₁ f) (SimplexCategory.σ (1 : Fin 2))
      (stdSimplex.objMk₁ (2 : Fin 4))

include hq hd in
/-- **Homotopic families give cohomologous cochains.** -/
theorem faceValue_sub_eq {x y z : I} (f : x ⟶ y) (g : y ⟶ z) :
    faceValue q φ (ComposableArrows.mk₂ f g) (𝟙 _) (stdSimplex.objMk₁ (0 : Fin 4)) -
        faceValue q φ (ComposableArrows.mk₂ f g) (𝟙 _) (stdSimplex.objMk₁ (3 : Fin 4)) =
      M.map g (arrowValue q φ f) - arrowValue q φ (f ≫ g) + arrowValue q φ g := by
  let A := ComposableArrows.mk₂ f g
  let V : (⦋2⦌ ⟶ ⦋2⦌) → (Δ[1] : SSet.{u}) _⦋2⦌ → M.obj z := fun θ w => faceValue q φ A θ w
  have w01 : ∀ (θ : ⦋2⦌ ⟶ ⦋1⦌) w, V (θ ≫ SimplexCategory.δ 2) w =
      M.map g (faceValue q φ (ComposableArrows.mk₁ f) θ w) := fun θ w => by
    refine (faceValue_comp q φ A (SimplexCategory.δ 2) θ w).trans
      (faceValue_congr q φ (A := (nerve I).map (SimplexCategory.δ 2).op A)
        (B := ComposableArrows.mk₁ f) (ComposableArrows.ext₁ rfl rfl
          (((Category.id_comp _).trans (Category.comp_id _)).symm)) θ w _ g
        ?_)
    exact Category.id_comp g
  have w02 : ∀ (θ : ⦋2⦌ ⟶ ⦋1⦌) w, V (θ ≫ SimplexCategory.δ 1) w =
      faceValue q φ (ComposableArrows.mk₁ (f ≫ g)) θ w := fun θ w => by
    refine (faceValue_comp q φ A (SimplexCategory.δ 1) θ w).trans
      ((faceValue_congr q φ (A := (nerve I).map (SimplexCategory.δ 1).op A)
        (B := ComposableArrows.mk₁ (f ≫ g)) (ComposableArrows.ext₁ rfl rfl
          (((Category.id_comp _).trans (Category.comp_id _)).symm)) θ w _
        (𝟙 z) ?_).trans (ConcreteCategory.congr_hom (M.map_id z) _))
    exact (Category.id_comp _).trans
      ((congrArg A.map (Subsingleton.elim (homOfLE (Fin.le_last _)) (𝟙 (Fin.last 2)))).trans
        (A.map_id _)).symm
  have w12 : ∀ (θ : ⦋2⦌ ⟶ ⦋1⦌) w, V (θ ≫ SimplexCategory.δ 0) w =
      faceValue q φ (ComposableArrows.mk₁ g) θ w := fun θ w => by
    refine (faceValue_comp q φ A (SimplexCategory.δ 0) θ w).trans
      ((faceValue_congr q φ (A := (nerve I).map (SimplexCategory.δ 0).op A)
        (B := ComposableArrows.mk₁ g) (ComposableArrows.ext₁ rfl rfl
          (((Category.id_comp _).trans (Category.comp_id _)).symm)) θ w _
        (𝟙 z) ?_).trans (ConcreteCategory.congr_hom (M.map_id z) _))
    exact (Category.id_comp _).trans
      ((congrArg A.map (Subsingleton.elim (homOfLE (Fin.le_last _)) (𝟙 (Fin.last 2)))).trans
        (A.map_id _)).symm
  -- the three prisms
  have key : ∀ (π : ⦋3⦌ ⟶ ⦋2⦌) (l : Fin 5) (θ₀ θ₁ θ₂ θ₃ : ⦋2⦌ ⟶ ⦋2⦌) (l₀ l₁ l₂ l₃ : Fin 4),
      SimplexCategory.δ 0 ≫ π = θ₀ → SimplexCategory.δ 1 ≫ π = θ₁ →
      SimplexCategory.δ 2 ≫ π = θ₂ → SimplexCategory.δ 3 ≫ π = θ₃ →
      (Δ[1] : SSet.{u}).δ 0 (stdSimplex.objMk₁ l) = stdSimplex.objMk₁ l₀ →
      (Δ[1] : SSet.{u}).δ 1 (stdSimplex.objMk₁ l) = stdSimplex.objMk₁ l₁ →
      (Δ[1] : SSet.{u}).δ 2 (stdSimplex.objMk₁ l) = stdSimplex.objMk₁ l₂ →
      (Δ[1] : SSet.{u}).δ 3 (stdSimplex.objMk₁ l) = stdSimplex.objMk₁ l₃ →
      V θ₀ (stdSimplex.objMk₁ l₀) - V θ₁ (stdSimplex.objMk₁ l₁) +
        V θ₂ (stdSimplex.objMk₁ l₂) -
        V θ₃ (stdSimplex.objMk₁ l₃) = 0 := by
    intro π l θ₀ θ₁ θ₂ θ₃ l₀ l₁ l₂ l₃ h₀ h₁ h₂ h₃ e₀ e₁ e₂ e₃
    subst h₀ h₁ h₂ h₃
    rw [← e₀, ← e₁, ← e₂, ← e₃]
    exact sum_faceValue q hq hd φ A π _
  have p₀ := key (SimplexCategory.σ 0) 1 (𝟙 _) (𝟙 _)
    (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) (SimplexCategory.σ 0 ≫ SimplexCategory.δ 2)
    0 1 1 1 (by decide) (by decide) (by decide) (by decide) (by simp [stdSimplex.δ_objMk₁_of_lt])
    (by decide) (by decide) (by decide)
  have p₁ := key (SimplexCategory.σ 1) 2 (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) (𝟙 _)
    (𝟙 _) (SimplexCategory.σ 1 ≫ SimplexCategory.δ 2)
    1 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have p₂ := key (SimplexCategory.σ 2) 3 (SimplexCategory.σ 1 ≫ SimplexCategory.δ 0)
    (SimplexCategory.σ 1 ≫ SimplexCategory.δ 1) (𝟙 _) (𝟙 _)
    2 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [w02, w01] at p₀
  rw [w12, w01] at p₁
  rw [w12, w02] at p₂
  have alg : ∀ {N : Type v} [AddCommGroup N] {c₁ c₀ U V' Af Bf Afg Bfg Ag Bg : N},
      c₁ - U + Afg - Af = 0 → Ag - U + V' - Bf = 0 → Bg - Bfg + V' - c₀ = 0 →
      c₁ - c₀ = (Af - Bf) - (Afg - Bfg) + (Ag - Bg) := by
    intro N _ c₁ c₀ U V' Af Bf Afg Bfg Ag Bg h₀ h₁ h₂
    have h := congrArg₂ (· + ·) (congrArg₂ (· - ·) h₀ h₁) h₂
    simp only [sub_zero, add_zero] at h
    rw [← sub_eq_zero, ← h]
    abel
  exact (alg p₀ p₁ p₂).trans (congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (map_sub (M.map g).hom _ _).symm rfl) rfl)

/-- The vertex of the sections given by a family over the nerve. -/
def sectionVertex (σ : Family (𝟙 (nerve I)) F) :
    (mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj F)) _⦋0⦌ :=
  ⟨fst (nerve I) (stdSimplex.obj ⦋0⦌) ≫ σ.toHom,
    by rw [Category.assoc, Family.toHom_proj]⟩

/-- The two-cochain of the values of a section on the pairs of composable arrows. -/
def sectionValue (σ : Family (𝟙 (nerve I)) F) {x y z : I} (f : x ⟶ y) (g : y ⟶ z) : M.obj z :=
  q z (σ.val ⦋2⦌ (ComposableArrows.mk₂ f g))

include hq hd in
/-- **Sections in one component give cohomologous cochains.** -/
theorem exists_coboundary_of_π₀_eq
    [SSet.KanComplex (mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj F))]
    (σ τ : Family (𝟙 (nerve I)) F)
    (h : SSet.π₀.mk (sectionVertex σ) = SSet.π₀.mk (sectionVertex τ)) :
    ∃ t : ∀ ⦃x y : I⦄, (x ⟶ y) → M.obj y, ∀ ⦃x y z : I⦄ (f : x ⟶ y) (g : y ⟶ z),
      sectionValue q τ f g - sectionValue q σ f g =
        M.map g (t f) - t (f ≫ g) + t g := by
  obtain ⟨E⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  let K := fst (nerve I) (Δ[1] : SSet.{u})
  have hE : E.edge.1 ≫ Export.relativeNerve.proj F = K := E.edge.2.trans (Category.comp_id _)
  let φ : Family K F := Family.ofHom E.edge.1 hE
  have key : ∀ (ρ : Family (𝟙 (nerve I)) F) (i : Fin 2) (w : (Δ[1] : SSet.{u}) _⦋2⦌),
      (nerve I ◁ stdSimplex.map (SimplexCategory.δ i)) ≫ E.edge.1 =
        fst (nerve I) (stdSimplex.obj ⦋0⦌) ≫ ρ.toHom →
      ∀ (w₀ : (Δ[0] : SSet.{u}) _⦋2⦌), w = (stdSimplex.map (SimplexCategory.δ i)).app _ w₀ →
      ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z),
        faceValue q φ (ComposableArrows.mk₂ f g) (𝟙 _) w = sectionValue q ρ f g := by
    intro ρ i w hρ w₀ hw x y z f g
    subst hw
    have hv : φ.val ⦋2⦌ (ComposableArrows.mk₂ f g,
        (stdSimplex.map (SimplexCategory.δ i)).app _ w₀) =
          ρ.val ⦋2⦌ (ComposableArrows.mk₂ f g) := by
      have h₁ := Family.ofHom_comp E.edge.1 hE (nerve I ◁ stdSimplex.map (SimplexCategory.δ i)) ⦋2⦌
        (ComposableArrows.mk₂ f g, w₀)
      refine h₁.symm.trans ?_
      simp only [hρ]
      refine (Family.ofHom_comp ρ.toHom ρ.toHom_proj (fst (nerve I) (stdSimplex.obj ⦋0⦌)) ⦋2⦌
        (ComposableArrows.mk₂ f g, w₀)).trans ?_
      rw [Family.ofHom_toHom]
      rfl
    refine (congrArg₂ (fun (e : _ ⟶ _) v => M.map e (q z v))
      ((congrArg (ComposableArrows.mk₂ f g).map (Subsingleton.elim _ _)).trans
        ((ComposableArrows.mk₂ f g).map_id (Fin.last 2))) hv).trans ?_
    exact ConcreteCategory.congr_hom (M.map_id z) _
  refine ⟨fun x y f => arrowValue q φ f, fun x y z f g => ?_⟩
  rw [← key σ 1 (stdSimplex.objMk₁ 3) (congrArg Subtype.val E.src_eq)
      (stdSimplex.const 0 0 _) ?_ f g,
    ← key τ 0 (stdSimplex.objMk₁ 0) (congrArg Subtype.val E.tgt_eq)
      (stdSimplex.const 0 0 _) ?_ f g]
  · exact faceValue_sub_eq q hq hd φ f g
  · ext j : 1
    fin_cases j <;> rfl
  · ext j : 1
    fin_cases j <;> rfl

end InfinityCat.RelativeNerve

end
