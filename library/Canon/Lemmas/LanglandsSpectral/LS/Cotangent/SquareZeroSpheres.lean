import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteValues
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.NormalisedCycles
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SphereClasses

/-!
# Spheres in a square-zero extension without homology in low degrees

If the normalised chains of a simplicial module `M` are exact in degree one, every map from the
boundary of a triangle to `K ⊕ M` extends to the triangle, so the classes of maps from the circle
are determined by their value at the base point; if they are exact in degree zero, the components
of `K ⊕ M` are the elements of `K`.

## Main results

* `LanglandsSpectral.injectiveSphereClasses_squareZero`
* `LanglandsSpectral.injective_mapπ₀_augmentation`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat DerivedGeometry
open DerivedGeometry.animatedAlgebras (sphere basePoint)

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable {k : Type u} [CommRing k]

/-- In a simplicial algebra where loops at zero bound, three edges forming the boundary of a
triangle are the faces of one. -/
theorem exists_triangle_of_loops (B : SimplicialObject (CommAlgCat.{u} k))
    (hB : ∀ g : B _⦋1⦌, (B.δ 0).hom g = 0 → (B.δ 1).hom g = 0 →
      ∃ c : B _⦋2⦌, (B.δ 0).hom c = g ∧ (B.δ 1).hom c = 0 ∧ (B.δ 2).hom c = 0)
    (e₀ e₁ e₂ : B _⦋1⦌) (h₀₁ : (B.δ 0).hom e₁ = (B.δ 0).hom e₀)
    (h₀₂ : (B.δ 0).hom e₂ = (B.δ 1).hom e₀) (h₁₂ : (B.δ 1).hom e₂ = (B.δ 1).hom e₁) :
    ∃ c : B _⦋2⦌, (B.δ 0).hom c = e₀ ∧ (B.δ 1).hom c = e₁ ∧ (B.δ 2).hom c = e₂ := by
  have hσ : ∀ {n : ℕ} (j : Fin (n + 1)) (x : B _⦋n⦌),
      (B.δ j.castSucc).hom ((B.σ j).hom x) = x ∧ (B.δ j.succ).hom ((B.σ j).hom x) = x :=
    fun j x => ⟨congr($(B.δ_comp_σ_self (i := j)) x), congr($(B.δ_comp_σ_succ (i := j)) x)⟩
  have hlt : ∀ x : B _⦋1⦌, (B.δ 0).hom ((B.σ 1).hom x) = (B.σ 0).hom ((B.δ 0).hom x) := fun x =>
    congr($(B.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) x)
  have hgt : ∀ x : B _⦋1⦌, (B.δ 2).hom ((B.σ 0).hom x) = (B.σ 0).hom ((B.δ 1).hom x) := fun x =>
    congr($(B.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) x)
  let d := (B.σ 0).hom ((B.δ 1).hom e₀)
  have hd₀ : (B.δ 0).hom d = (B.δ 1).hom e₀ := (hσ 0 _).1
  have hd₁ : (B.δ 1).hom d = (B.δ 1).hom e₀ := (hσ 0 _).2
  let g := e₁ - e₂ - e₀ + d
  obtain ⟨c, hc₀, hc₁, hc₂⟩ := hB g
    (by simp only [g, map_add, map_sub, hd₀, h₀₁, h₀₂]; ring)
    (by simp only [g, map_add, map_sub, hd₁, h₁₂]; ring)
  have hg : (B.δ 1).hom g = 0 := by simp only [g, map_add, map_sub, hd₁, h₁₂]; ring
  have t₁ : (B.δ 2).hom ((B.σ 1).hom e₂) = e₂ := (hσ 1 _).2
  have t₂ : (B.δ 1).hom ((B.σ 1).hom e₂) = e₂ := (hσ 1 _).1
  have t₃ : ∀ x : B _⦋1⦌, (B.δ 0).hom ((B.σ 0).hom x) = x := fun x => (hσ 0 x).1
  have t₄ : ∀ x : B _⦋1⦌, (B.δ 1).hom ((B.σ 0).hom x) = x := fun x => (hσ 0 x).2
  refine ⟨(B.σ 1).hom e₂ + (B.σ 0).hom e₀ - (B.σ 0).hom d + ((B.σ 0).hom g - c), ?_, ?_, ?_⟩
  · simp only [map_add, map_sub, hlt, t₃, hc₀, h₀₂, d]
    ring
  · simp only [map_add, map_sub, t₂, t₄, hc₁, g]
    ring
  · simp only [map_add, map_sub, t₁, hgt, hc₂, hd₁, hg, map_zero, d] at hd₁ ⊢
    ring

/-- The space at one variable of a simplicial algebra. -/
abbrev oneVariableSpace (B : SimplicialObject (CommAlgCat.{u} k)) : SSet.{u} :=
  (tupleSpace B 1).obj

/-- Where loops at zero bound, maps from the boundary of a triangle extend. -/
theorem exists_extension_boundary_two (B : SimplicialObject (CommAlgCat.{u} k))
    (hB : ∀ g : B _⦋1⦌, (B.δ 0).hom g = 0 → (B.δ 1).hom g = 0 →
      ∃ c : B _⦋2⦌, (B.δ 0).hom c = g ∧ (B.δ 1).hom c = 0 ∧ (B.δ 2).hom c = 0)
    (f : (∂Δ[2] : SSet.{u}) ⟶ oneVariableSpace B) :
    ∃ F : Δ[2] ⟶ oneVariableSpace B, (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ F = f := by
  let e : Fin 3 → (oneVariableSpace B) _⦋1⦌ := fun i => SSet.yonedaEquiv (boundary.ι i ≫ f)
  have he : ∀ {i j : Fin 2}, i ≤ j → (oneVariableSpace B).δ i (e j.succ) =
      (oneVariableSpace B).δ j (e i.castSucc) := by
    intro i j hij
    have h : SSet.stdSimplex.δ i ≫ boundary.ι.{u} j.succ =
        SSet.stdSimplex.δ j ≫ boundary.ι.{u} i.castSucc := by
      rw [← cancel_mono (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι, Category.assoc, Category.assoc,
        boundary.ι_ι, boundary.ι_ι]
      exact CosimplicialObject.δ_comp_δ _ hij
    simp only [e, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv (congrArg (· ≫ f) h)
  obtain ⟨c, hc₀, hc₁, hc₂⟩ := exists_triangle_of_loops B hB ((show Fin 1 → _ from e 0) 0)
    ((show Fin 1 → _ from e 1) 0) ((show Fin 1 → _ from e 2) 0)
    (congrFun (he (i := 0) (j := 0) le_rfl) 0)
    (congrFun (he (i := 0) (j := 1) (by decide)) 0)
    (congrFun (he (i := 1) (j := 1) le_rfl) 0)
  refine ⟨SSet.yonedaEquiv.symm (fun _ => c : Fin 1 → B _⦋2⦌), boundary.hom_ext fun i => ?_⟩
  rw [boundary.ι_ι_assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
  refine (congrArg ((oneVariableSpace B).δ i) (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
  funext l
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  fin_cases i
  exacts [hc₀, hc₁, hc₂]

/-- Classes of maps from a boundary that all extend to the simplex are determined by their value
at the first vertex. -/
theorem injective_evaluateClass_of_extends (n : ℕ) {X : SSet.{u}}
    (hX : ∀ f : sphere.{u} n ⟶ X, ∃ F : Δ[n + 1] ⟶ X,
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ F = f) :
    Function.Injective (evaluateClass (basePoint.{u} n) (X := X)) := by
  refine Function.LeftInverse.injective (g := constantClass (sphere.{u} n)) fun c => ?_
  obtain ⟨f, rfl⟩ := classOf_surjective _ c
  obtain ⟨F, rfl⟩ := hX f
  let i := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  let H : sphere.{u} n ⊗ Δ[1] ⟶ X :=
    (i ▷ Δ[1]) ≫ (β_ _ _).hom ≫ InfinityCat.contraction (n + 1) ≫ F
  rw [evaluateClass_classOf]
  refine classOf_eq_of_homotopy (sphere.{u} n)
    ({ h := H, h₀ := ?_, h₁ := ?_, rel := ?_ } : SSet.Homotopy (SSet.const _) (i ≫ F))
  · ext d z
    change F.app d ((InfinityCat.contraction (n + 1)).app d _) = _
    refine Eq.trans ?_ (NatTrans.naturality_apply (i ≫ F) (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (basePoint.{u} n))
    refine congrArg (F.app d) (InfinityCat.asOrderHom_injective fun l => ?_)
    rfl
  · ext d z
    change F.app d ((InfinityCat.contraction (n + 1)).app d _) = F.app d _
    refine congrArg (F.app d) (InfinityCat.asOrderHom_injective fun l => ?_)
    rfl
  · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩
    exact hx.elim

variable {K : CommAlgCat.{u} k} (M : SimplicialObject (ModuleCat.{u} K))

/-- The square-zero extension by a simplicial module. -/
abbrev simplicialSquareZero : SimplicialObject (CommAlgCat.{u} k) :=
  M ⋙ squareZeroOfModule K

/-- **Loops at zero bound in `K ⊕ M`** where the chains of `M` are exact in degree one. -/
theorem loops_bound_squareZero (hM : ((normalisedChains K).obj M).ExactAt 1)
    (g : (simplicialSquareZero M) _⦋1⦌) (h₀ : ((simplicialSquareZero M).δ 0).hom g = 0)
    (h₁ : ((simplicialSquareZero M).δ 1).hom g = 0) :
    ∃ c : (simplicialSquareZero M) _⦋2⦌, ((simplicialSquareZero M).δ 0).hom c = g ∧
      ((simplicialSquareZero M).δ 1).hom c = 0 ∧ ((simplicialSquareZero M).δ 2).hom c = 0 := by
  have hfst : ∀ {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) (x : (simplicialSquareZero M).obj i),
      TrivSqZeroExt.fst (((simplicialSquareZero M).map θ).hom x) = TrivSqZeroExt.fst x :=
    fun θ x => TrivSqZeroExt.fst_map _ x
  have hsnd : ∀ {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) (x : (simplicialSquareZero M).obj i),
      TrivSqZeroExt.snd (((simplicialSquareZero M).map θ).hom x) =
        (M.map θ).hom (TrivSqZeroExt.snd x) :=
    fun θ x => TrivSqZeroExt.snd_map _ x
  obtain ⟨c, hc₀, hc₁, hc₂⟩ := exists_filler_of_exactAt_one M hM (TrivSqZeroExt.snd g)
    ((hsnd _ g).symm.trans ((congrArg TrivSqZeroExt.snd h₀).trans TrivSqZeroExt.snd_zero))
    ((hsnd _ g).symm.trans ((congrArg TrivSqZeroExt.snd h₁).trans TrivSqZeroExt.snd_zero))
  refine ⟨TrivSqZeroExt.inr c, TrivSqZeroExt.ext ?_ ?_, TrivSqZeroExt.ext ?_ ?_,
    TrivSqZeroExt.ext ?_ ?_⟩
  · exact (hfst _ _).trans ((congrArg TrivSqZeroExt.fst h₀).symm.trans (hfst _ g))
  · exact (hsnd _ _).trans hc₀
  · exact hfst _ _
  · exact (hsnd _ _).trans (hc₁.trans TrivSqZeroExt.snd_zero.symm)
  · exact hfst _ _
  · exact (hsnd _ _).trans (hc₂.trans TrivSqZeroExt.snd_zero.symm)

/-- **Classes of maps from the circle to `K ⊕ M`** are determined by their value at the base
point, where the chains of `M` are exact in degree one. -/
theorem injectiveSphereClasses_squareZero (hM : ((normalisedChains K).obj M).ExactAt 1) :
    InjectiveSphereClasses 1 ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (simplicialSquareZero M))) (0 : Fin 1) := by
  rw [← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
  unfold InjectiveSphereClasses
  erw [kanObj_diagrams (m := op ⦋0⦌)]
  exact injective_evaluateClass_of_extends 1
    (exists_extension_boundary_two _ (loops_bound_squareZero M hM))

/-- **The components of `K ⊕ M`** are those of `K` where the chains of `M` are exact in degree
zero. -/
theorem injective_mapπ₀_augmentation (hM : ((normalisedChains K).obj M).ExactAt 0) :
    Function.Injective (mapπ₀ (((simplicialPoints k).map ((simplicialAugmentation K).app M)).app
      (op ⟨1⟩)).hom) := by
  intro a b h
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  have hc : TrivSqZeroExt.fst ((show Fin 1 → (simplicialSquareZero M) _⦋0⦌ from x) 0) =
      TrivSqZeroExt.fst ((show Fin 1 → (simplicialSquareZero M) _⦋0⦌ from y) 0) := by
    let π : π₀ (((simplicialPoints k).obj (constantSimplicialAlgebra K)).obj (op ⟨1⟩)).obj →
        K := π₀.lift (fun v => (show Fin 1 → K from v) 0) fun u v e =>
      (congrArg (fun w : Fin 1 → K => w 0) e.src_eq).symm.trans
        (congrArg (fun w : Fin 1 → K => w 0) e.tgt_eq)
    exact congrArg π h
  have key : ∀ z : (simplicialSquareZero M) _⦋0⦌,
      π₀.mk (X := (((simplicialPoints k).obj (simplicialSquareZero M)).obj (op ⟨1⟩)).obj)
        (fun _ => z : Fin 1 → (simplicialSquareZero M) _⦋0⦌) =
      π₀.mk (fun _ => TrivSqZeroExt.inl (TrivSqZeroExt.fst z) :
        Fin 1 → (simplicialSquareZero M) _⦋0⦌) := fun z => by
    obtain ⟨c, hc₀, hc₁⟩ := exists_filler_of_exactAt_zero M hM (TrivSqZeroExt.snd z)
    let e : (simplicialSquareZero M) _⦋1⦌ :=
      TrivSqZeroExt.inl (TrivSqZeroExt.fst z) + TrivSqZeroExt.inr c
    have hef : TrivSqZeroExt.fst e = TrivSqZeroExt.fst z := (TrivSqZeroExt.fst_add _ _).trans
      ((congrArg₂ (· + ·) (TrivSqZeroExt.fst_inl _ _) (TrivSqZeroExt.fst_inr _ _)).trans
        (add_zero _))
    have hes : TrivSqZeroExt.snd e = c := (TrivSqZeroExt.snd_add _ _).trans
      ((congrArg₂ (· + ·) (TrivSqZeroExt.snd_inl _ _) (TrivSqZeroExt.snd_inr _ _)).trans
        (zero_add _))
    refine (π₀.sound (SSet.Edge.mk (fun _ => e : Fin 1 → (simplicialSquareZero M) _⦋1⦌)
      (funext fun _ => ?_) (funext fun _ => ?_))).symm
    · exact TrivSqZeroExt.ext ((TrivSqZeroExt.fst_map _ e).trans hef)
        ((TrivSqZeroExt.snd_map _ e).trans ((congrArg (M.δ 1).hom hes).trans
          (hc₁.trans (TrivSqZeroExt.snd_inl _ _).symm)))
    · exact TrivSqZeroExt.ext ((TrivSqZeroExt.fst_map _ e).trans hef)
        ((TrivSqZeroExt.snd_map _ e).trans ((congrArg (M.δ 0).hom hes).trans hc₀))
  have hx : ∀ w : Fin 1 → (simplicialSquareZero M) _⦋0⦌, w = fun _ => w 0 := fun w =>
    funext fun i => congrArg w (Subsingleton.elim i 0)
  refine ((congrArg π₀.mk (hx x)).trans (key _)).trans (Eq.trans ?_
    ((congrArg π₀.mk (hx y)).trans (key _)).symm)
  exact congrArg π₀.mk (funext fun _ => congrArg TrivSqZeroExt.inl hc)

end LanglandsSpectral

end
