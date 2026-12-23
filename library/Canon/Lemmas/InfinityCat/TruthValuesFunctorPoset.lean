/-
Simplicial sets of maps to the truth values are partial orders.
-/
import Canon.Lemmas.InfinityCat.TruthValuesValuation
import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Simplicial sets of maps to the truth values are partial orders

A simplex of maps from `K` to families of propositions over a fixed map `p : K ⟶ N(Fin_*)` is
a chain of valuations of the members of the vertices of `K`.  So a map into a full part `T` of
that simplicial set is determined by its values at vertices, pointwise inequalities give chains
of maps, and two maps with the two inequalities of a Galois connection are adjoint.

## Main results

* `InfinityCat.PropFam.hom_ext_valAt`, `InfinityCat.PropFam.exists_chain`.
* `InfinityCat.PropFam.exists_adjunction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.PropFam

variable {K : SSet.{u}} (p : K ⟶ NFin.{u})

/-- The maps from `K` to families of propositions over `p`. -/
abbrev overMaps : ((ihom K).obj (nerve PropFam.{u})).Subcomplex :=
  fibre ((ihom K).map proj) (homVertexEquiv K NFin.{u} p)

/-- The valuation of a vertex of the simplicial set of maps. -/
def valAt (A : ((ihom K).obj (nerve PropFam.{u})) _⦋0⦌) (x : K _⦋0⦌) (a : ℕ) : Prop :=
  valOf ((homVertexEquiv K (nerve PropFam.{u})).symm A) x a

variable {p}

/-- The map of two variables of a constant map. -/
theorem uncurry_const_homVertexEquiv {Y : SSet.{u}} (F : K ⟶ NFin.{u}) :
    MonoidalClosed.uncurry (SSet.const (X := Y) (homVertexEquiv K NFin.{u} F)) = fst K Y ≫ F := by
  have h : homVertexEquiv K NFin.{u} F =
      yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ F)) := by
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have h' : SSet.const (X := Y) (homVertexEquiv K NFin.{u} F) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ MonoidalClosed.curry (fst K Δ[0] ≫ F) := by
    rw [h]
    ext d y
    refine ((NatTrans.naturality_apply (MonoidalClosed.curry (fst K Δ[0] ≫ F)) _ _).symm.trans ?_)
    exact congrArg (ConcreteCategory.hom ((MonoidalClosed.curry (fst K Δ[0] ≫ F)).app d))
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))
  rw [h', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_fst_assoc]

/-- A map into the maps over `p`, as a map of two variables, is over `p`. -/
theorem uncurry_comp_proj {Y : SSet.{u}} (Φ : Y ⟶ (ihom K).obj (nerve PropFam.{u}))
    (h : Subcomplex.range Φ ≤ overMaps p) :
    MonoidalClosed.uncurry Φ ≫ proj = fst K Y ≫ p := by
  rw [← MonoidalClosed.uncurry_natural_right, ← uncurry_const_homVertexEquiv]
  refine congrArg MonoidalClosed.uncurry ?_
  ext d y
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (h _ ⟨y, rfl⟩)
  refine hθ.symm.trans ?_
  exact congrArg (fun ψ : d.unop ⟶ ⦋0⦌ => ((ihom K).obj NFin.{u}).map ψ.op _)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)))

/-- A map whose map of two variables is over `p` maps into the maps over `p`. -/
theorem range_le_overMaps {Y : SSet.{u}} (Φ : Y ⟶ (ihom K).obj (nerve PropFam.{u}))
    (h : MonoidalClosed.uncurry Φ ≫ proj = fst K Y ≫ p) :
    Subcomplex.range Φ ≤ overMaps p := by
  refine range_le_fibre _ _ _ (MonoidalClosed.uncurry_injective ?_)
  rw [MonoidalClosed.uncurry_natural_right, h, uncurry_const_homVertexEquiv]

/-- The valuation at a value of a map, read in the map of two variables. -/
theorem valAt_app {Y : SSet.{u}} (Φ : Y ⟶ (ihom K).obj (nerve PropFam.{u})) (y : Y _⦋0⦌)
    (x : K _⦋0⦌) (a : ℕ) :
    valAt (Φ.app _ y) x a ↔ valOf (MonoidalClosed.uncurry Φ) (x, y) a := by
  unfold valAt
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  refine iff_of_eq ?_
  have hy : (SSet.const (X := K) y).app (op ⦋0⦌) x = y :=
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => Y.map θ.op y) (Subsingleton.elim _ (𝟙 _))).trans
      (Functor.map_id_apply Y _ y)
  exact congrArg (fun w => valOf (MonoidalClosed.uncurry Φ) (x, w) a) hy

/-- A map over `p` is a vertex of the maps over `p`, and conversely. -/
theorem vertex_mem_overMaps_iff (F : K ⟶ nerve PropFam.{u}) :
    homVertexEquiv K (nerve PropFam.{u}) F ∈ (overMaps p).obj (op ⦋0⦌) ↔ F ≫ proj = p := by
  rw [vertex_mem_fibre_iff]
  exact (homVertexEquiv K NFin.{u}).injective.eq_iff (a := F ≫ proj) (b := p)

theorem symm_comp_proj {A : ((ihom K).obj (nerve PropFam.{u})) _⦋0⦌}
    (hA : A ∈ (overMaps p).obj (op ⦋0⦌)) :
    (homVertexEquiv K (nerve PropFam.{u})).symm A ≫ proj = p := by
  rw [← (homVertexEquiv K (nerve PropFam.{u})).apply_symm_apply A] at hA
  exact (vertex_mem_overMaps_iff _).1 hA

/-- A vertex over `p` is its valuation. -/
theorem vertex_ext_valAt {A A' : ((ihom K).obj (nerve PropFam.{u})) _⦋0⦌}
    (hA : A ∈ (overMaps p).obj (op ⦋0⦌)) (hA' : A' ∈ (overMaps p).obj (op ⦋0⦌))
    (h : ∀ x a, valAt A x a ↔ valAt A' x a) : A = A' :=
  (homVertexEquiv K (nerve PropFam.{u})).symm.injective
    (hom_ext_valOf ((symm_comp_proj hA).trans (symm_comp_proj hA').symm) h)

/-- The valuation along an edge of maps over `p`. -/
theorem valAt_mono {Y : SSet.{u}} (Φ : Y ⟶ (ihom K).obj (nerve PropFam.{u}))
    (h : Subcomplex.range Φ ≤ overMaps p) (e : (K ⊗ Y) _⦋1⦌) (a c : ℕ)
    (hac : Sends (p.app _ e.1) 0 1 a c) (hm : valAt (Φ.app _ (Y.δ 1 e.2)) (K.δ 1 e.1) a) :
    valAt (Φ.app _ (Y.δ 0 e.2)) (K.δ 0 e.1) c :=
  (valAt_app Φ _ _ c).2 ((isMonotoneValuation_valOf (π := fst K Y ≫ p) (MonoidalClosed.uncurry Φ)
    (uncurry_comp_proj Φ h)) e a c hac ((valAt_app Φ _ _ a).1 hm))

section Part

variable {T : ((ihom K).obj (nerve PropFam.{u})).Subcomplex}

/-- Maps into a part of the maps over `p` are determined by the valuations at vertices. -/
theorem hom_ext_valAt (hT : T ≤ overMaps p) {Y : SSet.{u}} {f g : Y ⟶ (T : SSet.{u})}
    (h : ∀ y x a, valAt (f.app _ y).1 x a ↔ valAt (g.app _ y).1 x a) : f = g := by
  rw [← cancel_mono T.ι]
  have hr : ∀ f : Y ⟶ (T : SSet.{u}), Subcomplex.range (f ≫ T.ι) ≤ overMaps p := by
    rintro f d _ ⟨y, rfl⟩
    exact hT _ (f.app d y).2
  refine MonoidalClosed.uncurry_injective (hom_ext_valOf
    ((uncurry_comp_proj _ (hr f)).trans (uncurry_comp_proj _ (hr g)).symm) fun z a => ?_)
  exact ((valAt_app (f ≫ T.ι) z.2 z.1 a).symm.trans (h z.2 z.1 a)).trans
    (valAt_app (g ≫ T.ι) z.2 z.1 a)

/-- A monotone family of valuations, with values among the vertices of `T`, is a map into a
full part of the maps over `p`. -/
theorem exists_hom_valAt {P : Set (((ihom K).obj (nerve PropFam.{u})) _⦋0⦌)}
    (hT : T = overMaps p ⊓ InfinityCat.fullSubcomplex _ P) {Y : SSet.{u}}
    (v : Y _⦋0⦌ → K _⦋0⦌ → ℕ → Prop)
    (hmono : ∀ (e : (K ⊗ Y) _⦋1⦌) a c, Sends (p.app _ e.1) 0 1 a c →
      v (Y.δ 1 e.2) (K.δ 1 e.1) a → v (Y.δ 0 e.2) (K.δ 0 e.1) c)
    (hmem : ∀ y, ∃ A : (T : SSet.{u}) _⦋0⦌, ∀ x a, valAt A.1 x a ↔
      a < ((p.app _ x).obj 0).card ∧ v y x a) :
    ∃ f : Y ⟶ (T : SSet.{u}), ∀ y x a,
      valAt (f.app _ y).1 x a ↔ a < ((p.app _ x).obj 0).card ∧ v y x a := by
  let H := valuationMap (fst K Y ≫ p) (fun z a => v z.2 z.1 a) fun e a c h hm =>
    hmono e a c h hm
  let Φ := MonoidalClosed.curry H
  have hH : MonoidalClosed.uncurry Φ = H := MonoidalClosed.uncurry_curry H
  have hr : Subcomplex.range Φ ≤ overMaps p := range_le_overMaps Φ (by rw [hH]; rfl)
  have hv : ∀ y x a, valAt (Φ.app _ y) x a ↔ a < ((p.app _ x).obj 0).card ∧ v y x a :=
    fun y x a => (valAt_app Φ y x a).trans (by rw [hH]; exact valOf_valuationMap _ _ _ a)
  have hle : Subcomplex.range Φ ≤ T := by
    rw [hT]
    refine le_inf hr (range_le_fullSubcomplex Φ fun y => ?_)
    obtain ⟨⟨A, hA⟩, hAv⟩ := hmem y
    rw [hT] at hA
    rw [vertex_ext_valAt (hr _ ⟨y, rfl⟩) hA.1 fun x a => (hv y x a).trans (hAv x a).symm]
    exact (vertex_mem_fullSubcomplex_iff _).1 hA.2
  exact ⟨Subcomplex.lift Φ hle, hv⟩

theorem lt_card_of_valAt {A : ((ihom K).obj (nerve PropFam.{u})) _⦋0⦌}
    (hA : A ∈ (overMaps p).obj (op ⦋0⦌)) {x : K _⦋0⦌} {a : ℕ} (h : valAt A x a) :
    a < ((p.app _ x).obj 0).card := by
  conv_rhs => rw [← symm_comp_proj hA]
  exact h.1

/-- A chain of pointwise increasing maps into `T` is a map from the product with a simplex. -/
theorem exists_chain {P : Set (((ihom K).obj (nerve PropFam.{u})) _⦋0⦌)}
    (hT : T = overMaps p ⊓ InfinityCat.fullSubcomplex _ P) {Y : SSet.{u}} {n : ℕ}
    (f : Fin (n + 1) → (Y ⟶ (T : SSet.{u})))
    (hf : ∀ i j, i ≤ j → ∀ y x a, valAt ((f i).app _ y).1 x a → valAt ((f j).app _ y).1 x a) :
    ∃ H : Y ⊗ Δ[n] ⟶ (T : SSet.{u}), ∀ (w : (Y ⊗ Δ[n]) _⦋0⦌) x a, valAt (H.app _ w).1 x a ↔
      valAt ((f (stdSimplex.obj₀Equiv w.2)).app _ w.1).1 x a := by
  have hle : ∀ i, Subcomplex.range (f i ≫ T.ι) ≤ overMaps p := by
    intro i d _ ⟨y, hy⟩
    subst hy
    exact ((hT.le : T ≤ _).trans inf_le_left) _ ((f i).app d y).2
  have hover : ∀ i y, ((f i).app _ y).1 ∈ (overMaps p).obj (op ⦋0⦌) := fun i y => hle i _ ⟨y, rfl⟩
  obtain ⟨H, hH⟩ := exists_hom_valAt hT
    (Y := Y ⊗ Δ[n]) (fun w x a => valAt ((f (stdSimplex.obj₀Equiv w.2)).app _ w.1).1 x a)
    (fun e a c hac hm => hf _ _ (stdSimplex_δ_one_le_δ_zero e.2.2) _ _ _
      (valAt_mono (f _ ≫ T.ι) (hle _) (e.1, e.2.1) a c hac hm))
    fun w => ⟨(f _).app _ w.1, fun x a =>
      ⟨fun h => ⟨lt_card_of_valAt (hover _ _) h, h⟩, fun h => h.2⟩⟩
  exact ⟨H, fun w x a => (hH w x a).trans
    ⟨fun h => h.2, fun h => ⟨lt_card_of_valAt (hover _ _) h, h⟩⟩⟩

end Part

/-! ### Adjunctions -/

section Adjunction

variable {K' : SSet.{u}} {p' : K' ⟶ NFin.{u}}
  {T : ((ihom K).obj (nerve PropFam.{u})).Subcomplex}
  {P : Set (((ihom K).obj (nerve PropFam.{u})) _⦋0⦌)}
  {T' : ((ihom K').obj (nerve PropFam.{u})).Subcomplex}
  {P' : Set (((ihom K').obj (nerve PropFam.{u})) _⦋0⦌)}
  [Quasicategory (T : SSet.{u})] [Quasicategory (T' : SSet.{u})]

/-- Maps between parts of the maps to the truth values with the inequalities of a Galois
connection are adjoint. -/
theorem exists_adjunction (hT : T = overMaps p ⊓ InfinityCat.fullSubcomplex _ P)
    (hT' : T' = overMaps p' ⊓ InfinityCat.fullSubcomplex _ P')
    (F : (⟨(T : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(T' : SSet.{u}), inferInstance⟩)
    (R : (⟨(T' : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(T : SSet.{u}), inferInstance⟩)
    (hF : ∀ A A', (∀ x a, valAt A.1 x a → valAt A'.1 x a) →
      ∀ x a, valAt (F.hom.app _ A).1 x a → valAt (F.hom.app _ A').1 x a)
    (hR : ∀ B B', (∀ x a, valAt B.1 x a → valAt B'.1 x a) →
      ∀ x a, valAt (R.hom.app _ B).1 x a → valAt (R.hom.app _ B').1 x a)
    (hunit : ∀ (A : (T : SSet.{u}) _⦋0⦌) x a,
      valAt A.1 x a → valAt (R.hom.app _ (F.hom.app _ A)).1 x a)
    (hcounit : ∀ (B : (T' : SSet.{u}) _⦋0⦌) x a,
      valAt (F.hom.app _ (R.hom.app _ B)).1 x a → valAt B.1 x a) :
    Nonempty (InfinityCat.Adjunction F R) := by
  have hle : T ≤ overMaps p := hT.le.trans inf_le_left
  have hle' : T' ≤ overMaps p' := hT'.le.trans inf_le_left
  obtain ⟨η, hη⟩ := exists_chain hT (n := 1) ![𝟙 _, F.hom ≫ R.hom] (by
    intro i j hij y x a h
    fin_cases i <;> fin_cases j
    exacts [h, hunit y x a h, absurd hij (by decide), h])
  obtain ⟨ε, hε⟩ := exists_chain hT' (n := 1) ![R.hom ≫ F.hom, 𝟙 _] (by
    intro i j hij y x a h
    fin_cases i <;> fin_cases j
    exacts [h, hcounit y x a h, absurd hij (by decide), h])
  obtain ⟨σ, hσ⟩ := exists_chain hT' (n := 2) ![F.hom, F.hom ≫ R.hom ≫ F.hom, F.hom] (by
    intro i j hij y x a h
    fin_cases i <;> fin_cases j
    exacts [h, hF y _ (hunit y) x a h, h, absurd hij (by decide), h,
      hcounit (F.hom.app _ y) x a h, absurd hij (by decide), absurd hij (by decide), h])
  obtain ⟨τ, hτ⟩ := exists_chain hT (n := 2) ![R.hom, R.hom ≫ F.hom ≫ R.hom, R.hom] (by
    intro i j hij y x a h
    fin_cases i <;> fin_cases j
    exacts [h, hunit (R.hom.app _ y) x a h, h, absurd hij (by decide), h,
      hR _ y (hcounit y) x a h, absurd hij (by decide), absurd hij (by decide), h])
  have η₀ : ι₀ ≫ η = 𝟙 _ := hom_ext_valAt hle fun y x a => by
    change valAt (η.app _ ((ι₀ : _ ⟶ _ ⊗ Δ[1]).app _ y)).1 x a ↔ _
    rw [InfinityCat.ι₀_app_zero]
    refine (hη _ x a).trans ?_
    simp only [Equiv.apply_symm_apply]
    rfl
  have η₁ : ι₁ ≫ η = F.hom ≫ R.hom := hom_ext_valAt hle fun y x a => by
    change valAt (η.app _ ((ι₁ : _ ⟶ _ ⊗ Δ[1]).app _ y)).1 x a ↔ _
    rw [InfinityCat.ι₁_app_zero]
    refine (hη _ x a).trans ?_
    simp only [Equiv.apply_symm_apply]
    rfl
  have ε₀ : ι₀ ≫ ε = R.hom ≫ F.hom := hom_ext_valAt hle' fun y x a => by
    change valAt (ε.app _ ((ι₀ : _ ⟶ _ ⊗ Δ[1]).app _ y)).1 x a ↔ _
    rw [InfinityCat.ι₀_app_zero]
    refine (hε _ x a).trans ?_
    simp only [Equiv.apply_symm_apply]
    rfl
  have ε₁ : ι₁ ≫ ε = 𝟙 _ := hom_ext_valAt hle' fun y x a => by
    change valAt (ε.app _ ((ι₁ : _ ⟶ _ ⊗ Δ[1]).app _ y)).1 x a ↔ _
    rw [InfinityCat.ι₁_app_zero]
    refine (hε _ x a).trans ?_
    simp only [Equiv.apply_symm_apply]
    rfl
  refine ⟨{
    unit := η
    counit := ε
    ι₀_unit := η₀
    ι₁_unit := η₁
    ι₀_counit := ε₀
    ι₁_counit := ε₁
    left_triangle := ⟨σ, hom_ext_valAt hle' fun w x a => ?_, hom_ext_valAt hle' fun w x a => ?_,
      hom_ext_valAt hle' fun w x a => ?_⟩
    right_triangle := ⟨τ, hom_ext_valAt hle fun w x a => ?_, hom_ext_valAt hle fun w x a => ?_,
      hom_ext_valAt hle fun w x a => ?_⟩ }⟩
  all_goals
    obtain ⟨y, t⟩ := w
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  · refine (hσ _ x a).trans ?_
    change _ ↔ valAt (F.hom.app _ (η.app _ _)).1 x a
    fin_cases i
    · exact iff_of_eq (congrArg (fun B => valAt (F.hom.app _ B).1 x a)
        ((congrArg (η.app _) (InfinityCat.ι₀_app_zero y).symm).trans
          (ConcreteCategory.congr_hom (congr_app η₀ _) y))).symm
    · exact iff_of_eq (congrArg (fun B => valAt (F.hom.app _ B).1 x a)
        ((congrArg (η.app _) (InfinityCat.ι₁_app_zero y).symm).trans
          (ConcreteCategory.congr_hom (congr_app η₁ _) y))).symm
  · refine (hσ _ x a).trans ?_
    change _ ↔ valAt (ε.app _ (F.hom.app _ y, stdSimplex.obj₀Equiv.symm i)).1 x a
    refine Iff.trans ?_ (hε _ x a).symm
    fin_cases i <;> rfl
  · refine (hσ _ x a).trans ?_
    change _ ↔ valAt (F.hom.app _ y).1 x a
    fin_cases i <;> rfl
  · refine (hτ _ x a).trans ?_
    change _ ↔ valAt (η.app _ (R.hom.app _ y, stdSimplex.obj₀Equiv.symm i)).1 x a
    refine Iff.trans ?_ (hη _ x a).symm
    fin_cases i <;> rfl
  · refine (hτ _ x a).trans ?_
    change _ ↔ valAt (R.hom.app _ (ε.app _ _)).1 x a
    fin_cases i
    · exact iff_of_eq (congrArg (fun B => valAt (R.hom.app _ B).1 x a)
        ((congrArg (ε.app _) (InfinityCat.ι₀_app_zero y).symm).trans
          (ConcreteCategory.congr_hom (congr_app ε₀ _) y))).symm
    · exact iff_of_eq (congrArg (fun B => valAt (R.hom.app _ B).1 x a)
        ((congrArg (ε.app _) (InfinityCat.ι₁_app_zero y).symm).trans
          (ConcreteCategory.congr_hom (congr_app ε₁ _) y))).symm
  · refine (hτ _ x a).trans ?_
    change _ ↔ valAt (R.hom.app _ y).1 x a
    fin_cases i <;> rfl

end Adjunction

end InfinityCat.PropFam
