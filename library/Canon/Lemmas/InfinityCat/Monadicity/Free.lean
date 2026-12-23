/-
Free sections and their universal property.
-/
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.Monadicity.Transport

/-!
# Free sections

In the situation of `InfinityCat.Monadicity.IsTransport` suppose that the edges that forget the
marked vertex have coCartesian lifts out of the chart.  Transporting the marked intervals
labelled by the objects of `C` along these edges gives the free sections, with their unit.  For a
monad they are the free modules, and the unit has the universal property that makes the free
functor left adjoint to the forgetful one (Lurie, *Higher algebra*, Proposition 4.2.4.2 and
Corollary 4.2.4.8): a section given on the boundary of a simplex, with a map to its value at `[0]`
from given objects whose transport at the vertex `0` is coCartesian, extends over the simplex.

## Main definitions and results

* `InfinityCat.Monadicity.FreeSection`: free sections with their transport and unit.
* `InfinityCat.Monadicity.exists_freeSection`: they exist.
* `InfinityCat.Monadicity.exists_extension_of_isCoCartesian_transport`: the universal property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Monadicity

noncomputable section

variable {N C Z W : SSet.{u}}

variable (q : N ⟶ NDelta.{u} 1) (chart : nerve TopDelta.{u}ᵒᵖ ⊗ C ⟶ N) in
/-- Free sections: a section over `C` with the coCartesian transport to it from the marked
intervals, and a unit of that transport. -/
structure FreeSection where
  /-- The free section on each object. -/
  sections : NDelta.{u} 1 ⊗ C ⟶ N
  /-- The value at `[0]` of the free section on each object. -/
  underlying : C ⟶ C
  /-- The unit. -/
  unit : FamilyArrow (𝟙 C) underlying
  /-- The transport from the marked intervals. -/
  transport : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ 𝟙 C)) sections
  transport_comp : transport.map ≫ q = homotopyAt skipTop
  isCoCartesianEdge_transport : ∀ k : (NDelta.{u} 1 ⊗ C : SSet.{u}) _⦋0⦌,
    IsCoCartesianEdge q (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ transport.map))
  moveTo_sections : moveTo pointOp ≫ sections = chartVertex chart baseOp (snd _ _ ≫ underlying)
  isUnit : IsUnit chart transport unit

variable {q : N ⟶ NDelta.{u} 1} {chart : nerve TopDelta.{u}ᵒᵖ ⊗ C ⟶ N}

/-- Restricting a family in the chart restricts its part in `C`. -/
theorem whiskerLeft_chartVertex (ψ : W ⟶ Z) (F : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ) (z : Z ⟶ C) :
    NDelta.{u} 1 ◁ ψ ≫ chartVertex chart F (snd _ _ ≫ z) =
      chartVertex chart F (snd _ _ ≫ ψ ≫ z) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) (by ext d a <;> rfl))

/-- Moving the parameters commutes with restriction. -/
theorem moveTo_whiskerLeft (A : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ) (ψ : W ⟶ Z)
    {X : SSet.{u}} (M : NDelta.{u} 1 ⊗ Z ⟶ X) :
    moveTo A ≫ NDelta.{u} 1 ◁ ψ ≫ M = NDelta.{u} 1 ◁ ψ ≫ moveTo A ≫ M :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ M) (by ext d a <;> rfl)).trans (Category.assoc _ _ _))

/-- Being a unit depends only on the maps. -/
theorem IsUnit.congr {x x' M₀ M₀' : Z ⟶ C} {F F' : NDelta.{u} 1 ⊗ Z ⟶ N}
    {G : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ x)) F} {η : FamilyArrow x M₀}
    (h : IsUnit chart G η) (G' : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ x')) F')
    (η' : FamilyArrow x' M₀') (hG : G'.map = G.map) (hη : η'.map = η.map) :
    IsUnit chart G' η' := by
  obtain rfl : x' = x := η'.src.symm.trans ((congrArg (ι₀ ≫ ·) hη).trans η.src)
  obtain rfl : M₀' = M₀ := η'.tgt.symm.trans ((congrArg (ι₁ ≫ ·) hη).trans η.tgt)
  obtain rfl : F' = F := G'.tgt.symm.trans ((congrArg (ι₁ ≫ ·) hG).trans G.tgt)
  obtain rfl : G' = G := by cases G'; cases G; cases hG; rfl
  obtain rfl : η' = η := by cases η'; cases η; cases hη; rfl
  exact h

/-- An object of a product in the chart that agrees with another at the interval with one vertex
is equal to it. -/
theorem eq_of_chartVertex_eq (hchart : IsPullback chart (fst _ _) q TopDelta.nerveForget)
    {a b : Z ⟶ C}
    (h : chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ a) =
      chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ b)) : a = b := by
  have e := congrArg (atPoint Z ≫ ·) (chart_hom_ext hchart h)
  simpa [← Category.assoc, atPoint_snd] using e

variable [InnerFibration q]

/-- Free sections exist as soon as the edges that forget the mark have coCartesian lifts out of
the chart. -/
theorem exists_freeSection [Quasicategory N]
    (hchart : IsPullback chart (fst _ _) q TopDelta.nerveForget)
    (hlift : ∀ k : (NDelta.{u} 1 ⊗ C : SSet.{u}) _⦋0⦌, ∃ e : N _⦋1⦌,
      N.δ 1 e = (chartVertex chart topOp (snd _ _ ≫ 𝟙 C)).app _ k ∧
      q.app _ e = yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ homotopyAt skipTop) ∧
      IsCoCartesianEdge q e) :
    Nonempty (FreeSection q chart) := by
  choose e he₁ he₂ he using hlift
  let a : NDelta.{u} 1 ⊗ C ⟶ N := chartVertex chart topOp (snd _ _ ≫ 𝟙 C)
  let h : (NDelta.{u} 1 ⊗ C) ⊗ Δ[1] ⟶ NDelta.{u} 1 := homotopyAt skipTop
  obtain ⟨l, hl, hl₀, hlv⟩ := exists_lift_homotopy_of_components (p := q) a ((β_ _ _).hom ≫ h)
    (by
      refine (chartVertex_comp hchart topOp _).trans ?_
      refine Eq.trans (ι₀_homotopyAt (Z := C) skipTop).symm ?_
      exact (congrArg (· ≫ h) (show ι₀ = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (β_ _ _).hom by ext d x <;> rfl)).trans (Category.assoc _ _ _))
    e he₁ (fun k => (he₂ k).trans (congrArg yonedaEquiv
      ((congrArg (· ≫ h) (show lift (const k) (𝟙 Δ[1]) = lift (𝟙 Δ[1]) (const k) ≫ (β_ _ _).hom by
        ext d x <;> rfl)).trans (Category.assoc _ _ _)))) he
  let G : FamilyArrow a (ι₁ ≫ (β_ _ _).hom ≫ l) := ⟨(β_ _ _).hom ≫ l,
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ l)
      (show ι₀ ≫ (β_ _ _).hom = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) by
        ext d x <;> rfl))).trans hl₀, rfl⟩
  have hG : G.map ≫ q = homotopyAt skipTop := by
    change ((β_ _ _).hom ≫ l) ≫ q = h
    rw [Category.assoc, hl, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  obtain ⟨F₀, η, hF₀, hη⟩ := exists_unit hchart G hG
  refine ⟨⟨_, F₀, η, G, hG, fun k => ?_, hF₀, hη⟩⟩
  refine (congrArg (IsCoCartesianEdge q) ((hlv k).symm.trans (congrArg yonedaEquiv ?_))).mp (he k)
  exact (congrArg (· ≫ l) (show lift (𝟙 Δ[1]) (const k) = lift (const k) (𝟙 Δ[1]) ≫ (β_ _ _).hom by
    ext d x <;> rfl)).trans (Category.assoc _ _ _)

/-- The exchange of the parameters and the last factor. -/
def exchange (A B : SSet.{u}) : (NDelta.{u} 1 ⊗ A) ⊗ B ⟶ (NDelta.{u} 1 ⊗ B) ⊗ A :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The least of two vertices of the interval. -/
def minHom : Fin 2 × Fin 2 →o Fin 2 :=
  ⟨fun p => min p.1 p.2, fun _ _ h => min_le_min h.1 h.2⟩

/-- The deformation of the marked cylinder onto its beginning. -/
def shrink : Δ[1] ⊗ (NDelta.{u} 1 ⊗ Δ[1]) ⟶ NDelta.{u} 1 ⊗ Δ[1] :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ mapOfPair minHom)

variable [Quasicategory C] [Quasicategory N]

/-- **Sections with coCartesian transport are free.** A section given on the boundary of a
simplex, with a map to its value at `[0]` from given objects whose transport at the vertex `0`
is coCartesian, extends to the simplex with a map from the given objects. -/
theorem exists_extension_of_isCoCartesian_transport
    (hchart : IsPullback chart (fst _ _) q TopDelta.nerveForget) (n : ℕ) (x : Δ[n + 1] ⟶ C)
    {M₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ C} (M : NDelta.{u} 1 ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ N)
    (hM : M ≫ q = fst _ _)
    (hM₀ : moveTo pointOp ≫ M = chartVertex chart baseOp (snd _ _ ≫ M₀))
    (η : FamilyArrow (∂Δ[n + 1].ι ≫ x) M₀)
    (hco : ∀ ρ : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ ∂Δ[n + 1].ι ≫ x)) M,
      ρ.map ≫ q = homotopyAt skipTop → IsTransport chart M η ρ →
      ∀ a : (NDelta.{u} 1) _⦋0⦌, IsCoCartesianEdge q
        (yonedaEquiv (lift (const ((a, boundaryVertex n 0) :
          (NDelta.{u} 1 ⊗ (∂Δ[n + 1] : SSet.{u}) : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ ρ.map))) :
    ∃ (M' : NDelta.{u} 1 ⊗ Δ[n + 1] ⟶ N) (M'₀ : Δ[n + 1] ⟶ C) (η' : FamilyArrow x M'₀),
      M' ≫ q = fst _ _ ∧ moveTo pointOp ≫ M' = chartVertex chart baseOp (snd _ _ ≫ M'₀) ∧
      NDelta.{u} 1 ◁ ∂Δ[n + 1].ι ≫ M' = M ∧ ∂Δ[n + 1].ι ▷ Δ[1] ≫ η'.map = η.map := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  -- the transport of the boundary has coCartesian edges at the vertex `0`
  obtain ⟨ρ, hρq, hρ⟩ := exists_isTransport hchart M hM hM₀ η
  -- extend along the deformation of the cylinder onto its beginning
  let K : SSet.{u} := NDelta.{u} 1 ⊗ Δ[1]
  let Q : K.Subcomplex := Subcomplex.range (ι₀ : NDelta.{u} 1 ⟶ K)
  let f₁ : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ N := exchange Δ[1] _ ≫ ρ.map
  let f₂ : (Q : SSet.{u}) ⊗ Δ[n + 1] ⟶ N :=
    (Q.ι ≫ fst _ _) ▷ Δ[n + 1] ≫ chartVertex chart topOp (snd _ _ ≫ x)
  have hf : Q.ι ▷ (∂Δ[n + 1] : SSet.{u}) ≫ f₁ = (Q : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ f₂ := by
    ext d ⟨⟨_, a, rfl⟩, z⟩
    exact congrArg (fun g => g.app d (a, z)) ρ.src
  let w : K ⊗ Δ[n + 1] ⟶ NDelta.{u} 1 := fst _ _ ≫ nerveHomotopy skipTop
  let u := (Subcomplex.unionProd.isPushout Q (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).desc
    f₁ f₂ hf
  have hu₁ : Subcomplex.unionProd.ι₁ Q ∂Δ[n + 1] ≫ u = f₁ := IsPushout.inl_desc _ _ _ _
  have hu₂ : Subcomplex.unionProd.ι₂ Q ∂Δ[n + 1] ≫ u = f₂ := IsPushout.inr_desc _ _ _ _
  have huw : u ≫ q = (Subcomplex.unionProd Q ∂Δ[n + 1]).ι ≫ w := by
    refine (Subcomplex.unionProd.isPushout Q
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).hom_ext ?_ ?_
    · rw [reassoc_of% hu₁, Subcomplex.unionProd.ι₁_ι_assoc]
      refine (congrArg (exchange Δ[1] _ ≫ ·) hρq).trans ?_
      ext d a
      rfl
    · rw [reassoc_of% hu₂, Subcomplex.unionProd.ι₂_ι_assoc]
      refine (congrArg (_ ≫ ·) (chartVertex_comp hchart topOp _)).trans ?_
      ext d ⟨⟨_, a, rfl⟩, z⟩
      exact (congrArg (fun g => g.app d a) (ι₀_nerveHomotopy skipTop.{u})).symm
  obtain ⟨F, hF, hFq⟩ := exists_extension_of_deformation (p := q) Q shrink
    (by
      ext d ⟨a, e⟩
      · rfl
      · refine stdSimplex.ext _ _ fun i => ?_
        exact min_eq_right (Fin.le_last _))
    (by
      rintro d _ ⟨⟨a, e⟩, rfl⟩
      refine ⟨a, Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_)⟩
      exact (min_eq_left (Fin.zero_le _)).symm)
    (by
      rintro d t _ ⟨a, rfl⟩
      refine ⟨a, Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_)⟩
      exact (min_eq_right (Fin.zero_le _)).symm)
    n u w huw (fun k => by
      obtain ⟨a, e⟩ := k
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
      rw [hu₁]
      let z : (NDelta.{u} 1 ⊗ (∂Δ[n + 1] : SSet.{u}) : SSet.{u}) _⦋0⦌ := (a, boundaryVertex n 0)
      have hw : ∀ s : (Δ[1] : SSet.{u}) ⟶ Δ[1],
          lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm i)) ≫ mapOfPair minHom = s →
          lift (lift (𝟙 Δ[1]) (const ((a, stdSimplex.obj₀Equiv.symm i) : K _⦋0⦌)) ≫ shrink)
            (const (boundaryVertex n 0)) ≫ f₁ = lift (const z) s ≫ ρ.map := by
        rintro s rfl
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ρ.map) (by ext d t <;> rfl))
      fin_cases i
      · rw [hw (const (stdSimplex.obj₀Equiv.symm 0)) (by
          ext d t
          exact stdSimplex.ext _ _ fun i => min_eq_right (Fin.zero_le _))]
        refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_σ_zero ‹InnerFibration q›
          (ρ.map.app _ (z, stdSimplex.obj₀Equiv.symm 0)))
        apply yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero,
          comp_const]
        rw [show lift (const z) (const (stdSimplex.obj₀Equiv.symm 0)) =
          (const ((z, stdSimplex.obj₀Equiv.symm 0) :
            ((NDelta.{u} 1 ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
              (Δ[1] : SSet.{u}) ⟶ _) by ext d t <;> rfl]
        exact const_comp _ _
      · rw [hw (𝟙 _) (by
          ext d t
          exact stdSimplex.ext _ _ fun i => min_eq_left (Fin.le_last _))]
        exact hco ρ hρq hρ a)
  have hF₁ : K ◁ ∂Δ[n + 1].ι ≫ F = f₁ := by
    rw [← Subcomplex.unionProd.ι₁_ι Q, Category.assoc, hF, hu₁]
  have hF₂ : Q.ι ▷ Δ[n + 1] ≫ F = f₂ := by
    rw [← Subcomplex.unionProd.ι₂_ι Q (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex),
      Category.assoc, hF, hu₂]
  let M' : NDelta.{u} 1 ⊗ Δ[n + 1] ⟶ N := ι₁ ▷ Δ[n + 1] ≫ F
  have hM' : M' ≫ q = fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hFq).trans
      ((whiskerRight_fst_assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·)
        (ι₁_nerveHomotopy skipTop.{u})).trans (Category.comp_id _))))
  let G : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ x)) M' := ⟨exchange _ Δ[1] ≫ F, by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) (show ι₀ ≫ exchange _ Δ[1] =
      Subcomplex.toRange (ι₀ : NDelta.{u} 1 ⟶ K) ▷ Δ[n + 1] ≫ Q.ι ▷ Δ[n + 1] by
        ext d a <;> rfl)).trans ?_)
    rw [Category.assoc, hF₂, ← Category.assoc]
    exact (congrArg (· ≫ chartVertex chart topOp (snd _ _ ≫ x)) (by ext d a <;> rfl)).trans
      (Category.id_comp _),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (by ext d a <;> rfl))⟩
  have hGq : G.map ≫ q = homotopyAt skipTop :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hFq).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveHomotopy _) (by ext d a <;> rfl))))
  obtain ⟨M'₀, η', hM'₀, hU'⟩ := exists_unit hchart G hGq
  -- the new unit restricts to a unit of the given transport
  have hGρ : (NDelta.{u} 1 ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ G.map = ρ.map := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) (show _ = exchange _ Δ[1] ≫
      K ◁ ∂Δ[n + 1].ι by ext d a <;> rfl)).trans ?_)
    rw [Category.assoc, hF₁]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ.map) (show _ = 𝟙 _ by
      ext d a <;> rfl)).trans (Category.id_comp _))
  have hMM' : NDelta.{u} 1 ◁ ∂Δ[n + 1].ι ≫ M' = M := by
    rw [← G.tgt, ← ρ.tgt, ← hGρ]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.map) (by ext d a <;> rfl))).trans
      (Category.assoc _ _ _)
  have hM'M₀ : ∂Δ[n + 1].ι ≫ M'₀ = M₀ := by
    refine eq_of_chartVertex_eq hchart ?_
    rw [← hM₀, ← hMM', moveTo_whiskerLeft, hM'₀, whiskerLeft_chartVertex]
  let G' : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ ∂Δ[n + 1].ι ≫ x))
      (NDelta.{u} 1 ◁ ∂Δ[n + 1].ι ≫ M') :=
    (G.pre (NDelta.{u} 1 ◁ ∂Δ[n + 1].ι)).copy (whiskerLeft_chartVertex _ topOp _) rfl
  let ηr : FamilyArrow (∂Δ[n + 1].ι ≫ x) M₀ := (η'.pre ∂Δ[n + 1].ι).copy rfl hM'M₀
  have hUr : IsUnit chart ρ ηr :=
    (hU'.pre (G := G) hM'₀ ∂Δ[n + 1].ι G' rfl).congr ρ ηr hGρ.symm rfl
  have hηr : ηr.hom = η.hom := IsUnit.hom_unique hchart ρ hUr (hρ.isUnit ρ hM₀) hM₀
  obtain ⟨η'', hη''⟩ := η'.exists_extension_of_hom_eq ∂Δ[n + 1] (η.copy rfl hM'M₀.symm) (by
    refine (FamilyArrow.hom_comp_id _).symm.trans ?_
    exact FamilyArrow.hom_comp_congr ((FamilyArrow.hom_comp_id _).trans hηr) _ _ _ rfl
      (congrArg (fst _ _ ≫ ·) hM'M₀) rfl)
  exact ⟨M', M'₀, η'', hM', hM'₀, hMM', hη''⟩

end

end InfinityCat.Monadicity
