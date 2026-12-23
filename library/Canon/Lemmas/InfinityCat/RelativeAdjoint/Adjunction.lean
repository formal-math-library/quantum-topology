import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Existence
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialSquare
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Adjunctions from universal arrows

A map `F : C ⟶ D` of quasicategories with a transformation from the identity of `C` to `F ≫ G`
whose components are initial among the arrows out of their sources into values of `G` is left
adjoint to `G`, with that transformation as the unit: the counit is a cylinder in the comma
object from the units at the values of `G` to the identities, the right triangle is that cylinder,
and the left triangle is a square in the comma object with initial first corner.

With the existence of fibrewise universal arrows this makes the relative left adjoint of a map of
Cartesian fibrations a left adjoint (Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `InfinityCat.exists_triangle_of_square`: a square with two constant sides gives a composition.
* `InfinityCat.exists_adjunction_of_isInitialOver`: the adjunction.
* `InfinityCat.exists_adjunction_of_isFibrewiseUniversal`: the relative left adjoint is a left
  adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCat' (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D : SSet.QCat.{u}}

/-- The map from `T ⊗ Δ[1]` to the cylinder on `T` that interchanges the factors. -/
abbrev intervalSwap (T : SSet.{u}) : T ⊗ Δ[1] ⟶ Δ[1] ⊗ T := lift (snd _ _) (fst _ _)

/-- The interchange at the end `0`. -/
theorem ι₀_intervalSwap (T : SSet.{u}) : ι₀ ≫ intervalSwap T = endIncl 0 T := rfl

/-- The interchange at the end `1`. -/
theorem ι₁_intervalSwap (T : SSet.{u}) : ι₁ ≫ intervalSwap T = endIncl 1 T := rfl

/-- A vertex of `Δ[1]` as a map from `Δ[1]`, and the identity, are the composites of the faces of
`Δ[2]` with its two projections. -/
theorem δ_σ_comp :
    stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] ∧
    stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ∧
    stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) ∧
    stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] ∧
    stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] ∧
    stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      asOrderHom_injective fun l => ?_
  · change Fin.predAbove 1 (Fin.succAbove 2 (stdSimplex.asOrderHom x l)) =
      stdSimplex.asOrderHom x l
    generalize stdSimplex.asOrderHom x l = v at *
    fin_cases v <;> rfl
  · change Fin.predAbove 0 (Fin.succAbove 2 (stdSimplex.asOrderHom x l)) = (0 : Fin 2)
    generalize stdSimplex.asOrderHom x l = v at *
    fin_cases v <;> rfl
  · change Fin.predAbove 1 (Fin.succAbove 0 (stdSimplex.asOrderHom x l)) = (1 : Fin 2)
    generalize stdSimplex.asOrderHom x l = v at *
    fin_cases v <;> rfl
  · change Fin.predAbove 0 (Fin.succAbove 0 (stdSimplex.asOrderHom x l)) =
      stdSimplex.asOrderHom x l
    generalize stdSimplex.asOrderHom x l = v at *
    fin_cases v <;> rfl
  · change Fin.predAbove 1 (Fin.succAbove 1 (stdSimplex.asOrderHom x l)) =
      stdSimplex.asOrderHom x l
    generalize stdSimplex.asOrderHom x l = v at *
    fin_cases v <;> rfl
  · change Fin.predAbove 0 (Fin.succAbove 1 (stdSimplex.asOrderHom x l)) =
      stdSimplex.asOrderHom x l
    generalize stdSimplex.asOrderHom x l = v at *
    fin_cases v <;> rfl

open TwoCells in
/-- A square whose sides through the corners `(0, 1)` are constant at `f` exhibits `f` as the
composite of the two others. -/
theorem exists_triangle_of_square (f : C ⟶ D) (R : Δ[1] ⊗ (Δ[1] ⊗ C.obj) ⟶ D.obj)
    (h₀ : endIncl 0 _ ≫ R = snd _ _ ≫ f.hom)
    (h₁ : (Δ[1] : SSet.{u}) ◁ endIncl 1 C.obj ≫ R = snd _ _ ≫ f.hom) :
    ∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj,
      (C.obj ◁ stdSimplex.δ 2) ≫ σ =
          intervalSwap _ ≫ (Δ[1] : SSet.{u}) ◁ endIncl 0 C.obj ≫ R ∧
        (C.obj ◁ stdSimplex.δ 0) ≫ σ = intervalSwap _ ≫ endIncl 1 _ ≫ R ∧
        (C.obj ◁ stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ f.hom := by
  obtain ⟨a₁, a₀, b₁, b₀, d₁, d₀⟩ := δ_σ_comp.{u}
  let triA : C.obj ⊗ Δ[2] ⟶ Δ[1] ⊗ (Δ[1] ⊗ C.obj) :=
    lift (snd _ _ ≫ stdSimplex.σ 1) (lift (snd _ _ ≫ stdSimplex.σ 0) (fst _ _))
  let triB : C.obj ⊗ Δ[2] ⟶ Δ[1] ⊗ (Δ[1] ⊗ C.obj) :=
    lift (snd _ _ ≫ stdSimplex.σ 0) (lift (snd _ _ ≫ stdSimplex.σ 1) (fst _ _))
  let diag : C.obj ⊗ Δ[1] ⟶ D.obj := lift (snd _ _) (intervalSwap _) ≫ R
  have hA₂ : (C.obj ◁ stdSimplex.δ 2) ≫ triA =
      intervalSwap _ ≫ (Δ[1] : SSet.{u}) ◁ endIncl 0 C.obj := by
    simp only [triA, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, a₁, a₀, Category.comp_id,
      lift_whiskerLeft, comp_const]
  have hA₀ : (C.obj ◁ stdSimplex.δ 0) ≫ triA = intervalSwap _ ≫ endIncl 1 _ := by
    simp only [triA, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, b₁, b₀, Category.comp_id,
      comp_const]
  have hA₁ : (C.obj ◁ stdSimplex.δ 1) ≫ triA = lift (snd _ _) (intervalSwap _) := by
    simp only [triA, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, d₁, d₀, Category.comp_id]
  have hB₂ : (C.obj ◁ stdSimplex.δ 2) ≫ triB = intervalSwap _ ≫ endIncl 0 _ := by
    simp only [triB, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, a₁, a₀, Category.comp_id,
      comp_const]
  have hB₀ : (C.obj ◁ stdSimplex.δ 0) ≫ triB =
      intervalSwap _ ≫ (Δ[1] : SSet.{u}) ◁ endIncl 1 C.obj := by
    simp only [triB, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, b₁, b₀, Category.comp_id,
      lift_whiskerLeft, comp_const]
  have hB₁ : (C.obj ◁ stdSimplex.δ 1) ≫ triB = lift (snd _ _) (intervalSwap _) := by
    simp only [triB, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, d₁, d₀, Category.comp_id]
  let a : C.obj ⊗ Δ[1] ⟶ D.obj := intervalSwap _ ≫ (Δ[1] : SSet.{u}) ◁ endIncl 0 C.obj ≫ R
  let b : C.obj ⊗ Δ[1] ⟶ D.obj := intervalSwap _ ≫ endIncl 1 _ ≫ R
  have hfst : intervalSwap C.obj ≫ snd Δ[1] C.obj ≫ f.hom = fst C.obj Δ[1] ≫ f.hom := by
    rw [lift_snd_assoc]
  let g : C ⟶ D := ObjectProperty.homMk (ι₁ ≫ a)
  have a0 : ι₀ ≫ a = f.hom := by
    rw [← Category.assoc, ι₀_intervalSwap, ← endIncl_naturality_assoc, h₀, lift_snd_assoc,
      Category.id_comp]
  have ab : ι₁ ≫ a = ι₀ ≫ b := by
    rw [← Category.assoc, ι₁_intervalSwap, ← endIncl_naturality_assoc, ← Category.assoc ι₀,
      ι₀_intervalSwap]
  have b1 : ι₁ ≫ b = f.hom := by
    rw [← Category.assoc, ι₁_intervalSwap, endIncl_naturality_assoc, h₁, lift_snd_assoc,
      Category.id_comp]
  have d0 : ι₀ ≫ diag = f.hom := by
    refine Eq.trans ?_ (a0)
    rfl
  have d1 : ι₁ ≫ diag = f.hom := by
    refine Eq.trans ?_ (b1)
    rfl
  have eA : twoCell a a0 (show ι₁ ≫ a = g.hom from rfl) ≫ twoCell b ab.symm b1 =
      twoCell diag d0 d1 :=
    (twoCell_comp_twoCell_iff (f := f) (g := g) (k := f) _ _ _ a0 rfl ab.symm b1 d0 d1).2
      ⟨triA ≫ R, by rw [reassoc_of% hA₂], by rw [reassoc_of% hA₀], by rw [reassoc_of% hA₁]⟩
  have eB : twoCell (fst C.obj Δ[1] ≫ f.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) ≫
      twoCell (fst C.obj Δ[1] ≫ f.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) =
      twoCell diag d0 d1 :=
    (twoCell_comp_twoCell_iff (f := f) (g := f) (k := f) _ _ _ _ _ _ _ d0 d1).2
      ⟨triB ≫ R, by rw [reassoc_of% hB₂, h₀, hfst], by rw [reassoc_of% hB₀, h₁, hfst],
        by rw [reassoc_of% hB₁]⟩
  rw [← eB, twoCell_fst f] at eA
  exact (twoCell_comp_twoCell_iff (f := f) (g := g) (k := f) _ _ _ a0 rfl ab.symm b1
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1
      (eA.trans (Category.id_comp _ |>.trans (twoCell_fst f _ _).symm))

open relComma in
/-- A map with a transformation from the identity to its composite with `G` whose components are
universal arrows is left adjoint to `G`, with that transformation as unit. -/
theorem exists_adjunction_of_isInitialOver (F : C ⟶ D) (G : D ⟶ C)
    (η : Δ[1] ⊗ C.obj ⟶ C.obj) (h₀ : endIncl 0 C.obj ≫ η = 𝟙 _)
    (h₁ : endIncl 1 C.obj ≫ η = F.hom ≫ G.hom)
    (hinit : ∀ (c : C.obj _⦋0⦌) (m : (relComma (toPoint C.obj) (toPoint D.obj) G.hom) _⦋0⦌),
      cod (SSet.const (X := Δ[0]) m) = SSet.const (F.hom.app _ c) →
      arrow (SSet.const (X := Δ[0]) m) = Δ[1] ◁ SSet.const c ≫ η →
        IsInitialOver (src (toPoint C.obj) (toPoint D.obj) G.hom) m) :
    ∃ adj : InfinityCat.Adjunction F G, adj.unit = intervalSwap _ ≫ η := by
  let π := src (toPoint C.obj) (toPoint D.obj) G.hom
  obtain ⟨s, hsd, hsa⟩ := exists_lift (q := toPoint C.obj) (p := toPoint D.obj) (G := G.hom)
    F.hom η h₁ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hsπ : s ≫ π = 𝟙 _ := by rw [← endIncl_zero_arrow, hsa, h₀]
  have hs : ∀ c, IsInitialOver π (s.app _ c) := fun c => by
    refine hinit c _ ?_ ?_
    · rw [← const_comp (Y := C.obj) (X := Δ[0]) c s, cod_comp, hsd, const_comp]
    · rw [← const_comp (Y := C.obj) (X := Δ[0]) c s, arrow_comp, hsa]
  obtain ⟨t, htd, hta⟩ := exists_lift (q := toPoint C.obj) (p := toPoint D.obj) (G := G.hom)
    (𝟙 D.obj) (snd Δ[1] D.obj ≫ G.hom) (by rw [lift_snd_assoc])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have htπ : t ≫ π = G.hom := by rw [← endIncl_zero_arrow, hta, lift_snd_assoc, Category.id_comp]
  -- the counit
  obtain ⟨Φ, hΦ, hΦπ⟩ := exists_cylinder_of_isInitialOver (π := π) ![G.hom ≫ s, t]
    (snd Δ[1] D.obj ≫ G.hom) (fun ε => by
      rw [lift_snd_assoc, Category.id_comp]
      match ε with
      | 0 => exact ((Category.assoc _ _ _).trans (by rw [hsπ, Category.comp_id])).symm
      | 1 => exact htπ.symm)
    (fun d => hs _)
  have hΦ₀ : endIncl 0 D.obj ≫ Φ = G.hom ≫ s := hΦ 0
  have hΦ₁ : endIncl 1 D.obj ≫ Φ = t := hΦ 1
  let e : Δ[1] ⊗ D.obj ⟶ D.obj := cod Φ
  have he₀ : endIncl 0 D.obj ≫ e = G.hom ≫ F.hom := by rw [← cod_comp, hΦ₀, cod_comp, hsd]
  have he₁ : endIncl 1 D.obj ≫ e = 𝟙 _ := by rw [← cod_comp, hΦ₁, htd]
  -- the right triangle
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := exists_triangle_of_square G (arrow Φ)
    (by rw [endIncl_zero_arrow, hΦπ])
    (by rw [← arrow_comp, hΦ₁, hta])
  -- the left triangle
  obtain ⟨z, hzd, hza⟩ := exists_lift (q := toPoint C.obj) (p := toPoint D.obj) (G := G.hom)
    (snd Δ[1] C.obj ≫ F.hom) (maxCylinder _ ≫ η)
    (by rw [reassoc_of% endIncl_one_maxCylinder, h₁, Category.assoc])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hz₀ : endIncl 0 C.obj ≫ z = s := by
    refine hom_ext ?_ ?_
    · rw [cod_comp, hzd, lift_snd_assoc, Category.id_comp, hsd]
    · rw [arrow_comp, hza, reassoc_of% whiskerLeft_endIncl_zero_maxCylinder, hsa]
  have hz₁ : endIncl 1 C.obj ≫ z = F.hom ≫ t := by
    refine hom_ext ?_ ?_
    · rw [cod_comp, hzd, lift_snd_assoc, Category.id_comp, cod_comp, htd, Category.comp_id]
    · rw [arrow_comp, hza, reassoc_of% whiskerLeft_endIncl_one_maxCylinder, h₁, arrow_comp, hta,
        whiskerLeft_snd_assoc]
  obtain ⟨R, hRf, hRg, -⟩ := exists_square_of_isInitialOver (π := π)
    ![snd _ _ ≫ s, (Δ[1] : SSet.{u}) ◁ F.hom ≫ Φ] ![η ≫ s, z]
    ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ η)
    (fun a b => by
      match a, b with
      | 0, 0 =>
        change endIncl 0 _ ≫ snd _ _ ≫ s = endIncl 0 _ ≫ η ≫ s
        rw [lift_snd_assoc, Category.id_comp, reassoc_of% h₀]
      | 0, 1 =>
        change endIncl 1 _ ≫ snd _ _ ≫ s = endIncl 0 _ ≫ z
        rw [lift_snd_assoc, Category.id_comp, hz₀]
      | 1, 0 =>
        change endIncl 0 _ ≫ (Δ[1] : SSet.{u}) ◁ F.hom ≫ Φ = endIncl 1 _ ≫ η ≫ s
        rw [← endIncl_naturality_assoc, hΦ₀, reassoc_of% h₁]
      | 1, 1 =>
        change endIncl 1 _ ≫ (Δ[1] : SSet.{u}) ◁ F.hom ≫ Φ = endIncl 1 _ ≫ z
        rw [← endIncl_naturality_assoc, hΦ₁, hz₁])
    (fun a => by
      rw [← endIncl_naturality_assoc]
      match a with
      | 0 =>
        change (snd _ _ ≫ s) ≫ π = _
        rw [Category.assoc, hsπ, h₀]
      | 1 =>
        change ((Δ[1] : SSet.{u}) ◁ F.hom ≫ Φ) ≫ π = _
        rw [Category.assoc, hΦπ, h₁, whiskerLeft_snd_assoc])
    (fun b => by
      rw [← whiskerLeft_comp_assoc, lift_snd, whiskerLeft_id, Category.id_comp]
      match b with
      | 0 =>
        change (η ≫ s) ≫ π = _
        rw [Category.assoc, hsπ, Category.comp_id]
      | 1 =>
        change z ≫ π = _
        rw [← endIncl_zero_arrow, hza, reassoc_of% endIncl_zero_maxCylinder])
    (fun c => by
      change IsInitialOver π ((endIncl 0 C.obj ≫ snd _ _ ≫ s).app _ c)
      rw [lift_snd_assoc, Category.id_comp]
      exact hs c)
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := exists_triangle_of_square F (cod R)
    (by rw [← cod_comp, hRf 0]; change cod (snd _ _ ≫ s) = _; rw [cod_comp, hsd])
    (by rw [← cod_comp, hRg 1]; exact hzd)
  refine ⟨{ unit := intervalSwap _ ≫ η
            counit := intervalSwap _ ≫ e
            ι₀_unit := h₀
            ι₁_unit := h₁
            ι₀_counit := he₀
            ι₁_counit := he₁
            left_triangle := ⟨σ, ?_, ?_, hσ₁⟩
            right_triangle := ⟨τ, ?_, ?_, hτ₁⟩ }, rfl⟩
  · rw [hσ₂, ← cod_comp, hRg 0]
    change intervalSwap _ ≫ cod (η ≫ s) = _
    rw [cod_comp, hsd, Category.assoc]
  · rw [hσ₀, ← cod_comp, hRf 1]
    change intervalSwap _ ≫ cod ((Δ[1] : SSet.{u}) ◁ F.hom ≫ Φ) = _
    rw [cod_comp, ← Category.assoc, ← Category.assoc]
    rfl
  · rw [hτ₂, ← arrow_comp, hΦ₀, arrow_comp, hsa, ← Category.assoc, ← Category.assoc]
    rfl
  · rw [hτ₀, endIncl_one_arrow, Category.assoc]

/-- The relative left adjoint of a map over a quasicategory with fibrewise universal arrows is a
left adjoint, and its unit lies over the constant transformation of the base. -/
theorem exists_adjunction_of_isFibrewiseUniversal {S : SSet.{u}} [Quasicategory S]
    {q : C.obj ⟶ S} {p : D.obj ⟶ S} [InnerFibration q] [InnerFibration p] (G : D ⟶ C)
    (hG : G.hom ≫ q = p) {𝒞 : C.obj _⦋1⦌ → Prop} {𝒟 : D.obj _⦋1⦌ → Prop}
    (hC : HasRelativeTransport q 𝒞) (hD : HasRelativeTransport p 𝒟)
    (hC₀ : ∀ x, 𝒞 (C.obj.σ 0 x)) (hD₀ : ∀ x, 𝒟 (D.obj.σ 0 x))
    (hG₁ : ∀ e, 𝒟 e → 𝒞 (G.hom.app _ e))
    (m : C.obj _⦋0⦌ → (relComma q p G.hom) _⦋0⦌)
    (hm : ∀ c, (relComma.src q p G.hom).app _ (m c) = c)
    (huniv : ∀ c, relComma.IsFibrewiseUniversal (m c)) :
    ∃ (F : C ⟶ D) (adj : InfinityCat.Adjunction F G), F.hom ≫ p = q ∧
      adj.unit ≫ q = fst _ _ ≫ q ∧
      ∀ c : C.obj _⦋0⦌, relComma.cod (SSet.const (X := Δ[0]) (m c)) = SSet.const (F.hom.app _ c) ∧
        relComma.arrow (SSet.const (X := Δ[0]) (m c)) =
          Δ[1] ◁ SSet.const c ≫ lift (snd _ _) (fst _ _) ≫ adj.unit := by
  obtain ⟨F₀, η, hF, hη₀, hη₁, hηq, hηm⟩ :=
    exists_relativeLeftAdjoint hG hC hD hC₀ hD₀ hG₁ m hm huniv
  let F : C ⟶ D := ObjectProperty.homMk F₀
  obtain ⟨adj, hadj⟩ := exists_adjunction_of_isInitialOver F G η hη₀ hη₁ fun c m' hcod harr =>
    relComma.isInitialOver_src_point hG hC hD hC₀ hD₀ hG₁
      (relComma.isInitialOver_src hG hC hD hC₀ hD₀ hG₁ (huniv c))
      (hcod.trans (hηm c).1.symm) (harr.trans (hηm c).2.symm)
  refine ⟨F, adj, hF, ?_, fun c => ⟨(hηm c).1, ?_⟩⟩
  · rw [hadj, Category.assoc, hηq, lift_snd_assoc]
  · rw [hadj, (hηm c).2]
    rfl

end InfinityCat
