import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial

/-!
# Relatively universal arrows are universal

Let `G : D ⟶ C` be a map over a quasicategory `S` for which cylinders lift from their ends `1`,
as for a map of Cartesian fibrations that preserves Cartesian edges. An arrow `c ⟶ G d` over a
degenerate edge that is initial in the relative comma object is then initial among all the
arrows out of `c` into values of `G`: an arrow over an edge of `S` factors through a lift of the
edge with the given target, and so an arrow in the relative comma object. This is why a left
adjoint relative to `S` is a left adjoint (Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main definitions and results

* `InfinityCat.minCylinder`: the square that is the minimum of the two coordinates.
* `InfinityCat.relComma.toPoint`: the projection to the point.
* `InfinityCat.relComma.isInitialOver_src_point`: relative initiality implies initiality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {C D S T T' : SSet.{u}}

/-- The map of squares to cylinders which takes the minimum of the two coordinates. -/
def minCylinder (T : SSet.{u}) : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ Δ[1] ⊗ T where
  app _ := ↾fun z => (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun l => min (stdSimplex.asOrderHom z.1 l) (stdSimplex.asOrderHom z.2.1 l),
      fun _ _ h => min_le_min ((stdSimplex.asOrderHom z.1).monotone h)
        ((stdSimplex.asOrderHom z.2.1).monotone h)⟩), z.2.2)
  naturality _ _ _ := rfl

/-- The minimum is natural in the base. -/
theorem minCylinder_naturality (f : T' ⟶ T) :
    (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ f) ≫ minCylinder T =
      minCylinder T' ≫ (Δ[1] : SSet.{u}) ◁ f := rfl

/-- The minimum lies over the base. -/
theorem minCylinder_snd (T : SSet.{u}) : minCylinder T ≫ snd _ _ = snd _ _ ≫ snd _ _ := rfl

/-- At the outer end `1` the minimum is the inner coordinate. -/
theorem endIncl_one_minCylinder (T : SSet.{u}) : endIncl 1 _ ≫ minCylinder T = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact min_eq_right (Fin.le_last (stdSimplex.asOrderHom z.1 l))

/-- At the outer end `0` the minimum is `0`. -/
theorem endIncl_zero_minCylinder (T : SSet.{u}) :
    endIncl 0 _ ≫ minCylinder T = snd _ _ ≫ endIncl 0 T := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact min_eq_left (Fin.zero_le (stdSimplex.asOrderHom z.1 l))

/-- At the inner end `1` the minimum is the outer coordinate. -/
theorem whiskerLeft_endIncl_one_minCylinder (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 1 T ≫ minCylinder T = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact min_eq_left (Fin.le_last (stdSimplex.asOrderHom z.1 l))

/-- At the inner end `0` the minimum is `0`. -/
theorem whiskerLeft_endIncl_zero_minCylinder (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 0 T ≫ minCylinder T = snd _ _ ≫ endIncl 0 T := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact min_eq_right (Fin.zero_le (stdSimplex.asOrderHom z.1 l))

namespace relComma

variable {q : C ⟶ S} {p : D ⟶ S} {G : D ⟶ C}

/-- The projection to the point. -/
noncomputable abbrev toPoint (X : SSet.{u}) : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X

/-- An arrow that is initial in the relative comma object is initial among all the arrows out of
its source into values of `G`. -/
theorem isInitialOver_src_point [Quasicategory S] [InnerFibration q] [InnerFibration p]
    (hG : G ≫ q = p) {𝒞 : C _⦋1⦌ → Prop} {𝒟 : D _⦋1⦌ → Prop}
    (hC : HasRelativeTransport q 𝒞) (hD : HasRelativeTransport p 𝒟)
    (hC₀ : ∀ x, 𝒞 (C.σ 0 x)) (hD₀ : ∀ x, 𝒟 (D.σ 0 x))
    (hG₁ : ∀ e, 𝒟 e → 𝒞 (G.app _ e))
    {m : (relComma q p G) _⦋0⦌} (hm : IsInitialOver (src q p G) m)
    {m' : (relComma (toPoint C) (toPoint D) G) _⦋0⦌}
    (hcod : cod (SSet.const (X := Δ[0]) m') = cod (SSet.const (X := Δ[0]) m))
    (harr : arrow (SSet.const (X := Δ[0]) m') = arrow (SSet.const (X := Δ[0]) m)) :
    IsInitialOver (src (toPoint C) (toPoint D) G) m' := by
  intro n σ τ hσ hσm
  let i₀ : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := boundaryZero n
  let mp : (Δ[0] : SSet.{u}) ⟶ relComma q p G := SSet.const m
  have hi₀σ : i₀ ≫ σ = SSet.const m' := by rw [const_comp, hσm]
  have hcod₀ : i₀ ≫ cod σ = cod mp := by rw [← cod_comp, hi₀σ, hcod]
  have harr₀ : (Δ[1] : SSet.{u}) ◁ i₀ ≫ arrow σ = arrow mp := by rw [← arrow_comp, hi₀σ, harr]
  have hdsimplex : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hfirst : ∀ k (b : (Δ[n + 1] : SSet.{u}) _⦋k + 1⦌),
      b ∉ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋k + 1⦌) →
      (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b, hdsimplex _⟩ :
        (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = i₀.app _ (stdSimplex.obj₀Equiv.symm 0) := fun k b hb =>
    Subtype.ext (map_const_zero_eq b hb)
  let v' : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ S := arrow σ ≫ q
  have hv'₀ : endIncl 0 _ ≫ v' = ∂Δ[n + 1].ι ≫ τ ≫ q := by
    rw [← Category.assoc, endIncl_zero_arrow, hσ, Category.assoc]
  have hv'₁ : endIncl 1 _ ≫ v' = cod σ ≫ p := by
    rw [← Category.assoc, endIncl_one_arrow, Category.assoc, hG]
  have hv'pt : (Δ[1] : SSet.{u}) ◁ i₀ ≫ v' = snd _ _ ≫ cod mp ≫ p := by
    rw [← Category.assoc, harr₀, arrow_comp_proj]
  -- the square in the base
  have : InnerFibration (toPoint S) := (quasicategory_iff_of_isTerminal (toPoint S)
    stdSimplex.isTerminalObj₀).1 inferInstance
  obtain ⟨v, hvA, hv₀, -⟩ := exists_lift_homotopy_zero (p := toPoint S) ∂Δ[n + 1] hdsimplex v'
    (τ ≫ q) (toPoint _) hv'₀ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (fun k b _ hb => by
      refine (congrArg (fun z => IsCoCartesianEdge (toPoint S) (cylinderEdge v' z))
        (hfirst k b hb)).mpr ?_
      rw [← cylinderEdge_whiskerLeft, hv'pt, cylinderEdge_snd]
      exact HomInitial.isCoCartesianEdge_degenerate rfl)
  -- the boundary of `D` moved back to the source
  obtain ⟨d₁, hd₁p, hd₁₀, hd₁₁, hd₁c⟩ := hD i₀ (cod σ) v' (snd _ _ ≫ i₀ ≫ cod σ) hv'₁
    (by rw [Category.assoc, Category.assoc, hv'pt, ← hcod₀, Category.assoc])
    (by rw [lift_snd_assoc, Category.id_comp])
    (fun k => by rw [cylinderEdge_snd]; exact hD₀ _)
  let u : Fin 2 → (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ C) :=
    ![snd _ _ ≫ ∂Δ[n + 1].ι ≫ τ, d₁ ≫ G]
  obtain ⟨H₁, hH₁q, hH₁u, hH₁c, hH₁₁⟩ := hC.exists_square i₀ u (snd _ _ ≫ arrow mp) (arrow σ)
    (minCylinder _ ≫ v')
    (fun ε => by
      rw [whiskerLeft_snd_assoc]
      match ε with
      | 0 =>
        change _ = (Δ[1] : SSet.{u}) ◁ i₀ ≫ snd _ _ ≫ ∂Δ[n + 1].ι ≫ τ
        rw [whiskerLeft_snd_assoc, ← harr₀, ← endIncl_naturality_assoc, endIncl_zero_arrow, hσ]
      | 1 =>
        change _ = (Δ[1] : SSet.{u}) ◁ i₀ ≫ d₁ ≫ G
        rw [← Category.assoc _ d₁, hd₁₀, endIncl_one_arrow, ← hcod₀]
        simp only [Category.assoc])
    (fun ε => by
      match ε with
      | 0 =>
        change endIncl 1 _ ≫ snd _ _ ≫ ∂Δ[n + 1].ι ≫ τ = _
        rw [lift_snd_assoc, Category.id_comp, endIncl_zero_arrow, hσ]
      | 1 =>
        change endIncl 1 _ ≫ d₁ ≫ G = _
        rw [reassoc_of% hd₁₁, endIncl_one_arrow])
    (by rw [lift_snd_assoc, Category.id_comp, harr₀])
    (fun ε => by
      match ε with
      | 0 =>
        rw [reassoc_of% whiskerLeft_endIncl_zero_minCylinder, hv'₀]
        change (snd _ _ ≫ ∂Δ[n + 1].ι ≫ τ) ≫ q = _
        simp only [Category.assoc]
      | 1 =>
        rw [reassoc_of% whiskerLeft_endIncl_one_minCylinder]
        change (d₁ ≫ G) ≫ q = _
        rw [Category.assoc, hG, hd₁p])
    (by
      rw [reassoc_of% minCylinder_naturality, hv'pt, reassoc_of% minCylinder_snd, Category.assoc,
        arrow_comp_proj])
    (by rw [reassoc_of% endIncl_one_minCylinder])
    (fun ε k => by
      match ε with
      | 0 =>
        change 𝒞 (cylinderEdge (snd _ _ ≫ ∂Δ[n + 1].ι ≫ τ) k)
        rw [cylinderEdge_snd]
        exact hC₀ _
      | 1 =>
        change 𝒞 (cylinderEdge (d₁ ≫ G) k)
        rw [cylinderEdge_comp]
        exact hG₁ _ (hd₁c k))
    (fun k => by rw [cylinderEdge_snd]; exact hC₀ _)
  -- the boundary in the relative comma object and its filler
  obtain ⟨σ₀, hσ₀d, hσ₀a⟩ := exists_lift (q := q) (p := p) (G := G) (endIncl 0 _ ≫ d₁)
    (endIncl 0 _ ≫ H₁)
    (by rw [endIncl_naturality_assoc, hH₁u 1]; simp [u])
    (by
      rw [Category.assoc, hH₁q, reassoc_of% endIncl_zero_minCylinder, Category.assoc, hd₁p])
  have hσ₀m : i₀ ≫ σ₀ = mp := by
    refine hom_ext ?_ ?_
    · rw [cod_comp, hσ₀d, endIncl_naturality_assoc, hd₁₀, lift_snd_assoc, Category.id_comp, hcod₀]
    · rw [arrow_comp, hσ₀a, endIncl_naturality_assoc, hH₁c, lift_snd_assoc, Category.id_comp]
  obtain ⟨l₀, hl₀σ, hl₀τ⟩ := hm n σ₀ τ
    (by
      rw [← endIncl_zero_arrow, hσ₀a, endIncl_naturality_assoc, hH₁u 0]
      change endIncl 0 _ ≫ snd _ _ ≫ ∂Δ[n + 1].ι ≫ τ = _
      rw [lift_snd_assoc, Category.id_comp])
    (by
      rw [const_comp] at hσ₀m
      exact SSet.yonedaEquiv.symm.injective (by
        rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, hσ₀m]))
  -- moving the filler forward
  obtain ⟨d₂, hd₂σ, hd₂₀, hd₂p⟩ := exists_lift_homotopy_zero (p := p) ∂Δ[n + 1] hdsimplex d₁
    (cod l₀) v
    (by rw [← cod_comp, hl₀σ, hσ₀d])
    (by rw [hd₁p, hvA])
    (by rw [← src_comp_proj, hl₀τ, hv₀])
    (fun k b _ hb => by
      refine (congrArg (fun z => IsCoCartesianEdge p (cylinderEdge d₁ z)) (hfirst k b hb)).mpr ?_
      rw [← cylinderEdge_whiskerLeft, hd₁₀, cylinderEdge_snd]
      exact isCoCartesianEdge_σ_zero' inferInstance _)
  let u' : Fin 2 → (Δ[1] ⊗ (Δ[n + 1] : SSet.{u}) ⟶ C) := ![snd _ _ ≫ τ, d₂ ≫ G]
  obtain ⟨H₂, hH₂q, hH₂u, hH₂c, -⟩ := exists_lift_square_zero (q := q) ∂Δ[n + 1] hdsimplex u' H₁
    (arrow l₀) (minCylinder _ ≫ v)
    (fun ε => by
      rw [hH₁u]
      match ε with
      | 0 =>
        change snd _ _ ≫ ∂Δ[n + 1].ι ≫ τ = (Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ snd _ _ ≫ τ
        rw [whiskerLeft_snd_assoc]
      | 1 =>
        change d₁ ≫ G = (Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ d₂ ≫ G
        rw [reassoc_of% hd₂σ])
    (fun ε => by
      match ε with
      | 0 =>
        change endIncl 0 _ ≫ snd _ _ ≫ τ = _
        rw [lift_snd_assoc, Category.id_comp, endIncl_zero_arrow, hl₀τ]
      | 1 =>
        change endIncl 0 _ ≫ d₂ ≫ G = _
        rw [reassoc_of% hd₂₀, endIncl_one_arrow])
    (by rw [← arrow_comp, hl₀σ, hσ₀a])
    (fun ε => by
      match ε with
      | 0 =>
        rw [reassoc_of% whiskerLeft_endIncl_zero_minCylinder, hv₀]
        change (snd _ _ ≫ τ) ≫ q = _
        rw [Category.assoc]
      | 1 =>
        rw [reassoc_of% whiskerLeft_endIncl_one_minCylinder]
        change (d₂ ≫ G) ≫ q = _
        rw [Category.assoc, hG, hd₂p])
    (by rw [hH₁q, reassoc_of% minCylinder_naturality, hvA])
    (by rw [arrow_comp_proj, ← src_comp_proj, hl₀τ, reassoc_of% endIncl_zero_minCylinder, hv₀])
    (fun k b hb t => by
      let z : (Δ[1] ⊗ Δ[0] : SSet.{u}) _⦋0⦌ := (t, stdSimplex.obj₀Equiv.symm 0)
      refine (congrArg (fun z => IsCoCartesianEdge q (cylinderEdge H₁ (t, z)))
        (hfirst k b hb)).mpr ?_
      have h := cylinderEdge_whiskerLeft ((Δ[1] : SSet.{u}) ◁ i₀) H₁ z
      rw [hH₁c, cylinderEdge_snd] at h
      refine (congrArg (IsCoCartesianEdge q) h).mp ?_
      exact isCoCartesianEdge_σ_zero' inferInstance _)
  obtain ⟨l, hld, hla⟩ := exists_lift (q := toPoint C) (p := toPoint D) (G := G)
    (endIncl 1 _ ≫ d₂) (endIncl 1 _ ≫ H₂)
    (by rw [endIncl_naturality_assoc, hH₂u 1]; simp [u'])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨l, hom_ext ?_ ?_, ?_⟩
  · rw [cod_comp, hld, endIncl_naturality_assoc, hd₂σ, hd₁₁]
  · rw [arrow_comp, hla, endIncl_naturality_assoc, hH₂c, hH₁₁]
  · rw [← endIncl_zero_arrow, hla, endIncl_naturality_assoc, hH₂u 0]
    change endIncl 1 _ ≫ snd _ _ ≫ τ = τ
    rw [lift_snd_assoc, Category.id_comp]

end relComma

end InfinityCat
