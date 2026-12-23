import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.Operators.TensorHomotopies

/-!
# Tensoring with a coCartesian section of a family

Let `q : X ⟶ S × N(Fin_*)` be a coCartesian family of symmetric monoidal infinity-categories and
`f : P ⟶ S`.  A coCartesian section `x` of the objects over `{*, 1}` has a map over `P` from
these objects to themselves, with operations over the projections and the fold that exhibit it,
on the coCartesian sections over every map `h : K ⟶ P`, as tensoring with the restriction of `x`.

## Main definitions and results

* `InfinityCat.familyOver.sectionsCategory`: the coCartesian sections over a map to `P`.
* `InfinityCat.familyOver.Tensoring`, with `nonempty_tensoring`.
* `InfinityCat.familyOver.Tensoring.exists_tensorHomotopies`: its action on sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

variable {X S P K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S]

/-- The coCartesian sections of a family over a map to the parameters, with their pointwise
tensor product. -/
abbrev sectionsCategory (hq : IsCoCartesianFamily q) (f : P ⟶ S) (h : K ⟶ P) :
    SymmetricMonoidalInfinityCategory.{u} :=
  ⟨(coCartesianSections q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) : SSet.{u}),
    coCartesianSectionsProj q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}),
    comp_whiskerRight h f NFin.{u} ▸ hq.isSymmetricMonoidal_sections (h ≫ f)⟩

variable {f : P ⟶ S}

/-- An operation followed by an invertible transformation over the parameters is an operation. -/
theorem IsOperation.exists_comp [Quasicategory P] (hq : IsCoCartesianFibration q)
    {v w r : NFin.{u} _⦋0⦌} {α : Edge v w}
    {d₀ : familyOver q f r ⟶ familyOver q f v} {d₁ e : familyOver q f r ⟶ familyOver q f w}
    {d : familyOver q f r ⊗ Δ[1] ⟶ X} (hd : IsOperation α d₀ d₁ d)
    (hd₁ : d₁ ≫ proj q f w = proj q f r)
    (H : familyOver q f r ⊗ Δ[1] ⟶ familyOver q f w) (h₀ : ι₀ ≫ H = d₁) (h₁ : ι₁ ≫ H = e)
    (hH : H ≫ proj q f w = fst _ _ ≫ proj q f r) (hi : IsInvertibleTransformation H) :
    ∃ d', IsOperation α d₀ e d' := by
  have := quasicategory_tensor_NFin S
  have : Quasicategory (familyOver q f w) :=
    have := (isCoCartesianFibration_proj (v := w) (f := f) hq).1
    quasicategory_of_innerFibration (proj q f w)
  let F := familyOver q f r
  let a : F ⊗ Δ[1] ⟶ X := d
  let b : F ⊗ Δ[1] ⟶ X := H ≫ toTotal q f w
  have hbq : b ≫ q = F ◁ (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) ≫ a ≫ q := by
    have hc : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      ext d x
      apply SSet.stdSimplex.ext
      intro l
      change (1 : Fin 2).predAbove ((0 : Fin 3).succAbove (stdSimplex.asOrderHom x l)) = (1 : Fin 2)
      generalize stdSimplex.asOrderHom x l = z
      revert z
      decide
    rw [Category.assoc, toTotal_comp, reassoc_of% hH, hd.comp_family, hc, comp_lift, comp_lift,
      comp_lift, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc, const_comp, comp_const, comp_const,
      yonedaEquiv_symm_app_vertex_one, α.tgt_eq, comp_const]
  obtain ⟨c, hcq, hc₀, hc₁, hcc⟩ := exists_composite_over hq.1 a b
    (by rw [hd.finish, ← reassoc_of% h₀])
    (F ◁ stdSimplex.σ (1 : Fin 2) ≫ a ≫ q)
    (by
      rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        𝟙 (Δ[1] : SSet.{u}) from SSet.stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)),
        MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [← whiskerLeft_comp_assoc, hbq]) hd.component fun z => by
      obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hi z)
      refine isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _) ?_
      exact ⟨(I.map (toTotal q f w)).ofEq rfl⟩
  refine ⟨c, hc₀.trans hd.start, ?_, ?_, hcc⟩
  · rw [hc₁, reassoc_of% h₁]
  · rw [hcq, ← whiskerLeft_comp_assoc, show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 (Δ[1] : SSet.{u}) from SSet.stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)),
      MonoidalCategory.whiskerLeft_id, Category.id_comp, hd.comp_family]

variable (q f) in
/-- A map `map` over the parameters that is tensoring with `x`: it and the identity and `x` are
the values of operations from one family of objects over `{*, 1, 2}`. -/
structure Tensoring (x : P ⟶ familyOver q f (NFin.pt 1)) where
  /-- The map. -/
  map : familyOver q f (NFin.pt 1) ⟶ familyOver q f (NFin.pt 1)
  map_proj : map ≫ proj q f (NFin.pt 1) = proj q f (NFin.pt 1)
  isCoCartesianEdge_map : ∀ e, IsCoCartesianEdge (proj q f (NFin.pt 1)) e →
    IsCoCartesianEdge (proj q f (NFin.pt 1)) (map.app _ e)
  /-- The family of objects over `{*, 1, 2}`. -/
  pair : familyOver q f (NFin.pt 1) ⟶ familyOver q f (NFin.pt 2)
  pair_proj : pair ≫ proj q f (NFin.pt 2) = proj q f (NFin.pt 1)
  isCoCartesianEdge_pair : ∀ e, IsCoCartesianEdge (proj q f (NFin.pt 1)) e →
    IsCoCartesianEdge (proj q f (NFin.pt 2)) (pair.app _ e)
  /-- The operation to the identity. -/
  first : familyOver q f (NFin.pt 1) ⊗ Δ[1] ⟶ X
  /-- The operation to `x`. -/
  second : familyOver q f (NFin.pt 1) ⊗ Δ[1] ⟶ X
  /-- The operation to the map. -/
  product : familyOver q f (NFin.pt 1) ⊗ Δ[1] ⟶ X
  isOperation_first : IsOperation (NFin.rho.{u} 2 0) pair (𝟙 _) first
  isOperation_second : IsOperation (NFin.rho.{u} 2 1) pair (proj q f (NFin.pt 1) ≫ x) second
  isOperation_product : IsOperation (NFin.fold.{u} 2) pair map product

variable [Quasicategory P]

/-- **Tensoring with a coCartesian section exists.** -/
theorem nonempty_tensoring (hq : IsCoCartesianFamily q)
    (x : P ⟶ familyOver q f (NFin.pt 1)) (hx : x ≫ proj q f (NFin.pt 1) = 𝟙 P)
    (hxc : ∀ e, IsCoCartesianEdge (proj q f (NFin.pt 1)) (x.app _ e)) :
    Nonempty (Tensoring q f x) := by
  choose R Θ hR using fun i : Fin 2 => exists_isTransport (f := f) hq.1 (NFin.rho.{u} 2 i)
  obtain ⟨A, ΘA, hA⟩ := exists_isTransport (f := f) hq.1 (NFin.fold.{u} 2)
  obtain ⟨c, H₀, H₁, hc, ⟨a₀, a₁, a₂, a₃⟩, ⟨b₀, b₁, b₂, b₃⟩, hcc⟩ :=
    exists_pairing hq hR (𝟙 _) (proj q f (NFin.pt 1) ≫ x)
      (by rw [Category.id_comp, Category.assoc, hx, Category.comp_id])
  rw [Category.id_comp] at hc a₂ b₂
  have hc' : ∀ e, IsCoCartesianEdge (proj q f (NFin.pt 1)) e →
      IsCoCartesianEdge (proj q f (NFin.pt 2)) (c.app _ e) := fun e he =>
    hcc e he (by rw [NatTrans.comp_app_apply]; exact hxc _)
  obtain ⟨d₀, hd₀⟩ := ((hR 0).operation.precomp c hc).exists_comp hq.1
    (by rw [Category.assoc, (hR 0).comp_proj, hc]) H₀ a₀ a₁ a₂ a₃
  obtain ⟨d₁, hd₁⟩ := ((hR 1).operation.precomp c hc).exists_comp hq.1
    (by rw [Category.assoc, (hR 1).comp_proj, hc]) H₁ b₀ b₁ b₂ b₃
  refine ⟨⟨c ≫ A, by rw [Category.assoc, hA.comp_proj, hc], fun e he => ?_,
    c, hc, hc', d₀, d₁, c ▷ Δ[1] ≫ ΘA, ?_, ?_, ?_⟩⟩
  · rw [NatTrans.comp_app_apply]
    exact hA.isCoCartesianEdge_app hq.1 _ (hc' e he)
  · exact Category.comp_id c ▸ hd₀
  · exact Category.comp_id c ▸ hd₁
  · exact Category.comp_id c ▸ hA.operation.precomp c hc

namespace Tensoring

open SymmetricMonoidalInfinityCategory Operators

variable {x : P ⟶ familyOver q f (NFin.pt 1)} (τ : Tensoring q f x)

/-- Homotopies of sections are induced by the operations of a tensoring if their families are. -/
structure IsInduced {hq : IsCoCartesianFamily q} {h : K ⟶ P}
    {φ : (sectionsCategory hq f h).underlyingQCat ⟶ (sectionsCategory hq f h).underlyingQCat}
    {b : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    (T : TensorHomotopies (sectionsCategory hq f h) φ b) : Prop where
  family_first : K ◁ T.first ≫ familiesMap q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
    (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ τ.first
  family_second : K ◁ T.second ≫ familiesMap q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
    (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ τ.second
  family_product : K ◁ T.product ≫ familiesMap q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
    (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ τ.product

/-- The sections over `h` see the map as tensoring with the restriction of `x`. -/
theorem exists_tensorHomotopies (hq : IsCoCartesianFamily q) (h : K ⟶ P)
    {φ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u})}
    (hφ : K ◁ φ ≫ sectionFamily q f (NFin.pt 1) h = sectionFamily q f (NFin.pt 1) h ≫ τ.map)
    {b : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    (hb : sectionMap q f (NFin.pt 1) h b = h ≫ x) :
    ∃ T : TensorHomotopies (sectionsCategory hq f h) (ObjectProperty.homMk φ) b,
      τ.IsInduced T := by
  obtain ⟨φc, hφc⟩ := exists_map hq.1 τ.pair τ.pair_proj τ.isCoCartesianEdge_pair h
  have hconst : K ◁ (SSet.const b : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) :
        SSet.{u}) ⟶ _) ≫ sectionFamily q f (NFin.pt 1) h =
      sectionFamily q f (NFin.pt 1) h ≫ proj q f (NFin.pt 1) ≫ x := by
    rw [reassoc_of% sectionFamily_proj h, ← hb, sectionMap, ← Category.assoc, comp_lift,
      Category.comp_id, comp_const]
    refine congrArg (· ≫ sectionFamily q f (NFin.pt 1) h) (CartesianMonoidalCategory.hom_ext _ _
      ?_ ?_) <;> simp [comp_const]
  obtain ⟨H₀, f₀, p₀, s₀, t₀, c₀⟩ := exists_operation hq.1 h _ τ.isOperation_first hφc
    (φ₁ := 𝟙 _) (by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id])
  obtain ⟨H₁, f₁, p₁, s₁, t₁, c₁⟩ := exists_operation hq.1 h _ τ.isOperation_second hφc hconst
  obtain ⟨H₂, f₂, p₂, s₂, t₂, c₂⟩ := exists_operation hq.1 h _ τ.isOperation_product hφc hφ
  exact ⟨{
    start := ObjectProperty.homMk (φc ≫ (sectionsAt q _ _).ι)
    first := H₀
    second := H₁
    product := H₂
    ι₀_first := s₀
    ι₀_second := s₁
    ι₀_product := s₂
    ι₁_first := t₀.trans (Category.id_comp _)
    ι₁_second := t₁.trans (const_comp _ _)
    ι₁_product := t₂
    first_proj := p₀
    second_proj := p₁
    product_proj := p₂
    coCartesian_first := c₀
    coCartesian_second := c₁
    coCartesian_product := c₂ }, ⟨f₀, f₁, f₂⟩⟩

end Tensoring

end InfinityCat.familyOver
