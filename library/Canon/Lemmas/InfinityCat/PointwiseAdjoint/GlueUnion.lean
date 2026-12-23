import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Glue

/-!
# Gluing maps to comma categories along a cover by two parts

A map to the comma category over `σ : L ⟶ K` is given by maps to those over two jointly
surjective simplicial subsets that agree on the common simplices.

## Main results

* `InfinityCat.LocalComma.exists_glue_union`, `InfinityCat.LocalComma.hom_ext_union`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.LocalComma

variable {X S K Z L L₁ L₂ A : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (MarkedPair.sectionsOver q (z ≫ v)) _⦋0⦌} {σ : L ⟶ K} {σ₁ : L₁ ⟶ K} {σ₂ : L₂ ⟶ K}
  {k₁ : L₁ ⟶ L} {k₂ : L₂ ⟶ L} {hk₁ : k₁ ≫ σ = σ₁} {hk₂ : k₂ ≫ σ = σ₂}

/-- The base of a simplex of the image. -/
theorem yonedaEquiv_symm_app_comp {m : L₁ ⟶ L} (hm : m ≫ σ = σ₁) {n : ℕ} (x : L₁ _⦋n⦌) :
    (SSet.yonedaEquiv.symm x) ≫ σ₁ = (SSet.yonedaEquiv.symm (m.app _ x)) ≫ σ := by
  rw [← hm, ← Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- Restrictions to a part and to a simplex of it compose to that of the image simplex. -/
theorem map_comp_simplex {n : ℕ} (x : L₁ _⦋n⦌) {σx : Δ[n] ⟶ K}
    (hx : (SSet.yonedaEquiv.symm x) ≫ σ₁ = σx)
    (hx' : (SSet.yonedaEquiv.symm (k₁.app _ x)) ≫ σ = σx) :
    map q v z d k₁ hk₁ ≫ map q v z d (SSet.yonedaEquiv.symm x) hx = map q v z d
      (SSet.yonedaEquiv.symm (k₁.app _ x)) hx' :=
  map_comp _ _ _ _ _ (SSet.yonedaEquiv_symm_comp _ _)

/-- Maps to a comma category are determined on two parts that cover. -/
theorem hom_ext_union
    (hcov : ∀ (n : ℕ) (x : L _⦋n⦌), (∃ x₁, k₁.app _ x₁ = x) ∨ ∃ x₂, k₂.app _ x₂ = x)
    {F F' : A ⟶ comma q v z d σ}
    (h₁ : F ≫ map q v z d k₁ hk₁ = F' ≫ map q v z d k₁ hk₁)
    (h₂ : F ≫ map q v z d k₂ hk₂ = F' ≫ map q v z d k₂ hk₂) : F = F' := by
  refine hom_ext_simplices fun n x => ?_
  rcases hcov n x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [← map_comp_simplex (hk₁ := hk₁) y (yonedaEquiv_symm_app_comp hk₁ y) rfl,
      reassoc_of% h₁]
  · rw [← map_comp_simplex (hk₁ := hk₂) y (yonedaEquiv_symm_app_comp hk₂ y) rfl,
      reassoc_of% h₂]

/-- **Maps on two parts that agree on their common simplices glue.** -/
theorem exists_glue_union [Mono k₁] [Mono k₂]
    (hcov : ∀ (n : ℕ) (x : L _⦋n⦌), (∃ x₁, k₁.app _ x₁ = x) ∨ ∃ x₂, k₂.app _ x₂ = x)
    (F₁ : A ⟶ comma q v z d σ₁) (F₂ : A ⟶ comma q v z d σ₂)
    (hF : ∀ (n : ℕ) (x₁ : L₁ _⦋n⦌) (x₂ : L₂ _⦋n⦌), k₁.app _ x₁ = k₂.app _ x₂ →
      ∀ (σx : Δ[n] ⟶ K) (h₁ : (SSet.yonedaEquiv.symm x₁) ≫ σ₁ = σx)
        (h₂ : (SSet.yonedaEquiv.symm x₂) ≫ σ₂ = σx),
        F₁ ≫ map q v z d (SSet.yonedaEquiv.symm x₁) h₁ = F₂ ≫ map q v z d (SSet.yonedaEquiv.symm x₂)
          h₂) :
    ∃ G : A ⟶ comma q v z d σ,
      G ≫ map q v z d k₁ hk₁ = F₁ ∧ G ≫ map q v z d k₂ hk₂ = F₂ := by
  classical
  let f : ∀ (n : ℕ) (x : L _⦋n⦌), A ⟶ comma q v z d ((SSet.yonedaEquiv.symm x) ≫ σ) := fun n x =>
    if h : ∃ x₁, k₁.app _ x₁ = x then
      F₁ ≫ map q v z d (SSet.yonedaEquiv.symm h.choose) ((yonedaEquiv_symm_app_comp hk₁ _).trans
        (congrArg (fun w => (SSet.yonedaEquiv.symm w) ≫ σ) h.choose_spec))
    else
      F₂ ≫ map q v z d (SSet.yonedaEquiv.symm ((hcov n x).resolve_left h).choose)
        ((yonedaEquiv_symm_app_comp hk₂ _).trans
        (congrArg (fun w => (SSet.yonedaEquiv.symm w) ≫ σ) ((hcov n x).resolve_left h).choose_spec))
  have spec₁ : ∀ (n : ℕ) (x : L _⦋n⦌) (x₁ : L₁ _⦋n⦌), k₁.app _ x₁ = x →
      ∀ h, f n x = F₁ ≫ map q v z d (SSet.yonedaEquiv.symm x₁) h := by
    intro n x x₁ hx h
    have hh : ∃ y, k₁.app _ y = x := ⟨x₁, hx⟩
    obtain rfl : x₁ = hh.choose :=
      (mono_iff_injective (k₁.app (op ⦋n⦌))).1 inferInstance (hx.trans hh.choose_spec.symm)
    exact dif_pos hh
  have spec₂ : ∀ (n : ℕ) (x : L _⦋n⦌) (x₂ : L₂ _⦋n⦌), k₂.app _ x₂ = x →
      ∀ h, f n x = F₂ ≫ map q v z d (SSet.yonedaEquiv.symm x₂) h := by
    intro n x x₂ hx h
    by_cases hh : ∃ y, k₁.app _ y = x
    · refine (dif_pos hh).trans ?_
      exact hF n _ x₂ (hh.choose_spec.trans hx.symm) _ _ _
    · obtain rfl : x₂ = ((hcov n x).resolve_left hh).choose :=
        (mono_iff_injective (k₂.app (op ⦋n⦌))).1 inferInstance
          (hx.trans ((hcov n x).resolve_left hh).choose_spec.symm)
      exact dif_neg hh
  have nat : ∀ {L' : SSet.{u}} {σ' : L' ⟶ K} {k : L' ⟶ L} (hk : k ≫ σ = σ')
      (F : A ⟶ comma q v z d σ'),
      (∀ (n : ℕ) (x : L _⦋n⦌) (x' : L' _⦋n⦌), k.app _ x' = x →
        ∀ h, f n x = F ≫ map q v z d (SSet.yonedaEquiv.symm x') h) →
      ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x' : L' _⦋n⦌) (h : SSet.stdSimplex.map θ ≫ (SSet.yonedaEquiv.symm
        (k.app _ x')) ≫ σ =
        (SSet.yonedaEquiv.symm (L.map θ.op (k.app _ x'))) ≫ σ),
        f n (k.app _ x') ≫ map q v z d (SSet.stdSimplex.map θ) h =
          f m (L.map θ.op (k.app _ x')) := by
    intro L' σ' k hk F hspec m n θ x' h
    have e : k.app _ (L'.map θ.op x') = L.map θ.op (k.app _ x') := NatTrans.naturality_apply _ _ _
    have hy : (SSet.yonedaEquiv.symm (L'.map θ.op x')) ≫ σ' =
      (SSet.yonedaEquiv.symm (L.map θ.op (k.app _ x'))) ≫ σ :=
      (yonedaEquiv_symm_app_comp hk _).trans (congrArg (fun w => (SSet.yonedaEquiv.symm w) ≫ σ) e)
    rw [hspec n _ x' rfl (yonedaEquiv_symm_app_comp hk x'), hspec m _ _ e hy, Category.assoc]
    exact congrArg (F ≫ ·) (map_comp _ _ _ _ _ (SSet.yonedaEquiv_symm_naturality_left _ _))
  obtain ⟨G, hG⟩ := exists_glue f fun m n θ x h => by
    rcases hcov n x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact nat hk₁ F₁ spec₁ m n θ y h
    · exact nat hk₂ F₂ spec₂ m n θ y h
  refine ⟨G, hom_ext_simplices fun n x => ?_, hom_ext_simplices fun n x => ?_⟩
  · have key : ∀ {σx : Δ[n] ⟶ K} (hx : (SSet.yonedaEquiv.symm x) ≫ σ₁ = σx)
    (hx' : (SSet.yonedaEquiv.symm (k₁.app _ x)) ≫ σ = σx),
        G ≫ map q v z d (SSet.yonedaEquiv.symm (k₁.app _ x)) hx' = F₁ ≫ map q v z d
          (SSet.yonedaEquiv.symm x) hx := by
      intro σx hx hx'
      subst hx'
      rw [hG]
      exact spec₁ n _ x rfl hx
    rw [Category.assoc, map_comp_simplex x rfl (yonedaEquiv_symm_app_comp hk₁ x).symm]
    exact key rfl _
  · have key : ∀ {σx : Δ[n] ⟶ K} (hx : (SSet.yonedaEquiv.symm x) ≫ σ₂ = σx)
    (hx' : (SSet.yonedaEquiv.symm (k₂.app _ x)) ≫ σ = σx),
        G ≫ map q v z d (SSet.yonedaEquiv.symm (k₂.app _ x)) hx' = F₂ ≫ map q v z d
          (SSet.yonedaEquiv.symm x) hx := by
      intro σx hx hx'
      subst hx'
      rw [hG]
      exact spec₂ n _ x rfl hx
    rw [Category.assoc, map_comp_simplex x rfl (yonedaEquiv_symm_app_comp hk₂ x).symm]
    exact key rfl _

end InfinityCat.LocalComma
