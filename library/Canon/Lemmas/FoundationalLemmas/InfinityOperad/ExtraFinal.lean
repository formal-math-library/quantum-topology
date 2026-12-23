import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# A second, final object over `⟨0⟩`

To the category of pointed finite sets adjoin a final object, lying over `⟨0⟩`. The nerve of
the category so obtained lies over `N(Fin_*)`; inert maps have coCartesian lifts, edges over the
maps `ρⁱ` out of an object over `⟨n⟩` exhibit it as a relative product for every `n ≥ 1`, and
every family of colours is a family of projections. The object `⟨0⟩` is not the product of the
empty family of colours: the new object has no map to it.

## Main definitions and results

* `FoundationalLemmas.InfinityOperad.extraFinalProj`: the map to `N(Fin_*)`.
* `FoundationalLemmas.InfinityOperad.isDiscreteRelativeLimit_extraFinal`: relative products of
  non-empty families.
* `FoundationalLemmas.InfinityOperad.not_exists_edge_star`: no edge leads from the new object to
  another one.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FoundationalLemmas.InfinityOperad

/-- The functor to the pointed finite sets that sends the adjoined final object to `⟨0⟩`. -/
def extraFinalFunctor : WithTerminal FinPtd.{0} ⥤ FinPtd.{0} :=
  WithTerminal.lift (Z := FinPtd.of 0) (𝟭 _) (fun _ _ => none) fun _ _ f => funext fun i => by
    change (f i).bind (fun _ => none) = none
    cases f i <;> rfl

/-- The nerve of the pointed finite sets with a final object adjoined. -/
abbrev extraFinal : SSet.{0} := nerve (WithTerminal FinPtd.{0})

/-- The map to `N(Fin_*)`. -/
def extraFinalProj : extraFinal ⟶ NFin.{0} := nerveMap extraFinalFunctor

/-- The section of `extraFinalProj` through the objects of `Fin_*`. -/
def extraFinalSection : NFin.{0} ⟶ extraFinal := nerveMap WithTerminal.incl

/-- The vertex of the adjoined object. -/
def starVertex : extraFinal _⦋0⦌ := ComposableArrows.mk₀ WithTerminal.star

/-- The section is a section. -/
theorem extraFinalSection_comp : extraFinalSection ≫ extraFinalProj = 𝟙 NFin.{0} := rfl

/-- A simplex none of whose objects is the adjoined one comes from `N(Fin_*)`. -/
theorem section_proj_app {m : SimplexCategoryᵒᵖ} (s : extraFinal.obj m)
    (h : ∀ a, s.obj a ≠ WithTerminal.star) :
    extraFinalSection.app m (extraFinalProj.app m s) = s := by
  refine CategoryTheory.Functor.ext (fun a => ?_) fun a b φ => ?_
  · change WithTerminal.of (extraFinalFunctor.obj (s.obj a)) = s.obj a
    cases hs : s.obj a with
    | of c => rfl
    | star => exact absurd hs (h a)
  · refine (conj_eqToHom_iff_heq' _ _ _ _).2 ?_
    have key : ∀ (A B : WithTerminal FinPtd.{0}) (g : A ⟶ B), A ≠ WithTerminal.star →
        B ≠ WithTerminal.star →
        HEq (WithTerminal.incl.map (extraFinalFunctor.map g)) g := by
      intro A B g hA hB
      cases A with
      | star => exact absurd rfl hA
      | of a' =>
        cases B with
        | star => exact absurd rfl hB
        | of b' => rfl
    exact key _ _ _ (h a) (h b)

/-- A morphism to an object of `Fin_*` has its source in `Fin_*`. -/
theorem ne_star_of_hom {A B : WithTerminal FinPtd.{0}} (g : A ⟶ B)
    (hB : B ≠ WithTerminal.star) : A ≠ WithTerminal.star := by
  rintro rfl
  cases B with
  | star => exact hB rfl
  | of b => exact PEmpty.elim g

/-- No edge leads from the adjoined object to another one. -/
theorem not_exists_edge_star (c : FinPtd.{0}) :
    ¬ ∃ h : extraFinal _⦋1⦌, extraFinal.δ 1 h = starVertex ∧
      extraFinal.δ 0 h = (ComposableArrows.mk₀ (WithTerminal.of c) : extraFinal _⦋0⦌) := by
  rintro ⟨h, h₁, h₀⟩
  obtain ⟨A, B, g, rfl⟩ := ComposableArrows.mk₁_surjective h
  have hA : A = WithTerminal.star := congrArg (fun s : ComposableArrows _ 0 => s.obj 0) h₁
  have hB : B = WithTerminal.of c := congrArg (fun s : ComposableArrows _ 0 => s.obj 0) h₀
  subst hA hB
  exact PEmpty.elim g

/-- Two maps into `⟨0⟩` are equal. -/
theorem eq_of_target_card_zero {a b : FinPtd.{0}} (hb : b.card = 0) (f g : a ⟶ b) : f = g :=
  funext fun i => by
    rcases f i with _ | j
    · rcases g i with _ | j'
      · rfl
      · exact absurd j'.isLt (by omega)
    · exact absurd j.isLt (by omega)

/-- The edge of a morphism of `Fin_*` is coCartesian. -/
theorem isCoCartesianEdge_incl_map {a b : FinPtd.{0}} (f : a ⟶ b) :
    IsCoCartesianEdge extraFinalProj
      (ComposableArrows.mk₁ (WithTerminal.incl.map f) : extraFinal _⦋1⦌) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff extraFinalFunctor _).2 fun z => ?_
  cases z with
  | of c => exact fun g w hw => ⟨w, ⟨rfl, hw⟩, fun h hh => hh.1⟩
  | star =>
    exact fun g w _ => ⟨PUnit.unit, ⟨eq_of_target_card_zero rfl _ _, rfl⟩, fun h _ => rfl⟩

/-- A vertex other than the adjoined one is an object of `Fin_*`. -/
theorem exists_eq_of_proj_ne {x : extraFinal _⦋0⦌} {n : ℕ} (hn : 0 < n)
    (hx : extraFinalProj.app _ x = NFin.pt n) :
    x = ComposableArrows.mk₀ (WithTerminal.of (FinPtd.of n)) := by
  obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective x
  have h : extraFinalFunctor.obj A = FinPtd.of n :=
    congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) hx
  cases A with
  | of a => exact congrArg (fun c => ComposableArrows.mk₀ (WithTerminal.of c)) h
  | star => exact absurd (congrArg FinPtd.card h) (by change ¬ (0 = n); omega)

/-- Inert maps have coCartesian lifts. -/
theorem exists_inert_lift_extraFinal (x : extraFinal _⦋0⦌) (g : NFin.{0} _⦋1⦌)
    (hg : NFin.IsInertEdge g) (hx : NFin.δ 1 g = extraFinalProj.app _ x) :
    ∃ e : extraFinal _⦋1⦌, extraFinal.δ 1 e = x ∧ extraFinalProj.app _ e = g ∧
      IsCoCartesianEdge extraFinalProj e := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective x
  have ha : a = extraFinalFunctor.obj A :=
    congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) hx
  cases A with
  | of a' =>
    obtain rfl : a = a' := ha
    exact ⟨ComposableArrows.mk₁ (WithTerminal.incl.map f), ComposableArrows.ext₀ rfl,
      (nerveMap_app_mk₁ extraFinalFunctor _).trans rfl, isCoCartesianEdge_incl_map f⟩
  | star =>
    obtain rfl : a = FinPtd.of 0 := ha
    have hb : b = FinPtd.of 0 := by
      obtain ⟨m⟩ := b
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · exact Fin.elim0 (hg (⟨0, hm⟩ : Fin m)).exists.choose
    subst hb
    refine ⟨ComposableArrows.mk₁ (𝟙 WithTerminal.star), ComposableArrows.ext₀ rfl,
      ComposableArrows.ext₁ rfl rfl (eq_of_target_card_zero rfl _ _), ?_⟩
    refine (isCoCartesianEdge_nerveMap_mk₁_iff extraFinalFunctor _).2 fun z k w hw => ?_
    exact ⟨k, ⟨by simpa using hw.symm, Category.id_comp k⟩,
      fun h hh => (Category.id_comp h).symm.trans hh.2⟩

/-- For `n ≥ 1`, edges over the maps `ρⁱ` exhibit their source as a relative product: every
simplex that has to be filled has all its objects in `Fin_*`. -/
theorem isDiscreteRelativeLimit_extraFinal {n : ℕ} (hn : 0 < n) (x : extraFinal _⦋0⦌)
    (e : Fin n → extraFinal _⦋1⦌)
    (he : ∀ i, extraFinalProj.app _ (e i) = (NFin.rho n i).edge) :
    SSet.IsDiscreteRelativeLimit extraFinalProj x e := by
  intro k ω₀ σ τ₀ τ _ h₂ h₃ h₄ h₅ h₆
  have hlast : ∀ i, (e i).obj 1 ≠ WithTerminal.star := fun i h => by
    have h' : extraFinalFunctor.obj ((e i).obj 1) = FinPtd.of 1 :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 1 => s.obj 1) (he i)
    rw [h] at h'
    exact absurd (congrArg FinPtd.card h') (by change ¬ (0 = 1); omega)
  have hσv : ∀ i (v : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) _⦋0⦌),
      ((σ i).app _ v).obj 0 ≠ WithTerminal.star := by
    intro i v
    obtain ⟨a, ha⟩ : ∃ a, v.1 = stdSimplex.obj₀Equiv.symm a :=
      ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
    let ε := horn.edge (k + 2) (Fin.last (k + 2)) a (Fin.last (k + 2)) (Fin.le_last _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact Finset.card_le_two.trans (by omega))
    let ε' := horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
      (Fin.last (k + 2)) (Fin.le_last _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact Finset.card_le_two.trans (by omega))
    have hv : v = (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).δ 1 ε := by
      apply Subtype.ext
      rw [ha]
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hεε : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).δ 0 ε =
        (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).δ 0 ε' :=
      Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)
    have h1 : ((σ i).app _ ε).obj 1 = (e i).obj 1 := by
      have := congrArg (fun s => ((σ i).app _ s).obj 0) hεε
      rw [← h₂ i]
      simp only [SimplicialObject.δ, NatTrans.naturality_apply] at this
      exact this
    have h0 : ((σ i).app _ v).obj 0 = ((σ i).app _ ε).obj 0 := by
      rw [hv]
      simp only [SimplicialObject.δ, NatTrans.naturality_apply]
      rfl
    rw [h0]
    exact ne_star_of_hom (((σ i).app _ ε).map' 0 1) (h1 ▸ hlast i)
  have hσ : ∀ i, σ i ≫ extraFinalProj ≫ extraFinalSection = σ i := fun i => by
    ext m t
    refine section_proj_app _ fun a => ?_
    have := hσv i ((Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).map
      (SimplexCategory.const ⦋0⦌ m.unop a).op t)
    rw [NatTrans.naturality_apply] at this
    exact this
  have hω : ω₀ ≫ extraFinalProj ≫ extraFinalSection = ω₀ := by
    ext m s
    refine section_proj_app _ fun a => ?_
    let v := (∂Δ[k + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ m.unop a).op s
    have hmem : (stdSimplex.δ (Fin.last (k + 2))).app _ v.1 ∈
        (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      rw [← stdSimplex.obj₀Equiv.symm_apply_apply ((stdSimplex.δ (Fin.last (k + 2))).app _ v.1)]
      simp
    have := hσv ⟨0, hn⟩ ⟨_, hmem⟩
    rw [h₃ ⟨0, hn⟩ _ v ⟨_, hmem⟩ rfl] at this
    rw [NatTrans.naturality_apply] at this
    exact this
  refine ⟨τ₀ ≫ extraFinalSection, ?_, ?_, fun i => ⟨τ i ≫ extraFinalSection, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, h₄, Category.assoc, hω]
  · rw [Category.assoc, extraFinalSection_comp, Category.comp_id]
  · rw [← Category.assoc, h₅ i, Category.assoc, hσ i]
  · rw [Category.assoc, extraFinalSection_comp, Category.comp_id]
  · rw [← Category.assoc, h₆ i]

/-- Every family of colours is a family of projections. -/
theorem exists_projections_extraFinal (n : ℕ) (c : Fin n → extraFinal _⦋0⦌)
    (hc : ∀ i, extraFinalProj.app _ (c i) = NFin.pt 1) :
    ∃ (x : extraFinal _⦋0⦌) (e : Fin n → extraFinal _⦋1⦌),
      extraFinalProj.app _ x = NFin.pt n ∧ ∀ i, extraFinal.δ 1 (e i) = x ∧
        extraFinal.δ 0 (e i) = c i ∧ extraFinalProj.app _ (e i) = (NFin.rho n i).edge ∧
        IsCoCartesianEdge extraFinalProj (e i) :=
  ⟨ComposableArrows.mk₀ (WithTerminal.of (FinPtd.of n)),
    fun i => ComposableArrows.mk₁ (WithTerminal.incl.map (FinPtd.rho.{0} n i)),
    ComposableArrows.ext₀ rfl, fun i => ⟨ComposableArrows.ext₀ rfl,
      Eq.trans (b := (ComposableArrows.mk₀ (WithTerminal.of (FinPtd.of 1)) : extraFinal _⦋0⦌))
        (ComposableArrows.ext₀ rfl) (exists_eq_of_proj_ne Nat.one_pos (hc i)).symm,
      (nerveMap_app_mk₁ extraFinalFunctor _).trans rfl, isCoCartesianEdge_incl_map _⟩⟩

end FoundationalLemmas.InfinityOperad
