import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# CoCartesian lifts of inert morphisms

Over a fibration of infinity-operads every inert morphism of the base has a coCartesian lift with
a given source: the inert lift over pointed sets is one, up to an invertible edge that lifts too.
So an edge of a base change over an inert morphism is coCartesian exactly when its image is.

## Main results

* `FurtherTheory.InertLifts.exists_isCoCartesianEdge`
* `FurtherTheory.InertLifts.isCoCartesianEdge_app_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open InfinityCat InfinityCat.Straightening

namespace FurtherTheory.InertLifts

/-- The two notions of a coCartesian edge agree. -/
theorem isCocartesianEdge_iff {X S : SSet.{u}} (q : X ⟶ S) (e : X _⦋1⦌) :
    IsCocartesianEdge q e ↔ IsCoCartesianEdge q e :=
  ⟨fun h n σ₀ τ w hd => by
    obtain ⟨⟨l⟩⟩ := h n σ₀ τ hd ⟨w⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩, fun h n σ τ hd sq => by
    obtain ⟨l, h₁, h₂⟩ := h n σ τ sq.w hd
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩⟩

/-- Every map from a quasicategory to the nerve of pointed finite sets is an inner fibration. -/
theorem innerFibration_finPointedNerve {B : SSet.{u}} [Quasicategory B]
    (p : B ⟶ finPointedNerve.{u}) : InnerFibration p := by
  have h := innerFibration_of_quasicategory_nerve (p ≫ nfinIso.inv)
  have h' := innerFibrations.comp_mem _ nfinIso.hom h.mem (MorphismProperty.of_isIso _ _)
  have e : (p ≫ nfinIso.inv) ≫ nfinIso.hom = p :=
    (Category.assoc _ _ _).trans (by rw [Iso.inv_hom_id, Category.comp_id])
  exact ⟨e ▸ h'⟩

variable {V B : SSet.{u}} {pB : B ⟶ finPointedNerve.{u}} {q : V ⟶ B}

/-- Over a fibration of infinity-operads an inert morphism has a coCartesian lift with any given
source over its own. -/
theorem exists_isCoCartesianEdge (hq : IsFibrationOfOperads pB q) (x : V _⦋0⦌) (f : B _⦋1⦌)
    (hf : IsInertOver pB f) (h₁ : B.δ 1 f = q.app _ x) :
    ∃ e : V _⦋1⦌, V.δ 1 e = x ∧ q.app _ e = f ∧ IsCoCartesianEdge q e := by
  have hB := hq.2.2.2
  have hi : InnerFibration q := ⟨hq.1.1⟩
  have hpB := innerFibration_finPointedNerve pB
  have hF : Quasicategory finPointedNerve.{u} :=
    SSet.quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  obtain ⟨e₀, he₀, he₀f, he₀c⟩ := hq.2.1.2.1 x (pB.app _ f) hf.1 (by
    rw [← δ_naturality_apply, h₁]; rfl)
  have hin : IsInertOver pB (q.app _ e₀) := hq.2.2.1 e₀ ⟨by rw [he₀f]; exact hf.1, he₀c⟩
  have he₀q : IsCoCartesianEdge q e₀ :=
    ((isCocartesianEdge_iff _ _).1 he₀c).of_comp hi ((isCocartesianEdge_iff _ _).1 hin.2)
  -- the comparison of the two inert morphisms of the base
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := ((isCocartesianEdge_iff _ _).1 hin.2).exists_two_simplex f
    (by rw [h₁, ← δ_naturality_apply, he₀]) (finPointedNerve.σ 1 (pB.app _ f))
    ((δ_comp_σ_succ_apply 1 _).trans he₀f.symm) (δ_comp_σ_self_apply 1 _)
  have hr : IsCoCartesianEdge pB (B.δ 0 τ) :=
    IsCoCartesianEdge.second_of_triangle hpB τ
      (by rw [hτ₂]; exact (isCocartesianEdge_iff _ _).1 hin.2)
      (by rw [hτ₁]; exact (isCocartesianEdge_iff _ _).1 hf.2)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := finPointedNerve.δ 0 (pB.app _ f))
    (by rw [δ_naturality_apply, hτ]; exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _)
  -- its lift, and the composite
  obtain ⟨ε, hε, hεr, hεi⟩ := hq.1.2 (V.δ 0 e₀) (B.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) τ).symm.trans
      ((congrArg (B.δ 0) hτ₂).trans (δ_naturality_apply q 0 e₀).symm)) ⟨I⟩
  obtain ⟨σ, hσ, hστ⟩ := exists_simplex_of_innerFibration (m := 0) q 1 (by decide) (by decide)
    ![ε, e₀, e₀] (fun a b hab ha hb => by
      fin_cases a <;> fin_cases b <;> simp_all) τ (fun j hj => by
      fin_cases j
      · exact hεr.symm
      · exact absurd rfl hj
      · exact hτ₂)
  refine ⟨V.δ 1 σ, ?_, ?_, ?_⟩
  · exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans
      ((congrArg (V.δ 1) (hσ 2 (by decide))).trans he₀)
  · rw [δ_naturality_apply, hστ, hτ₁]
  · refine IsCoCartesianEdge.long_of_triangle hi σ ?_ ?_
    · rw [hσ 2 (by decide)]; exact he₀q
    · rw [hσ 0 (by decide)]
      exact isCoCartesianEdge_of_isInvertibleEdge hi (Edge.mk' ε) hεi

/-- An edge of a base change of an inner fibration is coCartesian exactly when its image is, if the
image of the edge in the base has a coCartesian lift with the same source. -/
theorem isCoCartesianEdge_app_iff_of_exists {X X' S S' : SSet.{u}} {p : X ⟶ S} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {g : S' ⟶ S} (hp : InnerFibration p) (sq : IsPullback t p' p g) (a : X' _⦋1⦌)
    (h : ∃ e : X _⦋1⦌, X.δ 1 e = X.δ 1 (t.app _ a) ∧ p.app _ e = g.app _ (p'.app _ a) ∧
      IsCoCartesianEdge p e) :
    IsCoCartesianEdge p (t.app _ a) ↔ IsCoCartesianEdge p' a := by
  refine ⟨IsCoCartesianEdge.of_isPullback sq, fun ha => ?_⟩
  let f := SSet.yonedaEquiv.symm (p'.app _ a)
  let sq₁ := IsPullback.of_hasPullback p' f
  obtain ⟨a₁, ha₁t, ha₁p⟩ := exists_app_of_isPullback sq₁ a
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])
  obtain ⟨e', he'₁, he'p, he'⟩ := h
  have sq₂ : IsPullback (pullback.fst p' f ≫ t) (pullback.snd p' f) p
      (SSet.yonedaEquiv.symm (g.app _ (p'.app _ a))) := by
    rw [← SSet.yonedaEquiv_symm_comp]
    exact sq₁.paste_horiz sq
  have h := isCoCartesianEdge_of_edge_pullback hp sq₂ ha₁p
    (IsCoCartesianEdge.of_isPullback sq₁ (ha₁t.symm ▸ ha)) he' he'p (by
      rw [he'₁]
      exact congrArg (fun z => X.δ 1 (t.app _ z)) ha₁t.symm)
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, ha₁t] using h

/-- In a base change of a fibration of infinity-operads, an edge whose image in the base is inert
is coCartesian exactly when its image is. -/
theorem isCoCartesianEdge_app_iff (hq : IsFibrationOfOperads pB q) {V' B' : SSet.{u}} {t : V' ⟶ V}
    {q' : V' ⟶ B'} {g : B' ⟶ B} (sq : IsPullback t q' q g) (a : V' _⦋1⦌)
    (ha : IsInertOver pB (g.app _ (q'.app _ a))) :
    IsCoCartesianEdge q (t.app _ a) ↔ IsCoCartesianEdge q' a := by
  refine isCoCartesianEdge_app_iff_of_exists ⟨hq.1.1⟩ sq a
    (exists_isCoCartesianEdge hq _ _ ha ?_)
  rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) _).symm

end FurtherTheory.InertLifts
