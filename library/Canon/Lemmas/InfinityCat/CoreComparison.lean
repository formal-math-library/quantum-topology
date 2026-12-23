import Canon.Lemmas.InfinityCat.CoreHomotopy
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Weak equivalences onto cores

A natural equivalence between maps from a simplicial set to the core of a quasicategory is a
homotopy in the core.  So an equivalence of quasicategories detects the maps that are weak
equivalences onto the core.

## Main results

* `InfinityCat.range_le_core_of_isInvertibleTransformation`
* `InfinityCat.exists_isWeakEquivalence_core_of_isEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open LocalizationExistence (sqEdge sqTriangle)

variable {N A B X Y : SSet.{u}}

/-- If the first side and the two transversal sides of a square are invertible, so are the diagonal
and the last side. -/
theorem isInvertibleEdge_sqEdge_map [Quasicategory Y] (H : Δ[1] ⊗ Δ[1] ⟶ Y)
    (h₀ : Y.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 0)).map H).edge)
    (h : ∀ a, Y.IsInvertibleEdge ((sqEdge (le_refl a) zero_le_one).map H).edge) {b b' : Fin 2}
    (hb : b ≤ b') : Y.IsInvertibleEdge ((sqEdge zero_le_one hb).map H).edge := by
  simp only [isInvertibleEdge_iff_isIso_homMk] at h₀ h ⊢
  have h₂ : IsIso (Truncated.HomotopyCategory.homMk
      ((sqEdge.{u} zero_le_one (zero_le_one (α := Fin 2))).map H).toTruncated) := by
    have := h 1
    rw [← Truncated.HomotopyCategory.homMk_comp_homMk ((sqTriangle (zero_le_one (α := Fin 2))
      (le_refl 1) (le_refl 0) zero_le_one).map H).toTruncated]
    infer_instance
  match b, b', hb with
  | 0, 0, _ => exact h₀
  | 0, 1, _ => exact h₂
  | 1, 1, _ =>
    have := h 0
    exact IsIso.of_isIso_fac_left (hh := h₂) (Truncated.HomotopyCategory.homMk_comp_homMk
      ((sqTriangle (le_refl (0 : Fin 2)) zero_le_one zero_le_one (le_refl 1)).map H).toTruncated)

/-- A natural equivalence from a map that lands in the core lands in the core. -/
theorem range_le_core_of_isInvertibleTransformation [Quasicategory Y] {η : X ⊗ Δ[1] ⟶ Y}
    (hη : IsInvertibleTransformation η) (h₀ : Subcomplex.range (ι₀ ≫ η) ≤ core Y) :
    Subcomplex.range η ≤ core Y := by
  have key : ∀ (a : X _⦋1⦌) (s : (Δ[1] : SSet.{u}) _⦋1⦌),
      Y.IsInvertibleEdge (η.app _ (a, s)) := by
    intro a s
    obtain ⟨b, b', hb, rfl⟩ : ∃ (b b' : Fin 2) (hb : b ≤ b'),
        s = SSet.stdSimplex.edge 1 b b' hb :=
      ⟨s 0, s 1, SSet.stdSimplex.monotone_apply s (Fin.zero_le 1),
        SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl⟩
    have ha : (yonedaEquiv.symm a).app (op ⦋1⦌) (SSet.stdSimplex.edge 1 0 1 zero_le_one) = a :=
      (congrArg _ (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)).trans
        (yonedaEquiv_symm_app_id a)
    have h := isInvertibleEdge_sqEdge_map (yonedaEquiv.symm a ▷ Δ[1] ≫ η) ?_ (fun i => ?_) hb
    · exact ha ▸ h
    · have h := (isInvertibleEdge_iff_edge _).1 (h₀ _ ⟨a, rfl⟩ (𝟙 _))
      refine (congrArg Y.IsInvertibleEdge ?_).mp h
      refine (Functor.map_id_apply Y _ _).trans ?_
      exact congrArg₂ (fun z w => η.app (op ⦋1⦌) (z, w)) ha.symm
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    · have h := (isInvertibleEdge_iff_edge _).1 (hη (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op a))
      refine (congrArg Y.IsInvertibleEdge ?_).mp h
      refine congrArg₂ (fun z w => η.app (op ⦋1⦌) (z, w)) ?_
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      refine (Functor.map_comp_apply X (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a).symm.trans ?_
      exact congrArg (fun k : ⦋1⦌ ⟶ ⦋1⦌ => X.map k.op a) (a₂ := SSet.stdSimplex.objEquiv
        (SSet.stdSimplex.edge.{u} 1 i i (le_refl i))) (by ext l; fin_cases l <;> rfl)
  rintro d _ ⟨⟨x, t⟩, rfl⟩ e
  refine (isInvertibleEdge_iff_edge _).2 ((congrArg Y.IsInvertibleEdge
    (NatTrans.naturality_apply η e.op (show (X ⊗ Δ[1] : SSet.{u}).obj d from (x, t)))).mp
      (key (X.map e.op x) ((Δ[1] : SSet.{u}).map e.op t)))

/-- **Weak equivalences onto the core**: a map from a quasicategory is one if its composite with an
equivalence is one, up to natural equivalence. -/
theorem exists_isWeakEquivalence_core_of_isEquivalence [Quasicategory N] {Φ : A ⟶ B}
    (hΦ : IsEquivalence Φ) {g : N ⟶ A} {h : N ⟶ (core B : SSet.{u})}
    (hh : HigherCat.IsWeakEquivalence h)
    (hn : AreNaturallyEquivalent (g ≫ Φ) (h ≫ (core B).ι)) :
    ∃ w : N ⟶ (core A : SSet.{u}), w ≫ (core A).ι = g ∧ HigherCat.IsWeakEquivalence w := by
  have := hΦ.1
  have := hΦ.2.1
  have hg : Subcomplex.range g ≤ core A := by
    rintro d _ ⟨x, rfl⟩ e
    refine (isInvertibleEdge_iff_edge _).2 (hΦ.isInvertibleEdge_of_app ?_)
    have h₁ := (isInvertibleEdge_map_iff_of_areNaturallyEquivalent hn (Edge.mk' (N.map e.op x))).2
      (isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply (h ≫ (core B).ι) e.op x).symm
        ((h.app d x).2 e))
    exact (congrArg (fun z => B.IsInvertibleEdge (Φ.app _ z))
      (NatTrans.naturality_apply g e.op x)).mp ((isInvertibleEdge_iff_edge _).1 h₁)
  let w : N ⟶ (core A : SSet.{u}) := Subcomplex.lift g hg
  refine ⟨w, rfl, ?_⟩
  obtain ⟨η, h₀, h₁, hη⟩ := hn
  have hη' := range_le_core_of_isInvertibleTransformation hη (by
    rw [h₀]
    rintro d _ ⟨x, rfl⟩
    exact ((w ≫ coreMap Φ).app d x).2)
  have hw : HigherCat.HomotopyClass.mk (w ≫ coreMap Φ) = HigherCat.HomotopyClass.mk h :=
    HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk (Subcomplex.lift η hη')
      ((cancel_mono (core B).ι).1 h₀) ((cancel_mono (core B).ι).1 h₁))
  obtain ⟨ψ, H, K, H₀, H₁, K₀, K₁⟩ := hΦ.exists_homotopy_inverse_coreMap
  exact HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_homotopyInverse _ ψ
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk H H₀ H₁)).symm
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk K K₀ K₁)).symm)
    (hh.of_homotopyClass_eq hw.symm)

end InfinityCat
