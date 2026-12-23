import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionVertex

/-!
# Families of sections pushed along transformations and descended

A family of objects over the start of a transformation of maps to the base moves along it by
coCartesian lifts, and its coCartesian edges stay coCartesian.  If sections descend along a
diagram, a family of coCartesian sections over the diagram is, up to an invertible transformation
over the base, the restriction of a family of sections over the whole.

## Main results

* `InfinityCat.exists_coCartesian_pushforward`: the pushed family.
* `InfinityCat.MarkedPair.Descends.exists_family`: the descended family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S T T' C K : SSet.{u}} {q : X ⟶ S}

/-- **A family moves along a transformation by coCartesian lifts**, and its coCartesian edges stay
coCartesian. -/
theorem exists_coCartesian_pushforward [Quasicategory S] (hq : IsCoCartesianFibration q)
    (a : C ⟶ X) (H : C ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = a ≫ q) :
    ∃ G : C ⊗ Δ[1] ⟶ X, G ≫ q = H ∧ ι₀ ≫ G = a ∧
      (∀ c : C _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ G))) ∧
      ∀ e : C _⦋1⦌, IsCoCartesianEdge q (a.app _ e) →
        IsCoCartesianEdge q ((ι₁ ≫ G).app _ e) := by
  obtain ⟨G, hG, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy a H h₀
  refine ⟨G, hG, hG₀, hGc, fun e he => ?_⟩
  refine (congrArg (IsCoCartesianEdge q) ?_).mp (isCoCartesianEdge_end_one hq.1
    (lift (snd _ _) (fst _ _) ≫ G) e (fun i => ?_) ?_)
  · exact congrArg (G.app _) (Prod.ext rfl
      (const_app_one (A := C) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm)
  · have h := hGc (C.δ i e)
    rw [SSet.yonedaEquiv_comp] at h
    have h' : SSet.yonedaEquiv (lift (SSet.const (C.δ i e)) (𝟙 (Δ[1] : SSet.{u}))) =
        (C.σ 0 (C.δ i e), stdSimplex.objEquiv.symm (𝟙 _)) :=
      Prod.ext (const_app_one (A := (Δ[1] : SSet.{u})) (C.δ i e) _) rfl
    rw [h'] at h
    exact h
  · refine (congrArg (IsCoCartesianEdge q) ?_).mp he
    rw [← hG₀]
    exact congrArg (G.app _) (Prod.ext rfl
      (const_app_one (A := C) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e))

namespace MarkedPair

variable {v : K ⟶ S} {r : C ⟶ K}

/-- **A family of sections over a diagram along which sections descend comes from the whole**, up
to an invertible transformation over the base. -/
theorem Descends.exists_family (h : Descends q v r) (hq : InnerFibration q) {g : K ⊗ T ⟶ S}
    {t : T _⦋0⦌} (hg : baseAt g t = v) (l : C ⊗ T' ⟶ X) (hl : l ≫ q = fst _ _ ≫ r ≫ v)
    (he : ∀ (e : C _⦋1⦌) (y : T' _⦋0⦌), IsCoCartesianEdge q (l.app _ (e, T'.σ 0 y))) :
    ∃ (s : T' ⟶ (sectionsAt q g t : SSet.{u})) (Φ : C ⊗ (T' ⊗ Δ[1]) ⟶ X),
      Φ ≫ q = fst _ _ ≫ r ≫ v ∧
      C ◁ ι₀ ≫ Φ = r ▷ T' ≫ K ◁ s ≫ sectionFamily q g t ∧ C ◁ ι₁ ≫ Φ = l ∧
      ∀ (c : C _⦋0⦌) (y : T' _⦋0⦌), IsInvertibleEdge
        (Edge.mk' (SSet.yonedaEquiv
          (lift (SSet.const c) (lift (SSet.const y) (𝟙 Δ[1])) ≫ Φ))) := by
  let g' := fst C (Δ[0] : SSet.{u}) ≫ r ≫ v
  let t' : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨F, hF⟩ := exists_restrict (q := q) (g := g) (t := t) (g' := g') (t' := t') r
    (by rw [hg, baseAt_fst])
  obtain ⟨-, -, G, -, H, hH₀, hH₁, hH⟩ := (Descends.iff_isEquivalence hq hg (baseAt_fst _) hF).2 h
  obtain ⟨m, hm⟩ := exists_hom_sectionsAt (q := q) (g := g') (t := t') l
    (by rw [hl, baseAt_fst]) he
  refine ⟨m ≫ G, C ◁ (m ▷ Δ[1] ≫ H) ≫ sectionFamily q g' t', ?_, ?_, ?_, fun c y => ?_⟩
  · rw [Category.assoc, sectionFamily_comp, baseAt_fst, whiskerLeft_fst_assoc]
  · have h₀ : ι₀ ≫ m ▷ Δ[1] ≫ H = (m ≫ G) ≫ F :=
      (ι₀_comp_assoc m H).trans ((congrArg (m ≫ ·) hH₀).trans (Category.assoc _ _ _).symm)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₀, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hF, whisker_exchange_assoc]
  · have h₁ : ι₁ ≫ m ▷ Δ[1] ≫ H = m :=
      (ι₁_comp_assoc m H).trans ((congrArg (m ≫ ·) hH₁).trans (Category.comp_id _))
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₁, hm]
  · let ev : (sectionsAt q g' t' : SSet.{u}) ⟶ X :=
      lift (SSet.const c) (𝟙 _) ≫ sectionFamily q g' t'
    have hk : lift (SSet.const c) (lift (SSet.const y) (𝟙 Δ[1])) ≫
        C ◁ (m ▷ Δ[1] ≫ H) ≫ sectionFamily q g' t' =
          (lift (SSet.const (m.app _ y)) (𝟙 Δ[1]) ≫ H) ≫ ev := by
      simp only [ev, ← Category.assoc]
      congr 1
      have h₂ : lift (SSet.const y) (𝟙 Δ[1]) ≫ m ▷ Δ[1] ≫ H =
          lift (SSet.const (m.app _ y)) (𝟙 Δ[1]) ≫ H :=
        (lift_whiskerRight_assoc _ _ m H).trans (by rw [const_comp])
      rw [lift_whiskerLeft, comp_lift, comp_const, Category.comp_id, h₂]
    rw [hk, SSet.yonedaEquiv_comp]
    refine isInvertibleEdge_of_edge_eq ?_ ((hH (m.app _ y)).map ev)
    rfl

end MarkedPair

end InfinityCat
