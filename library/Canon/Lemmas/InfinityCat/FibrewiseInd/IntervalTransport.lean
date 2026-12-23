import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Transport across an interval of bases

A coCartesian fibration over `S × Δ[1]` gives a map between its restrictions to the two ends, by
transport along the intervals.  It preserves coCartesian edges, and on the fibres it is the functor
associated to the interval.

## Main results

* `InfinityCat.exists_map_of_interval`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {S W W₀ W₁ : SSet.{u}}

/-- The interval over a vertex of the base. -/
def baseIntervalEdge (s : S _⦋0⦌) :
    Edge (X := (S ⊗ Δ[1] : SSet.{u})) ((ι₀ : S ⟶ S ⊗ Δ[1]).app _ s)
      ((ι₁ : S ⟶ S ⊗ Δ[1]).app _ s) :=
  Edge.mk (S.σ 0 s, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 1)) s)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    (Prod.ext (δ_comp_σ_self_apply (i := (0 : Fin 1)) s)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))

/-- **Transport across an interval of bases.** -/
theorem exists_map_of_interval {r : W ⟶ S ⊗ Δ[1]} (hr : IsCoCartesianFibration r) {t₀ : W₀ ⟶ W}
    {q₀ : W₀ ⟶ S} (sq₀ : IsPullback t₀ q₀ r ι₀) {t₁ : W₁ ⟶ W} {q₁ : W₁ ⟶ S}
    (sq₁ : IsPullback t₁ q₁ r ι₁) :
    ∃ (k : W₀ ⟶ W₁) (hk : k ≫ q₁ = q₀),
      (∀ e, IsCoCartesianEdge q₀ e → IsCoCartesianEdge q₁ (k.app _ e)) ∧
      ∀ (s : S _⦋0⦌) (P : (fibre r ((ι₀ : S ⟶ S ⊗ Δ[1]).app _ s) : SSet.{u}) ⟶
          fibre r ((ι₁ : S ⟶ S ⊗ Δ[1]).app _ s)),
        IsAssociatedFunctor r (baseIntervalEdge s) P →
        NatEquiv ((fibreIsoOfIsPullback sq₀ s).hom ≫ P)
          (fibreMap k hk s ≫ (fibreIsoOfIsPullback sq₁ s).hom) := by
  obtain ⟨h, hhr, hh₀, hhc⟩ := hr.exists_coCartesian_homotopy t₀ (q₀ ▷ Δ[1])
    (by rw [ι₀_comp, sq₀.w])
  have hk₁ : (ι₁ ≫ h) ≫ r = q₀ ≫ ι₁ := by rw [Category.assoc, hhr, ι₁_comp]
  let k := sq₁.lift (ι₁ ≫ h) q₀ hk₁
  have hkt : k ≫ t₁ = ι₁ ≫ h := sq₁.lift_fst _ _ _
  refine ⟨k, sq₁.lift_snd _ _ _, fun e he => ?_, fun s P hP => ?_⟩
  · refine IsCoCartesianEdge.of_isPullback sq₁ ?_
    rw [show t₁.app _ (k.app _ e) = (ι₁ ≫ h).app _ e from
      ConcreteCategory.congr_hom (NatTrans.congr_app hkt _) e]
    have h₀ : IsCoCartesianEdge r (h.app _ ((ι₀ : W₀ ⟶ W₀ ⊗ Δ[1]).app _ e)) := by
      rw [show h.app _ ((ι₀ : W₀ ⟶ W₀ ⊗ Δ[1]).app _ e) = t₀.app _ e from
        ConcreteCategory.congr_hom (NatTrans.congr_app hh₀ _) e]
      exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hr sq₀ e).2 he
    let id₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))
    have hvert : ∀ x : W₀ _⦋0⦌, IsCoCartesianEdge r (h.app _ (W₀.σ 0 x, id₁)) := fun x => by
      refine (congrArg (IsCoCartesianEdge r) ?_).mp (hhc x)
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (h.app _) (Prod.ext (const_app_one x id₁) rfl)
    -- the two triangles of the square of the edge and the interval
    let A : (W₀ ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (W₀.σ 1 e, (Δ[1] : SSet.{u}).σ 0 id₁)
    let B : (W₀ ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (W₀.σ 0 e, (Δ[1] : SSet.{u}).σ 1 id₁)
    have hA₂ : (W₀ ⊗ Δ[1] : SSet.{u}).δ 2 A = (ι₀ : W₀ ⟶ W₀ ⊗ Δ[1]).app _ e :=
      Prod.ext (δ_comp_σ_succ_apply (i := (1 : Fin 2)) e)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    have hA₀ : (W₀ ⊗ Δ[1] : SSet.{u}).δ 0 A = (W₀.σ 0 (W₀.δ 0 e), id₁) :=
      Prod.ext (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e)
        (δ_comp_σ_self_apply (i := (0 : Fin 2)) id₁)
    have hAB : (W₀ ⊗ Δ[1] : SSet.{u}).δ 1 A = (W₀ ⊗ Δ[1] : SSet.{u}).δ 1 B :=
      Prod.ext ((δ_comp_σ_self_apply (i := (1 : Fin 2)) e).trans
          (δ_comp_σ_succ_apply (i := (0 : Fin 2)) e).symm)
        ((δ_comp_σ_succ_apply (i := (0 : Fin 2)) id₁).trans
          (δ_comp_σ_self_apply (i := (1 : Fin 2)) id₁).symm)
    have hB₂ : (W₀ ⊗ Δ[1] : SSet.{u}).δ 2 B = (W₀.σ 0 (W₀.δ 1 e), id₁) :=
      Prod.ext (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e)
        (δ_comp_σ_succ_apply (i := (1 : Fin 2)) id₁)
    have hB₀ : (W₀ ⊗ Δ[1] : SSet.{u}).δ 0 B = (ι₁ : W₀ ⟶ W₀ ⊗ Δ[1]).app _ e :=
      Prod.ext (δ_comp_σ_self_apply (i := (0 : Fin 2)) e)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    have hdiag : IsCoCartesianEdge r (h.app _ ((W₀ ⊗ Δ[1] : SSet.{u}).δ 1 A)) := by
      rw [δ_naturality_apply]
      refine Straightening.isCoCartesianEdge_long hr _ ?_ ?_
      · rw [← δ_naturality_apply, hA₂]; exact h₀
      · rw [← δ_naturality_apply, hA₀]; exact hvert _
    rw [NatTrans.comp_app_apply, ← hB₀, δ_naturality_apply]
    refine Straightening.isCoCartesianEdge_second hr _ ?_ ?_
    · rw [← δ_naturality_apply, hB₂]; exact hvert _
    · rw [← δ_naturality_apply, ← hAB]; exact hdiag
  · have hq := IsCoCartesianFibration.of_isPullback sq₀ hr
    have := hq.1
    refine Straightening.natEquiv_comp_of_transformation hr hP
      (h := (fibre q₀ s).ι ▷ Δ[1] ≫ h) ⟨?_, fun x => ?_⟩ ?_ ?_
    · rw [Category.assoc, hhr, ← comp_whiskerRight, fibre_ι_comp]
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => Prod.ext ?_ ?_
      · change S.map (d.unop.const ⦋0⦌ 0).op s = S.map _ (S.map _ s)
        rw [← Functor.map_comp_apply]
        exact congrArg (fun g => S.map g s) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      · exact SSet.stdSimplex.ext _ _ fun i => rfl
    · rw [← Category.assoc, lift_whiskerRight, const_comp]
      exact hhc _
    · rw [ι₀_comp_assoc, hh₀, fibreIsoOfIsPullback_hom_ι]
    · rw [ι₁_comp_assoc, Category.assoc, fibreIsoOfIsPullback_hom_ι]
      exact (congrArg ((fibre q₀ s).ι ≫ ·) hkt).symm.trans
        (Straightening.fibreMap_ι_assoc k _ s t₁).symm

end InfinityCat
