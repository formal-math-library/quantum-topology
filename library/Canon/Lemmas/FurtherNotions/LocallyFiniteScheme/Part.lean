import Canon.Lemmas.InfinityCat.CompactObjects.SliceLifts
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredColimits

/-!
# Filtered colimits at one point of a part

The paths of a left fibration over the legs of a cocone that end at one point are eventually
trivial once they are so for a part of the left fibration that all of them reach, or over a part
of the diagram that every vertex reaches.

## Main results

* `FurtherNotions.LocallyFiniteScheme.eventuallyTrivial_of_part`
* `FurtherNotions.LocallyFiniteScheme.eventuallyTrivial_of_reached`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

variable {C C₁ K : SSet.{u}}

/-- The edge of a homotopy over an edge lies over that edge. -/
theorem exists_edge_transport {A : SSet.{u}} {π : C ⟶ K} {k k' : K _⦋0⦌} {e : SSet.Edge k k'}
    {U : A ⊗ Δ[1] ⟶ C} (hU : U ≫ π = snd _ _ ≫ e.toMap) (a : A _⦋0⦌) :
    ∃ d : SSet.Edge ((ι₀ ≫ U).app _ a) ((ι₁ ≫ U).app _ a), π.app _ d.edge = e.edge := by
  refine ⟨homotopyEdge U a, ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋1⦌))
    ((A.σ 0 a, SSet.yonedaEquiv (𝟙 Δ[1])) : (A ⊗ Δ[1]) _⦋1⦌)
  refine h.trans ?_
  change e.toMap.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = _
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.Edge.toMap, Equiv.apply_symm_apply]

/-- **A part that all points reach controls eventual triviality.** -/
theorem eventuallyTrivial_of_reach [Quasicategory K] {π : C ⟶ K} (hπ : leftFibrations π)
    (Φ : C₁ ⟶ C) {T : Set (C _⦋0⦌)} (hT : ∀ x y, SSet.Edge x y → x ∈ T → y ∈ T)
    (hfac : ∀ {A : SSet.{u}} (u : A ⟶ C), (∀ a, u.app _ a ∈ T) → ∃ u₁, u₁ ≫ Φ = u)
    (hreach : ∀ c, ∃ (k' : K _⦋0⦌) (e : SSet.Edge (π.app _ c) k'), ∀ (c' : C _⦋0⦌)
      (d : SSet.Edge c c'), π.app _ d.edge = e.edge → c' ∈ T)
    (h : EventuallyTrivial (Φ ≫ π) (𝟙 K)) : EventuallyTrivial π (𝟙 K) := by
  intro n k u v hu hv
  have hfin : Finite ((∂Δ[n] : SSet.{u}) _⦋0⦌) := inferInstance
  suffices H : ∀ (m : ℕ) (k : K _⦋0⦌) (u : (∂Δ[n] : SSet.{u}) ⟶ C) (v : Δ[n] ⟶ K),
      u ≫ π = ∂Δ[n].ι ≫ v → v ≫ 𝟙 K = const k → Set.ncard {a | u.app _ a ∉ T} = m →
        EventuallySolvable π (𝟙 K) ∂Δ[n].ι k u v from H _ k u v hu hv rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k u v hu hv hm
  by_cases hall : ∀ a, u.app _ a ∈ T
  · obtain ⟨u₁, rfl⟩ := hfac u hall
    obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hwi, hw⟩ := h n k u₁ v (by rwa [← Category.assoc]) hv
    exact ⟨k', e, H, U ≫ Φ, hH, hH₀, by rw [Category.assoc, hU], by rw [← hU₀, Category.assoc],
      w ≫ Φ, by rw [reassoc_of% hwi], by rw [Category.assoc, hw]⟩
  · obtain ⟨a, ha⟩ := not_forall.1 hall
    have hk : π.app _ (u.app _ a) = k := by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⦋0⦌)) a
      rw [Category.comp_id] at hv
      rw [hv, comp_const] at h₁
      exact h₁.trans (SSet.const_app_vertex _ _)
    obtain ⟨k', e, he⟩ := hreach (u.app _ a)
    obtain ⟨H, U, hH, hH₀, hU, hU₀⟩ := exists_transports hπ (leftHornInclusions.{u}.rlp.id_mem K)
      hu hv (e.ofEq hk rfl)
    refine EventuallySolvable.step hπ (leftHornInclusions.{u}.rlp.id_mem K) hu hv _ hH hH₀ hU hU₀ ?_
    have hUe : U ≫ π = snd _ _ ≫ (e.ofEq hk rfl).toMap := by
      rw [hU, ← Category.comp_id H, hH, whiskerRight_snd_assoc]
    have hedge := exists_edge_transport hUe
    refine ih _ ?_ k' (ι₁ ≫ U) (ι₁ ≫ H) ?_ ?_ rfl
    · rw [← hm]
      refine Set.ncard_lt_ncard ⟨fun b hb hb' => hb ?_, fun hs => ?_⟩ (Set.toFinite _)
      · obtain ⟨d, -⟩ := hedge b
        rw [hU₀] at d
        exact hT _ _ d hb'
      · refine hs ha ?_
        obtain ⟨d, hd⟩ := hedge a
        exact he _ (d.ofEq (by rw [hU₀]) rfl) hd
    · rw [Category.assoc, hU, ι₁_comp_assoc]
    · rw [Category.assoc, hH, Edge.ι₁_snd_toMap]

variable {Y S : SSet.{u}} {p : Y ⟶ S} {h : K ⊗ Δ[1] ⟶ S}

/-- **Filtered colimits at a point of a part.**  Let a set of points be closed under targets of
edges and reached, after transport along the diagram, from each path of the cocone that ends at
one of its points.  Then the paths ending there are eventually trivial once those in the part
are. -/
theorem eventuallyTrivial_of_part [Quasicategory K] (hp : leftFibrations p) {P : Set (Y _⦋0⦌)}
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    (y : (InfinityCat.fullSubcomplex Y P : SSet.{u}) _⦋0⦌) (hend : ι₁ ≫ h = const (p.app _ y.1))
    (hdesc : ∀ (k : K _⦋0⦌) (z : Y _⦋0⦌) (b : SSet.Edge z y.1),
      p.app _ b.edge = h.app _ (K.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])) →
      ∃ (k' : K _⦋0⦌) (e : SSet.Edge k k'), ∀ (z' : Y _⦋0⦌) (d : SSet.Edge z z'),
        p.app _ d.edge = (ι₀ ≫ h).app _ e.edge → z' ∈ P)
    (ht : EventuallyTrivial (conePointsBase ((InfinityCat.fullSubcomplex Y P).ι ≫ p) h y) (𝟙 K)) :
    EventuallyTrivial (conePointsBase p h y.1) (𝟙 K) := by
  let j := (InfinityCat.fullSubcomplex Y P).ι
  let σ : conePoints p h y.1 ⟶ Y := ι₀ ≫ conePointsEval (𝟙 (conePoints p h y.1))
  have hσ {A : SSet.{u}} (g : A ⟶ conePoints p h y.1) : ι₀ ≫ conePointsEval g = g ≫ σ := by
    rw [← Category.assoc, ← ι₀_comp, Category.assoc, conePointsEval_naturality, Category.comp_id]
  let Φ : conePoints (j ≫ p) h y ⟶ conePoints p h y.1 := conePointsMap j rfl rfl
  have hΦ : Φ ≫ conePointsBase p h y.1 = conePointsBase (j ≫ p) h y := conePointsMap_base _ _ _
  have hΦe : ∀ {A : SSet.{u}} (g : A ⟶ conePoints (j ≫ p) h y),
      conePointsEval (g ≫ Φ) = conePointsEval g ≫ j := fun g => conePointsEval_map j rfl rfl g
  rw [← hΦ] at ht
  refine eventuallyTrivial_of_reach (leftFibrations_conePointsBase hp hend) Φ
    (T := σ.app _ ⁻¹' P) (fun a b d ha => hP _ _ (d.map σ) ha) (fun {A} u hu => ?_) (fun c => ?_) ht
  · have hm : ∀ z, (conePointsEval u).app _ z ∈ P := fun ⟨a, v⟩ => by
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
      have h₀ : (ι₀ ≫ conePointsEval u).app _ a ∈ P := by
        rw [hσ]
        exact hu a
      fin_cases i
      · exact h₀
      · change (ι₁ ≫ conePointsEval u).app _ a ∈ P
        rw [ι₁_conePointsEval]
        simpa using (vertex_mem_fullSubcomplex_iff y.1).1 y.2
    let H := SSet.Subcomplex.lift (conePointsEval u) (range_le_fullSubcomplex _ hm)
    have hH : H ≫ j = conePointsEval u := SSet.Subcomplex.lift_ι _ _
    refine ⟨conePointsMk H (u ≫ conePointsBase p h y.1)
      (by rw [reassoc_of% hH, conePointsEval_comp])
      ((cancel_mono j).1 (by rw [Category.assoc, hH, ι₁_conePointsEval, const_comp]; rfl)),
      conePoints_hom_ext ?_ ?_⟩
    · rw [hΦe, conePointsEval_mk, hH]
    · rw [Category.assoc, hΦ, conePointsMk_base]
  · have hy₁ : (ι₁ ≫ conePointsEval (𝟙 (conePoints p h y.1))).app _ c = y.1 := by
      rw [ι₁_conePointsEval]
      exact SSet.const_app_vertex _ _
    have hσp : σ ≫ p = conePointsBase p h y.1 ≫ ι₀ ≫ h := by
      rw [Category.assoc, conePointsEval_comp, ι₀_comp_assoc, Category.id_comp]
    have hb : p.app _ (homotopyEdge (conePointsEval (𝟙 (conePoints p h y.1))) c).edge =
        h.app _ (K.σ 0 ((conePointsBase p h y.1).app _ c), SSet.yonedaEquiv (𝟙 Δ[1])) := by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (conePointsEval_comp (p := p) (h := h) (𝟙 (conePoints p h y.1))) (op ⦋1⦌))
        (((conePoints p h y.1).σ 0 c, SSet.yonedaEquiv (𝟙 Δ[1])) :
          (conePoints p h y.1 ⊗ Δ[1]) _⦋1⦌)
      rw [← σ_naturality_apply (conePointsBase p h y.1)]
      exact h₁
    obtain ⟨k', e, he⟩ := hdesc ((conePointsBase p h y.1).app _ c) (σ.app _ c)
      ((homotopyEdge (conePointsEval (𝟙 (conePoints p h y.1))) c).ofEq rfl hy₁) hb
    refine ⟨k', e, fun c' d hd => he _ (d.map σ) ?_⟩
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hσp (op ⦋1⦌)) d.edge
    refine Eq.trans ?_ (h₁.trans ?_)
    · rfl
    · change (ι₀ ≫ h).app (op ⦋1⦌) ((conePointsBase p h y.1).app _ d.edge) = _
      rw [hd]

/-- **A diagram that every vertex reaches controls eventual triviality** of the paths over a
cocone. -/
theorem eventuallyTrivial_of_reached {K' : SSet.{u}} {y : Y _⦋0⦌} [Quasicategory K]
    (hp : leftFibrations p) (φ : K' ⟶ K)
    (hφ : ∀ k : K _⦋0⦌, ∃ k' : K' _⦋0⦌, Nonempty (SSet.Edge k (φ.app _ k')))
    (hend : ι₁ ≫ h = const (p.app _ y))
    (ht : EventuallyTrivial (conePointsBase p (φ ▷ Δ[1] ≫ h) y) (𝟙 K')) :
    EventuallyTrivial (conePointsBase p h y) (𝟙 K) := by
  have hπ := leftFibrations_conePointsBase hp hend
  have hid := leftHornInclusions.{u}.rlp.id_mem K
  let Ψ : conePoints p (φ ▷ Δ[1] ≫ h) y ⟶ conePoints p h y :=
    conePointsMk (conePointsEval (𝟙 _)) (conePointsBase p (φ ▷ Δ[1] ≫ h) y ≫ φ)
      (by rw [conePointsEval_comp, Category.id_comp, comp_whiskerRight_assoc])
      (ι₁_conePointsEval _)
  have hΨ : Ψ ≫ conePointsBase p h y = conePointsBase p (φ ▷ Δ[1] ≫ h) y ≫ φ :=
    conePointsMk_base _ _ _ _
  have hΨe : ∀ {A : SSet.{u}} (f : A ⟶ conePoints p (φ ▷ Δ[1] ≫ h) y),
      conePointsEval (f ≫ Ψ) = conePointsEval f := fun f => by
    rw [← conePointsEval_naturality, conePointsEval_mk, conePointsEval_naturality, Category.comp_id]
  intro n k u v hu hv
  obtain ⟨k', ⟨e⟩⟩ := hφ k
  obtain ⟨H, U, hH, hH₀, hU, hU₀⟩ := exists_transports hπ hid hu hv e
  refine EventuallySolvable.step hπ hid hu hv e hH hH₀ hU hU₀ ?_
  have hH₁ : ι₁ ≫ H = const (φ.app _ k') := by
    rw [← Category.comp_id H, hH, Edge.ι₁_snd_toMap]
  have hU₁ : (ι₁ ≫ U) ≫ conePointsBase p h y = const (φ.app _ k') := by
    rw [Category.assoc, hU, ι₁_comp_assoc, hH₁, comp_const]
  let u' : (∂Δ[n] : SSet.{u}) ⟶ conePoints p (φ ▷ Δ[1] ≫ h) y :=
    conePointsMk (conePointsEval (ι₁ ≫ U)) (const k')
      (by rw [conePointsEval_comp, hU₁, ← comp_whiskerRight_assoc, const_comp])
      (ι₁_conePointsEval _)
  have hu'b : u' ≫ conePointsBase p (φ ▷ Δ[1] ≫ h) y = const k' := conePointsMk_base _ _ _ _
  have hu' : u' ≫ Ψ = ι₁ ≫ U := conePoints_hom_ext (by rw [hΨe, conePointsEval_mk])
    (by rw [Category.assoc, hΨ, reassoc_of% hu'b, const_comp, hU₁])
  obtain ⟨k'', e', H', U', hH', hH'₀, hU', hU'₀, w, hwi, hw⟩ := ht n k' u' (const k')
    (by rw [hu'b, comp_const]) (Category.comp_id _)
  refine ⟨φ.app _ k'', e'.map φ, H' ≫ φ, U' ≫ Ψ, ?_, ?_, ?_, ?_, w ≫ Ψ, ?_, ?_⟩
  · rw [Category.comp_id] at hH' ⊢
    rw [hH', Category.assoc, InfinityCat.toMap_map]
  · rw [reassoc_of% hH'₀, const_comp, hH₁]
  · rw [Category.assoc, hΨ, reassoc_of% hU']
  · rw [reassoc_of% hU'₀, hu']
  · rw [reassoc_of% hwi]
  · rw [Category.assoc, hΨ, reassoc_of% hw]

end FurtherNotions.LocallyFiniteScheme
