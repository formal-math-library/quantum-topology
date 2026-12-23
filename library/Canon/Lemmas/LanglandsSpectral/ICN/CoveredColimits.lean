import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.LanglandsSpectral.ICN.PartMaps

/-!
# Filtered colimits in a part closed under targets of edges

Let a left fibration take a cocone on a filtered diagram to a colimit, and let a set of its
vertices, closed under targets of edges, be reached from each path of the cocone that ends in it
after transport along an edge of the diagram.  Then the part on that set takes the cocone to a
colimit.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3.

## Main results

* `LanglandsSpectral.eventuallyTrivial_fullSubcomplex`
* `LanglandsSpectral.isWeakEquivalence_start_fullSubcomplex`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {C K : SSet.{u}}

/-- **A part that every point reaches along an edge is eventually trivial with the whole.** -/
theorem eventuallyTrivial_fullSubcomplex [Quasicategory K] {π : C ⟶ K} (hπ : leftFibrations π)
    {T : Set (C _⦋0⦌)} (hT : ∀ x y, SSet.Edge x y → x ∈ T → y ∈ T)
    (hreach : ∀ c, ∃ c', Nonempty (SSet.Edge c c') ∧ c' ∈ T)
    (h : EventuallyTrivial π (𝟙 K)) :
    EventuallyTrivial ((InfinityCat.fullSubcomplex C T).ι ≫ π) (𝟙 K) := by
  intro n k u v hu hv
  let j := (InfinityCat.fullSubcomplex C T).ι
  have hj : leftFibrations j := leftFibrations_fullSubcomplex_ι T hT
  have hjπ : leftFibrations (j ≫ π) := hj.comp hπ
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hwi, hw⟩ :=
    h n k (u ≫ j) v (by rw [Category.assoc, hu]) hv
  obtain ⟨L, hL, hL₀⟩ := hj.exists_homotopy_lift₀ U u hU₀.symm
  refine EventuallySolvable.step hjπ (leftHornInclusions.{u}.rlp.id_mem K) hu hv e hH hH₀
    (by rw [reassoc_of% hL, hU]) hL₀ ?_
  rw [Category.comp_id] at hH
  match n with
  | 0 =>
    obtain ⟨c', ⟨d⟩, hc'⟩ := hreach (yonedaEquiv w)
    have hkw : k' = π.app _ (yonedaEquiv w) := by
      have h₀ := congrArg yonedaEquiv (hw.trans (by rw [hH, Edge.ι₁_snd_toMap]))
      rw [yonedaEquiv_comp, SSet.yonedaEquiv_const] at h₀
      exact h₀.symm
    let e' : SSet.Edge k' (π.app _ c') := (d.map π).ofEq hkw.symm rfl
    have hv' : (ι₁ ≫ H) ≫ 𝟙 K = const k' := by
      rw [Category.comp_id, hH, Edge.ι₁_snd_toMap]
    obtain ⟨H', U', hH', hH'₀, hU', hU'₀⟩ := exists_transports hjπ
      (leftHornInclusions.{u}.rlp.id_mem K) (i := ∂Δ[0].ι) (u := ι₁ ≫ L) (v := ι₁ ≫ H)
      (by rw [Category.assoc, reassoc_of% hL, hU, ι₁_comp_assoc]) hv' e'
    refine EventuallySolvable.step hjπ (leftHornInclusions.{u}.rlp.id_mem K)
      (by rw [Category.assoc, reassoc_of% hL, hU, ι₁_comp_assoc]) hv' e' hH' hH'₀ hU' hU'₀ ?_
    rw [Category.comp_id] at hH'
    let c₁ : (InfinityCat.fullSubcomplex C T : SSet.{u}) _⦋0⦌ :=
      ⟨c', (vertex_mem_fullSubcomplex_iff c').2 hc'⟩
    have hs := EventuallySolvable.of_lift (p := j ≫ π) (π := 𝟙 K) (i := ∂Δ[0].ι)
      (k := π.app _ c') (v := ι₁ ≫ H') (by rw [Category.comp_id, hH', Edge.ι₁_snd_toMap])
      (const c₁) (by rw [hH', Edge.ι₁_snd_toMap, const_comp]; rfl)
    rwa [show ∂Δ[0].ι ≫ const c₁ = ι₁ ≫ U' from boundary.hom_ext₀] at hs
  | m + 1 =>
    have hwT : ∀ x, w.app _ x ∈ T := fun x => by
      have hx : x ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        intro hs
        obtain ⟨a, ha⟩ := hs 0
        obtain ⟨b, hb⟩ := hs 1
        obtain rfl : a = b := Fin.ext (by have := a.isLt; have := b.isLt; simp at *)
        exact absurd (ha.symm.trans hb) (by simp)
      rw [show w.app _ x = (∂Δ[m + 1].ι ≫ w).app _ ⟨x, hx⟩ from rfl, hwi, ← hL]
      exact (vertex_mem_fullSubcomplex_iff _).1
        ((ι₁ ≫ L).app _ (⟨x, hx⟩ : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌)).2
    let w' := SSet.Subcomplex.lift w (range_le_fullSubcomplex w hwT)
    have hw' : w' ≫ j = w := SSet.Subcomplex.lift_ι w _
    have hs := EventuallySolvable.of_lift (p := j ≫ π) (π := 𝟙 K) (i := ∂Δ[m + 1].ι)
      (k := k') (v := ι₁ ≫ H) (by rw [Category.comp_id, hH, Edge.ι₁_snd_toMap]) w'
      (by rw [reassoc_of% hw', hw])
    rwa [show ∂Δ[m + 1].ι ≫ w' = ι₁ ≫ L from (cancel_mono j).1 (by
      rw [Category.assoc, hw', hwi, Category.assoc, hL])] at hs

variable {Y S : SSet.{u}} {p : Y ⟶ S} {h : K ⊗ Δ[1] ⟶ S}

/-- The start of a family of paths. -/
private abbrev pathsStart (y : Y _⦋0⦌) : conePoints p h y ⟶ Y :=
  ι₀ ≫ conePointsEval (𝟙 (conePoints p h y))

/-- Starts are natural. -/
private theorem ι₀_conePointsEval {A : SSet.{u}} {y : Y _⦋0⦌} (g : A ⟶ conePoints p h y) :
    ι₀ ≫ conePointsEval g = g ≫ pathsStart y := by
  rw [pathsStart, ← Category.assoc, ← ι₀_comp, Category.assoc, conePointsEval_naturality,
    Category.comp_id]

/-- Every path ending in the part reaches the paths starting in it. -/
private theorem exists_edge_pathsStart_mem (hp : leftFibrations p) {P : Set (Y _⦋0⦌)}
    {y : Y _⦋0⦌} (hend : ι₁ ≫ h = const (p.app _ y))
    (hdesc : ∀ (k : K _⦋0⦌) (z : Y _⦋0⦌) (b : SSet.Edge z y),
      p.app _ b.edge = h.app _ (K.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])) →
      ∃ (k' : K _⦋0⦌) (e : SSet.Edge k k'), ∀ (z' : Y _⦋0⦌) (d : SSet.Edge z z'),
        p.app _ d.edge = (ι₀ ≫ h).app _ e.edge → z' ∈ P)
    (c : (conePoints p h y) _⦋0⦌) :
    ∃ c', Nonempty (SSet.Edge c c') ∧ c' ∈ (pathsStart y).app _ ⁻¹' P := by
  have hy₁ : (ι₁ ≫ conePointsEval (𝟙 (conePoints p h y))).app _ c = y := by
    rw [ι₁_conePointsEval]
    simp
  have hsp : pathsStart y ≫ p = conePointsBase p h y ≫ ι₀ ≫ h := by
    rw [Category.assoc, conePointsEval_comp, ι₀_comp_assoc, Category.id_comp]
  have hb : p.app _ (homotopyEdge (conePointsEval (𝟙 (conePoints p h y))) c).edge =
      h.app _ (K.σ 0 ((conePointsBase p h y).app _ c), SSet.yonedaEquiv (𝟙 Δ[1])) := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (conePointsEval_comp (p := p) (h := h) (𝟙 (conePoints p h y))) (op ⦋1⦌))
      (((conePoints p h y).σ 0 c, SSet.yonedaEquiv (𝟙 Δ[1])) :
        (conePoints p h y ⊗ Δ[1]) _⦋1⦌)
    rw [← σ_naturality_apply (conePointsBase p h y)]
    exact h₁
  obtain ⟨k', e, he⟩ := hdesc ((conePointsBase p h y).app _ c) ((pathsStart y).app _ c)
    ((homotopyEdge (conePointsEval (𝟙 (conePoints p h y))) c).ofEq rfl hy₁) hb
  obtain ⟨c', d, -, hd⟩ :=
    SSet.leftFibrations.exists_edge_lift (leftFibrations_conePointsBase hp hend) c e
  refine ⟨c', ⟨d⟩, he _ (d.map (pathsStart y)) ?_⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hsp (op ⦋1⦌)) d.edge
  refine Eq.trans ?_ (h₁.trans ?_)
  · rfl
  · change (ι₀ ≫ h).app (op ⦋1⦌) ((conePointsBase p h y).app _ d.edge) = _
    rw [hd]


/-- The paths of a part are the paths that start in it. -/
private theorem exists_isIso_conePoints_part {P : Set (Y _⦋0⦌)}
    (y : (InfinityCat.fullSubcomplex Y P : SSet.{u}) _⦋0⦌) :
    ∃ φ : conePoints ((InfinityCat.fullSubcomplex Y P).ι ≫ p) h y ⟶
        InfinityCat.fullSubcomplex (conePoints p h y.1) ((pathsStart y.1).app _ ⁻¹' P),
      IsIso φ ∧ φ ≫ (InfinityCat.fullSubcomplex (conePoints p h y.1)
        ((pathsStart y.1).app _ ⁻¹' P)).ι ≫ conePointsBase p h y.1 =
          conePointsBase ((InfinityCat.fullSubcomplex Y P).ι ≫ p) h y := by
  let j := (InfinityCat.fullSubcomplex Y P).ι
  let T : Set ((conePoints p h y.1) _⦋0⦌) := (pathsStart y.1).app _ ⁻¹' P
  let Φ : conePoints (j ≫ p) h y ⟶ conePoints p h y.1 :=
    conePointsMk (conePointsEval (𝟙 _) ≫ j) (conePointsBase (j ≫ p) h y)
      (by rw [Category.assoc, conePointsEval_comp, Category.id_comp])
      (by rw [← Category.assoc, ι₁_conePointsEval, const_comp]; rfl)
  have hΦT : ∀ a, Φ.app _ a ∈ T := fun a => by
    change (Φ ≫ pathsStart y.1).app _ a ∈ P
    rw [← ι₀_conePointsEval, conePointsEval_mk, ← Category.assoc]
    exact (vertex_mem_fullSubcomplex_iff _).1 ((ι₀ ≫ conePointsEval (𝟙 _)).app _ a).2
  let J := (InfinityCat.fullSubcomplex (conePoints p h y.1) T).ι
  let φ := SSet.Subcomplex.lift Φ (range_le_fullSubcomplex Φ hΦT)
  have hφ : φ ≫ J = Φ := SSet.Subcomplex.lift_ι Φ _
  have hφb : φ ≫ J ≫ conePointsBase p h y.1 = conePointsBase (j ≫ p) h y := by
    rw [reassoc_of% hφ, conePointsMk_base]
  have hm : ∀ z, (conePointsEval J).app _ z ∈ P := fun ⟨a, v⟩ => by
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    have h₀ : (ι₀ ≫ conePointsEval J).app _ a ∈ P := by
      rw [ι₀_conePointsEval]
      exact (vertex_mem_fullSubcomplex_iff a.1).1 a.2
    fin_cases i
    · exact h₀
    · change (ι₁ ≫ conePointsEval J).app _ a ∈ P
      rw [ι₁_conePointsEval]
      simpa using (vertex_mem_fullSubcomplex_iff y.1).1 y.2
  let H := SSet.Subcomplex.lift (conePointsEval J) (range_le_fullSubcomplex _ hm)
  have hH : H ≫ j = conePointsEval J := SSet.Subcomplex.lift_ι _ _
  let ψ : (InfinityCat.fullSubcomplex (conePoints p h y.1) T : SSet.{u}) ⟶
      conePoints (j ≫ p) h y :=
    conePointsMk H (J ≫ conePointsBase p h y.1) (by rw [reassoc_of% hH, conePointsEval_comp])
      ((cancel_mono j).1 (by rw [Category.assoc, hH, ι₁_conePointsEval, const_comp]; rfl))
  refine ⟨φ, ⟨ψ, ?_, ?_⟩, hφb⟩
  · refine conePoints_hom_ext ((cancel_mono j).1 ?_) ?_
    · rw [← conePointsEval_naturality, conePointsEval_mk, Category.assoc, hH,
        conePointsEval_naturality, hφ, conePointsEval_mk]
    · rw [Category.assoc, conePointsMk_base, hφb, Category.id_comp]
  · refine (cancel_mono J).1 (conePoints_hom_ext ?_ ?_)
    · rw [Category.assoc, hφ, ← conePointsEval_naturality, conePointsEval_mk,
        conePointsEval_naturality_assoc, Category.comp_id, conePointsEval_mk, hH, Category.id_comp]
    · rw [Category.assoc, Category.assoc, hφb, conePointsMk_base, Category.id_comp]

/-- **A part closed under targets of edges takes a cocone to a colimit with the whole**, when
the paths ending in it reach it after transport along the diagram. -/
theorem isWeakEquivalence_start_fullSubcomplex [Quasicategory K] (hp : leftFibrations p)
    {P : Set (Y _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) {x : S _⦋0⦌}
    (hx : ι₁ ≫ h = const x)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (hdesc : ∀ (k : K _⦋0⦌) (z y : Y _⦋0⦌) (b : SSet.Edge z y), y ∈ P → p.app _ y = x →
      p.app _ b.edge = h.app _ (K.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])) →
      ∃ (k' : K _⦋0⦌) (e : SSet.Edge k k'), ∀ (z' : Y _⦋0⦌) (d : SSet.Edge z z'),
        p.app _ d.edge = (ι₀ ≫ h).app _ e.edge → z' ∈ P) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      ((InfinityCat.fullSubcomplex Y P).ι ≫ p) (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  refine isWeakEquivalence_start_of_eventuallyTrivial
    ((leftFibrations_fullSubcomplex_ι P hP).comp hp) hx hK fun y hy => ?_
  have hend : ι₁ ≫ h = const (p.app _ y.1) := hx.trans (congrArg const hy.symm)
  have hT : ∀ a b, SSet.Edge a b → a ∈ (pathsStart (p := p) (h := h) y.1).app _ ⁻¹' P →
      b ∈ (pathsStart (p := p) (h := h) y.1).app _ ⁻¹' P := fun a b d ha =>
    hP _ _ (d.map (pathsStart y.1)) ha
  have hsub := eventuallyTrivial_fullSubcomplex (leftFibrations_conePointsBase hp hend) hT
    (exists_edge_pathsStart_mem hp hend fun k z b =>
      hdesc k z y.1 b ((vertex_mem_fullSubcomplex_iff y.1).1 y.2) hy)
    (eventuallyTrivial_conePointsBase hp hK hw y.1 hend)
  obtain ⟨φ, hφi, hφb⟩ := exists_isIso_conePoints_part (p := p) (h := h) y
  rw [← hφb]
  exact EventuallyTrivial.comp (MorphismProperty.of_isIso leftHornInclusions.{u}.rlp φ)
    ((leftFibrations_fullSubcomplex_ι _ hT).comp (leftFibrations_conePointsBase hp hend))
    (leftHornInclusions.{u}.rlp.id_mem K)
    (EventuallyTrivial.of_rlp fun n => inferInstance) hsub

end LanglandsSpectral

end
