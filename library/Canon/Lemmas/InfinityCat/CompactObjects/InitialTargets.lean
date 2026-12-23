import Canon.Lemmas.InfinityCat.CompactObjects.Spans
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallySurjective
import Canon.Lemmas.InfinityCat.PrRLimits.OrthTransformation
import Canon.Lemmas.InfinityCat.SmallClosure

/-!
# Objects with an edge to an initial object

Let `π : K ⟶ D` be a filtered family in a quasicategory and `S` a class of objects such that the
colimit of a span of edges from an object in `S` to initial objects is in `S`, every object in `S`
has an edge to a value of `π`, and an edge from an object `e` in `S` to a value factors eventually
through an initial object as soon as `e` has an edge to one.  Then every object in `S` with an
edge to an initial object is good: the colimit of the spaces of maps out of it is contractible.

The proof is by induction on the dimension.  For an edge `q : e ⟶ o` the cocones under `q` are
eventually contractible and map eventually onto those under `e`; their fibre square is the space
of cocones under the span of `q` with itself, whose colimit again has an edge to `o`.  This is
the long exact sequence of a loop space, one dimension at a time.

## Main results

* `InfinityCat.IsColimitCocone.eventuallyTrivialAt_base`,
  `InfinityCat.IsColimitCocone.isGoodDiagram_apex`: goodness and colimit cocones.
* `InfinityCat.isGoodDiagram_of_edge_initial`: the theorem.
* `InfinityCat.IsColimitCocone.isGoodDiagram_of_edgeSpan`: colimits of spans.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D K : SSet.{u}} [Quasicategory D] [Quasicategory K] {π : K ⟶ D}

section Cocone

variable {U : SSet.{u}} {h : U ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌}

/-- If the vertex of a colimit cocone is good in dimension `n`, so is its diagram. -/
theorem IsColimitCocone.eventuallyTrivialAt_base (hh : IsColimitCocone h x) {n : ℕ}
    (hx : EventuallyTrivialAt (sliceOver.proj π (SSet.const x : Δ[0] ⟶ D)) (𝟙 K) n) :
    EventuallyTrivialAt (sliceOver.proj π (ι₀ ≫ h)) (𝟙 K) n := by
  have hx₁ : ι₁ ≫ h = SSet.const x := hh.1
  let p := coneDesc h x hx₁
  have hpt : conePoint U ≫ p = (SSet.const x : Δ[0] ⟶ D) := pushout.inr_desc _ _ _
  have : Mono (conePoint U) := stdSimplex.isTerminalObj₀.mono_from _
  have h₁ : EventuallyTrivialAt (sliceOver.proj π p) (𝟙 K) n := by
    rw [← sliceOver.restrict_proj (conePoint U) hpt]
    refine EventuallyTrivialAt.comp (sliceOver.leftFibrations_restrict _ _)
      sliceOver.leftFibrations_proj ((leftHornInclusions.{u}.rlp).id_mem K) ?_ hx
    rw [Category.comp_id]
    exact sliceOver.eventuallyTrivial_restrict_of_isOrth _ hpt
      (fun z => (LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_conePoint p) n
  refine EventuallyTrivialAt.of_comp_left
    (p := sliceOver.restrict π (coneBase U) (coneBase_coneDesc h x hx₁)) (fun k v hv => ?_)
    (by rwa [sliceOver.restrict_proj])
  obtain ⟨w, hw, -⟩ := sliceOver.exists_fibre_lift_of_isOrth (π := π) (coneBase U)
    (coneBase_coneDesc h x hx₁) (isOrth_coneBase h x hh hx₁ (π.app _ k)) v hv
  exact ⟨w, hw⟩

/-- If the diagram of a colimit cocone is good, so is its vertex. -/
theorem IsColimitCocone.isGoodDiagram_apex (hh : IsColimitCocone h x)
    (hg : IsGoodDiagram π (ι₀ ≫ h)) : IsGoodDiagram π (SSet.const x : Δ[0] ⟶ D) := by
  have hx₁ : ι₁ ≫ h = SSet.const x := hh.1
  let p := coneDesc h x hx₁
  have hpt : conePoint U ≫ p = (SSet.const x : Δ[0] ⟶ D) := pushout.inr_desc _ _ _
  have hp : IsGoodDiagram π p := by
    have := mono_coneBase U
    refine IsGoodDiagram.of_restrict (coneBase U) rfl ?_
      (sliceOver.eventuallyTrivial_of_isOrth _ _ fun z => isOrth_coneBase h x hh hx₁ z)
    rwa [coneBase_coneDesc]
  intro n
  refine EventuallyTrivialAt.of_comp_left (p := sliceOver.restrict π (conePoint U) hpt)
    (fun k v hv => ?_) (by rw [sliceOver.restrict_proj]; exact hp n)
  obtain ⟨w, hw, -⟩ := sliceOver.exists_fibre_lift_of_isOrth (π := π) (conePoint U) hpt
    ((LiftsHomotopiesFromOne.altSliceOver_forget (π.app _ k)).isOrth_conePoint p) v hv
  exact ⟨w, hw⟩

end Cocone

variable (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) {S : D _⦋0⦌ → Prop}
  (hspan : ∀ {e o o' : D _⦋0⦌} (q : Edge e o) (q' : Edge e o'), S e → IsHomInitial D o →
    IsHomInitial D o' → ∃ (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ D) (c : D _⦋0⦌),
      ι₀ ≫ h = edgeSpan q q' ∧ IsColimitCocone h c ∧ S c)
  (hfac : ∀ c, S c → ∃ k, Nonempty (Edge c (π.app _ k)))
  (hker : ∀ {e o : D _⦋0⦌}, S e → IsHomInitial D o → Edge e o → ∀ (k : K _⦋0⦌)
    (t : Edge e (π.app _ k)), ∃ (k' : K _⦋0⦌) (l : Edge k k') (o' : D _⦋0⦌) (q' : Edge e o')
      (j : Edge o' (π.app _ k')), IsHomInitial D o' ∧
      Truncated.HomotopyCategory.homMk t.toTruncated ≫
          Truncated.HomotopyCategory.homMk (l.map π).toTruncated =
        Truncated.HomotopyCategory.homMk q'.toTruncated ≫
          Truncated.HomotopyCategory.homMk j.toTruncated)

include hK hspan hfac hker in
/-- An edge out of `e` to a value factors eventually through the given edge to an initial
object. -/
theorem exists_factor_through_edge {e o : D _⦋0⦌} (he : S e) (ho : IsHomInitial D o)
    (q : Edge e o) (k : K _⦋0⦌) (t : Edge e (π.app _ k)) :
    ∃ (k' : K _⦋0⦌) (l : Edge k k') (j : Edge o (π.app _ k')),
      Truncated.HomotopyCategory.homMk t.toTruncated ≫
          Truncated.HomotopyCategory.homMk (l.map π).toTruncated =
        Truncated.HomotopyCategory.homMk q.toTruncated ≫
          Truncated.HomotopyCategory.homMk j.toTruncated := by
  obtain ⟨k₁, l₁, o', q', j', ho', e₁⟩ := hker he ho q k t
  obtain ⟨h, c, hh₀, hh, hc⟩ := hspan q q' he ho ho'
  obtain ⟨i, i', eq'⟩ := exists_legs_edgeSpan q q' hh₀ hh.1
  obtain ⟨k₀, ⟨m⟩⟩ := hfac c hc
  obtain ⟨z, leg, -⟩ := hK.exists_cocone_edges Cardinal.isRegular_aleph0 (J := Fin 2)
    (ι := Fin 0) (hasCardinalLT_of_finite _ _ le_rfl) (hasCardinalLT_of_finite _ _ le_rfl)
    ![k₁, k₀] Fin.elim0 Fin.elim0 (fun a => Fin.elim0 a)
  let l₂ : Edge k₁ z := leg 0
  let l₀ : Edge k₀ z := leg 1
  have := quasicategory₂_truncation (E := K)
  obtain ⟨⟨L, T⟩⟩ := Truncated.Quasicategory₂.fill21 l₁.toTruncated l₂.toTruncated
  let L' : Edge k z := Edge.ofTruncated L
  have hL : Truncated.HomotopyCategory.homMk (l₁.map π).toTruncated ≫
      Truncated.HomotopyCategory.homMk (l₂.map π).toTruncated =
        Truncated.HomotopyCategory.homMk (L'.map π).toTruncated :=
    Truncated.HomotopyCategory.homMk_comp_homMk
      ((Edge.CompStruct.ofTruncated (e₀₁ := l₁) (e₁₂ := l₂) (e₀₂ := L') T).map π).toTruncated
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk i.toTruncated ≫
      Truncated.HomotopyCategory.homMk m.toTruncated ≫
        Truncated.HomotopyCategory.homMk (l₀.map π).toTruncated)
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk j'.toTruncated ≫
      Truncated.HomotopyCategory.homMk (l₂.map π).toTruncated)
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk i'.toTruncated ≫
      Truncated.HomotopyCategory.homMk m.toTruncated ≫
        Truncated.HomotopyCategory.homMk (l₀.map π).toTruncated)
  have hab := homMk_eq_of_isHomInitial ho' a b
  rw [ha, hb] at hab
  refine ⟨z, L', j, ?_⟩
  rw [← hL, reassoc_of% e₁, hab, ← reassoc_of% eq', hj]

include hK hspan hfac hker in
/-- Cocones under the edge map eventually onto those under its source. -/
theorem eventuallyTrivialAt_zero_restrict {e o : D _⦋0⦌} (he : S e) (ho : IsHomInitial D o)
    (q : Edge e o) : EventuallyTrivialAt
      (sliceOver.restrict π (stdSimplex.δ (1 : Fin 2)) (δ_one_toMap q))
      (sliceOver.proj π (SSet.const e : Δ[0] ⟶ D)) 0 := by
  intro k u v hu hv
  obtain ⟨t, t₀, t₁, rfl⟩ := sliceOver.exists_edge v hv
  obtain ⟨k', l, j, hfe⟩ := exists_factor_through_edge hK hspan hfac hker he ho q k t
  have hp := sliceOver.leftFibrations_restrict (π := π) (stdSimplex.δ (1 : Fin 2)) (δ_one_toMap q)
  obtain ⟨H, U, hH, hH₀, hU, hU₀⟩ := exists_transports hp sliceOver.leftFibrations_proj hu hv l
  obtain ⟨t', t₀', t₁', ht'⟩ := sliceOver.exists_edge (k := k') (ι₁ ≫ H)
    (by rw [Category.assoc, hH, Edge.ι₁_snd_toMap])
  rw [sliceOver.homMk_transport l H hH t₀ t₁ t₀' t₁' hH₀ ht'] at hfe
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff q j t').2 hfe.symm
  obtain ⟨w, hw⟩ := sliceOver.exists_lift_of_compStruct s t₀' t₁'
  exact ⟨k', l, H, U, hH, hH₀, hU, hU₀, w, boundary.hom_ext₀, hw.trans ht'.symm⟩

include hK hspan hfac hker in
/-- Objects in `S` with an edge to an initial object are good in every dimension. -/
theorem isGoodDiagram_of_edge_initial {e o : D _⦋0⦌} (he : S e) (ho : IsHomInitial D o)
    (q : Edge e o) : IsGoodDiagram π (SSet.const e : Δ[0] ⟶ D) := by
  suffices key : ∀ n, ∀ m ≤ n, ∀ {e : D _⦋0⦌}, S e → Edge e o →
      EventuallyTrivialAt (sliceOver.proj π (SSet.const e : Δ[0] ⟶ D)) (𝟙 K) m from
    fun n => key n n le_rfl he q
  intro n
  clear he q e
  have hA : ∀ {e : D _⦋0⦌} (q : Edge e o), IsGoodDiagram π q.toMap := fun {e} q =>
    IsGoodDiagram.of_lastVertex 1 q.toMap (by
      have h := δ_zero_toMap q
      rw [stdSimplex.δ_zero_eq_const] at h
      exact (show IsGoodDiagram π (SSet.const o : Δ[0] ⟶ D) from
        IsGoodDiagram.of_isHomInitial ho) |> fun g => by
          rwa [show (Fin.last 1 : Fin 2) = 1 from rfl, h])
  induction n with
  | zero =>
    intro m hm e he q
    obtain rfl := Nat.le_zero.1 hm
    refine EventuallyTrivialAt.of_comp_left
      (p := sliceOver.restrict π (stdSimplex.δ (1 : Fin 2)) (δ_one_toMap q))
      (fun k v _ => ⟨{ app := fun d => ↾fun y => absurd y.2 (by simp)
                       naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun y => absurd y.2 (by simp) },
        boundary.hom_ext₀⟩) ?_
    rw [sliceOver.restrict_proj]
    exact hA q 0
  | succ n ih =>
    intro m hm e he q
    obtain hm | rfl := Nat.le_succ_iff.1 hm
    · exact ih m hm he q
    obtain ⟨h, c, hh₀, hh, hc⟩ := hspan q q he ho ho
    obtain ⟨r⟩ := exists_edge_of_edgeSpan_self q hh₀ hh
    have hbase : EventuallyTrivialAt (sliceOver.proj π (edgeSpan q q)) (𝟙 K) n := by
      rw [← hh₀]
      exact hh.eventuallyTrivialAt_base (ih n le_rfl hc r)
    have hp := sliceOver.leftFibrations_restrict (π := π) (stdSimplex.δ (1 : Fin 2))
      (δ_one_toMap q)
    have hp₀ := eventuallyTrivialAt_zero_restrict hK hspan hfac hker he ho q
    have sq := sliceOver.isPullback_restrict (π := π) horn₂₀.isPushout (q := edgeSpan q q)
      (ι₀₁_edgeSpan q q) (ι₀₂_edgeSpan q q) (δ_one_toMap q) (δ_one_toMap q)
    have hpn : EventuallyTrivialAt (sliceOver.restrict π (stdSimplex.δ (1 : Fin 2)) (δ_one_toMap q))
        (sliceOver.proj π (SSet.const e : Δ[0] ⟶ D)) n := by
      refine EventuallyTrivialAt.of_isPullback sq hp hp sliceOver.leftFibrations_proj hp₀ ?_
      rw [sliceOver.restrict_proj]
      refine EventuallyTrivialAt.of_comp
        (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) sq.flip hp)
        sliceOver.leftFibrations_proj ?_ (hA q (n + 1))
      rwa [sliceOver.restrict_proj]
    refine EventuallyTrivialAt.succ_of_source hp sliceOver.leftFibrations_proj hp₀ hpn ?_
    rw [sliceOver.restrict_proj]
    exact hA q (n + 1)

include hK hspan hfac hker in
/-- The colimit of a span of edges from an object in `S` to initial objects is good. -/
theorem IsColimitCocone.isGoodDiagram_of_edgeSpan {e o o' c : D _⦋0⦌} (he : S e)
    (ho : IsHomInitial D o) (ho' : IsHomInitial D o') (q : Edge e o) (q' : Edge e o')
    {h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ D} (hh₀ : ι₀ ≫ h = edgeSpan q q')
    (hh : IsColimitCocone h c) : IsGoodDiagram π (SSet.const c : Δ[0] ⟶ D) := by
  refine hh.isGoodDiagram_apex ?_
  rw [hh₀]
  refine IsGoodDiagram.of_vertices hK Cardinal.isRegular_aleph0 _ (fun a => ?_)
    (hasCardinalLT_nonDegenerate_of_finite Cardinal.isRegular_aleph0)
  rw [const_comp]
  have key : ∀ (j : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u})) {o₁ : D _⦋0⦌} (q₁ : Edge e o₁),
      j ≫ edgeSpan q q' = q₁.toMap →
        (edgeSpan q q').app _ (j.app _ (stdSimplex.obj₀Equiv.symm 0)) = e ∧
          (edgeSpan q q').app _ (j.app _ (stdSimplex.obj₀Equiv.symm 1)) = o₁ := by
    intro j o₁ q₁ hj
    have h₁ := δ_one_toMap q₁
    have h₀ := δ_zero_toMap q₁
    rw [← hj, stdSimplex.δ_one_eq_const, const_comp] at h₁
    rw [← hj, stdSimplex.δ_zero_eq_const, const_comp] at h₀
    exact ⟨(yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h₁).trans
        (yonedaEquiv_const _)),
      (yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h₀).trans (yonedaEquiv_const _))⟩
  obtain ⟨e₁, o₁⟩ := key _ q (ι₀₁_edgeSpan q q')
  obtain ⟨-, o₂⟩ := key _ q' (ι₀₂_edgeSpan q q')
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, a = ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [SSet.horn_obj_zero]
      trivial⟩ :=
    ⟨stdSimplex.obj₀Equiv a.1, Subtype.ext (Equiv.symm_apply_apply _ _).symm⟩
  fin_cases i
  · refine Eq.mpr (congrArg (fun z => IsGoodDiagram π (SSet.const z : Δ[0] ⟶ D)) ?_)
      (isGoodDiagram_of_edge_initial hK hspan hfac hker he ho q)
    refine Eq.trans (congrArg ((edgeSpan q q').app _) (Subtype.ext ?_)) e₁
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl
  · refine Eq.mpr (congrArg (fun z => IsGoodDiagram π (SSet.const z : Δ[0] ⟶ D)) ?_)
      (IsGoodDiagram.of_isHomInitial ho)
    refine Eq.trans (congrArg ((edgeSpan q q').app _) (Subtype.ext ?_)) o₁
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl
  · refine Eq.mpr (congrArg (fun z => IsGoodDiagram π (SSet.const z : Δ[0] ⟶ D)) ?_)
      (IsGoodDiagram.of_isHomInitial ho')
    refine Eq.trans (congrArg ((edgeSpan q q').app _) (Subtype.ext ?_)) o₂
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl

end InfinityCat
