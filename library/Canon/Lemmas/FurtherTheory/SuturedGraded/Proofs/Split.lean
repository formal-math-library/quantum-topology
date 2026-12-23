/-
Lemmas only: the chosen generators along a split stabilisation of balanced diagrams.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Selection
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SmallSizes

/-!
# Chosen generators of a split stabilisation

Let adding the new crossing to the image points keep whether the structure of a generator lies in
a given set.  On cappings that form a split stabilisation the chosen generators then correspond,
so they are selected partners.  Since one split stabilisation serves all cappings of the smaller
diagram around a core, these are partners of each other, and the group of the chosen generators
passes in both directions.  A diagram without circles has one generator, and its group passes to
its stabilisations as well.

## Main results

* `FurtherTheory.SuturedGraded.exists_cappedIn_split_partners`: cappings around any compact sets.
* `FurtherTheory.SuturedGraded.hasCoreIn_of_isSplitStabilisation`: the core.
* `FurtherTheory.SuturedGraded.hasGroupIn_iff_of_size_eq_zero`: two diagrams without circles.
* `FurtherTheory.SuturedGraded.hasGroupIn_iff_of_split_size_eq_zero`: their stabilisation.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace FarFloer FarFloer.Sutured
open Manifold3 (circleSet)
open FarFloer.Based (AnalyticData Systems cappedDiagram isAdmissible_cappedDiagram
  map_mem_baseRegion_iff nonempty_analyticData nonempty_systems)

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc}

section Split

variable {D D₁ : BalancedDiagram γ}

/-- Adding the image crossings and the new one keeps whether a generator is chosen. -/
def KeepsInAcrossSplit (O : Set γ.Spinc) (D D₁ : BalancedDiagram γ)
    (e : D.Surface → D₁.Surface) (c : D₁.Surface) : Prop :=
  ∀ (x : D.Generator) (y : D₁.Generator),
    points (y : D₁.SymProduct) = c ::ₘ (points (x : D.SymProduct)).map e →
      (x ∈ generatorsIn O D ↔ y ∈ generatorsIn O D₁)

variable [Nonempty D.Surface] [Nonempty D₁.Surface]
  {e : OpenPartialHomeomorph D.Surface D₁.Surface}

/-- **Cappings that form a split stabilisation** whose map extends that of the surfaces on the
circles have selected partners on the chosen generators. -/
theorem hasSelectedPartners_cappedIn_of_split {c : D₁.Surface} (hD : D.IsAdmissible)
    (hD₁ : D₁.IsAdmissible) (hs : 0 < D.size) (hs₁ : 0 < D₁.size) {K : Set D.Surface}
    (C : D.Capping K) {K₁ : Set D₁.Surface} (C₁ : D₁.Capping K₁)
    {f : OpenPartialHomeomorph C.Closed C₁.Closed} {W : Set C₁.Closed}
    {σ τ : Option (Fin D.size) ≃ Fin D₁.size} {c' : C₁.Closed} {K' : Set C.Closed}
    (h : Based.IsSplitStabilisation (cappedDiagram C hs) (cappedDiagram C₁ hs₁) f W σ τ c' K')
    (hc : c' = C₁.map c)
    (hf : ∀ r ∈ circleSet D.lower ∪ circleSet D.upper, f (C.map r) = C₁.map (e r))
    (hold : circleSet D.lower ⊆ e.source ∧ e '' circleSet D.lower ⊆ circleSet D₁.lower)
    (hnew : c ∈ circleSet D₁.lower) (hclass : KeepsInAcrossSplit O D D₁ e c) :
    HasSelectedPartners (cappedDiagram C hs) (cappedDiagram C₁ hs₁) (cappedIn O C hs)
        (cappedIn O C₁ hs₁) ∧
      HasSelectedPartners (cappedDiagram C₁ hs₁) (cappedDiagram C hs) (cappedIn O C₁ hs₁)
        (cappedIn O C hs) := by
  refine hasSelectedPartners_of_split_points h (isAdmissible_cappedDiagram C hs hD)
    (isAdmissible_cappedDiagram C₁ hs₁ hD₁) (isClassClosed_cappedIn C hs)
    (isClassClosed_cappedIn C₁ hs₁) fun X Y hXY => ?_
  obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective X
  obtain ⟨y, rfl⟩ := C₁.generatorEquiv.surjective Y
  have hx : ∀ r ∈ points (x : D.SymProduct), r ∈ circleSet D.lower := fun r hr => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    rw [← hpx] at hr
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hr
    exact mem_iUnion.2 ⟨k, hp k⟩
  have hy : ∀ r ∈ points (y : D₁.SymProduct), r ∈ C₁.map.source := fun r hr => by
    obtain ⟨p, hp, hpy⟩ := y.2.1
    rw [← hpy] at hr
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hr
    exact C₁.lower_mem_source k (hp k)
  have hL : circleSet D₁.lower ⊆ C₁.map.source := iUnion_subset C₁.lower_mem_source
  have hmaps : (points (y : D₁.SymProduct)).map C₁.map =
      (c ::ₘ (points (x : D.SymProduct)).map e).map C₁.map := by
    have h' : points (Stab.mapPoints D₁.size C₁.map y.1) =
        points (Stab.gluePoint f (Stab.mapPoints D.size C.map x.1, c')) := hXY
    rw [Stab.points_gluePoint, hc] at h'
    have hx' : ((points (x : D.SymProduct)).map C.map).map f =
        ((points (x : D.SymProduct)).map e).map C₁.map := by
      rw [Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun r hr => hf r (Or.inl (hx r hr))
    simpa [Stab.mapPoints, points_map, hx'] using h'
  have hmem : ∀ r ∈ c ::ₘ (points (x : D.SymProduct)).map e, r ∈ C₁.map.source := fun r hr => by
    rcases Multiset.mem_cons.1 hr with rfl | hr
    · exact hL hnew
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
      exact hL (hold.2 (mem_image_of_mem e (hx q hq)))
  have hpts : points (y : D₁.SymProduct) = c ::ₘ (points (x : D.SymProduct)).map e := by
    have hback : ∀ m : Multiset D₁.Surface, (∀ r ∈ m, r ∈ C₁.map.source) →
        (m.map C₁.map).map C₁.map.symm = m := fun m hm => by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun r hr => C₁.map.left_inv (hm r hr)).trans
        (Multiset.map_id' m)
    rw [← hback _ hy, hmaps, hback _ hmem]
  exact (C.generatorEquiv.injective.mem_set_image).trans
    ((hclass x y hpts).trans C₁.generatorEquiv.injective.mem_set_image.symm)

variable {W : Set D₁.Surface} {σ τ : Option (Fin D.size) ≃ Fin D₁.size} {c : D₁.Surface}

/-- **Cappings around any compact sets** of the two diagrams of a split stabilisation have
selected partners on the chosen generators. -/
theorem exists_cappedIn_split_partners (h : IsSplitStabilisation D D₁ e W σ τ c)
    (hW : IsCompact (closure W)) (hclass : KeepsInAcrossSplit O D D₁ e c)
    (hD : D.IsAdmissible) (hD₁ : D₁.IsAdmissible) (hs : 0 < D.size) (hs₁ : 0 < D₁.size)
    {K : Set D.Surface} (hK : IsCompact K) {K₁ : Set D₁.Surface} (hK₁ : IsCompact K₁) :
    ∃ (C : D.Capping K) (C₁ : D₁.Capping K₁),
      HasSelectedPartners (cappedDiagram C hs) (cappedDiagram C₁ hs₁) (cappedIn O C hs)
          (cappedIn O C₁ hs₁) ∧
        HasSelectedPartners (cappedDiagram C₁ hs₁) (cappedDiagram C hs) (cappedIn O C₁ hs₁)
          (cappedIn O C hs) := by
  obtain ⟨C, C₁, f, W', c', K', hsplit, hc, hf⟩ :=
    exists_capped_splitStabilisation_map h hW hK hK₁ hs hs₁
  exact ⟨C, C₁, hasSelectedPartners_cappedIn_of_split hD hD₁ hs hs₁ C C₁ hsplit hc hf
    (split_circleSets h).1 (split_circleSets h).2 hclass⟩

omit [Nonempty D.Surface] in
/-- **The core of a split stabilisation.**  The cappings of the smaller diagram around its core
are selected partners of each other on the chosen generators. -/
theorem hasCoreIn_of_isSplitStabilisation (h : IsSplitStabilisation D D₁ e W σ τ c)
    (hW : IsCompact (closure W)) (hclass : KeepsInAcrossSplit O D D₁ e c)
    (hD : D.IsAdmissible) (hD₁ : D₁.IsAdmissible) : HasCoreIn O D := by
  intro _ hs
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨K, hK, -, hKi, hKout, -⟩ := h.exists_core
  have hs₁ : 0 < D₁.size := (σ none).pos
  obtain ⟨C₀, C₁, f, W', c', K', hsplit, hc, hf⟩ :=
    exists_capped_splitStabilisation_map h hW hK isCompact_empty hs hs₁
  have hKs : K ⊆ C₀.map.source := C₀.subset_source
  set K₀ := K ∩ C₀.map ⁻¹' K'
  have hK₀ : IsCompact K₀ := hK.of_isClosed_subset
    ((C₀.map.continuousOn.mono hKs).preimage_isClosed_of_isClosed hK.isClosed
      hsplit.isCompact.isClosed) inter_subset_left
  have hint : circleSet D.lower ∪ circleSet D.upper ⊆ interior K₀ := fun q hq => by
    have hqK : q ∈ C₀.map ⁻¹' interior K' := by
      refine hsplit.circles_subset ?_
      simpa [circleSet, BalancedDiagram.Capping.lower, BalancedDiagram.Capping.upper, range_comp,
        image_union, image_iUnion] using mem_image_of_mem C₀.map hq
    refine mem_interior.2 ⟨interior K ∩ C₀.map ⁻¹' interior K', fun z hz =>
      ⟨interior_subset hz.1, interior_subset (s := K') hz.2⟩, ?_, hKi hq, hqK⟩
    exact (C₀.map.continuousOn.mono (interior_subset.trans hKs)).isOpen_inter_preimage
      isOpen_interior isOpen_interior
  have hout : K₀ᶜ ⊆ D.outerRegions := fun q hq => by
    by_cases hqK : q ∈ K
    · exact (map_mem_baseRegion_iff C₀ hs hK hKs hKout (hKs hqK)).1
        (hsplit.base_of_notMem _ fun hm => hq ⟨hqK, hm⟩)
    · exact hKout hqK
  refine ⟨K₀, hK₀, fun {K₂ K₃} C C' hC hC' => ?_⟩
  have key : ∀ {K₄ : Set D.Surface} (C₂ : D.Capping K₄), K₀ ⊆ C₂.map.source →
      HasSelectedPartners (cappedDiagram C₂ hs) (cappedDiagram C₁ hs₁) (cappedIn O C₂ hs)
          (cappedIn O C₁ hs₁) ∧
        HasSelectedPartners (cappedDiagram C₁ hs₁) (cappedDiagram C₂ hs) (cappedIn O C₁ hs₁)
          (cappedIn O C₂ hs) := fun C₂ hC₂ => by
    refine hasSelectedPartners_cappedIn_of_split hD hD₁ hs hs₁ C₂ C₁
      (isSplitStabilisation_of_core C₀ C₂ hs hsplit hK₀ (inter_subset_left.trans hKs) hC₂
        (image_subset_iff.2 fun q hq => hsplit.subset_source hq.2) hint hout) hc
      (fun r hr => ?_) (split_circleSets h).1 (split_circleSets h).2 hclass
    simp [C₂.map.left_inv (hC₂ (interior_subset (hint hr))), hf r hr]
  exact (key C hC).1.trans (key C' hC').2

end Split

variable {D D' : BalancedDiagram γ}

/-- **Without circles** the groups agree when the generators are chosen together. -/
theorem hasGroupIn_iff_of_size_eq_zero {G : Type} [AddCommGroup G] (h : D.size = 0)
    (h' : D'.size = 0)
    (hiff : ∀ x y, x ∈ generatorsIn O D ↔ y ∈ generatorsIn O D') :
    HasGroupIn O G D ↔ HasGroupIn O G D' := by
  obtain ⟨x₀, hx₀, -⟩ := existsUnique_generator_of_size_eq_zero h
  obtain ⟨y₀, hy₀, -⟩ := existsUnique_generator_of_size_eq_zero h'
  let e : ↥(generatorsIn O D) ≃ ↥(generatorsIn O D') :=
    { toFun := fun x => ⟨y₀, (hiff x.1 y₀).1 x.2⟩
      invFun := fun y => ⟨x₀, (hiff x₀ y.1).2 y.2⟩
      left_inv := fun x => Subtype.ext (hx₀ x.1).symm
      right_inv := fun y => Subtype.ext (hy₀ y.1).symm }
  exact ⟨fun hG => ⟨fun _ => (hG.1 h).map fun f => f.trans (Finsupp.domCongr e),
      fun h0 => absurd h' h0.ne'⟩,
    fun hG => ⟨fun _ => (hG.1 h').map fun f => f.trans (Finsupp.domCongr e).symm,
      fun h0 => absurd h h0.ne'⟩⟩

variable {e : OpenPartialHomeomorph D.Surface D'.Surface} {W : Set D'.Surface}
  {σ τ : Option (Fin D.size) ≃ Fin D'.size} {c : D'.Surface}

/-- **Stabilised without circles** the group stays. -/
theorem hasGroupIn_iff_of_split_size_eq_zero {G : Type} [AddCommGroup G]
    (hsplit : IsSplitStabilisation D D' e W σ τ c) (hW : IsCompact (closure W))
    (hclass : KeepsInAcrossSplit O D D' e c) (hD' : D'.IsAdmissible) (h : D.size = 0) :
    HasGroupIn O G D ↔ HasGroupIn O G D' := by
  have : Nonempty D'.Surface := ⟨c⟩
  have : IsEmpty (Fin D.size) := by rw [h]; infer_instance
  have : Subsingleton (Fin D'.size) := ⟨fun a b => σ.symm.injective (Subsingleton.elim _ _)⟩
  have hs' : 0 < D'.size := (σ none).pos
  obtain ⟨x₀, hx₀, hpx₀⟩ := existsUnique_generator_of_size_eq_zero h
  have hy : ∀ y : D'.Generator, points (y : D'.SymProduct) = {c} := fun y => by
    obtain ⟨p, hp, hpy⟩ := y.2.1
    obtain ⟨q, hq, hqy⟩ := y.2.2
    have hsize : D'.size = 1 := by simpa [h] using (Fintype.card_congr σ).symm
    obtain ⟨a, ha⟩ : ∃ a, points (y : D'.SymProduct) = {a} :=
      Multiset.card_eq_one.1 (Sym.card_coe.trans hsize)
    have hmem : ∀ {r : Fin D'.size → D'.Surface},
        SymmetricProductSpace.mk r = (y : D'.SymProduct) → ∀ k, r k = a := fun {r} hr k =>
      Multiset.mem_singleton.1 (ha ▸ hr ▸ mem_points_mk.2 ⟨k, rfl⟩)
    have hac : a ∈ range (D'.lower (σ none)) ∩ range (D'.upper (τ none)) :=
      ⟨hmem hpy (σ none) ▸ hp (σ none), hmem hqy (τ none) ▸ hq (τ none)⟩
    rw [ha, mem_singleton_iff.1 (hsplit.inter_eq.subset hac)]
  have hout : ∀ y, x₀ ∈ generatorsIn O D ↔ y ∈ generatorsIn O D' := fun y =>
    hclass x₀ y (by rw [hy y, hpx₀, Multiset.map_zero]; rfl)
  by_cases hx : x₀ ∈ generatorsIn O D
  · -- all generators are chosen
    have hall : generatorsIn O D = univ :=
      eq_univ_iff_forall.2 fun x => (hx₀ x).symm ▸ hx
    have hall' : ∀ {K : Set D'.Surface} (C : D'.Capping K), cappedIn O C hs' = univ :=
      fun C => eq_univ_iff_forall.2 fun y =>
        ⟨C.generatorEquiv.symm y, (hout _).1 hx, C.generatorEquiv.apply_symm_apply y⟩
    have hint : HasGroupIn O G D ↔ Nonempty (G ≃+ ℤ) := by
      have : Unique ↥(generatorsIn O D) :=
        ⟨⟨⟨x₀, hx⟩⟩, fun x => Subtype.ext (hx₀ x.1)⟩
      let u : (↥(generatorsIn O D) →₀ ℤ) ≃+ ℤ :=
        (Finsupp.uniqueLinearEquiv ℤ ℤ (default : ↥(generatorsIn O D))).toAddEquiv
      exact ⟨fun hG => (hG.1 h).map fun f => f.trans u, fun hG =>
        ⟨fun _ => hG.map fun f => f.trans u.symm, fun h0 => absurd h h0.ne'⟩⟩
    rw [hint, ← hasCappedGroup_iff_int_of_forall_outer (G := G) hD' hs' (a := c) (fun k => by
      rw [Subsingleton.elim k (σ none)]
      nth_rw 2 [Subsingleton.elim (σ none) (τ none)]
      exact hsplit.inter_eq) fun _ hp => hsplit.mem_outerRegions_of_size_eq_zero hW h hp]
    refine ⟨fun hG => ⟨fun h0 => absurd h0 hs'.ne', fun {_} _ => ?_⟩,
      fun hG => ⟨fun h0 => absurd h0 hs'.ne', fun {_} _ => ?_⟩⟩
    all_goals
      obtain ⟨K₀, hK₀, hgroup⟩ := hG.2 hs'
      refine ⟨K₀, hK₀, fun {K} C hK hsub A => ?_⟩
      obtain ⟨oC, hoC⟩ := hgroup C hK hsub A
      refine ⟨oC, ?_⟩
      first
        | (rw [hall' C]; exact hoC)
        | (rw [hall' C] at hoC; exact hoC)
  · -- no generator is chosen
    have hnone : ∀ {K : Set D'.Surface} (C : D'.Capping K), IsEmpty ↥(cappedIn O C hs') :=
      fun C => ⟨fun ⟨_, y, hy', _⟩ => hx ((hout y).2 hy')⟩
    have hnone₀ : IsEmpty ↥(generatorsIn O D) := ⟨fun x => hx (hx₀ x.1 ▸ x.2)⟩
    refine ⟨fun hG => ⟨fun h0 => absurd h0 hs'.ne', fun {_} _ => ?_⟩,
      fun hG => ⟨fun _ => ?_, fun h0 => absurd h h0.ne'⟩⟩
    · obtain ⟨f⟩ := hG.1 h
      have : Subsingleton G := f.toEquiv.subsingleton
      refine ⟨∅, isCompact_empty, fun {K} C _ _ A => ?_⟩
      obtain ⟨oC⟩ := nonempty_systems A
      have := hnone C
      refine ⟨oC, Based.NearlySymmetricData.HoldsForGenericPath.mono
        (holdsForGenericPath_isPath_finite A (Based.isAdmissible_cappedDiagram C hs' hD'))
        fun J _ => ?_⟩
      have : Subsingleton (hatGroupOn oC J (cappedIn O C hs')) :=
        subsingleton_hatGroupOn_of_isEmpty oC J _
      exact ⟨AddEquiv.ofBijective (0 : _ →+ G)
        ⟨fun a b _ => Subsingleton.elim a b, fun g => ⟨0, Subsingleton.elim _ g⟩⟩⟩
    · obtain ⟨K₀, hK₀, hgroup⟩ := hG.2 hs'
      obtain ⟨C⟩ := D'.exists_capping hK₀
      obtain ⟨A⟩ := nonempty_analyticData (cappedDiagram C hs')
      obtain ⟨oC, hoC⟩ := hgroup C hK₀ Subset.rfl A
      obtain ⟨J, -, ⟨f⟩⟩ := A.exists_of_holdsForGenericPath hoC hoC
      have := hnone C
      have : Subsingleton (hatGroupOn oC J (cappedIn O C hs')) :=
        subsingleton_hatGroupOn_of_isEmpty oC J _
      have : Subsingleton G := f.symm.toEquiv.subsingleton
      exact ⟨AddEquiv.ofBijective (0 : G →+ ↥(generatorsIn O D) →₀ ℤ)
        ⟨fun a b _ => Subsingleton.elim a b, fun g => ⟨0, Subsingleton.elim _ g⟩⟩⟩

end FurtherTheory.SuturedGraded

end
