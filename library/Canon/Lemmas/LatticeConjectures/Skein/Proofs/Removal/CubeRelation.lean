/-
Skein relations across finitely many curves that have been removed.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.MoveOff
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Squeeze
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph
import Canon.Lemmas.Skein.RibbonSkein.Instance
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Skein relations across removed curves

Let `A` lie on finitely many smooth curves and let `W \ A` be open. A function on ribbon graphs
that is unchanged by loose moves in the open set `W` and agrees off `A` with an invariant on
`W \ A` is an invariant on `W`: an instance of the skein relation in `W` is carried by isotopies
with compact support in `W` first to one whose cube misses `A`, and then, fixing that cube, to
one whose graphs miss `A`.

## Main results

* `LatticeConjectures.Removal.map_eq_of_isPush`: pushes inside `W` keep the value.
* `LatticeConjectures.Removal.exists_isSpaceChart_of_isOrientedCube`: a cube is a chart near it.
* `LatticeConjectures.Removal.exists_isPush_squeeze`: the cube is pushed off the curves.
* `LatticeConjectures.Removal.exists_isPush_moveOff`: a graph is pushed off the curves.
* `LatticeConjectures.Removal.isRegionInvariant_of_agree`: the relations hold in `W`.
-/

open CategoryTheory MonoidalCategory Set Function MeasureTheory RibbonGraphB RibbonGraphB.Exists
open RibbonSkein LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {W A : Set M}

omit [TopologicalSpace M] [T2Space M] in
/-- The stages of a push inside `W` map `W` into itself. -/
theorem mapsTo_stage {C₀ : Set M} (hC : C₀ ⊆ W) {φ : M → M} (hφ : Injective φ)
    (hfix : ∀ y ∉ C₀, φ y = y) : MapsTo φ W W := by
  intro y hy
  by_contra hne
  exact hne ((hφ (hfix (φ y) fun h => hne (hC h))).symm ▸ hy)

omit [T2Space M] in
/-- **Pushes inside `W` keep the value** of a function that is unchanged by loose moves in `W`. -/
theorem map_eq_of_isPush {X : Type*} {F : InManifold C o → X}
    (hmove : ∀ T T', IsLooseMove W T T' → F T = F T') {U₀ : Set M} {Φ : M ≃ₘ⟮I, I⟯ M}
    (hΦ : Manifold.IsPush o U₀ Φ) (hU₀ : U₀ ⊆ W) {T : InManifold C o} (hT : T.support ⊆ W) :
    F (T.mapDiffeomorph Φ hΦ.preserves) = F T ∧
      (T.mapDiffeomorph Φ hΦ.preserves).support ⊆ W := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨φ, h1, -, -, h0, hone, C₀, -, hC, hfix⟩ := id hΦ
  have hmaps : ∀ t, MapsTo (φ t) W W := fun t =>
    mapsTo_stage (hC.trans hU₀) (φ t).injective (hfix t)
  have hΦeq : ⇑Φ = ⇑(φ 1) := funext fun y => (hone y).symm
  refine ⟨?_, ?_⟩
  · have hiso : IsLooseIsotopic W T (T.mapDiffeomorph Φ hΦ.preserves) :=
      isLooseIsotopic_of_isImage (Φ := fun t => φ t) h1 h0 (fun t => ⟨φ t, rfl⟩)
        (fun t _ => ((hmaps t).mono_left hT).image_subset)
        (hΦeq ▸ (T.carries_mapDiffeomorph Φ hΦ.preserves).isImage)
    have key : ∀ T₁ T₂, IsLooseIsotopic W T₁ T₂ → F T₂ = F T₁ := fun T₁ T₂ h => by
      induction h with
      | rel _ _ h => exact (hmove _ _ h).symm
      | refl _ => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h'.trans h
    exact key _ _ hiso
  · rw [InManifold.mapDiffeomorph_support, hΦeq]
    exact ((hmaps 1).mono_left hT).image_subset

/-- The map of an oriented coordinate cube is a chart near the closed cube. -/
theorem exists_isSpaceChart_of_isOrientedCube {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) :
    ∃ O, IsSpaceChart o β O ∧ Icc 0 1 ⊆ O := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨hsm, hor, hinj⟩ := hβ
  have hloc : ∀ x : ℝ × ℝ × ℝ, ∃ u ∈ 𝓝 x, InjOn β u := fun x => by
    refine IsLocalDiffeomorphAt.exists_injOn (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (by simp) BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hsm y)
      ?_)
    obtain ⟨L, hL, -⟩ := hor x
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β x) = ⇑L from funext fun v => (hL v).symm]
    exact L.bijective
  obtain ⟨O, hO, hcO, hinj⟩ := hinj.exists_isOpen_superset isCompact_Icc
    (fun x _ => hsm.continuous.continuousAt) fun x _ => hloc x
  exact ⟨O, ⟨hO, hsm.contMDiffOn, hinj, fun p _ => hor p⟩, hcO⟩

/-- **Pushing a cube off curves.** An oriented coordinate cube in `W` is carried by a push inside
`W` to one that misses `A`, when `A` lies on countably many smooth curves and `W \ A` is open. -/
theorem exists_isPush_squeeze (hW : IsOpen W) (hU : IsOpen (W \ A)) {κ : Type*} [Countable κ]
    {γ : κ → ℝ → M} (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) (hA : A ⊆ ⋃ j, range (γ j))
    {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) (hβW : β '' Icc 0 1 ⊆ W) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o W Φ ∧ (⇑Φ ∘ β) '' Icc 0 1 ⊆ W \ A := by
  have := FiniteDimensional.complete ℝ E
  have hsm := hβ.1
  obtain ⟨O₀, hO₀, hcO₀⟩ := exists_isSpaceChart_of_isOrientedCube hβ
  set O := O₀ ∩ β ⁻¹' W with hOdef
  have hO : IsOpen O := hO₀.isOpen.inter (hW.preimage hsm.continuous)
  have hcO : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ O := fun x hx => ⟨hcO₀ hx, hβW (mem_image_of_mem _ hx)⟩
  have hch : IsSpaceChart o β O := hO₀.mono hO inter_subset_left
  -- a point of the open cube off the curves
  choose a Oa hOa ha hcov using fun j => exists_chartCurve hch (hγ j)
  set mid₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)
  have hae : ∀ᵐ c : ℝ × ℝ × ℝ, ∀ j, ∀ z ∈ Oa j, c ≠ a j z :=
    ae_all_iff.2 fun j => (ae_translate_moving_point_ne (g := fun _ => 0) (differentiable_const 0)
      (hOa j) (ha j)).mono fun c hc z hz => by simpa using hc 0 z hz
  obtain ⟨p, hp, hpn⟩ := exists_near_of_ae hae mid₀ (η := 1 / 2) (by norm_num)
  simp only [mid₀, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_lt_iff,
    abs_lt] at hpn
  have h1 : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hpn.1.1], by linarith [hpn.1.2]⟩
  have h2 : p.2.1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hpn.2.1.1], by linarith [hpn.2.1.2]⟩
  have h3 : p.2.2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hpn.2.2.1], by linarith [hpn.2.2.2]⟩
  have hpO : p ∈ O := hcO ⟨⟨h1.1.le, h2.1.le, h3.1.le⟩, ⟨h1.2.le, h2.2.le, h3.2.le⟩⟩
  have hpA : β p ∈ W \ A := ⟨hpO.2, notMem_of_forall_ne hA hcov hpO hp⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (hU.preimage hsm.continuous) p hpA
  obtain ⟨Θ, hΘ, hΘball⟩ := exists_squeeze hO hcO h1 h2 h3 hε
  obtain ⟨Φ, hΦ, hΦeq⟩ := hΘ.exists_isPush spaceOrientation hO hch.contMDiffOn hch.preservesAt
    hch.injOn
  refine ⟨Φ, hΦ.mono (image_subset_iff.2 inter_subset_right), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Function.comp_apply, hΦeq x (hcO hx)]
  exact hball (hΘball x hx)

/-- **Pushing a graph off curves.** A ribbon graph in `W` whose squares lie in or miss a closed
set `K` off `A` is pushed off `A` inside `W \ K`, when `A` lies on countably many smooth curves. -/
theorem exists_isPush_moveOff (hW : IsOpen W) (hU : IsOpen (W \ A)) {κ : Type*} [Countable κ]
    {γ : κ → ℝ → M} (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) (hA : A ⊆ ⋃ j, range (γ j))
    {T : InManifold C o} (hT : T.support ⊆ W) {K : Set M} (hK : IsClosed K) (hKA : Disjoint K A)
    (hsq : ∀ w ∈ T.coupons, range w.1 ⊆ K ∨ Disjoint (range w.1) K) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o (W \ K) Φ ∧ ∀ x ∈ T.support, Φ x ∈ W \ A := by
  have := FiniteDimensional.complete ℝ E
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨Diffeomorph.refl I M ∞, Manifold.IsPush.refl _, fun x hx => by
      simp [InManifold.void_support] at hx⟩
  have hch := isSpaceChart_drawing P
  set S := P.diagram.shape
  have hSN : shapePoints S ⊆ P.nhd := P.support_subset_nhd
  have hSW : MapsTo P.chart (shapePoints S) W := fun x hx =>
    hT (P.support_graph.symm ▸ mem_image_of_mem _ hx)
  set V := P.nhd ∩ P.chart ⁻¹' (W \ K) with hVdef
  have hV : IsOpen V :=
    hch.contMDiffOn.continuousOn.isOpen_inter_preimage hch.isOpen (hW.sdiff hK)
  have hsq' : ∀ c, (∀ q ∈ unitSquare, S.plaque c q ∈ V) ∨
      ∀ q ∈ unitSquare, P.chart (S.plaque c q) ∉ A := fun c => by
    have hmem : ((P.chart ∘ unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)) :
        (unitSquare → M) × Arrow C) ∈ P.graph.coupons :=
      ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
    rcases hsq _ hmem with h | h
    · exact .inr fun q hq => Disjoint.notMem_of_mem_left hKA (h ⟨⟨q, hq⟩, rfl⟩)
    · exact .inl fun q hq => ⟨hSN (plaque_mem_shapePoints c hq),
        hSW (plaque_mem_shapePoints c hq),
        fun hK' => disjoint_left.1 h ⟨⟨q, hq⟩, rfl⟩ hK'⟩
  obtain ⟨G, B, hG, hB, hBV, hfix, -, hoff⟩ := exists_moveOff hch P.diagram.isLoose_shape hSN hU
    hγ hA hSW hV inter_subset_left (fun x hx => hx.2.1)
    (fun x hx hxA => ⟨hSN hx, hSW hx, fun hK' => disjoint_left.1 hKA hK' hxA⟩) hsq'
  obtain ⟨Φ, hΦ, hΦeq⟩ := (isSupportedFamily_of_isMove hG hB hBV 0 fun τ => hfix τ 0).exists_isPush
    spaceOrientation hV (hch.contMDiffOn.mono inter_subset_left)
    (fun z hz => hch.preservesAt z hz.1) (hch.injOn.mono inter_subset_left)
  refine ⟨Φ, hΦ.mono (image_subset_iff.2 inter_subset_right), fun x hx => ?_⟩
  rw [P.support_graph] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hoffz := hoff z hz
  by_cases hzV : z ∈ V
  · rwa [hΦeq z hzV]
  · rw [hfix 1 0 z fun h => hzV (hBV h)] at hoffz
    rwa [hΦ.eq_of_notMem fun ⟨y, hy, hyz⟩ => hzV (hch.injOn hy.1 (hSN hz) hyz ▸ hy)]

variable [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A square of a graph of an instance of the skein relation lies in the cube or misses it. -/
theorem range_subset_or_disjoint_cube {n : ℕ} {c : Fin n → k} {T : Fin n → InManifold C o}
    {β : ℝ × ℝ × ℝ → M} {Y Z : FreeMonoidalCategory (C × Bool)} {D : Fin n → RibbonDiagramB C Y Z}
    (h : IsRelationInstance θ o c T β D) (i : Fin n) {w : (unitSquare → M) × Arrow C}
    (hw : w ∈ (T i).coupons) :
    range w.1 ⊆ β '' Icc 0 1 ∨ Disjoint (range w.1) (β '' Icc 0 1) := by
  refine or_iff_not_imp_right.2 fun hd => ?_
  have hmem : w ∈ (ManifoldFigure.part (T i).figure (β '' Icc 0 1)).2 :=
    ⟨hw, Set.not_disjoint_iff_nonempty_inter.1 hd⟩
  rw [h.2.2.2.1 i] at hmem
  obtain ⟨w₀, hw₀, -, hsame⟩ := hmem
  obtain ⟨Δ, hΔ⟩ := RibbonDiagramB.isDrawn (D i)
  rw [← hΔ] at hw₀
  rw [hsame.range_eq, range_comp]
  refine image_mono ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2⟩ := Δ.figure_subset_cube.2 w₀ hw₀ q
  exact ⟨⟨a1.le, b1.le, c1.le⟩, ⟨a2.le, b2.le, c2.le⟩⟩

/-- **Skein relations across removed curves.** Let `A` lie on finitely many smooth curves, with
`W` and `W \ A` open. A function on ribbon graphs that is unchanged by the loose moves in `W` and
agrees on the graphs in `W \ A` with an invariant on `W \ A` is an invariant on `W`. -/
theorem isRegionInvariant_of_agree (hW : IsOpen W) (hU : IsOpen (W \ A)) {m : ℕ}
    {γ : Fin m → ℝ → M} (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) (hA : A ⊆ ⋃ j, range (γ j))
    {X : Type*} [AddCommGroup X] [Module k X] {f F : InManifold C o → X}
    (hf : IsRegionInvariant k θ (W \ A) f) (hmove : ∀ T T', IsLooseMove W T T' → F T = F T')
    (hagree : ∀ T, T.support ⊆ W \ A → F T = f T) : IsRegionInvariant k θ W F := by
  refine ⟨hmove, fun n c T β Y Z D h hT hβW => ?_⟩
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · simp
  obtain ⟨Φ, hΦ, hcube⟩ := exists_isPush_squeeze hW hU hγ hA h.isOrientedCube hβW
  have h₁ := h.mapDiffeomorph Φ hΦ.preserves
  have hT₁ : ∀ i, ((T i).mapDiffeomorph Φ hΦ.preserves).support ⊆ W := fun i =>
    (map_eq_of_isPush hmove hΦ Subset.rfl (hT i)).2
  obtain ⟨Ψ, hΨ, hoff⟩ := exists_isPush_moveOff hW hU hγ hA (hT₁ i₀)
    ((isCompact_Icc.image h₁.isOrientedCube.1.continuous).isClosed)
    (disjoint_left.2 fun x hx => (hcube hx).2)
    (fun w hw => range_subset_or_disjoint_cube h₁ i₀ hw)
  have h₂ := h₁.mapDiffeomorph Ψ hΨ.preserves
  have hfix : ∀ x ∈ (⇑Φ ∘ β) '' Icc 0 1, Ψ x = x := fun x hx =>
    hΨ.eq_of_notMem fun hmem => hmem.2 hx
  have hβ₂ : (⇑Ψ ∘ (⇑Φ ∘ β)) '' Icc 0 1 ⊆ W \ A := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, hfix _ (mem_image_of_mem _ hx)]
    exact hcube (mem_image_of_mem _ hx)
  have hT₂ : ∀ i, (((T i).mapDiffeomorph Φ hΦ.preserves).mapDiffeomorph Ψ hΨ.preserves).support ⊆
      W \ A := fun i => by
    rw [InManifold.mapDiffeomorph_support]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxK : x ∈ (⇑Φ ∘ β) '' Icc 0 1
    · rw [hfix x hxK]
      exact hcube hxK
    · exact hoff x ((h₁.support_diff_eq i i₀).subset ⟨hx, hxK⟩).1
  rw [← hf.map_relation n c _ _ Y Z D h₂ hT₂ hβ₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hagree _ (hT₂ i), (map_eq_of_isPush hmove hΨ sdiff_subset (hT₁ i)).1,
    (map_eq_of_isPush hmove hΦ Subset.rfl (hT i)).1]

end LatticeConjectures.Removal
