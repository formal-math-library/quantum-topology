/-
Movies of the empty surface.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.FoamCategories.CrossinglessChains
import Canon.Lemmas.FoamCategories.Lasagna.DrawnExamples
import Canon.Lemmas.FoamCategories.Lasagna.EmptyTrace
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.SingularHomology.EulerAdditivity

/-!
# Movies of the empty surface

A drawn link without components has the diagram without segments.  Every movie that presents an
empty surface between such links has the identity as its map, whatever links it passes through:
these can only be empty too.

## Main results

* `FoamCat.EmptyMovie.eq_id`: a movie map of an empty surface is the identity.
* `FoamCat.EmptyMovie.track_eq_empty`: tracks of isotopies of the empty link are empty.
* `FoamCat.EmptyMovie.exists_class`: every class of the empty diagram is one at every such link.
* `FoamCat.EmptyMovie.exists_movie`: between two such links there is a movie of an empty surface.
-/

open AlgebraicTopology GlFoam GlFoam.Witness Knot
open scoped Manifold ContDiff DirectSum

namespace FoamCat.EmptyMovie

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- A drawn diagram without segments is the empty diagram. -/
theorem diagram_eq_empty (D : DrawnDiagram) (h : D.numEdges = 0) : D = emptyDiagram := by
  rcases D with ⟨ne, tl, hd, col, cp, tne, nx, pv, cn, nc, ov, un, inj, cr, me, qe, qq⟩
  obtain rfl : ne = 0 := h
  obtain rfl : nc = 0 := Nat.eq_zero_of_not_pos fun hp => (ov ⟨0, hp⟩).elim0
  obtain rfl : tl = Fin.elim0 := funext fun e => e.elim0
  obtain rfl : hd = Fin.elim0 := funext fun e => e.elim0
  obtain rfl : col = Fin.elim0 := funext fun e => e.elim0
  obtain rfl : ov = Fin.elim0 := funext fun c => c.elim0
  obtain rfl : un = Fin.elim0 := funext fun c => c.elim0
  rfl

/-- A drawn link without points has the empty diagram and no components. -/
theorem facts_of_carrier_eq_empty (X : DrawnLink) (h : X.link.carrier = ∅) :
    X.numComponents = 0 ∧ X.diagram = emptyDiagram := by
  have hn : X.numComponents = 0 := Nat.eq_zero_of_not_pos fun hp => by
    have : X.link ⟨0, hp⟩ 0 ∈ X.link.carrier := Set.mem_iUnion.2 ⟨_, 0, rfl⟩
    simp [h] at this
  refine ⟨hn, diagram_eq_empty _ (Nat.eq_zero_of_not_pos fun hp => ?_)⟩
  obtain ⟨-, -, comp, -⟩ := X.draws
  exact absurd (comp ⟨0, hp⟩).isLt (by omega)

/-- The one state of the empty diagram has a web without segments. -/
theorem state_facts (r : emptyDiagram.State) :
    IsEmpty (Fin (emptyDiagram.resolution r).numEdges) ∧ ∀ r', r = r' :=
  ⟨⟨fun i => by
    rcases emptyDiagram.pieceAt r i with e | ⟨c, -⟩
    · exact e.elim0
    · exact c.elim0⟩, fun _ => funext fun c => c.elim0⟩

/-- A chain map of the empty diagram that is the identity between its resolutions is the
identity. -/
theorem toFun_eq_id {d : ℤ} (F : GradedChainMap N emptyDiagram emptyDiagram d)
    (h : ∀ r, F.component r r = LinearMap.id) (i : ℤ) : F.toFun i = LinearMap.id := by
  classical
  refine LinearMap.ext fun x => funext fun r' => ?_
  obtain ⟨r', rfl⟩ := r'
  have hx : x = Pi.single ⟨r', rfl⟩ (x ⟨r', rfl⟩) := funext fun s => by
    obtain rfl : s = ⟨r', rfl⟩ := Subtype.ext ((state_facts s.1).2 r')
    simp
  have h1 := LinearMap.congr_fun (h r') (x ⟨r', rfl⟩)
  rw [GradedChainMap.component, dif_pos rfl] at h1
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
    LinearMap.id_apply] at h1 ⊢
  rwa [← hx] at h1

/-- A chain map of the empty diagram that is the identity has degree zero. -/
theorem degree_eq_zero {d : ℤ} (F : GradedChainMap N emptyDiagram emptyDiagram d)
    (h : ∀ i, F.toFun i = LinearMap.id) : d = 0 := by
  by_contra hd
  obtain ⟨x, hx, φ, hφ⟩ := Crossingless.exists_unit_chain N ℤ
  have h1 := F.shifts 0 0 x hx
  rw [h 0, LinearMap.id_apply, zero_add] at h1
  have h0 := Submodule.disjoint_def.1
    ((emptyDiagram.iSupIndep_chainPart N ℤ 0).pairwiseDisjoint (Ne.symm hd)) x hx h1
  rw [h0, map_zero] at hφ
  exact zero_ne_one hφ

/-- A cobordism with empty surface has the sign one. -/
theorem sign_eq_one {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (E : LinkCobordism L₀ L₁) (hE : E.carrier = ∅) :
    ((eulerCharacteristic E.surface + n₀ - n₁) / 2).negOnePow = 1 := by
  have hχ : IsEmpty E.surface := ⟨fun x => (Set.ext_iff.1 hE x.1).1 x.2.1⟩
  obtain ⟨ε, hε, h₀⟩ := E.bottom'
  obtain ⟨ε', hε', h₁⟩ := E.top'
  obtain rfl : n₀ = 0 := Nat.eq_zero_of_not_pos fun hp =>
    (Set.ext_iff.1 hE _).1 (((h₀ 0 hε).1 (L₀ ⟨0, hp⟩ 0)).2 (Set.mem_iUnion.2 ⟨_, 0, rfl⟩))
  obtain rfl : n₁ = 0 := Nat.eq_zero_of_not_pos fun hp =>
    (Set.ext_iff.1 hE _).1 (((h₁ 1 (by linarith)).1 (L₁ ⟨0, hp⟩ 0)).2
      (Set.mem_iUnion.2 ⟨_, 0, rfl⟩))
  rw [eulerCharacteristic_of_isEmpty]
  rfl

/-- The map of a flat event with empty surface has no sign. -/
theorem exists_of_isFlatEvent {X Y : DrawnLink} {E : LinkCobordism X.link Y.link}
    (hE : E.carrier = ∅) {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (h : IsFlatEvent N k X Y E f) :
    ∃ (U : Set (ℝ × ℝ)) (T : LocalTerm N) (d : ℤ) (F : GradedChainMap N X.diagram Y.diagram d)
      (z₀ : ℝ) (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), IsFlatMap U T F ∧ f = F.homologyMap k ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.EqOn (H t) X.chart (interior U)ᶜ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
        ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support) := by
  obtain ⟨U, T, d, F, z₀, H, hF, hf, -, -, hH, -, -, -, hin⟩ := h
  rw [sign_eq_one E hE, one_smul] at hf
  exact ⟨U, T, d, F, z₀, H, hF, hf, hH, hin⟩

/-- A single event with empty surface between drawn links without components has the identity as
its map. -/
theorem event_eq_id {X Y : DrawnLink} (E : LinkCobordism X.link Y.link) (hE : E.carrier = ∅)
    (hX : X.diagram = emptyDiagram) (hY : Y.diagram = emptyDiagram)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram)
    (h : IsPlanarEvent N k X Y E f ∨ IsMoveEvent N k X Y E f ∨ IsFlatEvent N k X Y E f)
    (x : KhR N k X.diagram) : HEq (f x) x := by
  replace h := h.imp_right (Or.imp_right (exists_of_isFlatEvent hE))
  rcases X with ⟨D, hDu, hDa, n, L, χ, hdraw⟩
  rcases Y with ⟨D', hDu', hDa', n', L', χ', hdraw'⟩
  subst hX hY
  suffices f = LinearMap.id by rw [this]; exact HEq.rfl
  rcases h with ⟨ψ, σ, F, Φ, H, ⟨-, _, _, -, -, hF⟩, rfl, -⟩ |
    ⟨U, F, Φ, t₀, hF, -⟩ |
    ⟨U, T, d, F, z₀, H, ⟨m, -, -, -, -, -, -, hF⟩, rfl, hH, hin⟩
  · refine homologyMap_eq_id k F (toFun_eq_id F fun r => ?_)
    obtain ⟨W, ⟨-, hs⟩, hW⟩ := (hF.2.2.2 r r).2 fun c => c.elim0
    have := (state_facts r).1
    rw [foamMap_eq_id_of_numTriangles_eq_zero N ℤ W (numTriangles_eq_zero_of_support (by
      rw [hs]
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨y, hy, -⟩ := hx.2
      obtain ⟨e, -⟩ := Set.mem_iUnion.1 hy
      exact this.elim e))] at hW
    rw [show renumberSign σ r = 1 by
      unfold renumberSign
      rw [Finset.sum_eq_zero fun x _ => x.1.elim0]
      simp, one_smul] at hW
    exact hW
  · obtain ⟨m, a, j, j', -, -, -, -, hkind, ⟨hj, -⟩, ⟨hj', -⟩, -⟩ := hF.exists_pieces
    change 0 = m + j at hj
    change 0 = m + j' at hj'
    rcases hkind with h | h | h | h | h <;> omega
  · have hid : ∀ i, F.toFun i = LinearMap.id := toFun_eq_id F fun r => by
      obtain ⟨W, ⟨hp, hw, -⟩, hW⟩ := (hF r r).2 fun c => c.elim0
      refine hW.trans (foamMap_eq_id_of_numTriangles_eq_zero N ℤ W ?_)
      refine Nat.eq_zero_of_not_pos fun hn => ?_
      let t : Fin W.numTriangles := ⟨0, hn⟩
      by_cases ht : ∀ i, (W.vertex t i).1 ∈ U
      · have hmem : (W.vertex t 0).2 ∈ Set.Icc (0 : ℝ) 1 :=
          W.mem_slab _ (Finset.mem_image.2 ⟨(t, 0), Finset.mem_univ _, rfl⟩)
        have hsupp : W.vertex t 0 ∈ T.support := by
          refine Set.mem_iUnion₂.2 ⟨(fun i => W.vertex t (i + 0),
            W.thickness (W.toFoam.facet t)), ?_, subset_convexHull ℝ _ ⟨0, by simp⟩⟩
          rw [hp]
          exact ⟨t, 0, ht, rfl, rfl⟩
        set p := H (W.vertex t 0).2 (W.vertex t 0).1 with hpdef
        have hq : χ.symm p ∈ U := by
          by_contra hn'
          have h1 : H (W.vertex t 0).2 (χ.symm p) = χ (χ.symm p) :=
            hH _ hmem fun h => hn' (interior_subset h)
          rw [χ.apply_symm_apply, hpdef] at h1
          exact hn' (by rw [hpdef, (H _).injective h1]; exact ht 0)
        let y : EuclideanSpace ℝ (Fin 3) := !₂[p.1, p.2, z₀]
        have hy : planeProj y = p := by simp [planeProj, y]
        have := (hin _ hmem y ⟨_, hq, by rw [χ.apply_symm_apply, hy]⟩).2
          ⟨by simp [y], _, ht 0, hy.symm, hsupp⟩
        rw [hE] at this
        exact this
      · obtain ⟨h1, -⟩ := hw t (not_forall.1 ht) (subset_convexHull ℝ _ ⟨0, rfl⟩)
        obtain ⟨e, -⟩ := Set.mem_iUnion.1 h1.1
        exact (state_facts r).1.elim e
    obtain rfl := degree_eq_zero F hid
    exact homologyMap_eq_id k F hid

/-- The first part of a stack with empty surface has empty surface, as does the link between. -/
theorem of_stack_empty {n₀ n₁ n₂ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
    (S₁ : LinkCobordism L₀ L₁) (S₂ : LinkCobordism L₁ L₂) (h : (S₁.stack S₂).carrier = ∅) :
    S₁.carrier = ∅ ∧ L₁.carrier = ∅ ∧ S₂.carrier = ∅ := by
  have h1 : ∀ x t, t ≤ 1 → (x, t) ∉ S₁.carrier := fun x t ht hx => by
    have : (x, t / 2) ∈ (S₁.stack S₂).carrier :=
      Or.inl ⟨by show t / 2 ≤ 1 / 2; linarith, by
        show (x, 2 * (t / 2)) ∈ S₁.carrier
        rwa [mul_div_cancel₀ t two_ne_zero]⟩
    simp [h] at this
  have h2 : ∀ x t, 0 ≤ t → (x, t) ∉ S₂.carrier := fun x t ht hx => by
    have : (x, (t + 1) / 2) ∈ (S₁.stack S₂).carrier :=
      Or.inr ⟨by show (1 / 2 : ℝ) ≤ (t + 1) / 2; linarith, by
        show (x, 2 * ((t + 1) / 2) - 1) ∈ S₂.carrier
        rwa [mul_div_cancel₀ (t + 1) two_ne_zero, add_sub_cancel_right]⟩
    simp [h] at this
  obtain ⟨ε, hε, htop⟩ := S₁.top'
  have hL : L₁.carrier = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx =>
    h1 x 1 le_rfl (((htop 1 (by linarith)).1 x).2 hx)
  obtain ⟨ε', hε', hbot⟩ := S₂.bottom'
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_, hL,
    Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_⟩
  · rcases le_or_gt p.2 1 with ht | ht
    · exact h1 p.1 p.2 ht hp
    · have := ((htop p.2 (by linarith)).1 p.1).1 hp
      simp [hL] at this
  · rcases le_or_gt 0 p.2 with ht | ht
    · exact h2 p.1 p.2 ht hp
    · have := ((hbot p.2 (by linarith)).1 p.1).1 hp
      simp [hL] at this

/-- A cobordism isotopic relative to its ends to one with empty surface has empty surface, and
the other way round. -/
theorem carrier_eq_empty_iff {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') : S.carrier = ∅ ↔ S'.carrier = ∅ := by
  obtain ⟨ψ, -, -, -, him, -⟩ := h
  rw [← him, Set.image_eq_empty]

/-- **A movie of an empty surface has the identity as its map.** -/
theorem eq_id {X Y : DrawnLink} {S : LinkCobordism X.link Y.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (hf : IsMovieMap N k X Y S f) :
    X.link.carrier = ∅ → Y.link.carrier = ∅ → S.carrier = ∅ → ∀ x, HEq (f x) x := by
  induction hf with
  | @event X Y E S f h hS =>
    intro hX hY hS0 x
    exact event_eq_id E ((carrier_eq_empty_iff hS).1 hS0) (facts_of_carrier_eq_empty X hX).2
      (facts_of_carrier_eq_empty Y hY).2 f h x
  | @comp X Y Z S₁ S₂ S f g _ _ hS ih₁ ih₂ =>
    intro hX hZ hS0 x
    obtain ⟨h1, hY, h2⟩ := of_stack_empty S₁ S₂ ((carrier_eq_empty_iff hS).1 hS0)
    exact (ih₂ hY hZ h2 (f x)).trans (ih₁ hX hY h1 x)

/-- An isotopy that does not move. -/
theorem isotopicB_refl {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (S : LinkCobordism L₀ L₁) : S.IsotopicB S :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, Set.image_id _,
    fun _ _ hφ => hφ⟩

/-- Cobordisms without points are isotopic relative to their ends. -/
theorem isotopicB_of_empty {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {S S' : LinkCobordism L₀ L₁} (h : S.carrier = ∅) (h' : S'.carrier = ∅) : S.IsotopicB S' := by
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    by rw [h, h', Set.image_empty], fun V φ hφ => ?_⟩
  have hV : V = ∅ := Set.eq_empty_iff_forall_notMem.2 fun q hq => by
    obtain ⟨U, -, hU⟩ := hφ.2.2.2.1 V subset_rfl hφ.1
    have hmem : φ q ∈ φ '' V := ⟨q, hq, rfl⟩
    rw [hU, h] at hmem
    exact hmem.1
  subst hV
  refine ⟨isOpen_empty, contDiffOn_empty, Set.injOn_empty _, fun V' hV' _ =>
    ⟨∅, isOpen_empty, ?_⟩, fun q hq => hq.elim⟩
  rw [Set.subset_empty_iff.1 hV', Set.image_empty, Set.inter_empty]

/-- Links without points are joined by a cobordism without points. -/
theorem exists_emptyCobordism
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0)
    (hX : L.carrier = ∅) (hY : L'.carrier = ∅) :
    ∃ E : LinkCobordism L L', E.carrier = ∅ :=
  ⟨{ carrier := ∅
     coframe := fun _ => 0
     exists_chart' := fun p hp => hp.elim
     isCompact' := by rw [Set.empty_inter]; exact isCompact_empty
     bottom' := ⟨1, one_pos, fun _ _ => ⟨fun x => by simp [hX], fun i => i.elim0⟩⟩
     top' := ⟨1, one_pos, fun _ _ => ⟨fun x => by simp [hY], fun i => i.elim0⟩⟩ }, rfl⟩

/-- Between drawn links without components there is a movie whose surface is empty. -/
theorem exists_movie (X Y : DrawnLink) (hX : X.link.carrier = ∅) (hY : Y.link.carrier = ∅) :
    ∃ (S : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram),
      S.carrier = ∅ ∧ IsMovieMap N k X Y S f := by
  rcases X with ⟨D, hDu, hDa, n, L, χ, hdraw⟩
  rcases Y with ⟨D', hDu', hDa', n', L', χ', hdraw'⟩
  obtain ⟨hn, hD⟩ := facts_of_carrier_eq_empty ⟨D, hDu, hDa, n, L, χ, hdraw⟩ hX
  obtain ⟨hn', hD'⟩ := facts_of_carrier_eq_empty ⟨D', hDu', hDa', n', L', χ', hdraw'⟩ hY
  simp only at hn hn' hD hD' hX hY
  subst hn hn' hD hD'
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) (D := emptyDiagram) fun e => e.elim0
  obtain ⟨E, hE⟩ := exists_emptyCobordism L L' hX hY
  have hΦ : IsTracedBy ⟨emptyDiagram, hDu, hDa, 0, L, χ, hdraw⟩
      ⟨emptyDiagram, hDu', hDa', 0, L', χ', hdraw'⟩ E fun _ => L :=
    ⟨fun i => i.elim0, fun t _ x => by simp [hE, hX]⟩
  have hmark : Set.EqOn χ (fun x => χ' (PlaneIsotopy.refl.toFun 1 x))
      (markedSupport emptyDiagram) := fun x hx => by
    rcases hx with ⟨e, -⟩ | hx
    · exact e.elim0
    · obtain ⟨e, -⟩ := Set.mem_iUnion.1 hx
      exact e.elim0
  refine ⟨E, F.homologyMap k, hE, IsMovieMap.event (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, F,
    fun _ => L, fun _ => χ, hF.isIsotopyMap, rfl, hΦ, χ.continuous.comp continuous_snd,
    fun _ _ => hdraw, fun _ _ => rfl, hmark⟩) (isotopicB_refl E)⟩

/-- The track of an isotopy of links without components has no point, so neither has its end. -/
theorem track_eq_empty {n₀ n₁ : ℕ}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {φ : Link.Isotopy L L'}
    {S : LinkCobordism K K'} (h : S.IsTrackOf φ) : S.carrier = ∅ ∧ K'.carrier = ∅ := by
  have hno : ∀ x t, (x, t) ∉ S.carrier := fun x t hx => by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((h.2 t x).1 hx)
    exact i.elim0
  obtain ⟨ε, hε, htop⟩ := S.top'
  exact ⟨Set.eq_empty_iff_forall_notMem.2 fun p hp => hno p.1 p.2 hp,
    Set.eq_empty_iff_forall_notMem.2 fun x hx => hno x 1 (((htop 1 (by linarith)).1 x).2 hx)⟩

/-- A class of the empty diagram as a class of a drawn link without points. -/
theorem exists_class (X : DrawnLink) (h : X.link.carrier = ∅) (v : KhR N k emptyDiagram) :
    ∃ w : KhR N k X.diagram, HEq w v := by
  rcases X with ⟨D, hDu, hDa, n, L, χ, hdraw⟩
  obtain ⟨-, hD⟩ := facts_of_carrier_eq_empty ⟨D, hDu, hDa, n, L, χ, hdraw⟩ h
  simp only at hD
  subst hD
  exact ⟨v, HEq.rfl⟩

end FoamCat.EmptyMovie
