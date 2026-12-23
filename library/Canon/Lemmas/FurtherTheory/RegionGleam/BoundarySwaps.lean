/-
Swapped boundary sides and Möbius circles.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.FineTriangulation
import Canon.Lemmas.HandleCalculus.LineField.GraphParity
import Canon.Lemmas.FurtherTheory.RegionGleam.LiftProduct
import Canon.Lemmas.FurtherTheory.RegionGleam.SideLabels
import Canon.Lemmas.FurtherTheory.RegionGleam.TriangleTurns
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Swapped sides count the Möbius circles

Choose one of the two pushed points at each boundary vertex of a triangulated cut-open surface.
The boundary sides along which the continuation of the choice at one end is not the choice at the
other end are, modulo two, as many as the circles of the boundary with a Möbius band of lines.

## Main definitions and results

* `FurtherTheory.RegionGleam.IsSwapped`, `IsSwappedSide`: a side along which the choice changes.
* `FurtherTheory.RegionGleam.diffBit`: one for different values.
* `FurtherTheory.RegionGleam.boundarySides`: the sides of the boundary.
* `FurtherTheory.RegionGleam.eventually_swaps_eq_mobius`: the count.
* `FurtherTheory.RegionGleam.TriangleCharts.eventually_swaps_eq_mobius`: the count on a sheet with
  charts for the triangles.
* `FurtherTheory.RegionGleam.TriangleCharts.eventually_isSwappedSide_iff`: a swap in terms of the
  lifts of the triangle at the side.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} {k : ℕ} {P : (Fin k → ℝ) → ℝ → Sym2 E} {s : ℝ}
  {ch : (Fin k → ℝ) → E} {v w : Fin k → ℝ}

/-- Zero for equal values, one for different ones. -/
def diffBit (x y : E) : ZMod 2 := by classical exact if x = y then 0 else 1

/-- Among two values the bits add. -/
theorem diffBit_add {A B x y z : E} (hx : x = A ∨ x = B) (hy : y = A ∨ y = B)
    (hz : z = A ∨ z = B) : diffBit x z = diffBit x y + diffBit y z := by
  classical
  rcases eq_or_ne A B with rfl | h
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [diffBit]
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [diffBit, h, h.symm] <;> decide

/-- The bit is symmetric. -/
theorem diffBit_comm (x y : E) : diffBit x y = diffBit y x := by
  classical
  simp [diffBit, eq_comm]

/-- Along the side from `v` to `w` no continuous choice of one of the two points joins the choice
at `v` to that at `w`. -/
def IsSwapped [TopologicalSpace E] (P : (Fin k → ℝ) → ℝ → Sym2 E) (s : ℝ)
    (ch : (Fin k → ℝ) → E) (v w : Fin k → ℝ) : Prop :=
  ¬∃ γ : unitInterval → E, Continuous γ ∧
    (∀ t : unitInterval, γ t ∈ P (AffineMap.lineMap v w (t : ℝ)) s) ∧ γ 0 = ch v ∧ γ 1 = ch w

/-- The side is swapped in one direction when it is in the other. -/
theorem isSwapped_comm [TopologicalSpace E] : IsSwapped P s ch v w ↔ IsSwapped P s ch w v := by
  have key : ∀ {v w}, (∃ γ : unitInterval → E, Continuous γ ∧
      (∀ t : unitInterval, γ t ∈ P (AffineMap.lineMap v w (t : ℝ)) s) ∧
        γ 0 = ch v ∧ γ 1 = ch w) →
      ∃ γ : unitInterval → E, Continuous γ ∧
        (∀ t : unitInterval, γ t ∈ P (AffineMap.lineMap w v (t : ℝ)) s) ∧
          γ 0 = ch w ∧ γ 1 = ch v := fun {v w} ⟨γ, hγ, hm, h0, h1⟩ =>
    ⟨γ ∘ unitInterval.symm, hγ.comp unitInterval.continuous_symm, fun t => by
      simpa [AffineMap.lineMap_apply_one_sub] using hm (unitInterval.symm t),
      by simpa using h1, by simpa using h0⟩
  exact not_congr ⟨key, key⟩

/-- A side is swapped when it is from one of its ends to the other. -/
def IsSwappedSide [TopologicalSpace E] (P : (Fin k → ℝ) → ℝ → Sym2 E) (s : ℝ)
    (ch : (Fin k → ℝ) → E) (e : Finset (Fin k → ℝ)) : Prop :=
  ∃ v w, v ≠ w ∧ e = {v, w} ∧ IsSwapped P s ch v w

/-- A side in terms of its two ends. -/
theorem isSwappedSide_pair [TopologicalSpace E] (h : v ≠ w) :
    IsSwappedSide P s ch {v, w} ↔ IsSwapped P s ch v w := by
  refine ⟨fun ⟨a, b, hab, he, hs⟩ => ?_, fun hs => ⟨v, w, h, rfl, hs⟩⟩
  have ha : a = v ∨ a = w := by
    have : a ∈ ({v, w} : Finset (Fin k → ℝ)) := he ▸ Finset.mem_insert_self a _
    simpa using this
  have hb : b = v ∨ b = w := by
    have : b ∈ ({v, w} : Finset (Fin k → ℝ)) :=
      he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simpa using this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab, hs, isSwapped_comm.1 hs, absurd rfl hab]

variable [NormedAddCommGroup E]

/-- With continuous lifts along the side, it is swapped when the choice agrees with the first
lift at one end only. -/
theorem isSwapped_iff {α β : (Fin k → ℝ) → E}
    (hα : ContinuousOn α (segment ℝ v w)) (hβ : ContinuousOn β (segment ℝ v w))
    (he : ∀ z ∈ segment ℝ v w, P z s = s(α z, β z))
    (hne : ∀ z ∈ segment ℝ v w, α z ≠ β z) (hv : ch v ∈ P v s) (hw : ch w ∈ P w s) :
    IsSwapped P s ch v w ↔ diffBit (ch v) (α v) + diffBit (ch w) (α w) = 1 := by
  classical
  have hm : ∀ t : unitInterval, AffineMap.lineMap v w (t : ℝ) ∈ segment ℝ v w := fun t => by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ t.2
  have hlc : Continuous fun t : unitInterval => AffineMap.lineMap v w (t : ℝ) :=
    AffineMap.lineMap_continuous.comp continuous_subtype_val
  have hv' : ch v = α v ∨ ch v = β v := by
    rw [he v (left_mem_segment ℝ v w)] at hv; exact Sym2.mem_iff.1 hv
  have hw' : ch w = α w ∨ ch w = β w := by
    rw [he w (right_mem_segment ℝ v w)] at hw; exact Sym2.mem_iff.1 hw
  have nv := hne v (left_mem_segment ℝ v w)
  have nw := hne w (right_mem_segment ℝ v w)
  constructor
  · intro hs
    rcases hv' with e | e <;> rcases hw' with e' | e'
    · exact absurd ⟨_, hα.comp_continuous hlc hm,
        fun t => he _ (hm t) ▸ Sym2.mem_mk_left _ _, by simp [e], by simp [e']⟩ hs
    · simp [diffBit, e, e', nw.symm]
    · simp [diffBit, e, e', nv.symm]
    · exact absurd ⟨_, hβ.comp_continuous hlc hm,
        fun t => he _ (hm t) ▸ Sym2.mem_mk_right _ _, by simp [e], by simp [e']⟩ hs
  · rintro hbit ⟨γ, hγ, hγm, h0, h1⟩
    let γ' : unitInterval → E := fun t =>
      if γ t = α (AffineMap.lineMap v w (t : ℝ)) then β (AffineMap.lineMap v w (t : ℝ))
      else α (AffineMap.lineMap v w (t : ℝ))
    rcases eq_or_swap (S := (univ : Set unitInterval)) isPreconnected_univ (α' := γ) (β' := γ')
      (hα.comp_continuous hlc hm).continuousOn (hβ.comp_continuous hlc hm).continuousOn
      hγ.continuousOn (fun t _ => by
        have := hγm t
        rw [he _ (hm t)] at this
        rcases Sym2.mem_iff.1 this with e | e
        · simp [γ', e]
        · simp [γ', e, (hne _ (hm t)).symm, Sym2.eq_swap]) (fun t _ => hne _ (hm t)) with hh | hh
    all_goals
      have e0 := (hh 0 (mem_univ _)).1
      have e1 := (hh 1 (mem_univ _)).1
      simp [h0, h1] at e0 e1
      simp [diffBit, e0, e1, nv.symm, nw.symm] at hbit

variable [NormedSpace ℝ E]

/-- The sides of the boundary of a surface. -/
def boundarySides {K : SimplicialComplex ℝ (Fin k → ℝ)}
    (hK : IsSurfaceComplex K) : Finset (Finset (Fin k → ℝ)) := by
  classical exact hK.1.toFinset.filter fun e => e ∈ (K.boundary 2).faces ∧ e.card = 2

/-- The ends of a side of the boundary. -/
theorem mem_boundarySides {K : SimplicialComplex ℝ (Fin k → ℝ)}
    {hK : IsSurfaceComplex K} {e : Finset (Fin k → ℝ)} :
    e ∈ boundarySides hK ↔ e ∈ (K.boundary 2).faces ∧ e.card = 2 := by
  classical
  simp only [boundarySides, Finset.mem_filter, Set.Finite.mem_toFinset, and_iff_right_iff_imp]
  exact fun h => h.1.1

/-- **Swapped sides and Möbius circles.**  For short times, whatever points are chosen at the
boundary vertices, the number of swapped boundary sides is modulo two the number of boundary
circles without a continuous choice of one point. -/
theorem eventually_swaps_eq_mobius [DecidableEq E] {W X : Set E}
    {C K : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
    (hK : IsSurfaceComplex K)
    (hspace : K.space = C.space) (hKB : (K.boundary 2).space = (C.boundary 2).space)
    (hP : ∀ z ∈ (C.boundary 2).space, IsPushOffAt W X C.space (C.boundary 2).space f P z)
    (hlift : ∀ e ∈ boundarySides hK, ∃ ε > (0 : ℝ), ∃ α β : (Fin k → ℝ) × ℝ → E,
      ContinuousOn α (convexHull ℝ (e : Set (Fin k → ℝ)) ×ˢ Ioc 0 ε) ∧
      ContinuousOn β (convexHull ℝ (e : Set (Fin k → ℝ)) ×ˢ Ioc 0 ε) ∧
      ∀ z ∈ convexHull ℝ (e : Set (Fin k → ℝ)), ∀ s ∈ Ioc (0 : ℝ) ε,
        P z s = s(α (z, s), β (z, s))) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ch : (Fin k → ℝ) → E,
      (∀ v, {v} ∈ K.faces → v ∈ (C.boundary 2).space → ch v ∈ P v s) →
      ({e | e ∈ boundarySides hK ∧ IsSwappedSide P s ch e}.ncard : ZMod 2) =
        ({Q | (∃ y ∈ (C.boundary 2).space, Q = connectedComponentIn (C.boundary 2).space y) ∧
          ¬∃ δ > (0 : ℝ), ∃ a : (Fin k → ℝ) × ℝ → E, ContinuousOn a (Q ×ˢ Ioc 0 δ) ∧
            ∀ y ∈ Q, ∀ s ∈ Ioc (0 : ℝ) δ, a (y, s) ∈ P y s}.ncard : ZMod 2) := by
  classical
  set B := (C.boundary 2).space
  set sides := boundarySides hK
  have hBc : IsCompact B := hKB ▸ (hK.1.subset fun e he => he.1).isCompact_biUnion
    fun e _ => e.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hBC : B ⊆ C.space := fun z hz => by
    obtain ⟨e, he, hze⟩ := mem_space_iff.1 (hKB ▸ hz : z ∈ (K.boundary 2).space)
    exact hspace ▸ mem_space_iff.2 ⟨e, he.1, hze⟩
  -- the two ends and the lifts of each side
  have hends : ∀ e : sides, ∃ a b, a ≠ b ∧ (e : Finset (Fin k → ℝ)) = {a, b} := fun e =>
    Finset.card_eq_two.1 (mem_boundarySides.1 e.2).2
  choose a b hab hpair using hends
  choose εl hεl α β hα hβ heq using fun e : sides => hlift e e.2
  -- a common time
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_not_isDiag hBc hBC hP).and
      (eventually_all.2 fun e : sides => Ioc_mem_nhdsGT (hεl e)) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), (∀ z ∈ B, ¬(P z s).IsDiag) ∧ ∀ e : sides, s ∈ Ioc 0 (εl e))
  have hseg : ∀ e : sides, convexHull ℝ ((e : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) =
      segment ℝ (a e) (b e) := fun e => by rw [hpair e, Finset.coe_pair, convexHull_pair]
  have hsegB : ∀ e : sides, segment ℝ (a e) (b e) ⊆ B := fun e z hz =>
    hKB ▸ mem_space_iff.2 ⟨e, (mem_boundarySides.1 e.2).1, hseg e ▸ hz⟩
  have hlift' : ∀ e : sides, ∀ z ∈ segment ℝ (a e) (b e), ∀ t ∈ Ioc (0 : ℝ) ε,
      P z t = s(α e (z, t), β e (z, t)) ∧ α e (z, t) ≠ β e (z, t) := fun e z hz t ht => by
    have h := heq e z (hseg e ▸ hz) t ((hεs ht).2 e)
    exact ⟨h, fun h' => (hεs ht).1 z (hsegB e hz) (h ▸ Sym2.mk_isDiag_iff.2 h')⟩
  have hcont : ∀ e : sides, ContinuousOn (α e) (segment ℝ (a e) (b e) ×ˢ Ioc 0 ε) ∧
      ContinuousOn (β e) (segment ℝ (a e) (b e) ×ˢ Ioc 0 ε) := fun e =>
    ⟨(hα e).mono fun p hp => ⟨hseg e ▸ hp.1, (hεs hp.2).2 e⟩,
      (hβ e).mono fun p hp => ⟨hseg e ▸ hp.1, (hεs hp.2).2 e⟩⟩
  have hconts : ∀ (e : sides), ∀ t ∈ Ioc (0 : ℝ) ε,
      ContinuousOn (fun z => α e (z, t)) (segment ℝ (a e) (b e)) ∧
        ContinuousOn (fun z => β e (z, t)) (segment ℝ (a e) (b e)) := fun e t ht =>
    ⟨(hcont e).1.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, ht⟩,
      (hcont e).2.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, ht⟩⟩
  -- the vertices
  set Vb : Finset (Fin k → ℝ) := Finset.univ.image a ∪ Finset.univ.image b
  have hVb : ∀ {v}, v ∈ Vb ↔ ∃ e : sides, v = a e ∨ v = b e := fun {v} => by
    simp only [Vb, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim (fun ⟨e, he⟩ => ⟨e, Or.inl he.symm⟩) fun ⟨e, he⟩ => ⟨e, Or.inr he.symm⟩,
      fun ⟨e, he⟩ => he.elim (fun he => Or.inl ⟨e, he.symm⟩) fun he => Or.inr ⟨e, he.symm⟩⟩
  have hmemseg : ∀ (e : sides) {v}, v = a e ∨ v = b e → v ∈ segment ℝ (a e) (b e) :=
    fun e v hv => hv.elim (fun h => h ▸ left_mem_segment ℝ _ _) fun h => h ▸ right_mem_segment ℝ _ _
  have hVK : ∀ v ∈ Vb, {v} ∈ (K.boundary 2).faces ∧ v ∈ B := fun v hv => by
    obtain ⟨e, he⟩ := hVb.1 hv
    refine ⟨(K.boundary 2).down_closed (mem_boundarySides.1 e.2).1
      (Finset.singleton_subset_iff.2 ?_)
      (Finset.singleton_nonempty v), hsegB e (hmemseg e he)⟩
    rw [hpair e]; rcases he with rfl | rfl <;> simp
  -- a reference point at each vertex, and how each side's lift compares with it
  choose eref href using fun v : Vb => hVb.1 v.2
  let κ : Vb → ℝ → E := fun v t => α (eref v) ((v : Fin k → ℝ), t)
  let qb : sides → Vb → ZMod 2 := fun e v => diffBit (α e ((v : Fin k → ℝ), ε)) (κ v ε)
  have hεI : ε ∈ Ioc (0 : ℝ) ε := right_mem_Ioc.2 hε
  have hκmem : ∀ (v : Vb), ∀ t ∈ Ioc (0 : ℝ) ε, κ v t ∈ P v t := fun v t ht =>
    (hlift' _ _ (hmemseg _ (href v)) t ht).1 ▸ Sym2.mem_mk_left _ _
  have hconst : ∀ (e : sides) (v : Vb), (v : Fin k → ℝ) = a e ∨ (v : Fin k → ℝ) = b e →
      ∀ t ∈ Ioc (0 : ℝ) ε, diffBit (α e ((v : Fin k → ℝ), t)) (κ v t) = qb e v := by
    intro e v hv t ht
    have hpath : ∀ e' : sides, (v : Fin k → ℝ) ∈ segment ℝ (a e') (b e') →
        ContinuousOn (fun t => α e' ((v : Fin k → ℝ), t)) (Ioc 0 ε) ∧
          ContinuousOn (fun t => β e' ((v : Fin k → ℝ), t)) (Ioc 0 ε) := fun e' he' =>
      ⟨(hcont e').1.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨he', ht⟩,
      (hcont e').2.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨he', ht⟩⟩
    rcases eq_or_swap (isPreconnected_Ioc (a := (0 : ℝ)) (b := ε))
      (hpath e (hmemseg e hv)).1 (hpath e (hmemseg e hv)).2
      (α' := κ v) (β' := fun t => β (eref v) ((v : Fin k → ℝ), t))
      (hpath (eref v) (hmemseg _ (href v))).1
      (fun t ht => ((hlift' _ _ (hmemseg _ (href v)) t ht).1.symm.trans
        (hlift' e _ (hmemseg e hv) t ht).1))
      (fun t ht => (hlift' e _ (hmemseg e hv) t ht).2) with h | h
    · simp [qb, diffBit, (h t ht).1, (h ε hεI).1]
    · simp [qb, diffBit, (h t ht).1, (h ε hεI).1, (hlift' e _ (hmemseg e hv) t ht).2,
        (hlift' e _ (hmemseg e hv) ε hεI).2]
  let va : sides → Vb := fun e => ⟨a e, hVb.2 ⟨e, Or.inl rfl⟩⟩
  let vb : sides → Vb := fun e => ⟨b e, hVb.2 ⟨e, Or.inr rfl⟩⟩
  let τ : sides → ZMod 2 := fun e => qb e (va e) + qb e (vb e)
  -- the swaps at a time
  have hswap : ∀ t ∈ Ioc (0 : ℝ) ε, ∀ ch : (Fin k → ℝ) → E,
      (∀ v : Vb, ch v ∈ P v t) → ∀ e : sides,
        (IsSwappedSide P t ch (e : Finset (Fin k → ℝ)) ↔
          τ e + diffBit (ch (a e)) (κ (va e) t) + diffBit (ch (b e)) (κ (vb e) t) = 1) := by
    intro t ht ch hch e
    rw [hpair e, isSwappedSide_pair (hab e), isSwapped_iff (hconts e t ht).1 (hconts e t ht).2
      (fun z hz => (hlift' e z hz t ht).1) (fun z hz => (hlift' e z hz t ht).2) (hch (va e))
      (hch (vb e))]
    have key : ∀ v : Vb, (v : Fin k → ℝ) = a e ∨ (v : Fin k → ℝ) = b e →
        diffBit (ch v) (α e ((v : Fin k → ℝ), t)) = diffBit (ch v) (κ v t) + qb e v := by
      intro v hv
      have hpe := (hlift' e _ (hmemseg e hv) t ht).1
      have h1 := hpe ▸ hch v
      have h2 := hpe ▸ hκmem v t ht
      rw [← hconst e v hv t ht, diffBit_comm (α e _) (κ v t)]
      exact diffBit_add (Sym2.mem_iff.1 h1) (Sym2.mem_iff.1 h2) (Or.inl rfl)
    rw [key (va e) (Or.inl rfl), key (vb e) (Or.inr rfl)]
    simp only [τ, va, vb]
    constructor <;> intro h <;> linear_combination h
  -- the components
  set comp : (Fin k → ℝ) → Set (Fin k → ℝ) := connectedComponentIn B
  have hcompseg : ∀ (e : sides) (Q : Set (Fin k → ℝ)) (y : Fin k → ℝ), Q = comp y →
      ((segment ℝ (a e) (b e) ∩ Q).Nonempty → segment ℝ (a e) (b e) ⊆ Q) := by
    rintro e Q y rfl ⟨z, hz, hzQ⟩
    show _ ⊆ connectedComponentIn B y
    rw [connectedComponentIn_eq hzQ]
    exact (convex_segment _ _).isPreconnected.subset_connectedComponentIn hz (hsegB e)
  have hcover : ∀ z ∈ B, ∃ e : sides, z ∈ segment ℝ (a e) (b e) := fun z hz => by
    obtain ⟨r, ⟨-, u, hu, hru, hu2, huniq⟩, hzr⟩ :=
      mem_space_iff.1 (hKB ▸ hz : z ∈ (K.boundary 2).space)
    have hus : u ∈ sides := mem_boundarySides.2 ⟨⟨hu, u, hu, subset_rfl, hu2, huniq⟩, hu2⟩
    exact ⟨⟨u, hus⟩, hseg ⟨u, hus⟩ ▸ convexHull_mono (Finset.coe_subset.2 hru) hzr⟩
  set comps : Finset (Set (Fin k → ℝ)) := Finset.univ.image fun e : sides => comp (a e)
  -- one component
  have hone : ∀ Q ∈ comps, ((¬∃ δ > (0 : ℝ), ∃ sel : (Fin k → ℝ) × ℝ → E,
      ContinuousOn sel (Q ×ˢ Ioc 0 δ) ∧ ∀ y ∈ Q, ∀ t ∈ Ioc (0 : ℝ) δ, sel (y, t) ∈ P y t) ↔
        ∑ e ∈ Finset.univ.filter (fun e : sides => comp (a e) = Q), τ e = 1) ∧
      ∀ f : Vb → ZMod 2, ∑ e ∈ Finset.univ.filter (fun e : sides => comp (a e) = Q),
        (f (va e) + f (vb e)) = 0 := by
    intro Q hQ
    obtain ⟨e₀, -, hQe⟩ := Finset.mem_image.1 hQ
    have hQB : Q ⊆ B := hQe ▸ connectedComponentIn_subset _ _
    have hin : ∀ e : sides, comp (a e) = Q ↔ segment ℝ (a e) (b e) ⊆ Q := fun e =>
      ⟨fun he => hcompseg e Q (a e) he.symm ⟨a e, left_mem_segment ℝ _ _,
        he ▸ mem_connectedComponentIn (hsegB e (left_mem_segment ℝ _ _))⟩,
      fun he => by
        rw [← hQe]
        exact (connectedComponentIn_eq (hQe.symm ▸ he (left_mem_segment ℝ _ _) :
          a e ∈ comp (a e₀))).symm⟩
    let J := {e : sides // comp (a e) = Q}
    let I := {v : Vb // (v : Fin k → ℝ) ∈ Q}
    let ja : J → I := fun e => ⟨va e.1, (hin e.1).1 e.2 (left_mem_segment ℝ _ _)⟩
    let jb : J → I := fun e => ⟨vb e.1, (hin e.1).1 e.2 (right_mem_segment ℝ _ _)⟩
    have : Nonempty I := ⟨ja ⟨e₀, hQe⟩⟩
    have hconn : ∀ U : Set I, U.Nonempty → (∀ e, ja e ∈ U ↔ jb e ∈ U) → U = univ := by
      intro U ⟨u, hu⟩ hU
      by_contra hne
      obtain ⟨u', hu'⟩ := (ne_univ_iff_exists_notMem U).1 hne
      let part : Set J → Set (Fin k → ℝ) := fun S => ⋃ e ∈ S, segment ℝ (a e.1) (b e.1)
      have hclosed : ∀ S, IsClosed (part S) := fun S => (Set.toFinite S).isClosed_biUnion
        fun e _ => by
          rw [segment_eq_image_lineMap]
          exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
      have hat : ∀ (v : I) (e : J), ((v : Vb) : Fin k → ℝ) ∈ segment ℝ (a e.1) (b e.1) →
          v = ja e ∨ v = jb e := fun v e hv => by
        obtain ⟨hf, -⟩ := hVK _ v.1.2
        have h := K.inter_subset_convexHull hf.1 (mem_boundarySides.1 e.1.2).1.1
          ⟨subset_convexHull ℝ _ (by simp), hseg e.1 ▸ hv⟩
        have hvm : ((v : Vb) : Fin k → ℝ) ∈ ((e.1 : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
          by_contra hn
          rw [Finset.coe_singleton, Set.singleton_inter_eq_empty.2 hn, convexHull_empty] at h
          exact h
        rw [hpair e.1] at hvm
        simp at hvm
        exact hvm.imp (fun h => Subtype.ext (Subtype.ext h)) fun h => Subtype.ext (Subtype.ext h)
      have hreach : ∀ v : I, ∃ e : J, v = ja e ∨ v = jb e := fun v => by
        obtain ⟨e, he⟩ := hVb.1 v.1.2
        refine ⟨⟨e, (hin e).2 (hcompseg e Q (a e₀) hQe.symm ⟨_, hmemseg e he, v.2⟩)⟩, ?_⟩
        exact he.imp (fun h => Subtype.ext (Subtype.ext h)) fun h => Subtype.ext (Subtype.ext h)
      obtain ⟨e, he⟩ := hreach u
      obtain ⟨e', he'⟩ := hreach u'
      have hue : ja e ∈ U := he.elim (fun h => h ▸ hu) fun h => (hU e).2 (h ▸ hu)
      have hue' : ja e' ∉ U := he'.elim (fun h => h ▸ hu') fun h hh => hu' (h ▸ (hU e').1 hh)
      obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
        (hQe ▸ isPreconnected_connectedComponentIn : IsPreconnected Q)
        (part {e | ja e ∈ U}) (part {e | ja e ∉ U}) (hclosed _) (hclosed _) (fun z hz => by
          obtain ⟨f, hf⟩ := hcover z (hQB hz)
          have hfQ := (hin f).2 (hcompseg f Q (a e₀) hQe.symm ⟨z, hf, hz⟩)
          by_cases hfU : ja ⟨f, hfQ⟩ ∈ U
          · exact Or.inl (mem_biUnion (show (⟨f, hfQ⟩ : J) ∈ {e | ja e ∈ U} from hfU) hf)
          · exact Or.inr (mem_biUnion (show (⟨f, hfQ⟩ : J) ∈ {e | ja e ∉ U} from hfU) hf))
        ⟨a e.1, (ja e).2, mem_biUnion (show e ∈ {e | ja e ∈ U} from hue) (left_mem_segment ℝ _ _)⟩
        ⟨a e'.1, (ja e').2,
          mem_biUnion (show e' ∈ {e | ja e ∉ U} from hue') (left_mem_segment ℝ _ _)⟩
      obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hz
      obtain ⟨f', hf', hzf'⟩ := mem_iUnion₂.1 hz'
      obtain ⟨p, hp, hp'⟩ := convexHull_nonempty_iff.1 ⟨z, K.inter_subset_convexHull
        (mem_boundarySides.1 f.1.2).1.1 (mem_boundarySides.1 f'.1.2).1.1
        ⟨hseg f.1 ▸ hzf, hseg f'.1 ▸ hzf'⟩⟩
      have hpV : p ∈ Vb := hVb.2 ⟨f.1, by simpa [hpair f.1] using hp⟩
      have hps : p ∈ segment ℝ (a f.1) (b f.1) := hseg f.1 ▸ subset_convexHull ℝ _ hp
      have hps' : p ∈ segment ℝ (a f'.1) (b f'.1) := hseg f'.1 ▸ subset_convexHull ℝ _ hp'
      let vp : I := ⟨⟨p, hpV⟩, (hin f.1).1 f.2 hps⟩
      have hin' : vp ∈ U := (hat vp f hps).elim (fun h => h ▸ hf) fun h => h ▸ (hU f).1 hf
      exact hf' ((hat vp f' hps').elim (fun h => h ▸ hin') fun h => (hU f').2 (h ▸ hin'))
    have hdeg : ∀ i : I, (Finset.univ.filter fun e => ja e = i).card +
        (Finset.univ.filter fun e => jb e = i).card = 2 := by
      intro i
      have h2 := hK.ncard_sides _ (hVK _ i.1.2).1
      have hd : Disjoint (Finset.univ.filter fun e => ja e = i)
          (Finset.univ.filter fun e => jb e = i) := Finset.disjoint_filter.2 fun e _ h h' =>
        hab e.1 (congrArg (fun v : I => ((v : Vb) : Fin k → ℝ)) (h.trans h'.symm))
      rw [← Finset.card_union_of_disjoint hd, ← h2, ← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun e _ => ((e.1 : sides) : Finset (Fin k → ℝ)))
        (fun e he => ?_) (fun e e' _ _ h => Subtype.ext (Subtype.ext h)) fun r hr => ?_
      · simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and, mem_union,
          mem_ofPred_eq] at he
        refine ⟨(mem_boundarySides.1 e.1.2).1, ?_, (mem_boundarySides.1 e.1.2).2⟩
        rw [hpair e.1]
        rcases he with h | h <;> simp [← h, ja, jb, va, vb]
      · obtain ⟨hr1, hir, hr2⟩ := hr
        let e : sides := ⟨r, mem_boundarySides.2 ⟨hr1, hr2⟩⟩
        have hi : ((i : Vb) : Fin k → ℝ) = a e ∨ ((i : Vb) : Fin k → ℝ) = b e := by
          have := hpair e ▸ (show ((i : Vb) : Fin k → ℝ) ∈ (e : Finset (Fin k → ℝ)) from hir)
          simpa using this
        refine ⟨⟨e, (hin e).2 (hcompseg e Q (a e₀) hQe.symm ⟨_, hmemseg e hi, i.2⟩)⟩, ?_, rfl⟩
        simp only [Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and, mem_union,
          mem_ofPred_eq]
        exact hi.imp (fun h => Subtype.ext (Subtype.ext h.symm))
          fun h => Subtype.ext (Subtype.ext h.symm)
    have hsumJ : ∀ φ : sides → ZMod 2,
        ∑ e ∈ Finset.univ.filter (fun e : sides => comp (a e) = Q), φ e = ∑ e : J, φ e.1 :=
      fun φ => Finset.sum_subtype _ (by simp) φ
    have hchange := fun σ => exists_change_iff_sum_eq_zero hconn hdeg σ
    refine ⟨?_, fun f => ?_⟩
    swap
    · rw [hsumJ]
      exact (hchange _).1 ⟨fun i => f i.1, fun e => rfl⟩
    rw [hsumJ]
    have h01 : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0 := by decide
    rw [h01, ne_eq, ← hchange, not_iff_not]
    constructor
    · rintro ⟨δ, hδ, sel, hsel, hmem⟩
      -- choose the selection at one time
      set t := min δ ε
      have ht : t ∈ Ioc (0 : ℝ) ε := ⟨lt_min hδ hε, min_le_right _ _⟩
      have htδ : t ∈ Ioc (0 : ℝ) δ := ⟨lt_min hδ hε, min_le_left _ _⟩
      let ch : (Fin k → ℝ) → E := fun v => if hv : v ∈ Vb ∧ v ∈ Q then sel (v, t)
        else if hv : v ∈ Vb then κ ⟨v, hv⟩ t else sel (v, t)
      have hch : ∀ v : Vb, ch v ∈ P v t := fun v => by
        by_cases hv : (v : Fin k → ℝ) ∈ Q
        · simp only [ch, dif_pos (show (v : Fin k → ℝ) ∈ Vb ∧ _ from ⟨v.2, hv⟩)]
          exact hmem _ hv t htδ
        · simp only [ch, dif_neg (show ¬((v : Fin k → ℝ) ∈ Vb ∧ _) from fun h => hv h.2),
            dif_pos v.2]
          exact hκmem v t ht
      refine ⟨fun i => diffBit (ch (i.1 : Fin k → ℝ)) (κ i.1 t), fun e => ?_⟩
      have hno : ¬IsSwappedSide P t ch ((e.1 : sides) : Finset (Fin k → ℝ)) := by
        rw [hpair e.1, isSwappedSide_pair (hab e.1), IsSwapped, not_not]
        have hsub := (hin e.1).1 e.2
        have hm : ∀ u : unitInterval, AffineMap.lineMap (a e.1) (b e.1) (u : ℝ) ∈ Q := fun u =>
          hsub (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ u.2)
        refine ⟨fun u => sel (AffineMap.lineMap (a e.1) (b e.1) (u : ℝ), t),
          hsel.comp_continuous ((AffineMap.lineMap_continuous.comp continuous_subtype_val).prodMk
            continuous_const) fun u => ⟨hm u, htδ⟩, fun u => hmem _ (hm u) t htδ, ?_, ?_⟩
        · simp [ch, hVb.2 ⟨e.1, Or.inl rfl⟩, hsub (left_mem_segment ℝ _ _)]
        · simp [ch, hVb.2 ⟨e.1, Or.inr rfl⟩, hsub (right_mem_segment ℝ _ _)]
      have h := (hswap t ht ch hch e.1).not.1 hno
      rw [h01, not_not] at h
      show τ e.1 = diffBit (ch (a e.1)) (κ (va e.1) t) + diffBit (ch (b e.1)) (κ (vb e.1) t)
      linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) h
    · rintro ⟨φ, hφ⟩
      -- the selection from the labels
      let lab : J → (Fin k → ℝ) × ℝ → E := fun e =>
        if qb e.1 (va e.1) + φ (ja e) = 0 then α e.1 else β e.1
      have hbit : ∀ (e : J) (v : I), v = ja e ∨ v = jb e →
          qb e.1 v.1 + φ v = qb e.1 (va e.1) + φ (ja e) := by
        intro e v hv
        rcases hv with rfl | rfl
        · rfl
        · have := hφ e
          simp only [τ] at this
          show qb e.1 (vb e.1) + φ (jb e) = _
          linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) this
      have hlabv : ∀ (e : J) (v : I), v = ja e ∨ v = jb e → ∀ t ∈ Ioc (0 : ℝ) ε,
          diffBit (lab e (((v : Vb) : Fin k → ℝ), t)) (κ v.1 t) = φ v ∧
            lab e (((v : Vb) : Fin k → ℝ), t) ∈ P ((v : Vb) : Fin k → ℝ) t := by
        intro e v hv t ht
        have hv' : ((v : Vb) : Fin k → ℝ) = a e.1 ∨ ((v : Vb) : Fin k → ℝ) = b e.1 :=
          hv.imp (fun h => by rw [h]) fun h => by rw [h]
        have hb := hbit e v hv
        have hc := hconst e.1 v.1 hv' t ht
        obtain ⟨hpe, hpne⟩ := hlift' e.1 _ (hmemseg e.1 hv') t ht
        have hκv := hpe ▸ hκmem v.1 t ht
        by_cases h0 : qb e.1 (va e.1) + φ (ja e) = 0
        · simp only [lab, if_pos h0]
          refine ⟨hc.trans ?_, hpe ▸ Sym2.mem_mk_left _ _⟩
          rw [h0] at hb
          exact CharTwo.add_eq_zero.1 hb
        · simp only [lab, if_neg h0]
          refine ⟨?_, hpe ▸ Sym2.mem_mk_right _ _⟩
          rw [diffBit_add (Or.inr rfl) (Or.inl rfl) (Sym2.mem_iff.1 hκv), hc,
            show diffBit (β e.1 (((v : Vb) : Fin k → ℝ), t))
              (α e.1 (((v : Vb) : Fin k → ℝ), t)) = 1 by simp [diffBit, hpne.symm]]
          have h1 : qb e.1 v.1 + φ v = 1 := hb.trans ((h01 _).2 h0)
          linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) h1
      have hglue : ∀ (e e' : J) (z : Fin k → ℝ) (t : ℝ), z ∈ segment ℝ (a e.1) (b e.1) →
          z ∈ segment ℝ (a e'.1) (b e'.1) → t ∈ Ioc (0 : ℝ) ε → lab e (z, t) = lab e' (z, t) := by
        intro e e' z t hz hz' ht
        rcases eq_or_ne e e' with rfl | hne
        · rfl
        have hh := K.inter_subset_convexHull (mem_boundarySides.1 e.1.2).1.1
          (mem_boundarySides.1 e'.1.2).1.1 ⟨hseg e.1 ▸ hz, hseg e'.1 ▸ hz'⟩
        have hsub : ((e.1 : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) ∩ (e'.1 : Finset (Fin k → ℝ))
            = ↑((e.1 : Finset (Fin k → ℝ)) ∩ e'.1) := by simp
        rw [hsub] at hh
        have hcard : ((e.1 : Finset (Fin k → ℝ)) ∩ e'.1).card ≤ 1 := by
          by_contra hgt
          refine hne (Subtype.ext (Subtype.ext ?_))
          have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (show (e.1 : Finset (Fin k → ℝ)).card ≤
                ((e.1 : Finset (Fin k → ℝ)) ∩ e'.1).card by
              rw [(mem_boundarySides.1 e.1.2).2]; omega)
          exact Finset.eq_of_subset_of_card_le (h1 ▸ Finset.inter_subset_right)
            (by rw [(mem_boundarySides.1 e.1.2).2, (mem_boundarySides.1 e'.1.2).2])
        obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (le_antisymm hcard
          (Finset.card_pos.2 (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, hh⟩))))
        rw [hp, Finset.coe_singleton, convexHull_singleton] at hh
        obtain rfl : z = p := hh
        have hze : z ∈ (e.1 : Finset (Fin k → ℝ)) ∧ z ∈ (e'.1 : Finset (Fin k → ℝ)) :=
          Finset.mem_inter.1 (hp ▸ Finset.mem_singleton_self z)
        have hzV : z ∈ Vb := hVb.2 ⟨e.1, by simpa [hpair e.1] using hze.1⟩
        let v : I := ⟨⟨z, hzV⟩, (hin e.1).1 e.2 hz⟩
        have h1 := hlabv e v ((by simpa [hpair e.1] using hze.1 : z = a e.1 ∨ z = b e.1).imp
          (fun h => Subtype.ext (Subtype.ext h)) fun h => Subtype.ext (Subtype.ext h)) t ht
        have h2 := hlabv e' v ((by simpa [hpair e'.1] using hze.2 : z = a e'.1 ∨ z = b e'.1).imp
          (fun h => Subtype.ext (Subtype.ext h)) fun h => Subtype.ext (Subtype.ext h)) t ht
        obtain ⟨hpe, -⟩ := hlift' e.1 z hz t ht
        have hb := diffBit_add (Sym2.mem_iff.1 (hpe ▸ h1.2))
          (Sym2.mem_iff.1 (hpe ▸ hκmem v.1 t ht)) (Sym2.mem_iff.1 (hpe ▸ h2.2))
        rw [h1.1, diffBit_comm (κ _ _), h2.1, CharTwo.add_self_eq_zero] at hb
        by_contra hne'
        simp [diffBit, hne', v] at hb
      have hpick : ∀ z ∈ Q, ∃ e : J, z ∈ segment ℝ (a e.1) (b e.1) := fun z hz => by
        obtain ⟨f, hf⟩ := hcover z (hQB hz)
        exact ⟨⟨f, (hin f).2 (hcompseg f Q (a e₀) hQe.symm ⟨z, hf, hz⟩)⟩, hf⟩
      have : Nonempty J := ⟨⟨e₀, hQe⟩⟩
      choose! pick hpick using hpick
      let sel : (Fin k → ℝ) × ℝ → E := fun p => lab (pick p.1) p
      have hlabc : ∀ e : J, ContinuousOn (lab e) (segment ℝ (a e.1) (b e.1) ×ˢ Ioc 0 ε) :=
        fun e => by
          by_cases h0 : qb e.1 (va e.1) + φ (ja e) = 0
          · simp only [lab, if_pos h0]; exact (hcont e.1).1
          · simp only [lab, if_neg h0]; exact (hcont e.1).2
      refine ⟨ε, hε, sel, fun p hp => ?_, fun y hy t ht => ?_⟩
      · have hsub : Q ×ˢ Ioc (0 : ℝ) ε ⊆
            ⋃ e ∈ (univ : Set J), segment ℝ (a e.1) (b e.1) ×ˢ Ioc (0 : ℝ) ε :=
          fun p' hp' => mem_biUnion (mem_univ (pick p'.1)) ⟨hpick _ hp'.1, hp'.2⟩
        refine ContinuousWithinAt.mono ?_ hsub
        rw [ContinuousWithinAt, nhdsWithin_biUnion finite_univ]
        simp only [tendsto_iSup]
        intro e _
        by_cases hpe : p.1 ∈ segment ℝ (a e.1) (b e.1)
        · refine (((hlabc e) p ⟨hpe, hp.2⟩).congr (fun p' hp' => ?_) ?_).tendsto
          · exact hglue _ _ _ _ (hpick _ ((hin e.1).1 e.2 hp'.1)) hp'.1 hp'.2
          · exact hglue _ _ _ _ (hpick _ hp.1) hpe hp.2
        · have hnot : p ∉ closure (segment ℝ (a e.1) (b e.1) ×ˢ Ioc (0 : ℝ) ε) := fun hc => by
            rw [closure_prod_eq] at hc
            rw [IsClosed.closure_eq (by
              rw [segment_eq_image_lineMap]
              exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed)] at hc
            exact hpe hc.1
          rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hnot]
          exact tendsto_bot
      · obtain ⟨hpe, -⟩ := hlift' (pick y).1 y (hpick y hy) t ht
        show lab (pick y) (y, t) ∈ _
        by_cases h0 : qb (pick y).1 (va (pick y).1) + φ (ja (pick y)) = 0
        · simp only [lab, if_pos h0]; exact hpe ▸ Sym2.mem_mk_left _ _
        · simp only [lab, if_neg h0]; exact hpe ▸ Sym2.mem_mk_right _ _
  -- all components
  filter_upwards [Ioc_mem_nhdsGT hε] with s hs ch hch
  have hchV : ∀ v : Vb, ch v ∈ P v s := fun v => hch v (hVK v v.2).1.1 (hVK v v.2).2
  let f : Vb → ZMod 2 := fun v => diffBit (ch v) (κ v s)
  have hL : ({e | e ∈ sides ∧ IsSwappedSide P s ch e}.ncard : ZMod 2) =
      ∑ e : sides, (τ e + (f (va e) + f (vb e))) := by
    have hset : {e | e ∈ sides ∧ IsSwappedSide P s ch e} = ((↑) : sides → Finset (Fin k → ℝ)) ''
        {e | IsSwappedSide P s ch (e : Finset (Fin k → ℝ))} := by
      ext e; simp [and_comm]
    rw [hset, Subtype.val_injective.injOn.ncard_image, Set.ncard_eq_toFinset_card' _,
      Set.toFinset_ofPred, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h01 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    by_cases he : IsSwappedSide P s ch (e : Finset (Fin k → ℝ))
    · rw [if_pos he, ← add_assoc]; exact ((hswap s hs ch hchV e).1 he).symm
    · rw [if_neg he, ← add_assoc]; exact (h01 _ (mt (hswap s hs ch hchV e).2 he)).symm
  have hset : {Q | (∃ y ∈ B, Q = comp y) ∧ ¬∃ δ > (0 : ℝ), ∃ sel : (Fin k → ℝ) × ℝ → E,
      ContinuousOn sel (Q ×ˢ Ioc 0 δ) ∧ ∀ y ∈ Q, ∀ t ∈ Ioc (0 : ℝ) δ, sel (y, t) ∈ P y t} =
      ↑(comps.filter fun Q => ∑ e ∈ Finset.univ.filter (fun e : sides => comp (a e) = Q),
        τ e = 1) := by
    ext Q
    simp only [mem_ofPred_eq, Finset.coe_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hQ⟩
      obtain ⟨e, he⟩ := hcover y hy
      have hQc : comp y ∈ comps := Finset.mem_image.2 ⟨e, Finset.mem_univ e,
        (connectedComponentIn_eq (hcompseg e (comp y) y rfl
          ⟨y, he, mem_connectedComponentIn hy⟩ (left_mem_segment ℝ _ _))).symm⟩
      exact ⟨hQc, (hone _ hQc).1.1 hQ⟩
    · rintro ⟨hQc, hQ⟩
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hQc
      exact ⟨⟨a e, hsegB e (left_mem_segment ℝ _ _), rfl⟩, (hone _ hQc).1.2 hQ⟩
  rw [hL, hset, Set.ncard_coe_finset, Finset.natCast_card_filter,
    ← Finset.sum_fiberwise_of_maps_to (t := comps) (g := fun e : sides => comp (a e))
      fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e)]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Finset.sum_add_distrib, (hone Q hQ).2 f, add_zero]
  have h01 : ∀ x : ZMod 2, x = 1 ∨ x = 0 := by decide
  rcases h01 (∑ e ∈ Finset.univ.filter (fun e : sides => comp (a e) = Q), τ e) with h | h <;>
    rw [h] <;> simp

namespace TriangleCharts

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {J : Type*}
  {Q : J → (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {c : J → (Fin k → ℝ) → ℝ}
  {y : Fin k → ℝ} {t : Finset (Fin k → ℝ)}
  (TC : TriangleCharts ω X C f Q S c)

/-- The lifts of a triangle at the boundary, in the manifold. -/
theorem exists_lift_manifold (ht : t ∈ TC.triangles) (htB : ∃ v ∈ t, v ∈ (C.boundary 2).space)
    (j : J) :
    ∃ ε > (0 : ℝ),
      ContinuousOn (TC.chart t ∘ TC.fst j t) (convexHull ℝ (t : Set (Fin k → ℝ)) ×ˢ Ioc 0 ε) ∧
      ContinuousOn (TC.chart t ∘ TC.snd j t) (convexHull ℝ (t : Set (Fin k → ℝ)) ×ˢ Ioc 0 ε) ∧
      ∀ z ∈ convexHull ℝ (t : Set (Fin k → ℝ)), ∀ s ∈ Ioc (0 : ℝ) ε,
        Q j z s = s(TC.chart t (TC.fst j t (z, s)), TC.chart t (TC.snd j t (z, s))) := by
  classical
  obtain ⟨hf, h3⟩ := TC.mem_triangles.1 ht
  have hl := TC.lift t hf h3 htB j
  obtain ⟨v, hv, -⟩ := htB
  have hN := (TC.near t hf h3 t hf h3 ⟨v, hv, hv⟩).1
  have hsub : convexHull ℝ (t : Set (Fin k → ℝ)) ×ˢ Ioc 0 (TC.time j t) ⊆
      TC.domain t ×ˢ Icc 0 (TC.time j t) := prod_mono hN Ioc_subset_Icc_self
  have hg := (TC.isChart t hf h3).patch.isPositive.1.continuousOn
  have hin : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ 1 / 4 → q ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun q hq => by
    rw [← closedBall_zero_one_eq, mem_closedBall_zero_iff]
    linarith
  exact ⟨TC.time j t, hl.pos,
    hg.comp (hl.continuousOn_fst.mono hsub) fun p hp =>
      hin _ (hl.norm_le p.1 (hsub hp).1 p.2 (hsub hp).2).1,
    hg.comp (hl.continuousOn_snd.mono hsub) fun p hp =>
      hin _ (hl.norm_le p.1 (hsub hp).1 p.2 (hsub hp).2).2,
    fun z hz s hs => hl.eq z (hN hz) s hs⟩

/-- **Swapped sides on a sheet with charts.** -/
theorem eventually_swaps_eq_mobius (j : J)
    (hP : ∀ z ∈ (C.boundary 2).space,
      IsPushOffAt W.space X C.space (C.boundary 2).space f (Q j) z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ch : (Fin k → ℝ) → E,
      (∀ v, {v} ∈ TC.K.faces → v ∈ (C.boundary 2).space → ch v ∈ Q j v s) →
      ({e | e ∈ boundarySides TC.isSurface ∧ IsSwappedSide (Q j) s ch e}.ncard : ZMod 2) =
        ({A | (∃ y ∈ (C.boundary 2).space, A = connectedComponentIn (C.boundary 2).space y) ∧
          ¬∃ δ > (0 : ℝ), ∃ a : (Fin k → ℝ) × ℝ → E, ContinuousOn a (A ×ˢ Ioc 0 δ) ∧
            ∀ y ∈ A, ∀ s ∈ Ioc (0 : ℝ) δ, a (y, s) ∈ Q j y s}.ncard : ZMod 2) := by
  classical
  refine FurtherTheory.RegionGleam.eventually_swaps_eq_mobius TC.isSurface TC.space_eq
    TC.boundary_eq hP fun e he => ?_
  obtain ⟨⟨-, u, hu, heu, hu2, huniq⟩, he2⟩ := mem_boundarySides.1 he
  obtain rfl := Finset.eq_of_subset_of_card_le heu (by rw [hu2, he2])
  obtain ⟨w, ⟨hw, hew, hw3⟩, -⟩ := huniq
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [he2]; norm_num : 0 < e.card)
  have hvB : v ∈ (C.boundary 2).space := TC.boundary_eq ▸ mem_space_iff.2
    ⟨e, (mem_boundarySides.1 he).1, subset_convexHull ℝ _ (Finset.mem_coe.2 hv)⟩
  obtain ⟨ε, hε, hα, hβ, heq⟩ := TC.exists_lift_manifold (TC.mem_triangles.2 ⟨hw, hw3⟩)
    ⟨v, hew hv, hvB⟩ j
  have hm : convexHull ℝ (e : Set (Fin k → ℝ)) ⊆ convexHull ℝ (w : Set (Fin k → ℝ)) :=
    convexHull_mono (Finset.coe_subset.2 hew)
  exact ⟨ε, hε, _, _, hα.mono (prod_mono hm subset_rfl), hβ.mono (prod_mono hm subset_rfl),
    fun z hz => heq z (hm hz)⟩

/-- A boundary side is swapped when the first lift of its triangle is the choice at one end
only. -/
theorem eventually_isSwappedSide_iff (j : J)
    (hP : ∀ z ∈ (C.boundary 2).space,
      IsPushOffAt W.space X C.space (C.boundary 2).space f (Q j) z)
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) (hvw : v ≠ w)
    (hB : segment ℝ v w ⊆ (C.boundary 2).space) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ch : (Fin k → ℝ) → E, ch v ∈ Q j v s → ch w ∈ Q j w s →
      (IsSwappedSide (Q j) s ch {v, w} ↔
        Xor (TC.chart {v, w, y} (TC.fst j {v, w, y} (v, s)) = ch v)
          (TC.chart {v, w, y} (TC.fst j {v, w, y} (w, s)) = ch w)) := by
  classical
  have hsubt : segment ℝ v w ⊆
      convexHull ℝ ((({v, w, y} : Finset (Fin k → ℝ))) : Set (Fin k → ℝ)) := by
    rw [← convexHull_pair]
    exact convexHull_mono (by intro z; simp; tauto)
  obtain ⟨ε, hε, hα, hβ, heq⟩ :=
    TC.exists_lift_manifold ht ⟨v, by simp, hB (left_mem_segment ℝ v w)⟩ j
  obtain ⟨hf, h3⟩ := TC.mem_triangles.1 ht
  have hsC : segment ℝ v w ⊆ C.space := (TC.spec ht).2.2.2.trans' (by simpa using hsubt)
  filter_upwards [Ioc_mem_nhdsGT hε, eventually_not_isDiag
    (segment_eq_image_lineMap ℝ v w ▸ isCompact_Icc.image AffineMap.lineMap_continuous) hsC
    fun z hz => hP z (hB hz)] with s hs hd ch hv hw
  have hsl : ∀ α : (Fin k → ℝ) × ℝ → E,
      ContinuousOn α (convexHull ℝ
        ((({v, w, y} : Finset (Fin k → ℝ))) : Set (Fin k → ℝ)) ×ˢ Ioc 0 ε) →
      ContinuousOn (fun z => α (z, s)) (segment ℝ v w) := fun α hα =>
    hα.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hsubt hz, hs⟩
  rw [isSwappedSide_pair hvw, isSwapped_iff (hsl _ hα) (hsl _ hβ)
    (fun z hz => heq z (hsubt hz) s hs)
    (fun z hz he => hd z hz (heq z (hsubt hz) s hs ▸ Sym2.mk_isDiag_iff.2 he)) hv hw]
  simp only [diffBit, Function.comp_apply, Xor]
  split_ifs with h1 h2 h2 <;> simp [h1, h2, Ne.symm]

end TriangleCharts

end FurtherTheory.RegionGleam

end
