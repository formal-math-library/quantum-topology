/-
Adding marked points to converging stable curves.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NodalMarks
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Converge
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.ChangeCoordinates
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CoordinateSystem

/-!
# Adding marked points

Let stable curves converge to a stable curve by maps, and let points of them converge to different
points of the limit which are not special.  Then the curves with these points as further marked
points converge to the limit with its points as further marked points.

## Main definitions

* `StableNodalCurve.addMarks`: a stable curve with further marked points.

## Main results

* `StableMappingClass.Moduli.IsNearlyWithinBy.addMarks`: further marks on a curve near another.
* `StableMappingClass.Moduli.tendsto_mk_addMarks`: further marks on converging curves.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableNodalCurve

variable {g n m : ℕ}

/-- The stable curve `C` with the **further marked points** `x`, after its own. -/
abbrev addMarks (C : StableNodalCurve g n) (x : Fin m → C.carrier) (hx : Injective x)
    (hs : ∀ j, x j ∉ C.branchSet ∪ range C.mark) : StableNodalCurve g (n + m) where
  carrier := C.carrier
  compactSpace := C.compactSpace
  nodes := C.nodes
  node := C.node
  mark := Fin.append C.mark x
  injective_branch := C.injective_branch
  injective_mark := Fin.append_injective_iff.2
    ⟨C.injective_mark, hx, fun i j h => hs j (Or.inr ⟨i, h⟩)⟩
  mark_ne_branch i p := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact C.mark_ne_branch i p
    | right j =>
      rw [Fin.append_right]
      intro h
      refine hs j (Or.inl ?_)
      rw [h]
      split_ifs
      exacts [Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩]
  connected := C.connected
  genus_eq := C.genus_eq
  stable y hy := by
    refine (C.stable y hy).trans (Nat.add_le_add_right ?_ _)
    refine Nat.card_le_card_of_injective (fun i => ⟨Fin.castAdd m i.1, ?_⟩) fun i i' h => ?_
    · rw [Fin.append_left]
      exact i.2
    · exact Subtype.ext (Fin.castAdd_injective n m (congrArg Subtype.val h))

section

variable (C : StableNodalCurve g n) (x : Fin m → C.carrier) (hx : Injective x)
  (hs : ∀ j, x j ∉ C.branchSet ∪ range C.mark)

/-- The old marks. -/
theorem mark_addMarks_castAdd (i : Fin n) :
    (C.addMarks x hx hs).mark (Fin.castAdd m i) = C.mark i :=
  Fin.append_left _ _ i

/-- The further marks. -/
theorem mark_addMarks_natAdd (j : Fin m) : (C.addMarks x hx hs).mark (Fin.natAdd n j) = x j :=
  Fin.append_right _ _ j

end

end StableNodalCurve

namespace StableMappingClass.Moduli

section AddMarks

variable {g n m : ℕ} {D : StableNodalCurve g n} {y : Fin m → D.carrier} {hy : Injective y}
  {hs : ∀ j, y j ∉ D.branchSet ∪ range D.mark}

/-- **Further marks.**  A curve nearly within data without some of the marks, with points in the
discs of these marks, is with these points as marks nearly within the data. -/
theorem IsNearlyWithinBy.addMarks {X ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : (ι × Bool) ⊕ Fin (n + m) → X}
    {z : (ι × Bool) ⊕ Fin (n + m) → OpenPartialHomeomorph X ℂ} (hz : IsCoordinateSystem p z)
    {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {h : X → D.carrier}
    (hD : IsNearlyWithinBy (fun s => z (Sum.map id (Fin.castAdd m) s)) r ε D h)
    (hyz : ∀ j, y j ∈ h '' ((z (.inr (Fin.natAdd n j))).symm '' ball 0 r)) :
    IsNearlyWithinBy z r ε (D.addMarks y hy hs) h := by
  have hs' : ∀ j, y j ∉ (toNodalCurve D).specialSet := by
    rwa [NodalCurve.specialSet, toNodalCurve_branchSet]
  exact isNearlyWithinBy_toNodalCurve.1 ((isNearlyWithinBy_toNodalCurve.2 hD).addMarks (hy := hy)
    (hs := hs') hz hr hr1 hyz)

/-- A curve is another one with further marks when an isomorphism carries nodes, marks and these
points to nodes and marks. -/
theorem exists_isomorphic_addMarks {D' : StableNodalCurve g (n + m)}
    {e : RiemannSurface.Biholomorph D.carrier D'.carrier}
    (he : Sym2.map e.toEquiv '' D.nodePairs = D'.nodePairs)
    (hm : ∀ i, e.toEquiv (D.mark i) = D'.mark (Fin.castAdd m i))
    (hy : ∀ j, e.toEquiv (y j) = D'.mark (Fin.natAdd n j)) :
    ∃ hy hs, Isomorphic (D.addMarks y hy hs) D' := by
  refine ⟨fun j j' h => Fin.natAdd_injective m n (D'.injective_mark (by rw [← hy, ← hy, h])),
    fun j => ?_, e, he, fun i => ?_⟩
  · rintro (h | ⟨i, hi⟩)
    · obtain ⟨q, hq, hyq⟩ := mem_branchSet_iff.1 h
      refine mark_notMem_branchSet D' (Fin.natAdd n j) (mem_branchSet_iff.2
        ⟨_, he.subset (mem_image_of_mem _ hq), ?_⟩)
      rw [← hy j]
      exact Sym2.mem_map.2 ⟨_, hyq, rfl⟩
    · have h1 := congrArg Fin.val (D'.injective_mark
        ((hm i).symm.trans ((congrArg e.toEquiv hi).trans (hy j))))
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
  · induction i using Fin.addCases with
    | left i => rw [D.mark_addMarks_castAdd, hm]
    | right j => rw [D.mark_addMarks_natAdd, hy]

end AddMarks

/-- The open discs of a coordinate system are neighbourhoods of its points. -/
theorem IsCoordinateSystem.disc_mem_nhds {X σ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : σ → X} {z : σ → OpenPartialHomeomorph X ℂ} (hz : IsCoordinateSystem p z) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (s : σ) : (z s).symm '' ball 0 r ∈ 𝓝 (p s) :=
  (hz.isOpen_disc hr1 s).mem_nhds ⟨0, mem_ball_self hr, by
    rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]⟩

/-- **Further marks on converging curves.**  Let the curves `D a` tend to `C` by the maps `h a`, and
their points `y a j` to different points `x j` of `C` off its special points.  Then the curves with
the further marks `y a j` converge to the curve with the further marks `x j`. -/
theorem tendsto_mk_addMarks {g n m : ℕ} {α : Type*} {l : Filter α} {C : StableNodalCurve g n}
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (specialPoint C) z) {D : α → StableNodalCurve g n}
    {h : ∀ a, C.carrier → (D a).carrier}
    (hD : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ a in l, IsNearlyWithinBy z r ε (D a) (h a))
    {x : Fin m → C.carrier} (hx : Injective x) (hs : ∀ j, x j ∉ C.branchSet ∪ range C.mark)
    {y : ∀ a, Fin m → (D a).carrier} (hy : IsPoleFamily l h x y)
    {D' : α → StableNodalCurve g (n + m)}
    (hD' : ∀ᶠ a in l, ∃ hy hs, Isomorphic ((D a).addMarks (y a) hy hs) (D' a)) :
    Tendsto (fun a => StableNodalCurve.Moduli.mk (D' a)) l
      (𝓝 (StableNodalCurve.Moduli.mk (C.addMarks x hx hs))) := by
  have := C.compactSpace
  obtain ⟨z', hz'⟩ := exists_isCoordinateSystem (specialPoint_injective (C.addMarks x hx hs))
  refine tendsto_map'_iff.1 (tendsto_mk_of_isNearlyWithin _ z' hz' (l.map D')
    fun r' hr' ε hε => eventually_map.2 ?_)
  set z₀ : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ :=
    fun s => z' (Sum.map id (Fin.castAdd m) s)
  have hz₀ : IsCoordinateSystem (specialPoint C) z₀ := by
    refine ⟨fun s => ?_, hz'.2.comp_of_injective (injective_id.sumMap (Fin.castAdd_injective n m))⟩
    have h1 : specialPoint (C.addMarks x hx hs) (Sum.map id (Fin.castAdd m) s) =
        specialPoint C s := by
      obtain k | i := s
      exacts [rfl, C.mark_addMarks_castAdd x hx hs i]
    exact h1 ▸ hz'.1 (Sum.map id (Fin.castAdd m) s)
  -- the discs of the old coordinates are small
  obtain ⟨r, hr, hsub⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, ∀ s,
      (z s).symm '' closedBall 0 r ⊆ (z₀ s).symm '' ball 0 r' := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ s,
        (z s).symm '' closedBall 0 r ⊆ (z₀ s).symm '' ball 0 r' := by
      refine (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds one_pos)).and
        (eventually_all.2 fun s => eventually_nhdsWithin_of_eventually_nhds ?_)
      have h0 : (0 : ℂ) ∈ (z s).target := (hz.1 s).2.2.2 (mem_closedBall_self zero_le_one)
      have h2 : (z s).symm ⁻¹' ((z₀ s).symm '' ball 0 r') ∈ 𝓝 (0 : ℂ) := by
        have hp : (z s).symm 0 = specialPoint C s := by
          rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]
        refine ((z s).continuousAt_symm h0).preimage_mem_nhds ?_
        rw [hp]
        exact hz₀.disc_mem_nhds hr'.1 hr'.2 s
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h2
      filter_upwards [gt_mem_nhds hδ] with r hr
      exact image_subset_iff.2 ((closedBall_subset_ball hr).trans hball)
    obtain ⟨r, ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, ⟨h4, h2⟩, h3⟩
  -- the new points are in their discs
  have hpt : ∀ᶠ a in l, ∀ j, y a j ∈ h a '' ((z' (.inr (Fin.natAdd n j))).symm '' ball 0 r') := by
    refine eventually_all.2 fun j => hy j _ ?_
    have h1 := hz'.disc_mem_nhds hr'.1 hr'.2 (.inr (Fin.natAdd n j))
    rwa [show specialPoint (C.addMarks x hx hs) (.inr (Fin.natAdd n j)) = x j from
      C.mark_addMarks_natAdd x hx hs j] at h1
  filter_upwards [hD r hr ε hε, hpt, hD'] with a h1 h2 ⟨hy', hs', e, he⟩
  exact ⟨_, ((h1.change_coordinates hz hz₀ hr.1 hr.2 hr'.1 hr'.2 hsub).addMarks (hy := hy')
    (hs := hs') hz' hr'.1 hr'.2 h2).comp_iso he⟩

end StableMappingClass.Moduli
