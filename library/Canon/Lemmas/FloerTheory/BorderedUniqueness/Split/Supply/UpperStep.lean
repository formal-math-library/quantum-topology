/-
The block of triangles of an upper step of a glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Block
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.TorusBlocks

/-!
# The block of an upper step

In an upper step of a glued diagram the middle and the last family consist of circles in the
right core and, in the left core, the left upper circles or translates of them, in either order.  With thin triangles of the left side, the
scaled products of a family of a capped piece form, renumbered, a block of triangles: the tori
split, the only further tuples being those of the lower family with a point on the arc of the
capped piece, and between the cores there are only the regions of the neck marks.

## Main definitions

* `FloerTheory.BorderedUniqueness.Cap.leftLower`, `FloerTheory.BorderedUniqueness.Cap.leftUpper`: the
  circles of the glued diagram outside the capped piece.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.isTriangleBlock_upperStep`: the block.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Manifold3 BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The glued lower circles outside the capped piece of the arc `i`. -/
def leftLower (l : Fin L.genus) : Circle → GluedSurface L H :=
  lowerCircle L H (lowerPlace L H i (Sum.inl l))

/-- The glued upper circles outside the capped pieces. -/
def leftUpper (l : Fin L.genus) : Circle → GluedSurface L H :=
  upperCircle L H (Sum.inl l)

/-- The lower circles of the capped piece and the others, as one family, are the glued lower
circles, each once. -/
theorem append_lower :
    Fin.append (cappedBased L H i).lower (leftLower L H i) =
      lowerCircle L H ∘ (lowerPlace L H i ∘ Sum.swap ∘ finSumFinEquiv.symm) := by
  funext k
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · rw [Fin.append_left, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [Fin.append_right, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- The upper circles of the capped piece and the others, as one family, are the glued upper
circles, each once. -/
theorem append_upper :
    Fin.append (cappedBased L H i).upper (leftUpper L H) =
      upperCircle L H ∘ (Sum.swap ∘ finSumFinEquiv.symm) := by
  funext k
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · rw [Fin.append_left, Function.comp_apply, Function.comp_apply,
      finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [Fin.append_right, Function.comp_apply, Function.comp_apply,
      finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- Some of the glued lower circles form a family. -/
theorem isCurveFamily_lowerCircle {n : ℕ}
    {f : Fin n → (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2} (hf : Function.Injective f) :
    IsCurveFamily (lowerCircle L H ∘ f) := by
  have h := (gluedBased L H).isCurveFamily_lower
  have he : lowerCircle L H ∘ f = (gluedBased L H).lower ∘ ((lowerIndex L H).symm ∘ f) :=
    funext fun k => (congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply (f k))).symm
  rw [he]
  exact ⟨fun k => h.injective _, h.disjoint.comp_of_injective
    ((lowerIndex L H).symm.injective.comp hf), fun k => h.contMDiff _,
    fun k s => h.velocity_ne_zero _ s⟩

/-- Some of the glued upper circles form a family. -/
theorem isCurveFamily_upperCircle {n : ℕ} {f : Fin n → Fin L.genus ⊕ Fin H.genus}
    (hf : Function.Injective f) : IsCurveFamily (upperCircle L H ∘ f) := by
  have h := (gluedBased L H).isCurveFamily_upper
  have he : upperCircle L H ∘ f = (gluedBased L H).upper ∘ ((upperIndex L H).symm ∘ f) :=
    funext fun k => (congrArg (upperCircle L H) ((upperIndex L H).apply_symm_apply (f k))).symm
  rw [he]
  exact ⟨fun k => h.injective _, h.disjoint.comp_of_injective
    ((upperIndex L H).symm.injective.comp hf), fun k => h.contMDiff _,
    fun k s => h.velocity_ne_zero _ s⟩

/-- The upper circles of a capped piece lie in the right core, the others in the left core. -/
theorem upper_subset_cores :
    (∀ k, range ((cappedBased L H i).upper k) ⊆ rightCore L H) ∧
      ∀ l, range (leftUpper L H l) ⊆ leftCore L H :=
  ⟨fun k => ((isSplitPiece_cappedBased L H i).upper_subset k).trans interior_subset, fun l =>
    (congrArg range (upper_pieceUpper L H (Sum.inl l))).symm.trans_subset
      ((isSplitPiece_cappedBased L H i).upper_left_subset l)⟩

/-- Both glued families, read by the two pieces, are families that cross, with the glued lower
set. -/
theorem append_spec :
    IsCurveFamily (Fin.append (cappedBased L H i).lower (leftLower L H i)) ∧
      IsCurveFamily (Fin.append (cappedBased L H i).upper (leftUpper L H)) ∧
      Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i))
        (Fin.append (cappedBased L H i).upper (leftUpper L H)) ∧
      circleSet (Fin.append (cappedBased L H i).lower (leftLower L H i)) =
        circleSet (lowerCircle L H) := by
  have hswap : Function.Bijective (Sum.swap : Fin H.genus ⊕ Fin L.genus → _) :=
    ⟨Sum.swap_leftInverse.injective, Sum.swap_rightInverse.surjective⟩
  have hs := hswap.comp (finSumFinEquiv (m := H.genus) (n := L.genus)).symm.bijective
  rw [append_lower, append_upper]
  exact ⟨isCurveFamily_lowerCircle L H ((lowerPlace_bijective L H i).1.comp hs.1),
    isCurveFamily_upperCircle L H hs.1, fun a b s t h => crosses L H _ _ _ _ h,
    circleSet_comp (lowerCircle L H) (Equiv.ofBijective _ ((lowerPlace_bijective L H i).comp hs))⟩

/-- The first part of a family in two parts is a family. -/
theorem isCurveFamily_of_append {d m : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {a : Fin d → Circle → S} {α : Fin m → Circle → S} (h : IsCurveFamily (Fin.append a α)) :
    IsCurveFamily a := by
  have he : a = Fin.append a α ∘ Fin.castAdd m := funext fun k => (Fin.append_left a α k).symm
  rw [he]
  exact ⟨fun k => h.injective _, h.disjoint.comp_of_injective (Fin.castAdd_injective _ _),
    fun k => h.contMDiff _, fun k s => h.velocity_ne_zero _ s⟩

/-- The first parts of two crossing families in two parts cross. -/
theorem crosses_of_append {d m : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {a b : Fin d → Circle → S} {α β : Fin m → Circle → S}
    (h : Crosses (Fin.append a α) (Fin.append b β)) : Crosses a b := fun k l s t he => by
  have := h (Fin.castAdd m k) (Fin.castAdd m l) s t
  rw [Fin.append_left, Fin.append_left] at this
  exact this he

/-- The torus of a family in two parts on a block. -/
theorem exists_isTorusBlock_append {d m : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {a : Fin d → Circle → S} {α : Fin m → Circle → S} (h : IsCurveFamily (Fin.append a α))
    {O : Set S} (hO : IsOpen O) (U : Set S) [T2Space S] :
    ∃ Z, IsTorusBlock (OpenPartialHomeomorph.ofSet O hO) U (range ∘ a) (range ∘ α)
      (range ∘ Fin.append a α) Z := by
  refine ⟨_, isTorusBlock_of_circles 1 (fun k => ?_) (fun l => ?_) (fun l k => ?_)
    (fun k x _ => ?_) fun l x _ => ?_⟩
  · exact (isCompact_range (h.continuous _)).isClosed
  · simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Fin.append_right, subset_refl]
  · have := h.disjoint (show Fin.castAdd m k ≠ Fin.natAdd d l by simp [Fin.ext_iff]; omega)
    simp only [Function.onFun, Function.comp_apply, Fin.append_left, Fin.append_right] at this
    simpa using this.symm
  · simp
  · simp

/-- The torus of a family in two parts in the two sets of a block has no further tuples. -/
theorem exists_isTorusBlock_append_of_subset {d m : ℕ} {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {a : Fin d → Circle → S} {α : Fin m → Circle → S}
    (h : IsCurveFamily (Fin.append a α)) {O : Set S} (hO : IsOpen O) {U : Set S}
    (hd : Disjoint U O) (ha : ∀ k, range (a k) ⊆ O) (hα : ∀ l, range (α l) ⊆ U) [T2Space S] :
    ∃ Z, IsTorusBlock (OpenPartialHomeomorph.ofSet O hO) U (range ∘ a) (range ∘ α)
      (range ∘ Fin.append a α) Z := by
  refine ⟨∅, isTorusBlock_empty 1 (fun k => ?_) (fun k x _ => ?_) (fun l x _ => ?_) (fun k => ?_)
    (fun l => ?_) fun l k => ?_⟩
  · simpa using hd.symm.mono_left (ha k)
  · simp
  · simp
  · exact (isCompact_range (h.continuous _)).isClosed
  · simp
  · simpa using hd.mono (hα l) (ha k)

/-- Near a point outside the right core every point off the curves is in the region of the
basepoint. -/
theorem eventually_mem_basepointRegion {b γR : Fin H.genus → Circle → GluedSurface L H}
    (hb : ∀ a, range (b a) ⊆ rightCore L H) (hγR : ∀ a, range (γR a) ⊆ rightCore L H)
    {p : GluedSurface L H} (hp : p ∉ rightCore L H) :
    ∀ᶠ q in 𝓝 p,
      q ∈ (⋃ a, range ((cappedBased L H i).lower a) ∪ range (b a) ∪ range (γR a))ᶜ →
      q ∈ connectedComponentIn (⋃ a, range ((cappedBased L H i).lower a) ∪ range (b a) ∪
        range (γR a))ᶜ (gluedBasepoint L H) := by
  have hbc : circleSet b ∪ circleSet γR ⊆ rightCore L H :=
    union_subset (iUnion_subset hb) (iUnion_subset hγR)
  have hset : (⋃ a, range ((cappedBased L H i).lower a) ∪ range (b a) ∪ range (γR a)) =
      circleSet (cappedBased L H i).lower ∪ (circleSet b ∪ circleSet γR) := by
    simp only [circleSet, iUnion_union_distrib, union_assoc]
  rw [hset]
  filter_upwards [(isCompact_cores L H).2.isClosed.isOpen_compl.mem_nhds hp] with q hq hqc
  exact connectedComponentIn_eq (basepoint_mem_of_notMem_rightCore L H i hbc hq hqc) ▸
    mem_connectedComponentIn hqc

/-- Near a point outside both cores every point off the curves is in the region of a neck mark. -/
theorem eventually_mem_neckRegions {B Γ : Fin (H.genus + L.genus) → Circle → GluedSurface L H}
    (hB : circleSet B ⊆ leftCore L H ∪ rightCore L H)
    (hΓ : circleSet Γ ⊆ leftCore L H ∪ rightCore L H) {p : GluedSurface L H}
    (hp : p ∉ leftCore L H ∪ rightCore L H) :
    ∀ᶠ q in 𝓝 p,
      q ∈ (⋃ a, range (Fin.append (cappedBased L H i).lower (leftLower L H i) a) ∪
        range (B a) ∪ range (Γ a))ᶜ →
      ∃ z ∈ neckMarks L H,
        q ∈ connectedComponentIn (⋃ a, range (Fin.append (cappedBased L H i).lower
          (leftLower L H i) a) ∪ range (B a) ∪ range (Γ a))ᶜ z := by
  have hset : (⋃ a, range (Fin.append (cappedBased L H i).lower (leftLower L H i) a) ∪
      range (B a) ∪ range (Γ a)) =
        circleSet (lowerCircle L H) ∪ (circleSet B ∪ circleSet Γ) := by
    rw [← (append_spec L H i).2.2.2]
    simp only [circleSet, iUnion_union_distrib, union_assoc]
  rw [hset]
  filter_upwards [((isCompact_cores L H).1.union
    (isCompact_cores L H).2).isClosed.isOpen_compl.mem_nhds hp] with q hq hqc
  obtain ⟨z, hz, hzc⟩ := exists_mark_of_notMem_cores L H (union_subset hB hΓ)
    (fun h => hq (Or.inl h)) (fun h => hq (Or.inr h)) fun h => hqc (Or.inl h)
  exact ⟨z, hz, connectedComponentIn_eq hzc ▸ mem_connectedComponentIn hqc⟩

/-- A family in two parts, the first in the right core and the second in the left, lies in the two
cores. -/
theorem circleSet_append_subset_cores {b : Fin H.genus → Circle → GluedSurface L H}
    {β : Fin L.genus → Circle → GluedSurface L H} (hb : ∀ a, range (b a) ⊆ rightCore L H)
    (hβ : ∀ l, range (β l) ⊆ leftCore L H) :
    circleSet (Fin.append b β) ⊆ leftCore L H ∪ rightCore L H := iUnion_subset fun a => by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a
  · simpa using (hb a).trans subset_union_right
  · simpa using (hβ a).trans subset_union_left

variable {k : ℕ} {w : Fin k → GluedSurface L H}
  {b γR : Fin H.genus → Circle → GluedSurface L H} {β γ : Fin L.genus → Circle → GluedSurface L H}
  {xL yL vL : Fin L.genus → GluedSurface L H}
  {Ψ : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H)}

/-- **The block of an upper step.**  The middle and the last family have their first part in the
right core and their second in the left, as have the upper circles or pushed copies of them.  The
test points are off the right part and off the circles and include the neck marks; the scaled
products switch only at left tuples in `N`. -/
theorem isTriangleBlock_upperStep (hb : ∀ a, range (b a) ⊆ rightCore L H)
    (hβ : ∀ l, range (β l) ⊆ leftCore L H) (hγR : ∀ a, range (γR a) ⊆ rightCore L H)
    (hγ : ∀ l, range (γ l) ⊆ leftCore L H) (hB : IsCurveFamily (Fin.append b β))
    (hΓ : IsCurveFamily (Fin.append γR γ))
    (hAB : Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i)) (Fin.append b β))
    (hAΓ : Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i)) (Fin.append γR γ))
    (hBΓ : Crosses (Fin.append b β) (Fin.append γR γ))
    (hthin : IsThinTriangles (leftPart L H) (range w) (leftLower L H i) β γ xL yL vL Ψ)
    (hw : ∀ a, w a ∉ rightPart L H ∧ w a ∉ circleSet (lowerCircle L H) ∧
      w a ∉ circleSet (Fin.append b β) ∧ w a ∉ circleSet (Fin.append γR γ))
    (hneck : neckMarks L H ⊆ range w)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : GluedSurface L H => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : GluedSurface L H) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {V : Set (SymmetricProductSpace (GluedSurface L H) H.genus)} (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk ''
      {p : Fin H.genus → GluedSurface L H | ¬ Function.Injective p} ⊆ V)
    {KR : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) H.genus,
      TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x}
    (hKR : ∀ z ∈ puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => KR z)
    (hKRK : ∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (GluedSurface L H) H.genus,
      (∃ p ∈ points y, p ∉ rightCore L H) → ∀ v : Fin H.genus → ℂ, KR z y v = Complex.I • v)
    {χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {V₁ : Set (SymmetricProductSpace (GluedSurface L H) L.genus)} (hV₁o : IsOpen V₁)
    (hV₁ : SymmetricProductSpace.mk ''
      {p : Fin L.genus → GluedSurface L H | ¬ Function.Injective p} ⊆ V₁)
    (hχ0 : ∀ x ∈ V₁, χ x = 0) (hV₁C : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁)
    (hV₁w : ∀ a, ∀ x, w a ∈ points x → x ∈ V₁)
    {N : Set (SymmetricProductSpace (GluedSurface L H) L.genus)} (hN : IsClosed N)
    (hχ1 : ∀ x ∉ N, χ x = 1) {T : Set ℂ} (hT : IsOpen T)
    (hKRT : ∀ z ∈ T ∩ puncturedTriangle, ∀ y (v : Fin H.genus → ℂ), KR z y v = Complex.I • v)
    (hthinN : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ T → thinPart Ψ z ∉ N) :
    IsTriangleBlock (inclusion L H) (leftPart L H) (cappedBased L H i).lower b γR
      (cappedBased L H i).w (Fin.append (cappedBased L H i).lower (leftLower L H i))
      (Fin.append b β) (Fin.append γR γ) w (leftLower L H i) β γ xL yL vL Ψ KR
      fun z => castStructure (Nat.add_comm L.genus H.genus)
        (blockMap (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ
          (KR z)) := by
  obtain ⟨hC, hK⟩ := isCompact_cores L H
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  obtain ⟨hA, -, -, hsetA⟩ := append_spec L H i
  have hd := disjoint_leftPart_rightPart L H
  have hBs := circleSet_append_subset_cores L H hb hβ
  have hΓs := circleSet_append_subset_cores L H hγR hγ
  obtain ⟨a₀, ha₀⟩ := hneck (mem_insert (gluedBasepoint L H) _)
  have hbase : gluedBasepoint L H ∉ rightPart L H := ha₀ ▸ (hw a₀).1
  refine isTriangleBlock_blockMap (isOpen_leftPart L H) (isOpen_rightPart L H) hd
    ⟨(cappedBased L H i).isCurveFamily_lower, isCurveFamily_of_append hB,
      isCurveFamily_of_append hΓ, crosses_of_append hAB, crosses_of_append hBΓ,
      crosses_of_append hAΓ⟩
    ⟨hA, hB, hΓ, hAB, hBΓ, hAΓ⟩ hthin (exists_isTorusBlock_append hA _ _)
    (exists_isTorusBlock_append_of_subset hB _ hd (fun a => (hb a).trans hKW)
      fun l => (hβ l).trans hCU)
    (exists_isTorusBlock_append_of_subset hΓ _ hd (fun a => (hγR a).trans hKW)
      fun l => (hγ l).trans hCU)
    (fun a => ⟨hbase, fun c => ⟨fun h => (cappedBased L H i).w_notMem a
      (Or.inl (mem_iUnion.2 ⟨c, h⟩)), fun h => hbase (hKW (hb c h)),
        fun h => hbase (hKW (hγR c h))⟩⟩)
    (fun p hp => Or.inr (Or.inl fun c h => hp (hKW (hb c h))))
    (fun p hp => (eventually_mem_basepointRegion L H i hb hγR fun h => hp (hKW h)).mono
      fun q hq hqc => ⟨0, hq hqc⟩)
    (fun a => ⟨(hw a).1, fun c => ⟨fun h => (hw a).2.1 (hsetA ▸ mem_iUnion.2 ⟨c, h⟩),
      fun h => (hw a).2.2.1 (mem_iUnion.2 ⟨c, h⟩), fun h => (hw a).2.2.2 (mem_iUnion.2 ⟨c, h⟩)⟩⟩)
    (fun p hp => Or.inr (Or.inl fun c h => hp
      ((hBs (mem_iUnion.2 ⟨c, h⟩)).symm.imp (fun h => hKW h) fun h => hCU h)))
    (fun p hp => (eventually_mem_neckRegions L H i hBs hΓs
      fun h => hp (h.symm.imp (fun h => hKW h) fun h => hCU h)).mono fun q hq hqc => ?_)
    hC hCU hK hKW hg hVo hV hKR hKRK hχ hχI hV₁o hV₁ hχ0 hV₁C hV₁w hN hχ1 hT hKRT hthinN
  obtain ⟨z, hz, hqz⟩ := hq hqc
  obtain ⟨a, rfl⟩ := hneck hz
  exact ⟨a, hqz⟩

end FloerTheory.BorderedUniqueness.Cap

end
