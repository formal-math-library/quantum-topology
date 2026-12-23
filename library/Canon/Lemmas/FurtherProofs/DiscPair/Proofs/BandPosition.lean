/-
One homeomorphism of the sphere puts both bands of the knot of Hayden and Sundberg in position.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.SaddleStrip
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.StraightPosition

/-!
# The position of the two bands

The links of any two frames of `J` correspond to each other under a homeomorphism of the sphere.  If
the second frame shows the face of the two bands as a square, then this homeomorphism also carries
the two bands to the two straight bands, up to isotopies that keep the knot.

## Main results

* `FurtherProofs.DiscPair.exists_band_position`: the position over the one-point compactification.
-/

noncomputable section

open Metric Set Function Topology Diagram Knot Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

section OnePointCongr

variable {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]

theorem onePointCongr_apply_eq {f : V ≃ₜ V} (hf : ∀ x, f x = x) (x : OnePoint V) :
    f.onePointCongr x = x := by
  induction x with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (hf x)

theorem onePointCongr_image (f : V ≃ₜ W) (s : Set V) :
    f.onePointCongr '' (OnePoint.some '' s) = OnePoint.some '' (f '' s) := by
  rw [image_image, image_image]
  rfl

theorem onePointCongr_symm_image (f : V ≃ₜ W) (s : Set W) :
    f.onePointCongr.symm '' (OnePoint.some '' s) = OnePoint.some '' (f.symm '' s) :=
  onePointCongr_image f.symm s

end OnePointCongr

/-- A connected part of the sphere off the diagram that contains the point at infinity does not
meet the square face. -/
theorem HasSquareFace.notMem_of_isPreconnected {F : Frame knotCode} (hF : HasSquareFace F)
    {W : Set (OnePoint (EuclideanSpace ℝ (Fin 2)))} (hW : IsPreconnected W)
    (hinf : OnePoint.infty ∈ W)
    (hoff : ∀ i t, (F.diagram i t : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openSquare) :
    (x : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ W := by
  intro hxW
  have hk : ∀ k : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) => x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have ho : IsOpen openSquare :=
    (isOpen_Ioo.preimage (hk 0)).inter (isOpen_Ioo.preimage (hk 1))
  set C : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc 12 24 ∧ x 1 ∈ Icc 16 28} with hC
  have hCc : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage (hk 0)).inter (isClosed_Icc.preimage (hk 1)))
      ((Metric.isBounded_closedBall (x := 0) (r := 40)).subset ?_)
    rintro x ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg x),
      ← abs_of_pos (by norm_num : (0 : ℝ) < 40), ← sq_le_sq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hside : ∀ d, ∀ y ∈ F.strand d, (y : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ W := by
    rintro d _ ⟨θ, -, rfl, -⟩
    exact hoff _ _
  have hCD : ∀ y ∈ C, y ∉ openSquare → (y : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ W := by
    rintro y ⟨h0, h1⟩ hy
    rcases eq_or_lt_of_le h0.1 with h | h2
    · exact hside (bandDarts 0 2) y (hF.left ▸ ⟨h.symm, h1⟩)
    rcases eq_or_lt_of_le h0.2 with h | h3
    · exact hside (bandDarts 0 0) y (hF.right ▸ ⟨h, h1⟩)
    rcases eq_or_lt_of_le h1.1 with h | h4
    · exact hside (bandDarts 1 0) y (hF.bottom ▸ ⟨h.symm, h0⟩)
    rcases eq_or_lt_of_le h1.2 with h | h5
    · exact hside (bandDarts 1 2) y (hF.top ▸ ⟨h, h0⟩)
    · exact absurd ⟨⟨h2, h3⟩, h4, h5⟩ hy
  have hsub : W ⊆ OnePoint.some '' openSquare ∪ (OnePoint.some '' C)ᶜ := by
    intro y hy
    by_cases h : y ∈ OnePoint.some '' C
    · obtain ⟨y, hyC, rfl⟩ := h
      by_contra hn
      exact hCD y hyC (fun h => hn (.inl ⟨y, h, rfl⟩)) hy
    · exact .inr h
  obtain ⟨y, -, ⟨y, hy, rfl⟩, hy'⟩ := hW _ _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ ho)
    (hCc.image OnePoint.continuous_coe).isClosed.isOpen_compl hsub ⟨x, hxW, x, hx, rfl⟩
    ⟨_, hinf, by rintro ⟨y, -, hy⟩; exact OnePoint.coe_ne_infty y hy⟩
  exact hy' ⟨y, ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩, rfl⟩

/-- **Lowering.**  A homeomorphism over the plane carries the link of `F` to the link of `F'`.  The
strip of heights `h` over `ρ` at the link of `F'` comes from a strip at the link of `F`, which
vertical isotopies that keep this link bring to heights between `-B` and `B`. -/
theorem exists_lowering {F F' : Frame knotCode} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j t, |F.link j t 2| ≤ B)
    {G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ x, vertProj (G x) = θ (vertProj x)) {e : Fin F.n → Fin F'.n} {φ : Fin F.n → ℝ → ℝ}
    (hG : ∀ j t, G (F.link j t) = F'.link (e j) (φ j t))
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hρ : ContinuousOn ρ unitSquare)
    {h : ℝ} (hlev : ∀ j t, F'.diagram j t ∈ ρ '' unitSquare → F'.link j t 2 = h) :
    ∃ (V : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (C : ℝ),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => V p.1 p.2) ∧ (∀ x, V 0 x = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, dist (V u x) x ≤ C) ∧
      (∀ u, ∀ x ∈ F.link.carrier, V u x = x) ∧
      ∀ z ∈ unitSquare, |V 1 (G.symm (overPoint (ρ z) h)) 2| ≤ B ∧
        vertProj (V 1 (G.symm (overPoint (ρ z) h))) = θ.symm (ρ z) := by
  set s : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => G.symm (overPoint (θ x) h) 2 with hs
  have hsc : Continuous s := continuous_height.comp
    (G.symm.continuous.comp (continuous_overPoint θ.continuous continuous_const))
  have hsx : ∀ x, G.symm (overPoint (θ x) h) = overPoint x (s x) := fun x => by
    refine eq_of_vertProj_eq_of_height_eq (θ.injective ?_) (overPoint_two _ _).symm
    rw [← hθ, G.apply_symm_apply, vertProj_overPoint, vertProj_overPoint]
  have htc : Continuous fun x => max (-B) (min B (s x)) := by fun_prop
  have htB : ∀ x, |max (-B) (min B (s x))| ≤ B := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨V, C, hV, hV0, hC, hVD, hVp, hV1⟩ := exists_flattening
    (isCompact_unitSquare.image_of_continuousOn (θ.symm.continuous.comp_continuousOn hρ))
    (isCompact_diagramSet F).isClosed hsc htc (by
      rintro _ ⟨z, hz, rfl⟩ hx
      obtain ⟨j, t, hjt⟩ := mem_diagramSet.1 hx
      have h1 : F'.diagram (e j) (φ j t) = ρ z := by
        rw [diagram_eq_vertProj, ← hG, hθ, ← diagram_eq_vertProj, hjt]
        exact θ.apply_symm_apply _
      have h2 : G (F.link j t) = overPoint (ρ z) h := by
        rw [hG]
        refine eq_of_vertProj_eq_of_height_eq ?_ ?_
        · rw [← diagram_eq_vertProj, h1, vertProj_overPoint]
        · rw [hlev _ _ (h1 ▸ mem_image_of_mem ρ hz), overPoint_two]
      have h3 : s (θ.symm (ρ z)) = F.link j t 2 := by
        simp only [hs]
        rw [θ.apply_symm_apply, ← h2, G.symm_apply_apply]
      have h4 := abs_le.1 (h3 ▸ hB j t)
      simp only [comp_apply]
      rw [min_eq_right h4.2, max_eq_right h4.1])
  refine ⟨V, C, hV, hV0, hC, fun u x hx => hVD u x ?_, fun z hz => ?_⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_diagramSet.2 ⟨j, t, diagram_eq_vertProj F j t⟩
  · have h1 := hsx (θ.symm (ρ z))
    rw [θ.apply_symm_apply] at h1
    have h2 := hV1 (θ.symm (ρ z)) (mem_image_of_mem _ hz)
    rw [h1, h2, overPoint_two, vertProj_overPoint]
    exact ⟨htB _, rfl⟩

/-- **The strip of a saddle near `F₀`.**  Homeomorphisms that keep the two knots carry the strip of
a saddle to the straight band. -/
theorem exists_strip_position {F F₀ : Frame knotCode} (hF₀ : HasSquareFace F₀)
    {β : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3))}
    (hβ : β '' (OnePoint.some '' F.link.carrier) = OnePoint.some '' F₀.link.carrier)
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hb : ContinuousOn b unitSquare)
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hρ : ContinuousOn ρ unitSquare)
    (hinj : InjOn ρ unitSquare) {i : Fin 2}
    (hbρ : ∀ z ∈ unitSquare, ∃ y : EuclideanSpace ℝ (Fin 3), β (b z) = y ∧ vertProj y = ρ z)
    (hin : ∀ z ∈ unitSquare, |z 0| < 1 → ρ z ∈ openSquare)
    (hend : ∀ z ∈ unitSquare, |z 0| = 1 →
      squareChart i (ρ z) 0 = z 0 ∧ |squareChart i (ρ z) 1| < 1)
    (hknot : ∀ z ∈ unitSquare, |z 0| = 1 → b z ∈ F.link.carrier) :
    ∃ (X : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (C : ℝ),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => X p.1 p.2) ∧ (∀ x, X 0 x = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, dist (X u x) x ≤ C) ∧
      (∀ u, X u '' F₀.link.carrier = F₀.link.carrier) ∧
      (X 1).onePointCongr '' (β '' (OnePoint.some '' (b '' unitSquare))) =
        OnePoint.some '' straightBand i := by
  have hβb : ContinuousOn (fun z => β (b z)) unitSquare :=
    β.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn hb)
  obtain ⟨X, C, hX, hX0, hC, hXF, hX1⟩ := exists_straightening hF₀ i
    (b := fun z => finitePart (β (b z)))
    (fun z hz => by
      obtain ⟨y, hy, -⟩ := hbρ z hz
      exact ContinuousAt.comp_continuousWithinAt (g := finitePart)
        (continuousAt_finitePart (hy ▸ OnePoint.coe_ne_infty y)) (hβb z hz))
    hρ hinj
    (fun z hz => by
      obtain ⟨y, hy, h⟩ := hbρ z hz
      rw [hy, finitePart_coe, h])
    hin hend
    (fun z hz h0 => by
      obtain ⟨y, hy, h⟩ := hβ.subset (mem_image_of_mem β (mem_image_of_mem _ (hknot z hz h0)))
      rw [← h, finitePart_coe]
      exact hy)
  refine ⟨X, C, hX, hX0, hC, hXF, ?_⟩
  rw [← hX1]
  simp only [image_image]
  refine image_congr fun z hz => ?_
  obtain ⟨y, hy, -⟩ := hbρ z hz
  rw [hy, finitePart_coe]
  rfl

/-- **The position of the bands.**  One homeomorphism `β` of the sphere carries the link of the
frame `F` of `J` to the link of the frame `F₀`, whose square face has the two bands.  Let a planar
isotopy from `F` be followed by a saddle of either band.  Then `β` is the first of homeomorphisms
which carry the links of the isotopy to the link of `F₀`, and the last one carries the strip of the
saddle to the straight band. -/
theorem exists_band_position {F₀ : Frame knotCode} (hF₀ : HasSquareFace F₀) (F : Frame knotCode) :
    ∃ β : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3)),
      β '' (OnePoint.some '' F.link.carrier) = OnePoint.some '' F₀.link.carrier ∧
      ∀ (i : Fin 2) (F' : Frame knotCode) (I : LinkCobordism F.link F'.link)
        (G : Frame (bandCode i)) (E : LinkCobordism F'.link G.link)
        (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (h τ : ℝ) (γ : ℝ → ℝ → ℝ),
        IsPlanarIsotopy F F' I → IsSaddleAt F' G E (bandStep i) e h τ γ →
        ∃ Θ : unitInterval →
            (OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3))),
          IsFamily Θ ∧ Θ 0 = β ∧
          (∀ t, Θ t '' (OnePoint.some '' {x | (x, (t : ℝ)) ∈ I.carrier}) =
            OnePoint.some '' F₀.link.carrier) ∧
          Θ 1 '' (OnePoint.some '' {x | x 2 = h ∧ vertProj x ∈ e '' stripShape fun q => γ q 0}) =
            OnePoint.some '' straightBand i := by
  obtain ⟨B, hB⟩ := F.link.isCompact_carrier.exists_bound_of_continuousOn
    continuous_height.continuousOn
  have hcar : ∀ {F : Frame knotCode} (j t), F.link j t ∈ F.link.carrier := fun j t =>
    mem_iUnion.2 ⟨j, mem_range_self t⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (hcar (F.comp ((14, 0) : Fin 17 × ZMod 4)) 0))
  obtain ⟨β, S, U, τ, χ, hχ, hβ, hS, hU, hUi, hUD, hUβ⟩ := exists_frame_position F F₀ B
  have hβF : β '' (OnePoint.some '' F.link.carrier) = OnePoint.some '' F₀.link.carrier := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, hcar _ _, (hβ j t).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, rfl⟩ := τ.surjective j
      obtain ⟨t, rfl⟩ := (hχ j).surjective t
      exact ⟨_, ⟨_, hcar j t, rfl⟩, hβ j t⟩
  refine ⟨β, hβF, ?_⟩
  rintro i F' I G E e h τ' γ ⟨Φ, e', ⟨hΦ, hΦ0, hΦ1, hΦI⟩, hproj, -⟩ hE
  obtain ⟨H, θ, φ, C₀, hH, hH0, hHu⟩ := isCarried_of_isProjectionOf Φ hΦ hproj
  obtain ⟨-, hθ, hφ, hH1⟩ := hHu 1 (right_mem_Icc.2 zero_le_one)
  have hF' : ∀ j t, H 1 (F.link j t) = F'.link (e' j) (φ 1 j t) := fun j t => by
    rw [← hΦ0, hH1, hΦ1]
  obtain ⟨ρ, hρ, hρi, hρe, hρoff, hρ1, hρ2, hρh⟩ := hE.exists_strip
  -- the strip in the square face of `F₀`
  obtain ⟨ρ', hρ', hρ'i, hρ'S, hin, hend⟩ := exists_strip_in_square hF₀ i
    ((θ 1).symm.onePointCongr.trans S) (σ := e'.symm.trans τ)
    (φ := fun j => χ (e'.symm j) ∘ invFun (φ 1 (e'.symm j)))
    (fun j => (hχ _).comp (hφ _).invFun) (fun j t => by
      obtain ⟨j, rfl⟩ := e'.surjective j
      have h1 : (θ 1).symm (F'.diagram (e' j) t) = F.diagram j (invFun (φ 1 j) t) := by
        rw [Homeomorph.symm_apply_eq, diagram_eq_vertProj F, ← hθ, hF', ← diagram_eq_vertProj,
          (hφ j).apply_invFun]
      refine (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => S x) h1).trans ?_
      rw [hS]
      simp)
    hρ hρi hρoff hρ1 hρ2
  obtain ⟨V, C₁, hV, hV0, hC₁, hVF, hV1⟩ :=
    exists_lowering hB0 (fun j t => hB _ (hcar j t)) hθ hF' hρ hρh
  have hU' : ∀ z ∈ unitSquare,
      ((θ 1).symm (ρ z) : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ U := by
    intro z hz hzU
    have hWi : OnePoint.infty ∈ S '' U := ⟨_, hUi, S.apply_symm_apply _⟩
    have hWoff : ∀ j t, (F₀.diagram j t : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ S '' U := by
      rintro j t ⟨u, hu, h⟩
      obtain ⟨j, rfl⟩ := τ.surjective j
      obtain ⟨t, rfl⟩ := (hχ j).surjective t
      rw [← hS] at h
      exact hUD j t (S.injective h ▸ hu)
    have hzW : (ρ' z : OnePoint (EuclideanSpace ℝ (Fin 2))) ∈ S '' U := ⟨_, hzU, hρ'S z hz⟩
    rcases lt_or_eq_of_le hz.1 with h | h
    · exact hF₀.notMem_of_isPreconnected (hU.image _ S.continuous.continuousOn) hWi hWoff
        (hin z hz h) hzW
    · obtain ⟨j, t, hjt⟩ := hF₀.exists_eq i (x := ρ' z) (by rw [(hend z hz h).1, h]) (hend z hz h).2
      exact hWoff j t (hjt ▸ hzW)
  -- the strip near the link of `F`
  obtain ⟨X, C₂, hX, hX0, hC₂, hXF, hX1⟩ := exists_strip_position hF₀ hβF
    (b := fun z => V 1 ((H 1).symm (overPoint (ρ z) h)))
    ((V 1).continuous.comp_continuousOn ((H 1).symm.continuous.comp_continuousOn
      ((continuous_overPoint continuous_id continuous_const).comp_continuousOn hρ)))
    hρ' hρ'i
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hV1 z hz
      obtain ⟨y, hy, hy'⟩ := hUβ _ h1 (by rw [h2]; exact hU' z hz)
      refine ⟨y, hy, OnePoint.coe_injective ?_⟩
      rw [← hy', h2]
      exact hρ'S z hz)
    hin hend
    (fun z hz h0 => by
      obtain ⟨d, θ', -, h1, -⟩ : ∃ d, ρ z ∈ F'.strand d := by
        rcases (abs_eq zero_le_one).1 h0 with h | h
        exacts [⟨_, (hρ2 z hz h).1⟩, ⟨_, (hρ1 z hz h).1⟩]
      obtain ⟨j, t, h2⟩ : ∃ j t, F'.diagram (e' j) (φ 1 j t) = ρ z := by
        obtain ⟨j, hj⟩ := e'.surjective (F'.comp d)
        obtain ⟨t, ht⟩ := (hφ j).surjective (F'.par d + if knotCode.2.out d = true then θ' else -θ')
        exact ⟨j, t, by rw [hj, ht, h1]⟩
      have h3 : H 1 (F.link j t) = overPoint (ρ z) h := by
        rw [hF']
        refine eq_of_vertProj_eq_of_height_eq ?_ ?_
        · rw [← diagram_eq_vertProj, h2, vertProj_overPoint]
        · rw [hρh _ _ (h2 ▸ mem_image_of_mem ρ hz), overPoint_two]
      rw [← h3, (H 1).symm_apply_apply, hVF 1 _ (hcar j t)]
      exact hcar j t)
  have hlev : ∀ t ∈ Icc (0 : ℝ) 1, (H t).symm '' {x | (x, t) ∈ I.carrier} = F.link.carrier := by
    intro t ht
    obtain ⟨-, -, h1, h2⟩ := hHu t ht
    rw [(H t).symm.image_eq_preimage_symm]
    ext x
    change (H t x, t) ∈ I.carrier ↔ _
    rw [hΦI t ht]
    constructor
    · intro hx
      obtain ⟨j, u, hx⟩ := mem_iUnion.1 hx
      obtain ⟨u, rfl⟩ := (h1 j).surjective u
      rw [← h2, hΦ0] at hx
      exact (H t).injective hx ▸ hcar j u
    · intro hx
      obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
      rw [← hΦ0, h2]
      exact mem_iUnion.2 ⟨j, mem_range_self _⟩
  have hVF' : ∀ u, V u '' F.link.carrier = F.link.carrier := fun u =>
    (image_congr (hVF u)).trans (image_id' _)
  have himg : ∀ (t : unitInterval) (s : Set (EuclideanSpace ℝ (Fin 3))),
      ((H t).onePointCongr.symm.trans (V t).onePointCongr).trans
        (β.trans (X t).onePointCongr) '' (OnePoint.some '' s) =
      (X t).onePointCongr '' (β '' (OnePoint.some '' (V t '' ((H t).symm '' s)))) := by
    intro t s
    rw [← onePointCongr_image (V t), ← onePointCongr_symm_image]
    simp only [image_image]
    rfl
  refine ⟨fun t => ((H t).onePointCongr.symm.trans (V t).onePointCongr).trans
    (β.trans (X t).onePointCongr), ?_, ?_, fun t => ?_, ?_⟩
  · exact ((isFamily_onePointCongr hH fun u hu x => (hHu u hu).1 x).symm.trans
      (isFamily_onePointCongr hV.continuousOn hC₁)).trans
      ((isFamily_const β).trans (isFamily_onePointCongr hX.continuousOn hC₂))
  · refine Homeomorph.ext fun x => ?_
    change (X 0).onePointCongr (β ((V 0).onePointCongr ((H 0).onePointCongr.symm x))) = β x
    rw [onePointCongr_apply_eq hX0, onePointCongr_apply_eq hV0,
      (Homeomorph.symm_apply_eq _).2 (onePointCongr_apply_eq hH0 x).symm]
  · refine (himg t _).trans ?_
    rw [hlev t t.2, hVF', hβF, onePointCongr_image, hXF]
  · have h1 : {x | x 2 = h ∧ vertProj x ∈ e '' stripShape fun q => γ q 0} =
        (fun z => overPoint (ρ z) h) '' unitSquare := by
      rw [← hρe]
      ext x
      constructor
      · rintro ⟨h1, z, hz, h2⟩
        refine ⟨z, hz, ?_⟩
        change overPoint (ρ z) h = x
        rw [← h1, h2, overPoint_vertProj]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨overPoint_two _ _, z, hz, (vertProj_overPoint _ _).symm⟩
    refine (himg 1 _).trans ?_
    have h2 : V 1 '' ((H 1).symm '' ((fun z => overPoint (ρ z) h) '' unitSquare)) =
        (fun z => V 1 ((H 1).symm (overPoint (ρ z) h))) '' unitSquare := by
      simp only [image_image]
    rw [Icc.coe_one, h1, h2, hX1]

end FurtherProofs.DiscPair

end
