import Canon.Lemmas.HigherFusion.Ribbon.Regions.Proper
import Canon.Lemmas.Topology.ClosedEndExtension
import Mathlib.Topology.LocalAtTarget

/-!
# Composites of framed maps are bundles over the 2-simplex

Three framed maps `f : D → M`, `g : M → N` and `h : D → N` of regions give three bundles over the
half-line, with the special fibres `M`, `N` and `N`.  They are the restrictions of a bundle over the
quadrant, with the fibre `N` over the corner, `M` over the rest of one side and `D` elsewhere, if
and only if `h` is the composite of `f` and `g`.  The quadrant is a neighbourhood of a vertex of the
2-simplex.

## Main definitions

* `HigherFusion.Region.TriangleSpace D M N`: the points of the total space.
* `HigherFusion.Region.IsTriangle f g h τ`: `τ` makes them a bundle over the quadrant with the
  retractions `f`, `g` and `h`.

## Main results

* `HigherFusion.Region.existsUnique_isTriangle_iff_eq_comp`: there is such a topology if and only if
  `h` is the composite, and then exactly one.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.Region

variable {P : ParameterSpace} {D M N : Region P}

/-- The points of the total space of a bundle over the quadrant `[0, ∞) × [0, ∞)` with the fibre `N`
over the corner `(0, 0)`, the fibre `M` over `(a, 0)` for `a > 0` and the fibre `D` over `(a, b)`
for `b > 0`. -/
def TriangleSpace (D M N : Region P) : Type :=
  N.space ⊕ (M.space × Ioi (0 : ℝ)) ⊕ (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ))

namespace TriangleSpace

/-- The points over the corner. -/
def corner (n : N.space) : TriangleSpace D M N := .inl n

/-- The points over the rest of the side. -/
def side (y : M.space × Ioi (0 : ℝ)) : TriangleSpace D M N := .inr (.inl y)

/-- The points over the rest of the quadrant. -/
def face (x : D.space × Ici (0 : ℝ) × Ioi (0 : ℝ)) : TriangleSpace D M N := .inr (.inr x)

/-- The points that do not lie over the corner. -/
def away (z : (M.space × Ioi (0 : ℝ)) ⊕ (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ))) :
    TriangleSpace D M N := .inr z

/-- The projection to the parameters and the quadrant. -/
def base : TriangleSpace D M N → P.Point × ℝ × ℝ :=
  Sum.elim (fun n => (n.1.2, 0, 0))
    (Sum.elim (fun y => (y.1.1.2, y.2, 0)) fun x => (x.1.1.2, x.2.1, x.2.2))

/-- The neighbourhood of the points over the side. -/
def sideNeighbourhood (N : Region P) (f : Map D M) : Set (TriangleSpace D M N) :=
  {z | Sum.elim (fun _ => False) (Sum.elim (fun _ => True) fun x => x.1.1 ∈ f.U ∧ 0 < x.2.1.1) z}

/-- The neighbourhood of the points over the corner. -/
def cornerNeighbourhood (g : Map M N) (h : Map D N) : Set (TriangleSpace D M N) :=
  {z | Sum.elim (fun _ => True) (Sum.elim (fun y => y.1.1 ∈ g.U) fun x => x.1.1 ∈ h.U) z}

/-- The retraction of the neighbourhood of the points over the side to the fibre `M`. -/
def sideRetraction (N : Region P) (f : Map D M) : TriangleSpace D M N → P.Space :=
  Sum.elim (fun n => n.1) (Sum.elim (fun y => y.1.1) fun x => f.toTarget x.1.1)

/-- The retraction of the neighbourhood of the points over the corner to the fibre `N`. -/
def cornerRetraction (g : Map M N) (h : Map D N) : TriangleSpace D M N → P.Space :=
  Sum.elim (fun n => n.1) (Sum.elim (fun y => g.toTarget y.1.1) fun x => h.toTarget x.1.1)

/-- The retraction and the projection of the neighbourhood of the points over the side. -/
def sideMap (N : Region P) (f : Map D M) (z : sideNeighbourhood N f) :
    M.space × {p : ℝ × ℝ // 0 < p.1} :=
  (⟨sideRetraction N f z, match z with
    | ⟨.inr (.inl y), _⟩ => y.1.2
    | ⟨.inr (.inr _), hz⟩ => f.isFramedMap.mapsTo _ hz.1⟩, ⟨(base z.1).2, match z with
    | ⟨.inr (.inl y), _⟩ => y.2.2
    | ⟨.inr (.inr _), hz⟩ => hz.2⟩)

/-- The retraction and the projection of the neighbourhood of the points over the corner. -/
def cornerMap (g : Map M N) (h : Map D N) (z : cornerNeighbourhood g h) : N.space × ℝ × ℝ :=
  (⟨cornerRetraction g h z, match z with
    | ⟨.inl n, _⟩ => n.2
    | ⟨.inr (.inl _), hz⟩ => g.isFramedMap.mapsTo _ hz
    | ⟨.inr (.inr _), hz⟩ => h.isFramedMap.mapsTo _ hz⟩, (base z.1).2)

end TriangleSpace

open TriangleSpace

/-- The topology `τ` makes the three kinds of points the total space of a framed bundle over the
quadrant with the retractions `f`, `g` and `h`: the points over the corner are a closed subspace,
the points over the rest of the side a subspace and the others an open one, the projection is
continuous, and the neighbourhoods of the points over the side and over the corner are open and map
properly by the retractions and the projection.  The frames of the three retractions multiply. -/
structure IsTriangle (f : Map D M) (g : Map M N) (h : Map D N)
    (τ : TopologicalSpace (TriangleSpace D M N)) : Prop where
  isClosedEmbedding_corner : IsClosedEmbedding (corner : _ → TriangleSpace D M N)
  isEmbedding_side : IsEmbedding (side : _ → TriangleSpace D M N)
  isOpenEmbedding_face : IsOpenEmbedding (face : _ → TriangleSpace D M N)
  continuous_base : Continuous (base : TriangleSpace D M N → _)
  isOpen_sideNeighbourhood : IsOpen (sideNeighbourhood N f)
  isProperMap_sideMap : IsProperMap (sideMap N f)
  isOpen_cornerNeighbourhood : IsOpen (cornerNeighbourhood g h)
  isProperMap_cornerMap : IsProperMap (cornerMap g h)
  frame_mul : ∀ x ∈ Map.compSet f g, ∀ t, h.frame x t = g.frame (f.toTarget x) t * f.frame x t

variable {f : Map D M} {g : Map M N} {h : Map D N}

/-- A positive number that tends to zero. -/
theorem exists_ultrafilter_tendsto_zero :
    ∃ 𝒱 : Ultrafilter (Ioi (0 : ℝ)), Tendsto Subtype.val (𝒱 : Filter (Ioi (0 : ℝ))) (𝓝 0) := by
  have : (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝 0)).NeBot :=
    mem_closure_iff_comap_neBot.1 (by simp)
  exact ⟨.of _, tendsto_iff_comap.2 (Ultrafilter.of_le _)⟩

/-- In a bundle over the quadrant the points over `(1, b)` tend to points over the side. -/
theorem IsTriangle.toTarget_eq {τ : TopologicalSpace (TriangleSpace D M N)}
    (H : IsTriangle f g h τ) {x : P.Space} (hx : x ∈ h.U) :
    x ∈ Map.compSet f g ∧ g.toTarget (f.toTarget x) = h.toTarget x := by
  have := P.t2Space
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_tendsto_zero
  have hxD := h.subset hx
  let φ : Ioi (0 : ℝ) → TriangleSpace D M N := fun b =>
    face (⟨x, hxD⟩, ⟨1, mem_Ici.2 zero_le_one⟩, b)
  let φ' : Ioi (0 : ℝ) → cornerNeighbourhood g h := fun b => ⟨φ b, hx⟩
  obtain ⟨⟨z, hz⟩, hzb, hz𝒱⟩ := (isProperMap_iff_ultrafilter.1 H.isProperMap_cornerMap).2
    (𝒰 := 𝒱.map φ') (y := (⟨h.toTarget x, h.isFramedMap.mapsTo x hx⟩, 1, 0))
    (tendsto_map'_iff.2 (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h𝒱)))
  have hφ : Tendsto φ 𝒱 (𝓝 z) := (continuous_subtype_val.tendsto _).comp hz𝒱
  rcases z with n | y | x'
  · exact absurd (congrArg (·.2.1) hzb) zero_ne_one
  · have hxf : x ∈ f.U := by
      obtain ⟨b, hb⟩ := (hφ.eventually (H.isOpen_sideNeighbourhood.mem_nhds
        (x := side y) trivial)).exists
      exact hb.1
    have hxy : f.toTarget x = y.1 := by
      let φ'' : Ioi (0 : ℝ) → sideNeighbourhood N f := fun b => ⟨φ b, hxf, one_pos⟩
      have h₁ : Tendsto φ'' 𝒱 (𝓝 ⟨side y, trivial⟩) := tendsto_subtype_rng.2 hφ
      have h₂ := (continuous_subtype_val.comp' (continuous_fst.comp'
        H.isProperMap_sideMap.continuous)).continuousAt.tendsto.comp h₁
      exact tendsto_nhds_unique tendsto_const_nhds h₂
    exact ⟨⟨hxf, hxy ▸ hz⟩, hxy ▸ congrArg (fun p => (p.1 : P.Space)) hzb⟩
  · exact absurd (congrArg (·.2.2) hzb) (ne_of_gt x'.2.2.2)

/-- In a bundle over the quadrant the retraction to the corner is defined on the composites. -/
theorem IsTriangle.mem_of_mem_compSet {τ : TopologicalSpace (TriangleSpace D M N)}
    (H : IsTriangle f g h τ) {x : P.Space} (hx : x ∈ Map.compSet f g) : x ∈ h.U := by
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_tendsto_zero
  have hxD := f.subset hx.1
  let φ : Ioi (0 : ℝ) → TriangleSpace D M N := fun b =>
    face (⟨x, hxD⟩, ⟨1, mem_Ici.2 zero_le_one⟩, b)
  let φ' : Ioi (0 : ℝ) → sideNeighbourhood N f := fun b => ⟨φ b, hx.1, one_pos⟩
  obtain ⟨⟨z, hz⟩, hzb, hz𝒱⟩ := (isProperMap_iff_ultrafilter.1 H.isProperMap_sideMap).2
    (𝒰 := 𝒱.map φ') (y := (⟨f.toTarget x, f.isFramedMap.mapsTo x hx.1⟩, ⟨(1, 0), one_pos⟩))
    (tendsto_map'_iff.2 (tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.2
      (tendsto_const_nhds.prodMk_nhds h𝒱))))
  have hφ : Tendsto φ 𝒱 (𝓝 z) := (continuous_subtype_val.tendsto _).comp hz𝒱
  rcases z with n | y | x'
  · exact hz.elim
  · have hy : (y.1 : P.Space) = f.toTarget x := congrArg (fun p => (p.1 : P.Space)) hzb
    obtain ⟨b, hb⟩ := (hφ.eventually (H.isOpen_cornerNeighbourhood.mem_nhds
      (x := side y) (hy ▸ hx.2 : (y.1 : P.Space) ∈ g.U))).exists
    exact hb
  · exact absurd (congrArg (·.2.1.2) hzb) (ne_of_gt x'.2.2.2)

/-- In a bundle over the quadrant the retraction to the corner is the composite. -/
theorem IsTriangle.eq_comp {τ : TopologicalSpace (TriangleSpace D M N)}
    (H : IsTriangle f g h τ) : h = f.comp g := by
  refine Map.ext_of_mem (Set.ext fun x => ⟨fun hx => (H.toTarget_eq hx).1, H.mem_of_mem_compSet⟩)
    (fun x hx => ?_) fun x hx t => ?_
  · have h := H.toTarget_eq hx
    exact (congrArg Prod.fst h.2).symm.trans (Map.comp_ψ f g h.1).symm
  · have h := (H.toTarget_eq hx).1
    exact (H.frame_mul x h t).trans (Map.comp_frame f g h t).symm

/-- The points over the side and over the rest of the quadrant are the total space of a bundle. -/
theorem existsUnique_isClosedEnd_side [LocallyCompactSpace M.space] (N : Region P) (f : Map D M)
    (hD : ∀ s : P.Point, ∃ V ∈ 𝓝 s, ∃ B : Set (Fin 3 → ℝ), IsCompact B ∧
      ∀ x ∈ D.space, x.2 ∈ V → x.1 ∈ B) (hbox : D.box = univ) :
    ∃! τ : TopologicalSpace ((M.space × Ioi (0 : ℝ)) ⊕ (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ))),
      IsClosedEnd Sum.inl Sum.inr (away ⁻¹' sideNeighbourhood N f)
        (fun z => sideMap N f ⟨away z, z.2⟩) τ := by
  have := P.t2Space
  have hc : Continuous fun x : f.U => (⟨f.toTarget x, f.isFramedMap.mapsTo x x.2⟩ : M.space) :=
    (f.isProperMap_toTarget hD hbox).continuous
  let A : Set (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ)) :=
    Sum.inr ⁻¹' (away ⁻¹' sideNeighbourhood N f)
  let e : A → f.U := fun z => ⟨z.1.1, z.2.1⟩
  have he : Continuous e := by fun_prop
  refine existsUnique_isClosedEnd Sum.inr_injective isCompl_range_inl_range_inr ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨y, rfl⟩
    trivial
  · exact (f.isOpen_setOf_mem.preimage continuous_fst).inter (isOpen_lt continuous_const
      (continuous_subtype_val.comp' (continuous_fst.comp' continuous_snd)))
  · refine Function.LeftInverse.isClosedEmbedding
      (f := fun z : M.space × {p : ℝ × ℝ // 0 < p.1} => (z.1, (⟨z.2.1.1, z.2.2⟩ : Ioi (0 : ℝ))))
      (fun _ => rfl) (by fun_prop) ?_
    exact continuous_fst.prodMk (((continuous_subtype_val.comp' continuous_snd).prodMk
      continuous_const).subtype_mk _)
  · exact (hc.comp' he).prodMk (by fun_prop)
  · exact fun y x h => ne_of_gt x.1.2.2.2 (congrArg (·.2.1.2) h)
  · rintro 𝒰 ⟨y, ⟨α, β⟩, hα⟩ hb h𝒰
    obtain ⟨x, hx, hx𝒰⟩ := (isProperMap_iff_ultrafilter.1 (f.isProperMap_toTarget hD hbox)).2
      (𝒰 := 𝒰.map e) (y := y) (tendsto_map'_iff.2 ((continuous_fst.tendsto _).comp h𝒰))
    have hαβ := ((continuous_subtype_val.comp' continuous_snd).tendsto _).comp h𝒰
    have hβ : 0 < β := lt_of_le_of_ne (ge_of_tendsto' ((continuous_snd.tendsto _).comp hαβ)
      fun z => le_of_lt z.1.2.2.2) fun h => hb (y, ⟨α, hα⟩) (by subst h; rfl)
    have hx𝒰' : Tendsto e 𝒰 (𝓝 x) := hx𝒰
    refine ⟨⟨(⟨x, f.subset x.2⟩, ⟨α, le_of_lt hα⟩, ⟨β, hβ⟩), x.2, hα⟩, Prod.ext hx rfl, ?_⟩
    have h₁ : Tendsto (fun z : A => z.1.2.1) 𝒰 (𝓝 ⟨α, le_of_lt hα⟩) :=
      tendsto_subtype_rng.2 ((continuous_fst.tendsto _).comp hαβ)
    have h₂ : Tendsto (fun z : A => z.1.2.2) 𝒰 (𝓝 ⟨β, hβ⟩) :=
      tendsto_subtype_rng.2 ((continuous_snd.tendsto _).comp hαβ)
    have h₀ : Tendsto (fun z : A => z.1.1) 𝒰 (𝓝 ⟨x, f.subset x.2⟩) :=
      tendsto_subtype_rng.2 ((continuous_subtype_val.tendsto x).comp hx𝒰')
    exact tendsto_id'.1 (tendsto_subtype_rng.2 (h₀.prodMk_nhds (h₁.prodMk_nhds h₂)))

/-- Near the side the retraction to the corner is defined where the retraction to the side ends in
the open part of `g`. -/
theorem mem_cornerNeighbourhood_iff (z : sideNeighbourhood N f) :
    z.1 ∈ cornerNeighbourhood g (f.comp g) ↔ ((sideMap N f z).1 : P.Space) ∈ g.U := by
  obtain ⟨n | y | x, hz⟩ := z
  exacts [hz.elim, Iff.rfl, and_iff_right hz.1]

/-- Near the side the retraction to the corner is the composite of the retraction to the side and
`g`. -/
theorem cornerRetraction_eq (z : sideNeighbourhood N f)
    (hz : z.1 ∈ cornerNeighbourhood g (f.comp g)) :
    cornerRetraction g (f.comp g) z = g.toTarget (sideMap N f z).1 := by
  obtain ⟨n | y | x, hz'⟩ := z
  exacts [hz'.elim, rfl, Prod.ext (Map.comp_ψ f g hz) rfl]

/-- The points over the corner are a closed end of the others. -/
theorem existsUnique_isClosedEnd_corner [LocallyCompactSpace M.space] [LocallyCompactSpace N.space]
    (f : Map D M) (g : Map M N)
    (hD : ∀ s : P.Point, ∃ V ∈ 𝓝 s, ∃ B : Set (Fin 3 → ℝ), IsCompact B ∧
      ∀ x ∈ D.space, x.2 ∈ V → x.1 ∈ B) (hDbox : D.box = univ)
    (hM : ∀ s : P.Point, ∃ V ∈ 𝓝 s, ∃ B : Set (Fin 3 → ℝ), IsCompact B ∧
      ∀ x ∈ M.space, x.2 ∈ V → x.1 ∈ B) (hMbox : M.box = univ)
    {τ : TopologicalSpace ((M.space × Ioi (0 : ℝ)) ⊕ (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ)))}
    (H : IsClosedEnd Sum.inl Sum.inr (away ⁻¹' sideNeighbourhood N f)
      (fun z => sideMap N f ⟨away z, z.2⟩) τ) :
    ∃! τ', IsClosedEnd (corner : _ → TriangleSpace D M N) away (cornerNeighbourhood g (f.comp g))
      (cornerMap g (f.comp g)) τ' := by
  have := P.t2Space
  let A : Set ((M.space × Ioi (0 : ℝ)) ⊕ (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ))) :=
    away ⁻¹' cornerNeighbourhood g (f.comp g)
  have hA : IsOpen A := by
    have h₁ := H.isOpen.isOpenMap_subtype_val _ (g.isOpen_setOf_mem.preimage
      (continuous_fst.comp' H.isProperMap.continuous))
    have h₂ := H.isOpenEmbedding.isOpenMap _ ((f.comp g).isOpen_setOf_mem.preimage continuous_fst)
    refine Eq.mpr (congrArg IsOpen (Set.ext fun z => ⟨fun hz => ?_, ?_⟩)) (h₁.union h₂)
    · rcases z with y | x
      exacts [Or.inl ⟨⟨.inl y, trivial⟩, hz, rfl⟩, Or.inr ⟨x, hz, rfl⟩]
    · rintro (⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [(mem_cornerNeighbourhood_iff (f := f) ⟨away z.1, z.2⟩).2 hz, hx]
  let F : A → N.space × ℝ × ℝ := fun z => cornerMap g (f.comp g) ⟨away z, z.2⟩
  let A₁ : Set (away ⁻¹' sideNeighbourhood N f) := Subtype.val ⁻¹' A
  let A₂ : Set (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ)) := Sum.inr ⁻¹' A
  let k₁ : A₁ → A := A.restrictPreimage Subtype.val
  let k₂ : A₂ → A := A.restrictPreimage Sum.inr
  have hk₁ : IsOpenEmbedding k₁ :=
    A.restrictPreimage_isOpenEmbedding H.isOpen.isOpenEmbedding_subtypeVal
  have hk₂ : IsOpenEmbedding k₂ := Set.restrictPreimage_isOpenEmbedding A H.isOpenEmbedding
  let e₁ : A₁ → g.U := fun z => ⟨(sideMap N f ⟨away z.1.1, z.1.2⟩).1,
    (mem_cornerNeighbourhood_iff _).1 z.2⟩
  let e₂ : A₂ → (f.comp g).U := fun z => ⟨z.1.1, z.2⟩
  have he₁ : Continuous e₁ := (continuous_subtype_val.comp' (continuous_fst.comp'
    (H.isProperMap.continuous.comp' continuous_subtype_val))).subtype_mk _
  have he₂ : Continuous e₂ := by fun_prop
  have hF₁ : F ∘ k₁ = fun z => (⟨g.toTarget (e₁ z), g.isFramedMap.mapsTo _ (e₁ z).2⟩,
      ((sideMap N f ⟨away z.1.1, z.1.2⟩).2 : ℝ × ℝ)) :=
    funext fun z => Prod.ext (Subtype.ext (cornerRetraction_eq ⟨away z.1.1, z.1.2⟩ z.2)) rfl
  have hg := g.isProperMap_toTarget hM hMbox
  have hh := (f.comp g).isProperMap_toTarget hD hDbox
  refine existsUnique_isClosedEnd (j := away) Sum.inr_injective isCompl_range_inl_range_inr ?_ hA
    ?_ ?_ ?_ ?_
  · rintro _ ⟨y, rfl⟩
    trivial
  · exact Function.LeftInverse.isClosedEmbedding (f := fun z : N.space × ℝ × ℝ => z.1)
      (fun _ => rfl) continuous_fst (by exact continuous_id.prodMk continuous_const)
  · refine continuous_iff_continuousAt.2 ?_
    rintro ⟨y | x, hz⟩
    · refine (hk₁.continuousAt_iff (x := ⟨⟨.inl y, trivial⟩, hz⟩)).1 (Continuous.continuousAt
        (hF₁ ▸ (hg.continuous.comp' he₁).prodMk ?_))
      exact continuous_subtype_val.comp' (continuous_snd.comp'
        (H.isProperMap.continuous.comp' continuous_subtype_val))
    · refine (hk₂.continuousAt_iff (x := ⟨x, hz⟩)).1 (Continuous.continuousAt ?_)
      exact (hh.continuous.comp' he₂).prodMk (show Continuous fun z : A₂ =>
        ((z.1.2.1 : ℝ), (z.1.2.2 : ℝ)) by fun_prop)
  · rintro n ⟨y | x, hz⟩ h
    · exact ne_of_gt y.2.2 (congrArg (·.2.1) h)
    · exact ne_of_gt x.2.2.2 (congrArg (·.2.2) h)
  · rintro 𝒰 ⟨n, α, β⟩ hb h𝒰
    replace h𝒰 : Tendsto F 𝒰 (𝓝 (n, α, β)) := h𝒰
    have hα : Tendsto (fun z => (F z).2.1) 𝒰 (𝓝 α) :=
      ((continuous_fst.comp' continuous_snd).tendsto _).comp h𝒰
    have hβ : Tendsto (fun z => (F z).2.2) 𝒰 (𝓝 β) :=
      ((continuous_snd.comp' continuous_snd).tendsto _).comp h𝒰
    have hα₀ : 0 ≤ α := ge_of_tendsto' hα fun ⟨z, _⟩ => by
      rcases z with y | x
      exacts [le_of_lt y.2.2, x.2.1.2]
    have hβ₀ : 0 ≤ β := ge_of_tendsto' hβ fun ⟨z, _⟩ => by
      rcases z with y | x
      exacts [le_rfl, le_of_lt x.2.2.2]
    have hmap : ∀ {B : Type _} {k : B → A} (hk : Function.Injective k) (hr : range k ∈ 𝒰),
        Filter.map k (𝒰.comap hk hr) = 𝒰 := fun hk hr => by
      rw [Ultrafilter.coe_comap]
      exact map_comap_of_mem hr
    rcases hα₀.eq_or_lt with rfl | hα₀
    · replace hβ₀ : 0 < β := lt_of_le_of_ne hβ₀ fun h => hb n (by subst h; rfl)
      have hr : range k₂ ∈ 𝒰 := by
        filter_upwards [hβ.eventually (lt_mem_nhds hβ₀)] with ⟨z, hzA⟩ hz
        rcases z with y | x
        exacts [absurd hz (lt_irrefl (0 : ℝ)), ⟨⟨x, hzA⟩, rfl⟩]
      have h𝒱 := hmap hk₂.injective hr
      rw [← h𝒱, tendsto_map'_iff] at hα hβ h𝒰
      obtain ⟨x, hx, hx𝒱⟩ := (isProperMap_iff_ultrafilter.1 hh).2
        (𝒰 := (𝒰.comap hk₂.injective hr).map e₂) (y := n) ((continuous_fst.tendsto _).comp h𝒰)
      have hx𝒱' : Tendsto e₂ (𝒰.comap hk₂.injective hr) (𝓝 x) := hx𝒱
      have h₀ : Tendsto (fun z : A₂ => z.1.1) (𝒰.comap hk₂.injective hr)
          (𝓝 ⟨x, (f.comp g).subset x.2⟩) :=
        tendsto_subtype_rng.2 ((continuous_subtype_val.tendsto x).comp hx𝒱')
      have h₁ : Tendsto (fun z : A₂ => z.1.2.1) (𝒰.comap hk₂.injective hr)
          (𝓝 ⟨0, le_refl (0 : ℝ)⟩) := tendsto_subtype_rng.2 hα
      have h₂ : Tendsto (fun z : A₂ => z.1.2.2) (𝒰.comap hk₂.injective hr) (𝓝 ⟨β, hβ₀⟩) :=
        tendsto_subtype_rng.2 hβ
      refine ⟨k₂ ⟨(⟨x, (f.comp g).subset x.2⟩, ⟨0, le_refl (0 : ℝ)⟩, ⟨β, hβ₀⟩), x.2⟩,
        Prod.ext hx rfl, h𝒱.symm.trans_le (tendsto_subtype_rng.2 ?_)⟩
      exact (H.isOpenEmbedding.continuous.tendsto _).comp (h₀.prodMk_nhds (h₁.prodMk_nhds h₂))
    · have hr : range k₁ ∈ 𝒰 := by
        filter_upwards [hα.eventually (lt_mem_nhds hα₀)] with ⟨z, hzA⟩ hz
        rcases z with y | x
        exacts [⟨⟨⟨.inl y, trivial⟩, hzA⟩, rfl⟩, ⟨⟨⟨.inr x, hzA.1, hz⟩, hzA⟩, rfl⟩]
      have h𝒱 := hmap hk₁.injective hr
      rw [← h𝒱, tendsto_map'_iff, hF₁] at h𝒰
      obtain ⟨y, hy, hy𝒱⟩ := (isProperMap_iff_ultrafilter.1 hg).2
        (𝒰 := (𝒰.comap hk₁.injective hr).map e₁) (y := n) ((continuous_fst.tendsto _).comp h𝒰)
      have hy𝒱' : Tendsto e₁ (𝒰.comap hk₁.injective hr) (𝓝 y) := hy𝒱
      obtain ⟨z, hz, hz𝒱⟩ := (isProperMap_iff_ultrafilter.1 H.isProperMap).2
        (𝒰 := (𝒰.comap hk₁.injective hr).map Subtype.val)
        (y := (⟨y, g.subset y.2⟩, ⟨(α, β), hα₀⟩)) (tendsto_map'_iff.2 (Tendsto.prodMk_nhds
          (tendsto_subtype_rng.2 ((continuous_subtype_val.tendsto y).comp hy𝒱'))
          (tendsto_subtype_rng.2 ((continuous_snd.tendsto _).comp h𝒰))))
      have hzy : ((sideMap N f ⟨away z, z.2⟩).1 : P.Space) = y :=
        congrArg (fun w => (w.1 : P.Space)) hz
      have hzA : z.1 ∈ A := (mem_cornerNeighbourhood_iff (f := f) ⟨away z.1, z.2⟩).2
        (hzy ▸ y.2)
      refine ⟨k₁ ⟨z, hzA⟩, (congrFun hF₁ ⟨z, hzA⟩).trans (Prod.ext ?_ ?_),
        h𝒱.symm.trans_le (tendsto_subtype_rng.2 ((continuous_subtype_val.tendsto z).comp hz𝒱))⟩
      · exact (Subtype.ext (congrArg g.toTarget hzy)).trans hy
      · exact congrArg (fun w => (w.2 : ℝ × ℝ)) hz

/-- Properness near the side may be seen in the subspace of the points away from the corner. -/
theorem isProperMap_sideMap_iff
    {τ : TopologicalSpace ((M.space × Ioi (0 : ℝ)) ⊕ (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ)))}
    {τ' : TopologicalSpace (TriangleSpace D M N)}
    (h : IsOpenEmbedding (away : _ → TriangleSpace D M N)) :
    IsProperMap (fun z : away ⁻¹' sideNeighbourhood N f => sideMap N f ⟨away z, z.2⟩) ↔
      IsProperMap (sideMap N f) := by
  let e := ((sideNeighbourhood N f).restrictPreimage_isOpenEmbedding
    h).isEmbedding.toHomeomorphOfSurjective (by
      rintro ⟨n | z, hz⟩
      exacts [hz.elim, ⟨⟨z, hz⟩, rfl⟩])
  refine ⟨fun H => Eq.mpr (congrArg IsProperMap (funext fun z => ?_))
    (H.comp e.symm.isProperMap), fun H => H.comp e.isProperMap⟩
  exact congrArg (sideMap N f) (e.apply_symm_apply z).symm

/-- The two ends glue to a bundle over the quadrant. -/
theorem isTriangle_of_isClosedEnd
    {τ : TopologicalSpace ((M.space × Ioi (0 : ℝ)) ⊕ (D.space × Ici (0 : ℝ) × Ioi (0 : ℝ)))}
    (H : IsClosedEnd Sum.inl Sum.inr (away ⁻¹' sideNeighbourhood N f)
      (fun z => sideMap N f ⟨away z, z.2⟩) τ) {τ' : TopologicalSpace (TriangleSpace D M N)}
    (H' : IsClosedEnd (corner : _ → TriangleSpace D M N) away (cornerNeighbourhood g (f.comp g))
      (cornerMap g (f.comp g)) τ') : IsTriangle f g (f.comp g) τ' := by
  have hS : IsOpen (sideNeighbourhood N f) := by
    refine Eq.mpr (congrArg IsOpen (Set.ext fun z => ⟨fun hz => ?_, ?_⟩))
      (H'.isOpenEmbedding.isOpenMap _ H.isOpen)
    · rcases z with n | z
      exacts [hz.elim, ⟨z, hz, rfl⟩]
    · rintro ⟨z, hz, rfl⟩
      exact hz
  have hSm := (isProperMap_sideMap_iff H'.isOpenEmbedding).1 H.isProperMap
  refine ⟨H'.isClosedEmbedding,
    H'.isOpenEmbedding.isEmbedding.comp H.isClosedEmbedding.isEmbedding,
    H'.isOpenEmbedding.comp H.isOpenEmbedding, continuous_iff_continuousAt.2 ?_, hS, hSm,
    H'.isOpen, H'.isProperMap, fun x hx t => Map.comp_frame f g hx t⟩
  have hb₁ : ContinuousOn base (sideNeighbourhood N f) := by
    refine continuousOn_iff_continuous_domRestrict.2 (Eq.mpr (congrArg Continuous (funext ?_))
      ((continuous_snd.comp' (continuous_subtype_val.comp' (continuous_fst.comp'
        hSm.continuous))).prodMk (continuous_subtype_val.comp' (continuous_snd.comp'
          hSm.continuous))))
    rintro ⟨n | y | x, hz⟩
    exacts [hz.elim, rfl, rfl]
  have hb₂ : ContinuousOn base (cornerNeighbourhood g (f.comp g)) := by
    refine continuousOn_iff_continuous_domRestrict.2 (Eq.mpr (congrArg Continuous (funext ?_))
      ((continuous_snd.comp' (continuous_subtype_val.comp' (continuous_fst.comp'
        H'.isProperMap.continuous))).prodMk (continuous_snd.comp' H'.isProperMap.continuous)))
    rintro ⟨n | y | x, hz⟩
    exacts [rfl, rfl, rfl]
  rintro (n | y | x)
  · exact hb₂.continuousAt (H'.isOpen.mem_nhds trivial)
  · exact hb₁.continuousAt (hS.mem_nhds trivial)
  · exact ((H'.isOpenEmbedding.comp H.isOpenEmbedding).continuousAt_iff (x := x)).1
      (Continuous.continuousAt (f := fun x : D.space × Ici (0 : ℝ) × Ioi (0 : ℝ) =>
        (x.1.1.2, (x.2.1 : ℝ), (x.2.2 : ℝ))) (by fun_prop))

/-- In a bundle over the quadrant the points away from the corner are an open subspace. -/
theorem IsTriangle.isOpenEmbedding_away {τ : TopologicalSpace (TriangleSpace D M N)}
    (H : IsTriangle f g h τ) :
    @IsOpenEmbedding _ _ (τ.induced away) τ (away : _ → TriangleSpace D M N) := by
  let := τ.induced (away : _ → TriangleSpace D M N)
  refine ⟨⟨⟨rfl⟩, Sum.inr_injective⟩, ?_⟩
  have h : range (away : _ → TriangleSpace D M N) = (range corner)ᶜ :=
    isCompl_range_inl_range_inr.symm.eq_compl
  exact h ▸ H.isClosedEmbedding_corner.isClosed_range.isOpen_compl

/-- In a bundle over the quadrant the points away from the corner are the total space of a bundle
over the half-line. -/
theorem IsTriangle.isClosedEnd_side {τ : TopologicalSpace (TriangleSpace D M N)}
    (H : IsTriangle f g h τ) :
    IsClosedEnd Sum.inl Sum.inr (away ⁻¹' sideNeighbourhood N f)
      (fun z => sideMap N f ⟨away z, z.2⟩) (τ.induced away) := by
  let := τ.induced (away : _ → TriangleSpace D M N)
  have ha := H.isOpenEmbedding_away
  have hr : IsOpenEmbedding Sum.inr := .of_comp _ ha H.isOpenEmbedding_face
  refine ⟨⟨.of_comp (continuous_induced_rng.2 H.isEmbedding_side.continuous) ha.continuous
    H.isEmbedding_side, ?_⟩, hr, H.isOpen_sideNeighbourhood.preimage ha.continuous,
    (isProperMap_sideMap_iff ha).2 H.isProperMap_sideMap⟩
  rw [isCompl_range_inl_range_inr.eq_compl]
  exact hr.isOpen_range.isClosed_compl

/-- **Composites of framed maps are bundles over the 2-simplex.**  Three framed maps are the
retractions of a framed bundle over the quadrant if and only if the third is the composite of the
others, and the total space of this bundle is unique. -/
theorem existsUnique_isTriangle_iff_eq_comp [LocallyCompactSpace M.space]
    [LocallyCompactSpace N.space] (f : Map D M) (g : Map M N) (h : Map D N)
    (hD : ∀ s : P.Point, ∃ V ∈ 𝓝 s, ∃ B : Set (Fin 3 → ℝ), IsCompact B ∧
      ∀ x ∈ D.space, x.2 ∈ V → x.1 ∈ B) (hDbox : D.box = univ)
    (hM : ∀ s : P.Point, ∃ V ∈ 𝓝 s, ∃ B : Set (Fin 3 → ℝ), IsCompact B ∧
      ∀ x ∈ M.space, x.2 ∈ V → x.1 ∈ B) (hMbox : M.box = univ) :
    (∃! τ, IsTriangle f g h τ) ↔ h = f.comp g := by
  refine ⟨fun ⟨_, H, _⟩ => H.eq_comp, ?_⟩
  rintro rfl
  obtain ⟨σ, Hσ, hσ⟩ := existsUnique_isClosedEnd_side N f hD hDbox
  obtain ⟨τ, Hτ, hτ⟩ := existsUnique_isClosedEnd_corner f g hD hDbox hM hMbox Hσ
  refine ⟨τ, isTriangle_of_isClosedEnd Hσ Hτ, fun τ' H => hτ τ' ?_⟩
  obtain rfl := hσ _ H.isClosedEnd_side
  let := τ'.induced (away : _ → TriangleSpace D M N)
  exact ⟨H.isClosedEmbedding_corner, H.isOpenEmbedding_away, H.isOpen_cornerNeighbourhood,
    H.isProperMap_cornerMap⟩

end HigherFusion.Region

end
