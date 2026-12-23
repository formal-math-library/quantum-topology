/-
Which ribbon graphs given by curves and squares are figures in a closed three-manifold.
-/
import Canon.Bridge.Proofs.CGP.State.CoresExtend
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Picture

/-!
# Ribbon graphs with and without free ends

A `Canon.EmbeddedRibbonGraph` is given by framed circles, framed arcs and squares, and ends of arcs
may be free.  A `RibbonGraphB.InManifold` is a closed figure in an oriented three-manifold.  In a
closed oriented three-manifold a graph of the first kind is the picture of one of the second kind
exactly when it has no free ends, and every one of the second kind arises in this way.  Graphs with
free ends are those of bordisms, and `CGP.exists_isReading` compares them with `CGP.CobordismGraph`.

## Main results

* `Canon.EmbeddedRibbonGraph.numEnds_eq_zero_of_eq`: the subsets covered by the strands and by the
  coupons tell whether there are free ends.
* `Published2.Links.RibbonGraph.exists_hasPicture_ofGraph_iff`,
  `Published2.Links.RibbonGraph.exists_ofGraph_hasPicture`: the two notions agree on graphs without
  free ends.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.EmbeddedRibbonGraph

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T G : EmbeddedRibbonGraph κ Coupon I M}

/-- **Free ends are seen on the points.**  A ribbon graph whose strands and whose coupons cover the
same points as those of a graph without free ends has no free ends. -/
theorem numEnds_eq_zero_of_eq (hT : T.numEnds = 0)
    (hs : ⋃ e, G.curve e '' G.domain e = ⋃ e, T.curve e '' T.domain e)
    (hc : ⋃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1 = ⋃ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1) :
    G.numEnds = 0 := by
  refine (Nat.eq_zero_or_pos _).resolve_right fun h => ?_
  obtain ⟨⟨i, b⟩, hib⟩ := G.endpoint.surjective (.inr ⟨0, h⟩)
  have hb : ((b : ℕ) : ℝ) = 0 ∨ ((b : ℕ) : ℝ) = 1 := by fin_cases b <;> simp
  have hbG : ((b : ℕ) : ℝ) ∈ G.domain (.inr i) := by
    change _ ∈ Icc (0 : ℝ) 1
    rcases hb with hb | hb <;> simp [hb]
  have hoff := G.end_notMem_coupon i b _ hib
  have hoffT : ∀ c, G.curve (.inr i) b ∉ T.coupon c '' Icc (0 : ℝ × ℝ) 1 := fun c hx => by
    obtain ⟨c', hx'⟩ := mem_iUnion.1 (hc.symm ▸ mem_iUnion.2 ⟨c, hx⟩ :
      G.curve (.inr i) b ∈ ⋃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1)
    exact hoff c' hx'
  -- the strand of `T` through the free end, inside its parameters
  obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 (hs ▸ mem_iUnion.2 ⟨.inr i, _, hbG, rfl⟩ :
    G.curve (.inr i) b ∈ ⋃ e, T.curve e '' T.domain e)
  have hint : T.domain e ∈ 𝓝 t := by
    rcases e with j | j
    · exact univ_mem
    · have hend : ∀ b' : Fin 2, t ≠ ((b' : ℕ) : ℝ) := by
        rintro b' rfl
        rcases hb' : T.endpoint (j, b') with ⟨c, p⟩ | k
        · refine hoffT c ⟨_, ?_, (he.symm.trans (T.attached j b' c p hb').2.2.1).symm⟩
          exact (T.label c).portPoint_mem p
        · exact (Fin.cast hT k).elim0
      have h0 := hend 0
      have h1 := hend 1
      exact Icc_mem_nhds (lt_of_le_of_ne ht.1 (by simpa using h0.symm))
        (lt_of_le_of_ne ht.2 (by simpa using h1))
  have hsub : ∀ u ∈ T.domain e, T.curve e u ∈ G.image := fun u hu =>
    .inl (hs.symm ▸ mem_iUnion.2 ⟨e, u, hu, rfl⟩)
  obtain ⟨ψ, hψt, -, -, hev⟩ := exists_parameterGerm hsub ht (fun c => he ▸ hoff c) hbG he.symm
  -- the change of parameter has an extremum there, so the strand stops
  have hv := (hev.self_of_nhdsWithin ht).2.2.1
  rw [nhdsWithin_eq_nhds.2 hint] at hev
  have hψ : ∀ᶠ u in 𝓝 t, ψ u ∈ Icc (0 : ℝ) 1 := hev.mono fun u hu => hu.1
  have hd : deriv ψ t = 0 := by
    rcases hb with hb | hb
    · exact IsLocalMin.deriv_eq_zero (hψ.mono fun u hu => by rw [hψt, hb]; exact hu.1)
    · exact IsLocalMax.deriv_eq_zero (hψ.mono fun u hu => by rw [hψt, hb]; exact hu.2)
  rw [derivWithin_of_mem_nhds hint, hd, zero_smul] at hv
  exact (T.linearIndependent_band e ht).ne_zero (0 : Fin 2) hv

end Canon.EmbeddedRibbonGraph

namespace Published2.Links.RibbonGraph

open Canon (EmbeddedRibbonGraph ClosedEmbeddedRibbonGraph CouponColour)
open Canon.Skein (RibbonPicture)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T : RibbonGraphB.InManifold V o}
  {G : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

/-- The ribbons of a picture have the points of its strands. -/
theorem HasPicture.image_strands (h : HasPicture T (RibbonPicture.ofGraph G)) :
    (fun z => z.1) '' T.strands = ⋃ e, G.curve e '' G.domain e := by
  refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨_, ⟨e, t, ht, r, hr, rfl⟩, hd, -⟩ := h.exists_ribbon z hz
    exact mem_iUnion.2 ⟨e, t, ht, (Bundle.TotalSpace.mk.inj hd).1⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := h.exists_strand _ ⟨e, t, ht, 1, one_pos, rfl⟩
    exact ⟨_, hn, rfl⟩

/-- The coupons of a picture cover the points of its squares. -/
theorem HasPicture.iUnion_coupons (h : HasPicture T (RibbonPicture.ofGraph G)) :
    ⋃ w ∈ T.coupons, range w.1 = ⋃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
  rw [h.coupons_eq]
  refine Set.ext fun x => ?_
  simp only [mem_iUnion]
  constructor
  · rintro ⟨w, ⟨_, ⟨c, rfl⟩, -, hs⟩, hx⟩
    obtain ⟨q, rfl⟩ := hs.range_eq.symm ▸ hx
    exact ⟨c, q, unitSquare_eq ▸ q.2, rfl⟩
  · rintro ⟨c, q, hq, rfl⟩
    exact ⟨(fun q => G.coupon c q, labelArrow (G.label c)), ⟨_, ⟨c, rfl⟩, rfl, .refl _⟩,
      ⟨q, unitSquare_eq ▸ hq⟩, rfl⟩

/-- **A figure has no free ends**: a graph given by curves and squares that is the picture of a
ribbon graph in an oriented three-manifold has none. -/
theorem HasPicture.numEnds_eq_zero [T2Space M] (h : HasPicture T (RibbonPicture.ofGraph G)) :
    G.numEnds = 0 := by
  obtain ⟨G', hG'⟩ := exists_graph_isPictureOf T
  have h' := hasPicture_ofGraph_iff.2 hG'
  exact EmbeddedRibbonGraph.numEnds_eq_zero_of_eq G'.2
    (h.image_strands.symm.trans h'.image_strands) (h.iUnion_coupons.symm.trans h'.iUnion_coupons)

/-- **Every ribbon graph of an oriented three-manifold is given by curves and squares.** -/
theorem exists_ofGraph_hasPicture (T : RibbonGraphB.InManifold V o) :
    ∃ G : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      HasPicture T (RibbonPicture.ofGraph G) :=
  (exists_graph_isPictureOf T).imp' Subtype.val fun _ => hasPicture_ofGraph_iff.2

end

/-- **The two notions of a ribbon graph agree on graphs without free ends.**  In a closed oriented
three-manifold a graph given by curves and squares is the picture of a `RibbonGraphB.InManifold`
exactly when none of its ends is free. -/
theorem exists_hasPicture_ofGraph_iff {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (G : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) :
    (∃ T : RibbonGraphB.InManifold V o, HasPicture T (RibbonPicture.ofGraph G)) ↔
      G.numEnds = 0 := by
  refine ⟨fun ⟨T, h⟩ => h.numEnds_eq_zero, fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isUprightIn o ⟨G, h⟩
  exact (exists_isPictureOf hφ).imp fun T => hasPicture_ofGraph_iff.2

end Published2.Links.RibbonGraph

end
