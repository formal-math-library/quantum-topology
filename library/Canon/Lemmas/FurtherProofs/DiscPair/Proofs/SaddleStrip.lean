/-
The strip of a saddle along a band lies between the two strands that the band joins.
-/
import Canon.Lemmas.Diagram.PresentsCurls
import Canon.Lemmas.Knot.Cobordism.Opposite
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.StrandPieces
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.StripSquare

/-!
# The strip of a saddle along a band

A saddle along the band `i` changes the drawing of `J` only over its region, and afterwards the
strands that the band cuts are no longer there.  So both have points over the region, where the
drawing consists of the two arcs of the saddle: one arc lies on the one strand, the other arc on the
other, and the strip between them is a square with its ends on these two strands.

## Main results

* `FurtherProofs.DiscPair.IsSaddleAt.exists_strip`: the strip.
-/

noncomputable section

open Set Diagram Knot Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

section General

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {h τ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- Over the region of a saddle the first link is the curve at the height of the saddle. -/
theorem IsSaddleAt.mem_carrier_iff (hE : IsSaddleAt F G E s e h τ γ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : vertProj x ∈ e '' unitSquare) :
    x ∈ F.link.carrier ↔ x 2 = h ∧ ∃ z, e z = vertProj x ∧ z 0 ^ 2 = γ (z 1) 0 := by
  rw [← hE.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ x hx, ← E.slice_zero]
  rfl

/-- Off the region of a saddle the two links are the same. -/
theorem IsSaddleAt.mem_carrier_iff_of_notMem (hE : IsSaddleAt F G E s e h τ γ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : vertProj x ∉ e '' unitSquare) :
    x ∈ F.link.carrier ↔ x ∈ G.link.carrier := by
  rw [← hE.2.2.1 1 ⟨zero_le_one, le_rfl⟩ x hx, ← E.slice_one]
  rfl

/-- The points of the first diagram in the region of a saddle are those of the curve. -/
theorem IsSaddleAt.exists_diagram_eq_iff (hE : IsSaddleAt F G E s e h τ γ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ unitSquare) :
    (∃ j t, F.diagram j t = e z) ↔ z 0 ^ 2 = γ (z 1) 0 := by
  constructor
  · rintro ⟨j, t, ht⟩
    have hx : vertProj (F.link j t) = e z := (F.isProjectionOf.1 j t).symm.trans ht
    obtain ⟨-, z', hz', h'⟩ := (hE.mem_carrier_iff (hx ▸ mem_image_of_mem e hz)).1
      (mem_iUnion.2 ⟨j, t, rfl⟩)
    rwa [e.injective (hz'.trans hx)] at h'
  · intro hzγ
    have hx : vertProj !₂[e z 0, e z 1, h] = e z := by
      ext k
      fin_cases k <;> rfl
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 ((hE.mem_carrier_iff (hx ▸ mem_image_of_mem e hz)).2
      ⟨rfl, z, hx.symm, hzγ⟩)
    exact ⟨j, t, by rw [F.isProjectionOf.1, ht, hx]⟩

/-- Over the region of a saddle the first link has the height of the saddle. -/
theorem IsSaddleAt.height_eq (hE : IsSaddleAt F G E s e h τ γ) {j : Fin F.n} {t : ℝ}
    (ht : F.diagram j t ∈ e '' unitSquare) : F.link j t 2 = h :=
  ((hE.mem_carrier_iff (F.isProjectionOf.1 j t ▸ ht)).1 (mem_iUnion.2 ⟨j, t, rfl⟩)).1

/-- The first diagram has no crossing in the region of a saddle. -/
theorem IsSaddleAt.notMem_crossings (hE : IsSaddleAt F G E s e h τ γ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ e '' unitSquare) : x ∉ F.diagram.crossings := by
  rintro ⟨j, j', t, t', rfl, ht', hne⟩
  refine hne (F.link.injective ?_)
  have h2 : F.link j t 2 = F.link j' t' 2 := (hE.height_eq hx).trans (hE.height_eq (ht' ▸ hx)).symm
  rw [F.isProjectionOf.1, F.isProjectionOf.1] at ht'
  ext k
  fin_cases k
  exacts [(congrArg (fun u => u 0) ht').symm, (congrArg (fun u => u 1) ht').symm, h2]

end General

variable {i : Fin 2} {F : Frame knotCode} {G : Frame (bandCode i)}
  {E : LinkCobordism F.link G.link}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {h τ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- No arc of the diagram after a band move joins the crossings that a strand cut by it joined. -/
theorem not_bandArcs_fst_eq : ∀ (i : Fin 2) (x : Fin 17 × ZMod 4) (j : Fin 4),
    ¬ (x.1 = (bandDarts i j).1 ∧
      (bandArcs i x).1 = (knotArcs (bandDarts i j).1 (bandDarts i j).2).1) := by
  decide +kernel

/-- The strands that a band move cuts join different crossings. -/
theorem bandDarts_fst_ne : ∀ (i : Fin 2) (j : Fin 4),
    (bandDarts i j).1 ≠ (knotArcs (bandDarts i j).1 (bandDarts i j).2).1 := by
  decide +kernel

/-- A strand that the band move cuts has a point over the region of the saddle. -/
theorem IsSaddleAt.exists_mem_strand (hE : IsSaddleAt F G E (bandStep i) e h τ γ) {j : Fin 4}
    (hd : knotCode.2.out (bandDarts i j) = true) :
    ∃ z ∈ F.strand (bandDarts i j), z ∈ e '' unitSquare := by
  by_contra! hno
  set d : knotCode.1.Dart := bandDarts i j
  obtain ⟨δ, hδ, hstr, hend, hfree⟩ := exists_strand_eq F hd
  -- the two diagrams have the same crossings
  have hpt : ∀ x : Fin 17 × ZMod 4, F.dartPoint x = G.dartPoint x := fun x =>
    ((hE.2.2.2.2.2.2.1 x x).1 ⟨rfl, rfl⟩).1
  have hcr : ∀ z ∈ G.diagram.crossings, z ∈ F.diagram.crossings := fun z hz => by
    obtain ⟨c, -, rfl⟩ := G.isMarking.2.2.2.2.1.surjOn hz
    exact (congrArg (· ∈ F.diagram.crossings) (hpt (c, 0))).mp (F.isMarking.mem_crossings _)
  -- so the strand is one of the second diagram
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => F.diagram (F.comp d) (F.par d + θ)
  have hf : Continuous f := (F.diagram.contDiff _).continuous.comp (by fun_prop)
  obtain ⟨d', hd', hsub⟩ := exists_subset_strand G rfl
    (isPreconnected_Ioo.image f hf.continuousOn : IsPreconnected (f '' Ioo 0 δ))
    ((nonempty_Ioo.2 hδ).image f) (by
      rintro _ ⟨θ, hθ, rfl⟩
      have hx := hno (f θ) (hstr ▸ mem_image_of_mem f (Ioo_subset_Icc_self hθ))
      have hp : f θ = vertProj (F.link (F.comp d) (F.par d + θ)) := F.isProjectionOf.1 _ _
      obtain ⟨k, t, ht⟩ := mem_iUnion.1 ((hE.mem_carrier_iff_of_notMem (hp ▸ hx)).1
        (mem_iUnion.2 ⟨_, _, rfl⟩))
      exact ⟨k, t, by rw [G.isProjectionOf.1, ht, hp]⟩)
    (disjoint_left.2 (by
      rintro _ ⟨θ, hθ, rfl⟩ hc
      exact hfree θ hθ (hcr _ hc)))
  have hcl : f '' Icc 0 δ ⊆ G.strand d' := by
    rw [← closure_Ioo hδ.ne]
    exact (image_closure_subset_closure_image hf).trans
      ((isClosed_strand G hd').closure_subset_iff.2 hsub)
  -- with the same ends
  have hends : ∀ x : Fin 17 × ZMod 4, F.dartPoint x ∈ f '' Icc 0 δ →
      x.1 = d'.1 ∨ x.1 = (bandArcs i d').1 := fun x hx => by
    rw [hpt] at hx
    exact (eq_dartPoint_of_mem_strand G hd' (hcl hx) (G.isMarking.mem_crossings _)).imp
      (fun he => G.isMarking.fst_eq_of_apply_eq he) fun he => G.isMarking.fst_eq_of_apply_eq he
  have h0 := hends d ⟨0, ⟨le_rfl, hδ.le⟩, by simp [f, Frame.dartPoint]⟩
  have h1 := hends (knotCode.1.edge d) ⟨δ, ⟨hδ.le, le_rfl⟩, hend⟩
  have hne := bandDarts_fst_ne i j
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact hne (h0.trans h1.symm)
  · exact not_bandArcs_fst_eq i d' j ⟨h0.symm, h1.symm⟩
  · exact not_bandArcs_fst_eq i (bandArcs i d') j
      ⟨h0.symm, (congrArg Prod.fst (bandArcs_bandArcs i d')).trans h1.symm⟩
  · exact hne (h0.trans h1.symm)

/-- The knot leaves its crossing along one dart on either strand that a band move cuts. -/
theorem exists_out_bandDarts : ∀ i : Fin 2, ∃ j j' : Fin 4,
    knotOut (bandDarts i j).1 (bandDarts i j).2 = true ∧
    knotOut (bandDarts i j').1 (bandDarts i j').2 = true ∧ bandDarts i j ≠ bandDarts i j' ∧
    (bandDarts i j = bandDarts i 0 ∨
      knotArcs (bandDarts i j).1 (bandDarts i j).2 = bandDarts i 0) ∧
    (bandDarts i j' = bandDarts i 2 ∨
      knotArcs (bandDarts i j').1 (bandDarts i j').2 = bandDarts i 2) := by
  decide +kernel

/-- **The strip of a saddle along a band** is an embedded square whose ends lie on the two strands
that the band move cuts. -/
theorem IsSaddleAt.exists_strip (hE : IsSaddleAt F G E (bandStep i) e h τ γ) :
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContinuousOn ρ unitSquare ∧ InjOn ρ unitSquare ∧
      ρ '' unitSquare = e '' stripShape (fun q => γ q 0) ∧
      (∀ z ∈ unitSquare, |z 0| < 1 → ∀ j s, F.diagram j s ≠ ρ z) ∧
      (∀ z ∈ unitSquare, z 0 = -1 → ρ z ∈ F.strand (bandDarts i 0) \ F.diagram.crossings) ∧
      (∀ z ∈ unitSquare, z 0 = 1 → ρ z ∈ F.strand (bandDarts i 2) \ F.diagram.crossings) ∧
      ∀ j s, F.diagram j s ∈ ρ '' unitSquare → F.link j s 2 = h := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hg : IsThroughProfile (fun q => γ q 0) ∨ IsCutProfile (fun q => γ q 0) :=
    hE.2.2.2.2.2.1.imp (fun h => (h 0 h0I).1 hE.1) fun h => (h 0 h0I).1 hE.1
  have hC : IsClosed {z ∈ unitSquare | z 0 ^ 2 = γ (z 1) 0} := by
    have : {z ∈ unitSquare | z 0 ^ 2 = γ (z 1) 0} =
        unitSquare ∩ e ⁻¹' ⋃ j, range (F.diagram j) := by
      ext z
      refine and_congr_right fun hz => (hE.exists_diagram_eq_iff hz).symm.trans ?_
      simp [mem_iUnion]
    rw [this]
    refine isCompact_unitSquare.isClosed.inter ((isClosed_iUnion_of_finite fun j => ?_).preimage
      e.toContinuousAffineEquiv.continuous)
    rw [← (F.diagram.periodic j).image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image (F.diagram.contDiff j).continuous).isClosed
  obtain ⟨ρ, hρ, hinj, himg, hends⟩ := exists_strip_square hg (hE.2.2.2.2.1 0 h0I) hC
  have hρI : ∀ z ∈ unitSquare, ρ z ∈ unitSquare := fun z hz =>
    (himg.subset (mem_image_of_mem ρ hz)).1
  have hon : ∀ z ∈ unitSquare, (∃ j t, F.diagram j t = e (ρ z)) ↔ |z 0| = 1 := fun z hz =>
    (hE.exists_diagram_eq_iff (hρI z hz)).trans (hends z hz)
  have hcr : ∀ z ∈ unitSquare, e (ρ z) ∉ F.diagram.crossings := fun z hz =>
    hE.notMem_crossings (mem_image_of_mem e (hρI z hz))
  have he : Continuous e := e.toContinuousAffineEquiv.continuous
  have hpair : ∀ {W : Type} [TopologicalSpace W] (f g : W → ℝ), Continuous f → Continuous g →
      Continuous fun t => !₂[f t, g t] := fun f g hf hg =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => by fin_cases l; exacts [hf, hg])
  -- each end of the strip lies on one strand
  have hside : ∀ k : ℝ, |k| = 1 → ∃ d, knotCode.2.out d = true ∧
      ∀ z ∈ unitSquare, z 0 = k → e (ρ z) ∈ F.strand d := fun k hk => by
    have hI : ∀ t ∈ Icc (-1 : ℝ) 1, !₂[k, t] ∈ unitSquare := fun t ht => ⟨hk.le, abs_le.2 ht⟩
    obtain ⟨d, hd, hsub⟩ := exists_subset_strand F rfl
      (K := (fun t => e (ρ !₂[k, t])) '' Icc (-1) 1) (isPreconnected_Icc.image _
        (he.comp_continuousOn (hρ.comp (hpair _ _ continuous_const continuous_id).continuousOn hI)))
      ((nonempty_Icc.2 (by norm_num)).image _) (by
        rintro _ ⟨t, ht, rfl⟩
        exact (hon _ (hI t ht)).2 hk) (disjoint_left.2 (by
        rintro _ ⟨t, ht, rfl⟩
        exact hcr _ (hI t ht)))
    refine ⟨d, hd, fun z hz hzk => hsub ⟨z 1, abs_le.1 hz.2, ?_⟩⟩
    have : !₂[k, z 1] = z := by
      ext l
      fin_cases l
      exacts [hzk.symm, rfl]
    show e (ρ !₂[k, z 1]) = _
    rw [this]
  -- each strand that is cut meets an end of the strip
  have hmeet : ∀ j, knotCode.2.out (bandDarts i j) = true →
      ∃ k : ℝ, |k| = 1 ∧ ∀ z ∈ unitSquare, z 0 = k → e (ρ z) ∈ F.strand (bandDarts i j) := by
    intro j hj
    obtain ⟨_, hx, y, hy, rfl⟩ := hE.exists_mem_strand hj
    have hyγ : y 0 ^ 2 = γ (y 1) 0 := (hE.exists_diagram_eq_iff hy).1 (by
      obtain ⟨θ, -, h, -⟩ := hx
      exact ⟨_, _, h.symm⟩)
    have hys : y ∈ stripShape (fun q => γ q 0) := by
      refine ⟨hy, ?_⟩
      rcases hg with hg | ⟨q₁, q₂, hq₁, hq, hq₂, hgq⟩
      · exact .inl ⟨hg, hyγ.le⟩
      · have hI : q₁ ∈ Icc (-1 : ℝ) 1 := ⟨hq₁.le, (hq.trans hq₂).le⟩
        exact .inr ⟨⟨q₁, hI, ((hgq q₁ hI).2.2 (.inl rfl)).le⟩, hyγ.ge⟩
    obtain ⟨z, hz, rfl⟩ := himg.symm.subset hys
    have hz1 := (hends z hz).1 hyγ
    obtain ⟨d, hd, hsub⟩ := hside (z 0) hz1
    obtain rfl := eq_of_mem_strand F hd hj (hsub z hz rfl) hx (hcr z hz)
    exact ⟨z 0, hz1, hsub⟩
  obtain ⟨j, j', hj, hj', hne, h0, h2⟩ := exists_out_bandDarts i
  obtain ⟨k, hk, hka⟩ := hmeet j hj
  obtain ⟨k', hk', hkc⟩ := hmeet j' hj'
  have hkk : k' = -k := by
    refine (abs_eq_abs.1 (hk'.trans hk.symm)).resolve_left fun h => hne ?_
    subst h
    have hz : !₂[k', 0] ∈ unitSquare := ⟨hk.le, by simp⟩
    exact eq_of_mem_strand F hj hj' (hka _ hz rfl) (hkc _ hz rfl) (hcr _ hz)
  have hedge : ∀ {x y : Fin 17 × ZMod 4}, knotCode.2.out x = true →
      (x = y ∨ knotArcs x.1 x.2 = y) → F.strand x ⊆ F.strand y := by
    rintro x y hx (rfl | rfl)
    exacts [subset_rfl, strand_subset_strand_edge F hx]
  set r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => !₂[-k * z 0, z 1]
  have hk2 : k * k = 1 := by rw [← abs_mul_abs_self, hk, one_mul]
  have hrI : ∀ z ∈ unitSquare, r z ∈ unitSquare := fun z hz =>
    ⟨by simpa [r, abs_mul, hk] using hz.1, hz.2⟩
  have hrr : ∀ z, r (r z) = z := fun z => by
    ext l
    fin_cases l
    · show -k * (-k * z 0) = z 0
      linear_combination z 0 * hk2
    · rfl
  have hr : Continuous r := hpair _ _ (by fun_prop) (by fun_prop)
  refine ⟨fun z => e (ρ (r z)), he.comp_continuousOn (hρ.comp hr.continuousOn hrI),
    fun z hz z' hz' h => ?_, ?_, fun z hz hz0 j s h => hz0.ne ?_,
    fun z hz hz0 => ⟨hedge hj h0 (hka _ (hrI z hz) ?_), hcr _ (hrI z hz)⟩,
    fun z hz hz0 => ⟨hedge hj' h2 (hkc _ (hrI z hz) ?_), hcr _ (hrI z hz)⟩, ?_⟩
  · rw [← hrr z, ← hrr z', hinj (hrI z hz) (hrI z' hz') (e.injective h)]
  · rw [← himg]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_image_of_mem e (mem_image_of_mem ρ (hrI z hz))
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨r z, hrI z hz, congrArg (fun u => e (ρ u)) (hrr z)⟩
  · have := (hon _ (hrI z hz)).1 ⟨j, s, h⟩
    simpa [r, abs_mul, hk] using this
  · show -k * z 0 = k
    rw [hz0]
    ring
  · show -k * z 0 = k'
    rw [hz0, hkk]
    ring
  · rintro j s ⟨z, hz, h⟩
    exact hE.height_eq (h ▸ mem_image_of_mem e (hρI _ (hrI z hz)))

end FurtherProofs.DiscPair

end
